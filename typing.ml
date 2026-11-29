(** Static type checking of Mini Go programs (TODO) *)

open Format
open Lib
open Ast
open Tast

let debug = ref false

let dummy_loc = Lexing.dummy_pos, Lexing.dummy_pos

exception Error of Ast.location * string

(** use this function to report errors; it is a printf-like function, eg.

    errorm ~loc "bad arity %d for function %s" n f

*)
let errorm ?(loc=dummy_loc) f =
  Format.kasprintf (fun s -> raise (Error (loc, s))) ("@[" ^^ f ^^ "@]")

(** use this function to create variable, so that they all have a
    unique id if field `v_id` *)
let new_var : string -> Ast.location -> typ -> var =
  let id = ref 0 in
  fun x loc ty ->
    incr id;
    { v_name = x; v_id = !id; v_loc = loc; v_typ = ty;
      v_used = false; v_addr = false; v_ofs= -1 }

type env = {
  functions: (string, function_) Hashtbl.t;
  vars: var M.t;
  structs: (string, structure) Hashtbl.t;
  return_type: typ list;
  current_scope: S.t; (* Track variables in current block *)
  fmt_imported: bool;
  fmt_used: bool ref;
}

let rec types_equal t1 t2 =
  match t1, t2 with
  | Tint, Tint | Tbool, Tbool | Tstring, Tstring | Tnil, Tnil -> true
  | Tptr p1, Tptr p2 -> types_equal p1 p2
  | Tstruct s1, Tstruct s2 -> s1 == s2
  | Tmany l1, Tmany l2 -> 
      List.length l1 = List.length l2 && List.for_all2 types_equal l1 l2
  | _, _ -> false

let types_compatible t1 t2 =
  (* t1 is actual, t2 is expected *)
  match t1, t2 with
  | Tnil, Tptr _ -> true
  | _, _ -> types_equal t1 t2

let rec type_type env = function
  | PTident { id = "int"; _ } -> Tint
  | PTident { id = "bool"; _ } -> Tbool
  | PTident { id = "string"; _ } -> Tstring
  | PTptr ty -> Tptr (type_type env ty)
  | PTident { id; loc } ->       
    (* Check if it is a struct defined in environment *)
      try 
        let s = Hashtbl.find env.structs id in 
        Tstruct s
      with Not_found -> 
        errorm ~loc "unknown type %s" id

(* returns a expr *)
let typecheck_const c = match c with
| Cbool b -> {
    expr_desc = TEconstant c;
    expr_typ = Tbool;
  }
| Cint i -> {
    expr_desc = TEconstant c;
    expr_typ = Tint;
  }
| Cstring s -> {
    expr_desc = TEconstant c;
    expr_typ = Tstring;
  }

(* returns a expr *)
let rec typecheck_expr env (expr:pexpr) =
  match expr.pexpr_desc with
  | PEconstant c -> typecheck_const c

  | PEbinop (b, e1, e2) -> 
    let te1 = typecheck_expr env e1 in
    let te2 = typecheck_expr env e2 in
    let typ = match b with
      | Badd | Bsub | Bmul | Bdiv | Bmod ->
        if te1.expr_typ = Tint && te2.expr_typ = Tint then Tint
        else errorm ~loc:expr.pexpr_loc "type error in binary operator"
      | Beq | Bne ->
        let t1 = te1.expr_typ in
        let t2 = te2.expr_typ in
        let valid = match t1, t2 with
          | _, _ when types_equal t1 t2 && t1 <> Tnil -> true
          | Tptr p1, Tptr p2 when types_equal p1 p2 -> true (* pointer equality *)
          | Tptr _, Tnil -> true
          | Tnil, Tptr _ -> true
          | _, _ -> false
        in
        if valid then Tbool
        else errorm ~loc:expr.pexpr_loc "type error in binary operator"
      | Blt | Ble | Bgt | Bge ->
        if te1.expr_typ = Tint && te2.expr_typ = Tint then Tbool
        else errorm ~loc:expr.pexpr_loc "type error in binary operator"
      | Band | Bor ->
        if te1.expr_typ = Tbool && te2.expr_typ = Tbool then Tbool
        else errorm ~loc:expr.pexpr_loc "type error in binary operator"
    in
    { expr_desc = TEbinop (b, te1, te2); expr_typ = typ }

  | PEunop (u, e) ->
    let te = typecheck_expr env e in
    let typ = match u with
      | Uneg -> if te.expr_typ = Tint then Tint else errorm ~loc:expr.pexpr_loc "type error in unary operator"
      | Unot -> if te.expr_typ = Tbool then Tbool else errorm ~loc:expr.pexpr_loc "type error in unary operator"
      | Uamp -> 
        let is_lvalue = match te.expr_desc with
          | TEident v -> v.v_addr <- true; true
          | TEdot _ -> true
          | TEunop (Ustar, _) -> true
          | _ -> false 
        in
        if is_lvalue then Tptr te.expr_typ else errorm ~loc:expr.pexpr_loc "cannot take the address"
      | Ustar ->           
        (* Rule: e : *t and e != nil *)
        (match te.expr_typ with
          | Tptr t -> t
          | Tnil -> errorm ~loc:e.pexpr_loc "cannot dereference nil"
          | _ -> errorm ~loc:expr.pexpr_loc "type error: expected pointer")
    in
    { expr_desc = TEunop (u, te); expr_typ = typ }

  | PEdot (e, ident) ->
      let te = typecheck_expr env e in
      let s_fields = match te.expr_typ with
        | Tstruct s -> 
            (* Case 1: Direct struct *)
            s.s_fields
        | Tptr (Tstruct s) -> 
            (* Case 2: Pointer to struct *)
            s.s_fields
        | Tnil -> errorm ~loc:e.pexpr_loc "cannot access field of nil"
        (* case 3: TEdot (te, f) should be recognized as an
         L-value by the Uamp case (check TEdot _ -> true) *)
        | _ -> errorm ~loc:e.pexpr_loc "type error: expected struct or pointer to struct"
      in
      begin try
        let f = Hashtbl.find s_fields ident.id in
        { expr_desc = TEdot (te, f); expr_typ = f.f_typ }
      with Not_found ->
        errorm ~loc:ident.loc "struct has no field named %s" ident.id
      end

  | PEcall (ident, args) -> typecheck_call env ident args
  | PEident ident ->
    (if ident.id = "_" then errorm ~loc:ident.loc "cannot use _ as value";
    try
       let v = M.find ident.id env.vars in
       v.v_used <- true; (* Mark as used *)
       { expr_desc = TEident v; expr_typ = v.v_typ }
     with Not_found ->
       errorm ~loc:ident.loc "variable %s not found" ident.id)

  | PEnil -> { expr_desc = TEnil; expr_typ = Tnil }

  | PEblock _ | PEvars _ | PEassign _ | PEincdec _ | PEskip | PEif _ | PEreturn _ | PEfor _ ->
      (* Statements in expr ctxt (e.g. inside a block-list used as body) *)
       let (_, te) = typecheck_stmt env expr in
       te



and typecheck_stmt env stmt = 
  match stmt.pexpr_desc with
  | PEskip -> (env, { expr_desc = TEskip; expr_typ = Tnil })
  
  | PEblock el ->
      let rec loop env l = match l with
      | [] -> []
      | s :: sl ->
        let (env', te) = typecheck_stmt env s in
        te :: loop env' sl
      in
      (* Block creates new scope: reset current_scope *)
      let env_inner = { env with current_scope = S.empty } in
      let el' = loop env_inner el in
      
      S.iter (fun id ->
        let v = M.find id env_inner.vars in
        if not v.v_used then errorm ~loc:v.v_loc "unused variable %s" id
      ) env_inner.current_scope;

      (* Return ORIGINAL env, because block scope ends and we don't leak vars *)
      (env, { expr_desc = TEblock el'; expr_typ = Tnil })

  | PEincdec (e, op) ->
      let te = typecheck_expr env e in
      if te.expr_typ <> Tint then
        errorm ~loc:e.pexpr_loc "increment/decrement expects int";
      
      (* check if l-value *)
      let is_lvalue = match te.expr_desc with
        | TEident _ | TEdot _ | TEunop (Ustar, _) -> true
        | _ -> false
      in
      if not is_lvalue then
        errorm ~loc:e.pexpr_loc "increment/decrement expects lvalue";
        
      (env, { expr_desc = TEincdec (te, op); expr_typ = Tnil })

  | PEassign (lv, rv) ->
       let tlv = List.map (typecheck_expr env) lv in
       let trv = List.map (typecheck_expr env) rv in
       
       (* 1. l-value check *)
       List.iter (fun e -> 
         let is_lvalue = match e.expr_desc with
          | TEident _ | TEdot _ | TEunop (Ustar, _) -> true
          | _ -> false in
         if not is_lvalue then errorm ~loc:stmt.pexpr_loc "assignment to non-lvalue"
       ) tlv;

       (* 2. arity and type check *)
       if List.length trv = 1 && List.length tlv > 1 then
         (* case: function call returning multiple values *)
         (* e1, e2 = f() *)
         match (List.hd trv).expr_typ with
         | Tmany tys ->
            if List.length tlv <> List.length tys then
              errorm ~loc:stmt.pexpr_loc "assignment count mismatch: expected %d, got %d" (List.length tlv) (List.length tys);
            List.iter2 (fun le ty ->
               if not (types_compatible le.expr_typ ty) then
                 errorm ~loc:stmt.pexpr_loc "type mismatch in assignment"
            ) tlv tys
         | _ -> errorm ~loc:stmt.pexpr_loc "assignment count mismatch"
       else begin
         (* case: standard 1-to-1 assignment *)
         (* e1, e2, ... = v1, v2, ... *)
         if List.length trv <> List.length tlv then
             errorm ~loc:stmt.pexpr_loc "assignment count mismatch";
         
         List.iter2 (fun le re ->
             match re.expr_typ with
             | Tmany _ -> errorm ~loc:stmt.pexpr_loc "multiple-value function call in single-value context"
             | ty -> 
                if not (types_compatible re.expr_typ le.expr_typ) then
                  errorm ~loc:stmt.pexpr_loc "type mismatch in assignment"
         ) tlv trv
       end;

       (env, { expr_desc = TEassign (tlv, trv); expr_typ = Tnil })

  | PEif (cond, e_then, e_else) ->
       let t_cond = typecheck_expr env cond in
       if t_cond.expr_typ <> Tbool then 
         errorm ~loc:cond.pexpr_loc "non-bool used as condition";
       
       (* scope: branches have their own scope *)
       let (_, t_then) = typecheck_stmt env e_then in
       let (_, t_else) = typecheck_stmt env e_else in
       
       (env, { expr_desc = TEif (t_cond, t_then, t_else); expr_typ = Tnil })
 
  | PEfor (cond, body) ->
       let t_cond = typecheck_expr env cond in
       if t_cond.expr_typ <> Tbool then 
         errorm ~loc:cond.pexpr_loc "non-bool used as condition";
       
       let (_, t_body) = typecheck_stmt env body in
       (env, { expr_desc = TEfor (t_cond, t_body); expr_typ = Tnil })

  | PEreturn exprs ->
       let expected = env.return_type in 
       let texps = List.map (typecheck_expr env) exprs in
       let actual_types = match texps with
         | [{ expr_typ = Tmany tl }] -> tl 
         | _ -> List.map (fun e -> e.expr_typ) texps
       in
       if List.length actual_types <> List.length expected then
         errorm ~loc:stmt.pexpr_loc "return count mismatch";
       List.iter2 (fun t_act t_exp ->
         if not (types_compatible t_act t_exp) then
           errorm ~loc:stmt.pexpr_loc "type mismatch in return"
       ) actual_types expected;
       (env, { expr_desc = TEreturn texps; expr_typ = Tnil })

  | PEvars (ids, ty_opt, exprs) ->
       let texps = List.map (typecheck_expr env) exprs in

       let (var_types, texps) = match ty_opt, exprs with
         | None, [] -> errorm ~loc:stmt.pexpr_loc "syntax error: var declaration needs type or init"
         

         (* Γ ⊢ τ bf Γ + x1 : τ, . . . , xn : τ ⊢ {s2; . . . ; sm}
              Γ ⊢ {var x1, . . . , xn τ ; s2; . . . ; sm} *)
         | Some pty, [] -> 
             let ty = type_type env pty in
             (List.map (fun _ -> ty) ids, [])
             

         (* ∀i, ei ̸= nil ∀i, Γ ⊢ ei : τi Γ + x1 : τ1, . . . , xn : τn ⊢ {s2; . . . ; sm}
                  Γ ⊢ {var x1, . . . , xn = e1, . . . , en; s2; . . . ; sm} *)
          
          (* Γ ⊢ f(e1, . . . , ek) ⇒ τ1, . . . , τn Γ + x1 : τ1, . . . , xn : τn ⊢ {s2; . . . ; sm}
               Γ ⊢ {var x1, . . . , xn = f(e1, . . . , ek); s2; . . . ; sm} *)
         | None, _ ->
             let types = match texps with
                (* handle function call f(...) => (t1, ..., tn) *)
               | [{ expr_typ = Tmany tl }] -> tl
               (* handle list of expressions e1, ..., en *)
               | _ -> List.map (fun e -> e.expr_typ) texps
             in
             (* check arity: n variables = n return values *)
             if List.length ids <> List.length types then
               errorm ~loc:stmt.pexpr_loc "assignment count mismatch";
             (* ensure no untyped nil usage *) 
             List.iter (fun t -> if t = Tnil then errorm ~loc:stmt.pexpr_loc "use of untyped nil") types;
             (types, texps)


         (* Γ ⊢ τ bf ∀i, Γ ⊢ ei: τ Γ + x1 : τ, . . . , xn : τ ⊢ {s2; . . . ; sn}
              Γ ⊢ {var x1, . . . , xn τ = e1, . . . , en; s2; . . . ; sn} *)

         (* Γ ⊢ τ bf Γ ⊢ f(e1, . . . , ek) ⇒ τn Γ + x1 : τ, . . . , xn : τ ⊢ {s2; . . . ; sm}
               Γ ⊢ {var x1, . . . , xn τ = f(e1, . . . , ek); s2; . . . ; sm} *)
         | Some pty, _ ->
            (* 1. check tau is well-formed (bf) *)
             let ty = type_type env pty in
             (* 2. determine types of RHS *)
             let types = match texps with
                (* handle function call f(...) => (t1, ..., tn) *)
               | [{ expr_typ = Tmany tl }] -> tl
               (* handle list of expressions e1, ..., en *)
               | _ -> List.map (fun e -> e.expr_typ) texps
             in
             (* check arity: n variables = n return values *)
             if List.length ids <> List.length types then
               errorm ~loc:stmt.pexpr_loc "assignment count mismatch";
             (* check types: all return values must match tau *)
             (* corresponds to checking that the result is tau^n *)
             List.iter (fun t ->
                if not (types_compatible t ty) then
                  errorm ~loc:stmt.pexpr_loc "type mismatch in var declaration") types;
             (List.map (fun _ -> ty) ids, texps)
       in
       
       let (env', vars) = List.fold_left2 (fun (e, vs) ident ty ->
          if ident.id = "_" then (* _ is allowed and doesnt conflict *)
            let v = new_var ident.id ident.loc ty in
            (e, v :: vs)
          else begin
             (* check local scope for dupl *)
             if S.mem ident.id e.current_scope then
               errorm ~loc:ident.loc "redeclaration of variable %s in this block" ident.id;
             
             let v = new_var ident.id ident.loc ty in
             let next_scope = S.add ident.id e.current_scope in
             let next_vars = M.add ident.id v e.vars in
             ({ e with vars = next_vars; current_scope = next_scope }, v :: vs)
          end
       ) (env, []) ids var_types in
       
       let vars = List.rev vars in
       
       let decl = { expr_desc = TEvars vars; expr_typ = Tnil } in
       
       if texps = [] then (env', decl)
       else
         let lhs = List.map (fun v -> { expr_desc = TEident v; expr_typ = v.v_typ }) vars in
         let assign = { expr_desc = TEassign (lhs, texps); expr_typ = Tnil } in
         (env', { expr_desc = TEblock [decl; assign]; expr_typ = Tnil })

  | _ -> 
      (* expr stmt *)
      let te = typecheck_expr env stmt in
      (env, te)

(* returns a expr *)
and typecheck_call env ident (args:pexpr list) =
  if ident.id = "new" then begin
    match args with
    | [{ pexpr_desc = PEident { id = s_name; loc }; _ }] ->
       (try
          let s = Hashtbl.find env.structs s_name in
          { expr_desc = TEnew (Tstruct s); expr_typ = Tptr (Tstruct s) }
        with Not_found -> errorm ~loc:ident.loc "unknown struct %s" s_name)
    | _ -> errorm ~loc:ident.loc "new expects a single type identifier"
  end 
  else begin
    let targs = (List.map (fun e -> typecheck_expr env e) args) in
    if ident.id = "fmt.Print" then
      begin
        if not env.fmt_imported then errorm ~loc:ident.loc "fmt.Print used but fmt not imported";
        env.fmt_used := true;
        let param_types = match targs with
        | [{ expr_typ = Tmany tl }] -> tl
        | _ -> List.map (fun e -> e.expr_typ) targs
      in
      (* fake a function type for that particular call *)
      let fvars : var list = List.map (
        fun ty -> new_var (* not important name *)"t" ident.loc ty
        ) param_types in
      let ftype: function_ = {
        fn_name = "fmt.Print";
        fn_params = fvars;
        fn_typ = [];
      } in
      {
        expr_desc = TEcall (ftype, targs);
        expr_typ = Tnil;
      }
      end
    else
      try
        let f = Hashtbl.find env.functions ident.id in
        
        let actual_types = match targs with
          (* case: f(g()) where g -> multiple values matching f's params *)
          | [{ expr_typ = Tmany tl }] when List.length tl = List.length f.fn_params -> tl
          (* case: standard f(e1, e2, ...) *)
          | _ -> List.map (fun e -> e.expr_typ) targs
        in
        
        if List.length f.fn_params <> List.length actual_types then
        errorm ~loc:ident.loc "bad arity %d for function %s" (List.length actual_types) ident.id;
        
      List.iter2 (fun given_type param ->
        if not (types_compatible given_type param.v_typ) then
          errorm ~loc:ident.loc "type mismatch in function call %s" ident.id
      ) actual_types f.fn_params;

      let typ = match f.fn_typ with
        | [] -> Tnil
        | [t] -> t
        | l -> Tmany l
      in
      { expr_desc = TEcall (f, targs);
       expr_typ = typ; }
    with Not_found ->
      errorm ~loc:ident.loc "function %s not found" ident.id
  end


let rec stmt_returns e = match e.expr_desc with
  | TEreturn _ -> true
  | TEblock el -> List.exists stmt_returns el
  | TEif (_, t, e) -> stmt_returns t && stmt_returns e
  | TEfor (c, _) -> 
      (match c.expr_desc with
       | TEconstant (Cbool true) -> true
       | _ -> false)
  | _ -> false

let register_func env (pfunc: pfunc) =
  if Hashtbl.mem env.functions pfunc.pf_name.id then
    errorm ~loc:pfunc.pf_name.loc "Function already declared";
  let params = List.map (fun (id, ty) ->
    let v = new_var id.id id.loc (type_type env ty) in
    v.v_used <- true;
    v
  ) pfunc.pf_params in
  (* Check for duplicate parameter names *)
  ignore (List.fold_left (fun acc v ->
    if M.mem v.v_name acc then
      errorm ~loc:v.v_loc "Duplicate parameter name %s" v.v_name
    else M.add v.v_name v acc
  ) M.empty params);
  let ret_types = List.map (type_type env) pfunc.pf_typ in
  let ftype : function_ = {
    fn_name = pfunc.pf_name.id;
    fn_params = params;
    fn_typ = ret_types;
  } in
  Hashtbl.add env.functions pfunc.pf_name.id ftype


let typecheck_func env (pfunc: pfunc) =
  let ftype = Hashtbl.find env.functions pfunc.pf_name.id in
  let params = ftype.fn_params in
  let ret_types = ftype.fn_typ in
 
  let vars = List.fold_left
    (fun acc v -> M.add v.v_name v acc)
    env.vars params in
  let param_scope = List.fold_left (fun acc v -> S.add v.v_name acc) S.empty params in
  let env_body = { env with vars; return_type = ret_types; current_scope = param_scope } in
 
  let e = match pfunc.pf_body.pexpr_desc with
    | PEblock stmts ->
         let rec loop env l = match l with
           | [] -> (env, [])
           | s :: sl ->
             let (env', te) = typecheck_stmt env s in
             let (env_final, tail) = loop env' sl in
             (env_final, te :: tail)
         in
         let (env_final, el') = loop env_body stmts in
         S.iter (fun id ->
           let v = M.find id env_final.vars in
           let is_param = List.exists (fun p -> p.v_id = v.v_id) params in
           if not v.v_used && not is_param then 
             errorm ~loc:v.v_loc "unused variable %s" id
         ) env_final.current_scope;
         { expr_desc = TEblock el'; expr_typ = Tnil }
    | _ -> typecheck_expr env_body pfunc.pf_body
  in
 
  if ret_types <> [] && not (stmt_returns e) then
    errorm ~loc:pfunc.pf_name.loc "function %s missing return" pfunc.pf_name.id;
  TDfunction (ftype, e)


let register_struct env (ps: pstruct) =
  if Hashtbl.mem env.structs ps.ps_name.id then
    errorm ~loc:ps.ps_name.loc "struct %s already defined" ps.ps_name.id;
  
  let s = {
    s_name = ps.ps_name.id;
    s_fields = Hashtbl.create 5;
    s_size = 0; (* compute later *)
    s_list = []; (* compute later *)
  } in
  Hashtbl.add env.structs ps.ps_name.id s

let check_recursive_struct s =
  let rec visit path st =
     List.iter (fun f ->
       match f.f_typ with
       | Tstruct inner ->
          if List.mem inner.s_name path then 
             errorm ~loc:dummy_loc "invalid recursive type %s" s.s_name;
          visit (inner.s_name :: path) inner
       | _ -> ()
     ) st.s_list
  in
  visit [s.s_name] s

let typecheck_struct env (ps: pstruct) =
  let s = Hashtbl.find env.structs ps.ps_name.id in
  
  let fields = List.map (fun (id, ty) ->
    { f_name = id.id; f_typ = type_type env ty; f_ofs = 0 }
  ) ps.ps_fields in
  List.iter (fun f ->
    if Hashtbl.mem s.s_fields f.f_name then
      errorm ~loc:ps.ps_name.loc "duplicate field %s" f.f_name;
    Hashtbl.add s.s_fields f.f_name f
  ) fields;
  s.s_list <- fields;
  check_recursive_struct s;
  TDstruct s
  
(* returns a tdecl *)
let typecheck_decl env = function
| PDfunction pfunc -> typecheck_func env pfunc
| PDstruct pstruct -> TDstruct (Hashtbl.find env.structs pstruct.ps_name.id)

let file ~debug:b (imp, dl : Ast.pfile) : Tast.tfile =
  debug := b;
  let env = {
    functions = Hashtbl.create 7;
    vars = M.empty;
    structs = Hashtbl.create 7;
    return_type = [];
    current_scope = S.empty;
    fmt_imported = imp;
    fmt_used = ref false;
  } in
 
  (* Pass 1: register struct names *)
  List.iter (function PDstruct s -> register_struct env s | _ -> ()) dl;
  (* Pass 2: fill struct fields *)
  List.iter (function PDstruct s -> ignore (typecheck_struct env s) | _ -> ()) dl;
  (* Pass 3: register all function signatures (enables mutual recursion) *)
  List.iter (function PDfunction f -> register_func env f | _ -> ()) dl;
  (* Pass 4: typecheck all function bodies *)
  let tdl = List.map (fun d -> typecheck_decl env d) dl in
  
  if env.fmt_imported && not !(env.fmt_used) then
     errorm ~loc:dummy_loc "fmt imported but not used";
 
  if not (Hashtbl.mem env.functions "main") then
     errorm ~loc:dummy_loc "main function missing";
     
  let main = Hashtbl.find env.functions "main" in
  if main.fn_params <> [] then 
    errorm ~loc:dummy_loc "main function must not have arguments";
  if main.fn_typ <> [] then
    errorm ~loc:dummy_loc "main function must not have return value";
 
  tdl