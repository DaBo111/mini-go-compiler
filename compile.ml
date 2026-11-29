(** Code generation for Mini Go programs *)
 
open Format
open Ast
open Tast
open X86_64
 
let debug = ref false
 
let iter f = List.fold_left (fun code x -> code ++ f x) nop
 
let new_label =
  let r = ref 0 in fun () -> incr r; "L_" ^ string_of_int !r
 
let sizeof = 8
 
(* Helper to concat code and data *)
let concat_code_data
    ?(start_code=nop)
    ?(start_data=nop)
    ?(finish_code=nop)
    ?(finish_data=nop)
    (f:'a -> text*data) (ll:'a list): text*data =
  let (code,data) = List.fold_left (fun (code, data) e ->
      let (argscode, argsdata) = f e in (code ++ argscode, data ++ argsdata)
  ) (start_code, start_data) ll in
  (code ++ finish_code, data ++ finish_data)
 
(* Generate function label *)
let function_label name =
  if name = "main" then "main.main"
  else if String.contains name '.' then name
  else "main." ^ name
 

let rec typ_key = function
  | Tint      -> "int"
  | Tbool     -> "bool"
  | Tstring   -> "string"
  | Tnil      -> "nil"
  | Tstruct s -> "S:" ^ s.s_name
  | Tptr t    -> "*" ^ typ_key t
  | Tmany _   -> "many"

(* Map to store variable offsets *)
type context = {
  offsets:      (int,    int) Hashtbl.t; (* v_id   -> offset *)
  name_offsets: (string, int) Hashtbl.t; (* v_name -> offset, latest TEvars wins *)
  aux_slots:    (string, int) Hashtbl.t; (* typ_key(inner_ty) -> offset of aux var *)
  mutable frame_size: int;
}
let create_context () = {
  offsets      = Hashtbl.create 16;
  name_offsets = Hashtbl.create 8;
  aux_slots    = Hashtbl.create 4;
  frame_size   = 0;
}

(* Called from TEvars: always fresh slot. Later scopes overwrite name_offsets,
   but earlier vars are already in offsets so TEident finds them by v_id. *)
let alloc_var_decl ctx v =
  if !debug then
    Printf.eprintf "alloc_var: id=%-3d name=%-12s addr=%b v_ofs_before=%-4d\n%!"
      v.v_id v.v_name v.v_addr v.v_ofs;
  match Hashtbl.find_opt ctx.offsets v.v_id with
  | Some ofs -> v.v_ofs <- ofs  (* duplicate TEvars traversal, just sync *)
  | None ->
      ctx.frame_size <- ctx.frame_size + sizeof;
      let o = - ctx.frame_size in
      Hashtbl.add ctx.offsets v.v_id o;
      Hashtbl.replace ctx.name_offsets v.v_name o;
      (* If this is a Rewrite aux var (name="auxN", type=*T), register
         typ_key(T) → slot so leaked v_addr vars of type T can find it. *)
      (match v.v_typ with
       | Tptr inner_ty
         when (let n = v.v_name in
               String.length n >= 3 && String.sub n 0 3 = "aux") ->
           Hashtbl.replace ctx.aux_slots (typ_key inner_ty) o
       | _ -> ());
      v.v_ofs <- o

(* Called from TEident: find by v_id first (normal case), then by type-keyed
   aux_slots (leaked v_addr var), then by name (other Rewrite duplicates). *)
let alloc_var_use ctx v =
  if !debug then
    Printf.eprintf "alloc_var: id=%-3d name=%-12s addr=%b v_ofs_before=%-4d\n%!"
      v.v_id v.v_name v.v_addr v.v_ofs;
  match Hashtbl.find_opt ctx.offsets v.v_id with
  | Some ofs -> v.v_ofs <- ofs
  | None ->
      let ofs =
        if v.v_addr then
          (* Leaked heap-relocated var: find the aux slot that holds its heap ptr *)
          match Hashtbl.find_opt ctx.aux_slots (typ_key v.v_typ) with
          | Some existing -> existing
          | None ->
              (* fallback to name *)
              (match Hashtbl.find_opt ctx.name_offsets v.v_name with
               | Some existing -> existing
               | None ->
                   ctx.frame_size <- ctx.frame_size + sizeof;
                   let o = - ctx.frame_size in
                   Hashtbl.replace ctx.name_offsets v.v_name o; o)
        else
          (* Non-v_addr Rewrite dup: find by name *)
          (match Hashtbl.find_opt ctx.name_offsets v.v_name with
           | Some existing -> existing
           | None ->
               ctx.frame_size <- ctx.frame_size + sizeof;
               let o = - ctx.frame_size in
               Hashtbl.replace ctx.name_offsets v.v_name o; o)
      in
      Hashtbl.add ctx.offsets v.v_id ofs;
      v.v_ofs <- ofs

(* Allocate local variables *)
let alloc_vars ctx tfunc tbody =
  if !debug then
    Printf.eprintf "\n=== alloc_vars for %s ===\n%!" tfunc.fn_name;
  (* Stack-based ABI: ALL params live above rbp at rbp+16, rbp+24, ...
     store them in the hashtable so that if a duplicate TEident object
     for a parameter is encountered during traverse, alloc_var will sync
     its v_ofs correctly instead of wrongly allocating it as a local. *)
  List.iteri (fun i v ->
    let ofs = 16 + i * sizeof in
    v.v_ofs <- ofs;
    Hashtbl.add ctx.offsets v.v_id ofs;
    (* also register by name so Rewrite duplicates of params share this slot *)
    if not (Hashtbl.mem ctx.name_offsets v.v_name) then
      Hashtbl.add ctx.name_offsets v.v_name ofs
  ) tfunc.fn_params;

  let rec traverse e = match e.expr_desc with
    | TEvars vl           -> List.iter (alloc_var_decl ctx) vl  (* decl *)
    | TEident v           -> alloc_var_use ctx v                 (* use  *)
    | TEblock el          -> List.iter traverse el
    | TEif (e1, e2, e3)   -> traverse e1; traverse e2; traverse e3
    | TEfor (e1, e2)      -> traverse e1; traverse e2
    | TEreturn el         -> List.iter traverse el
    | TEassign (l1, l2)   -> List.iter traverse l1; List.iter traverse l2
    | TEcall (_, el)      -> List.iter traverse el
    | TEprint el          -> List.iter traverse el
    | TEbinop (_, e1, e2) -> traverse e1; traverse e2
    | TEunop (_, e1)      -> traverse e1
    | TEdot (e, _)        -> traverse e
    | TEincdec (e, _)     -> traverse e
    | _ -> ()
  in
  traverse tbody;
  (* Align frame size to 16 bytes *)
  if ctx.frame_size mod 16 <> 0 then ctx.frame_size <- ctx.frame_size + 8

let current_epilogue = ref ""
 

let rec compile_lvalue e : text * data =
  match e.expr_desc with
  | TEident v when v.v_addr && v.v_ofs < 0 ->
      (* Local heap-relocated by Rewrite: slot holds heap ptr = address of storage *)
      (movq (ind ~ofs:v.v_ofs rbp) !%rdi, nop)
  | TEident v ->
      (* Param (v_ofs > 0) or normal local: address = rbp + v_ofs *)
      (movq !%rbp !%rdi ++
      addq (imm64 (Int64.of_int v.v_ofs)) !%rdi, nop)
  | TEunop (Ustar, ptr) ->
      (* *ptr  lvalue:  address == value of ptr *)
      compile_expr ptr
  | TEdot (base, f) ->
      (* For a struct-typed base (e.g. TEdot(TEunop(Ustar, t), f) after Rewrite),
        we need the ADDRESS of the struct, not its value - use compile_lvalue.
        For a pointer-typed base (e.g. TEdot(TEident q, f) where q: *T),
        the value of the base IS the address - use compile_expr. *)
      let c, d = match base.expr_typ with
        | Tstruct _ -> compile_lvalue base
        | _         -> compile_expr  base
      in
      (c ++ addq (imm64 (Int64.of_int f.f_ofs)) !%rdi, d)
  | _ -> failwith "compile_lvalue: expression is not a valid lvalue"
 

and compile_print args =
  let args_arr = Array.of_list args in
  let n        = Array.length args_arr in
  let result   = ref (nop, nop) in
  for i = 0 to n - 1 do
    let arg        = args_arr.(i) in
    let c_arg, d_arg = compile_expr arg in
    let add_space =
      i < n - 1 &&
      (match arg.expr_typ           with Tstring -> false | _ -> true) &&
      (match args_arr.(i+1).expr_typ with Tstring -> false | _ -> true)
    in
    let (pc, pd) =
      match arg.expr_typ with
      | Tbool ->
          let l_true_str  = new_label () in
          let l_false_str = new_label () in
          let l_is_false  = new_label () in
          let l_done      = new_label () in
          let fmt_lbl     = new_label () in
          let fmt_str     = "%s" ^ (if add_space then " " else "") in
          (c_arg ++
           testq !%rdi !%rdi ++
           jz l_is_false ++
           movq (ilab l_true_str) !%rsi ++
           jmp l_done ++
           label l_is_false ++
           movq (ilab l_false_str) !%rsi ++
           label l_done ++
           movq (ilab fmt_lbl) !%rdi ++
           xorq !%rax !%rax ++
           call "printf_",
           d_arg ++
           label l_true_str  ++ string "true"  ++
           label l_false_str ++ string "false" ++
           label fmt_lbl     ++ string fmt_str)
      (* ---- pointer: nil prints as "<nil>", otherwise as address ---- *)
      | Tptr _ ->
          let l_nil_str = new_label () in
          let l_addr_fmt = new_label () in
          let l_is_nil  = new_label () in
          let l_done    = new_label () in
          let fmt_lbl   = new_label () in
          let fmt_str   = "%s" ^ (if add_space then " " else "") in
          let addr_fmt  = "%p"  ^ (if add_space then " " else "") in
          (c_arg ++
           testq !%rdi !%rdi ++
           jz l_is_nil ++
           (* non-nil: print with %p *)
           movq !%rdi !%rsi ++
           movq (ilab l_addr_fmt) !%rdi ++
           xorq !%rax !%rax ++
           call "printf_" ++
           jmp l_done ++
           label l_is_nil ++
           (* nil: print "<nil>" with %s *)
           movq (ilab l_nil_str) !%rsi ++
           movq (ilab fmt_lbl) !%rdi ++
           xorq !%rax !%rax ++
           call "printf_" ++
           label l_done,
           d_arg ++
           label l_nil_str  ++ string "<nil>" ++
           label l_addr_fmt ++ string addr_fmt ++
           label fmt_lbl    ++ string fmt_str)
      | Tstring ->
          let l_empty    = new_label () in
          let l_nonempty = new_label () in
          let l_done     = new_label () in
          let fmt_lbl    = new_label () in
          let fmt_str    = "%s" ^ (if add_space then " " else "") in
          (c_arg ++
          testq !%rdi !%rdi ++
          jnz l_nonempty ++
          movq (ilab l_empty) !%rsi ++
          jmp l_done ++
          label l_nonempty ++
          movq !%rdi !%rsi ++
          label l_done ++
          movq (ilab fmt_lbl) !%rdi ++
          xorq !%rax !%rax ++
          call "printf_",
          d_arg ++
          label l_empty ++ string "" ++
          label fmt_lbl ++ string fmt_str)
      | Tnil ->
      (* A bare nil literal always prints as "<nil>" regardless of type *)
      let l_nil_str = new_label () in
      let fmt_lbl   = new_label () in
      let fmt_str   = "%s" ^ (if add_space then " " else "") in
      (c_arg ++
        movq (ilab l_nil_str) !%rsi ++
        movq (ilab fmt_lbl) !%rdi ++
        xorq !%rax !%rax ++
        call "printf_",
        d_arg ++
        label l_nil_str ++ string "<nil>" ++
        label fmt_lbl   ++ string fmt_str)

      | _ ->
          let fmt = match arg.expr_typ with
            | Tint    -> "%lld"
            | _       -> "%p"
          in
          let fmt_str = fmt ^ (if add_space then " " else "") in
          let lbl = new_label () in
          (c_arg ++
           movq !%rdi !%rsi ++
           movq (ilab lbl) !%rdi ++
           xorq !%rax !%rax ++
           call "printf_",
           d_arg ++ label lbl ++ string fmt_str)
    in
    let (ac, ad) = !result in
    result := (ac ++ pc, ad ++ pd)
  done;
  !result
 

and compile_expr e : text * data =
  match e.expr_desc with
  (* ---- constants ---- *)
  | TEconstant (Cint n)  -> (movq (imm64 n) !%rdi, nop)
  | TEconstant (Cbool b) -> (movq (imm64 (if b then 1L else 0L)) !%rdi, nop)
  | TEconstant (Cstring s) ->
      let lbl = new_label () in
      (movq (ilab lbl) !%rdi, label lbl ++ string s)
  | TEnil -> (xorq !%rdi !%rdi, nop)
 
  (* ---- variable read ---- *)

  | TEident v when v.v_addr && v.v_ofs < 0 ->
      (* Leaked v_addr local: slot holds heap ptr → load ptr then deref to get value *)
      (movq (ind ~ofs:v.v_ofs rbp) !%rdi ++
      movq (ind rdi) !%rdi, nop)
  | TEident v ->
      (movq (ind ~ofs:v.v_ofs rbp) !%rdi, nop)
 
  | TEvars vl ->
      (iter (fun v -> movq (imm64 0L) (ind ~ofs:v.v_ofs rbp)) vl, nop)
 
  (* ---- binary operators ---- *)
  | TEbinop (op, e1, e2) ->
      let c1, d1 = compile_expr e1 in
      let c2, d2 = compile_expr e2 in
      (match op with
      | Band ->
          (* If e1 is false, skip e2 - %rdi already holds 0 (false). *)
          let l_done = new_label () in
          (c1 ++ testq !%rdi !%rdi ++ jz l_done ++
           c2 ++
           label l_done,
           d1 ++ d2)
      | Bor ->
          (* If e1 is true, skip e2 - %rdi already holds 1 (true). *)
          let l_done = new_label () in
          (c1 ++ testq !%rdi !%rdi ++ jnz l_done ++
           c2 ++
           label l_done,
           d1 ++ d2)
      | _ ->
          (* General binary op: evaluate e1->push, evaluate e2,
             pop e1 into %rax, apply op; result in %rdi. *)
          let op_code = match op with
            | Badd -> addq !%rax !%rdi
            | Bsub -> subq !%rdi !%rax ++ movq !%rax !%rdi
            | Bmul -> imulq !%rax !%rdi
            (* Division: %rax=e1, %rdi=e2  ->  cqto; idivq %rdi  ->  quot in %rax *)
            | Bdiv -> cqto ++ idivq !%rdi ++ movq !%rax !%rdi
            | Bmod -> cqto ++ idivq !%rdi ++ movq !%rdx !%rdi
            | _ ->
                (* Comparisons: flags set by %rax − %rdi (i.e. e1 − e2) *)
                cmpq !%rdi !%rax ++
                (match op with
                 | Beq  -> sete  !%dil
                 | Bne  -> setne !%dil
                 | Blt  -> setl  !%dil
                 | Ble  -> setle !%dil
                 | Bgt  -> setg  !%dil
                 | Bge  -> setge !%dil
                 | _ -> nop) ++
                movzbq !%dil rdi
          in
          (c1 ++ pushq !%rdi ++ c2 ++ popq rax ++ op_code, d1 ++ d2))
 
  | TEunop (Uamp, e1) ->
      compile_lvalue e1
 
  | TEunop (op, e1) ->
      let c1, d1 = compile_expr e1 in
      let op_code = match op with
        | Uneg -> negq !%rdi
        | Unot -> xorq (imm64 1L) !%rdi
        | Ustar -> movq (ind rdi) !%rdi   (* dereference pointer *)
        | Uamp  -> assert false            (* handled by the arm above *)
      in
      (c1 ++ op_code, d1)
 
  | TEassign ([{expr_desc=TEident v; _}], [e1]) when v.v_name = "_" ->
      compile_expr e1
  | TEassign ([lhs], [rhs]) ->
      (* Compute lhs address -> push; compute rhs value -> pop addr into %rax;
         store rhs (%rdi) at addr (%rax). *)
      let c_lhs, d_lhs = compile_lvalue lhs in
      let c_rhs, d_rhs = compile_expr  rhs in
      (c_lhs ++ pushq !%rdi ++
       c_rhs ++ popq rax ++
       movq !%rdi (ind rax),
       d_lhs ++ d_rhs)
 
  | TEassign _ -> failwith "Complex assignment not supported"
 
  (* ---- block ---- *)
  | TEblock el ->
      concat_code_data compile_expr el
 
  (* ---- if / else ---- *)
  | TEif (e1, e2, e3) ->
      let c_cond, d_cond = compile_expr e1 in
      let c_then, d_then = compile_expr e2 in
      let c_else, d_else = (match e3.expr_desc with
        | TEskip -> (nop, nop)
        | _      -> compile_expr e3)
      in
      let l_else = new_label () in
      let l_end  = new_label () in
      (c_cond ++ testq !%rdi !%rdi ++ jz l_else ++
       c_then ++ jmp l_end ++
       label l_else ++ c_else ++
       label l_end,
       d_cond ++ d_then ++ d_else)
 
  (* ---- for loop ---- *)
  | TEfor (cond, body) ->
      let l_start = new_label () in
      let l_end   = new_label () in
      let c_cond, d_cond = compile_expr cond in
      let c_body, d_body = compile_expr body in
      (label l_start ++
       c_cond ++ testq !%rdi !%rdi ++ jz l_end ++
       c_body ++ jmp l_start ++
       label l_end,
       d_cond ++ d_body)
 
  (* ---- print ---- *)
  | TEprint el        -> compile_print el
 
  (* ---- function call ---- *)
  | TEcall (f, args) ->
      if f.fn_name = "fmt.Print" then
        compile_print args
      else begin
        let n = List.length args in
        let push_code, push_data =
          List.fold_left
            (fun (ac, ad) arg ->
               let c, d = compile_expr arg in
               (ac ++ c ++ pushq !%rdi, ad ++ d))
            (nop, nop)
            (List.rev args)              (* reverse -> arg_n pushed first *)
        in
        (push_code ++
         call (function_label f.fn_name) ++
         (* Clean up pushed arguments *)
         (if n > 0
          then addq (imm64 (Int64.of_int (n * sizeof))) !%rsp
          else nop) ++
         movq !%rax !%rdi,              (* return value -> %rdi for chaining *)
         push_data)
      end
 
  | TEnew ty ->
      let size = match ty with Tstruct s -> s.s_size | _ -> sizeof in
      (* calloc(1, size) zero-initializes the block, matching Go's zero-value
        guarantee. malloc_ would leave fields as garbage. *)
      (movq (imm64 1L) !%rdi ++
      movq (imm64 (Int64.of_int size)) !%rsi ++
      call "calloc_" ++
      movq !%rax !%rdi,
      nop)
 
  | TEreturn [e] ->
      let c, d = compile_expr e in
      (c ++ movq !%rdi !%rax ++ jmp !current_epilogue, d)
 
  | TEreturn [] ->
      (jmp !current_epilogue, nop)
 
  | TEdot (e, f) ->
      let c, d = match e.expr_typ with
        | Tstruct _ -> compile_lvalue e   (* struct: need address of base *)
        | _         -> compile_expr  e    (* pointer: value of base IS address *)
      in
      (c ++ addq (imm64 (Int64.of_int f.f_ofs)) !%rdi ++
      movq (ind rdi) !%rdi,
      d)
 
  (* ---- increment / decrement ---- *)
  | TEincdec (e, op) ->
      let incdec_mem mem = if op = Inc then incq mem else decq mem in
      (match e.expr_desc with
      | TEident v when v.v_addr ->
          (* heap-relocated: slot holds a heap ptr -> go through it *)
          (movq (ind ~ofs:v.v_ofs rbp) !%rdi ++
          incdec_mem (ind rdi), nop)
      | TEident v ->
          (incdec_mem (ind ~ofs:v.v_ofs rbp), nop)
      | TEunop (Ustar, ptr) ->
          let c, d = compile_expr ptr in
          (c ++ incdec_mem (ind rdi), d)
      | TEdot _ ->
          let c, d = compile_lvalue e in
          (c ++ incdec_mem (ind rdi), d)
      | _ -> failwith "TEincdec: not a valid lvalue")
 
  | TEskip -> (nop, nop)
  | TEreturn _ -> failwith "Multiple return values not supported in backend"
 
 
(* -----------------------------------------------------------------------
   Compile a single function
   ----------------------------------------------------------------------- *)
let compile_func tfunc tbody =
  let ctx = create_context () in
  alloc_vars ctx tfunc tbody;

  let epilogue_lbl = new_label () in
  current_epilogue := epilogue_lbl;

  let (body_code, body_data) = compile_expr tbody in

  let zero_frame =
    let n_slots = ctx.frame_size / sizeof in
    let rec loop i acc =
      if i > n_slots then acc
      else loop (i + 1) (acc ++ movq (imm64 0L) (ind ~ofs:(- i * sizeof) rbp))
    in
    loop 1 nop
  in

  let fname = function_label tfunc.fn_name in
  let code =
    globl fname ++ label fname ++
    pushq !%rbp ++
    movq !%rsp !%rbp ++
    (* Only emit stack reservation when there are locals *)
    (if ctx.frame_size > 0
     then subq (imm64 (Int64.of_int ctx.frame_size)) !%rsp ++ zero_frame
     else nop) ++
    body_code ++
    label epilogue_lbl ++
    movq !%rbp !%rsp ++
    popq rbp ++
    ret
  in
  (code, body_data)
 
 
(* -----------------------------------------------------------------------
   Struct layout pass
   Assigns field offsets and struct sizes before any code is generated.
   These mutable fields in the TAST start at 0 (OCaml default) and are
   never filled in by the type checker - it is the code generator's job.
   Without this pass, every TEdot uses f_ofs=0 (all fields alias the same
   word), and every TEnew calls malloc(0) (allocating 0 bytes).
   ----------------------------------------------------------------------- *)
let layout_structs dl =
  List.iter (function
    | TDstruct s ->
        let ofs = ref 0 in
        List.iter (fun f ->
          f.f_ofs <- !ofs;
          ofs := !ofs + sizeof
        ) s.s_list;
        s.s_size <- !ofs
    | _ -> ()
  ) dl

(* -----------------------------------------------------------------------
   Entry point
   ----------------------------------------------------------------------- *)
let file ?debug:(b=false) (dl: Tast.tfile): X86_64.program =
  debug := b;
  (* MUST run before compile_func - sets f.f_ofs and s.s_size for all structs *)
  layout_structs dl;
  let (code, data) = concat_code_data (function
    | TDfunction (tfunc, tbody) -> compile_func tfunc tbody
    | _ -> (nop, nop)
  ) dl in
  { text =
      code ++
      inline "
.global main
main:
\tcall main.main
\txorq %rax, %rax
\tret
"
    ++ aligned_call_wrapper ~f:"malloc" ~newf:"malloc_"
    ++ aligned_call_wrapper ~f:"calloc" ~newf:"calloc_"
    ++ aligned_call_wrapper ~f:"printf" ~newf:"printf_"
  ;
    data = data
  }
 