# Mini Go Compiler

A compiler from **Mini Go**, a small fragment of Go with integers, Booleans, strings, structs and pointers, to **x86-64 assembly**, written in OCaml.

This was my course project for **CSC_52064_EP Compilation** at École Polytechnique (2025–26). The language and the project are specified on the [course's project page](https://www.enseignement.polytechnique.fr/informatique/CSC_52064/td/mini-go/index.html).

📄 [Report](Dat_compilation_report.pdf): the implementation choices that go beyond the specification.

## What's mine

The course provided the skeleton:
- the lexer and the parser
- the syntax trees
- a rewriting pass (`rewrite.ml`)
- Jean-Christophe Filliâtre's x86-64 library (`x86_64.ml`)
- the test suite (`tests/`)

I implemented the **static type checker** (`typing.ml`) and the **code generator** (`compile.ml`), and extended the typed syntax trees where needed.

## Results

On the course's test suite:

| Tests | Passed |
| :--- | :--- |
| Type checking (`./test -2`) | 109 / 109 |
| Code generation (`./test -3`): compilation, generated code, runtime behaviour | 36 / 36 each |

## Design highlights

The report explains each choice and its alternatives.

**Type checker**
- Struct types are compared by physical equality on their (unique) declaration records.
- A call that returns several values gets a `Tmany` type. It is unwrapped exactly where the specification allows several values: assignments, `var` declarations, `return` and passing the values on as arguments.
- Each block tracks the names it declares, to catch redeclarations and unused variables.
- All functions are registered before their bodies are checked, so mutual recursion works.

**Code generator**
- Local variables are allocated in a pre-pass, and each stack frame is zero-initialised. `new` uses `calloc`.
- Addresses are computed by a separate `compile_lvalue`.
- `&&` and `||` short-circuit, as in Go.
- Each function has a single epilogue that every `return` jumps to.
- `x++` and `x--` compile to a single in-place `incq` / `decq`.
- `fmt.Print`'s spacing between arguments is decided at compile time from the argument types.

**Known limitations**
- There is no register allocation, which the specification allows.
- Multiple returns and complex assignments rely on the provided rewriting pass.

## Build and run

This needs OCaml, dune (≥ 2.9), Menhir and gcc, on Linux x86-64.

```sh
dune build                        # builds minigo.exe
./minigo.exe prog.go              # writes prog.s
gcc -no-pie prog.s -o prog && ./prog
./minigo.exe --type-only prog.go  # type checking only
```

To run the test suite:

```sh
cd tests
./test -2 ../minigo.exe   # type checking
./test -3 ../minigo.exe   # code generation
```
