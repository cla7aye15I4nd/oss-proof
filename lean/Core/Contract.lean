import Core.IR

/-!
# Unified DSL Contract AST (`Core.Contract`)

Defines the semantics-independent syntax of Verus-style C function contracts
(`requires` / `modifies` / `ensures`) attached directly to `c_fn` declarations.

Both whole-program `main(argc, argv)` safety (e.g., putting a contract solely on
`main` with `posix_argv(argc, argv)`) and standalone library API specifications
use this single unified representation.

This module NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Core

/-- Terms appearing inside DSL `requires` / `modifies` / `ensures` clauses. -/
inductive SpecTerm where
  | param (idx : Nat) (name : String)
  | ret
  | intLit (v : Int)
  | nullPtr
  | add (a b : SpecTerm)
  | sub (a b : SpecTerm)
  | mul (a b : SpecTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Predicates appearing inside DSL `requires` / `ensures` clauses.
Includes both general library vocabulary (`readable`, `writable`, `cstr`) and
process-entry vocabulary (`posix_argv`) without hardcoding any specific program. -/
inductive SpecProp where
  | tt
  | ff
  | and (p q : SpecProp)
  | or (p q : SpecProp)
  | not (p : SpecProp)
  | imp (p q : SpecProp)
  | eq (a b : SpecTerm)
  | ne (a b : SpecTerm)
  | lt (a b : SpecTerm)
  | le (a b : SpecTerm)
  | gt (a b : SpecTerm)
  | ge (a b : SpecTerm)
  /-- Readable initialized byte range `[ptr, ptr + len)`. -/
  | readable (ptr len : SpecTerm)
  /-- Writable byte range `[ptr, ptr + len)`. -/
  | writable (ptr len : SpecTerm)
  /-- NUL-terminated readable C string at `ptr`. -/
  | cstr (ptr : SpecTerm)
  /-- Standard POSIX `main(argc, argv)` entry precondition:
  `0 ≤ argc ≤ INT_MAX`, `argv` points to `argc + 1` readable pointers where
  `argv[0..argc-1]` are valid NUL-terminated C strings and `argv[argc] = NULL`. -/
  | posixArgv (argc argv : SpecTerm)
  /-- Extensible named predicate (e.g., functional postcondition predicates). -/
  | custom (name : String) (args : List SpecTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Unified function contract carried by a DSL `c_fn` declaration. -/
structure FnContract where
  fnSym : SymRef
  paramNames : List String
  paramTys : List CTy
  retTy : CTy
  pre : SpecProp := .tt
  modifies : List SpecTerm := []
  post : SpecProp := .tt
  deriving DecidableEq, Repr, Inhabited

end Core
