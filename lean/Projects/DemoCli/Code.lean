import Core

/-!
# `DemoCli` Translated Code & Unified DSL Contract (`DemoCli.Code`)

Demonstrates writing a whole-program `main(argc, argv)` safety contract directly
via the unified DSL contract record (`requires argc >= 0 && posix_argv(argc, argv); ensures true;`).
Notice: this module NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace DemoCli.Code

open Core

def mainFn : FnDef where
  sym := ⟨none, "main"⟩
  retTy := .int .i32
  params := [("argc", .int .i32), ("argv", .ptr (.ptr (.int .i8)))]
  body := .seq .skip (.returnStmt (some (.intLit .i32 0)))

/-- DSL contract attached directly to `main`:
`requires argc >= 0 && posix_argv(argc, argv); ensures true;` -/
def mainContract : FnContract where
  fnSym := ⟨none, "main"⟩
  paramNames := ["argc", "argv"]
  paramTys := [.int .i32, .ptr (.ptr (.int .i8))]
  retTy := .int .i32
  pre := .and (.ge (.param 0 "argc") (.intLit 0))
              (.posixArgv (.param 0 "argc") (.param 1 "argv"))
  modifies := []
  post := .tt

def demoTU : TranslationUnit where
  tuId := "demo_main.c"
  cFile := "demo_main.c"
  fns := [mainFn]
  contracts := [mainContract]

def tus : List TranslationUnit := [demoTU]

end DemoCli.Code
