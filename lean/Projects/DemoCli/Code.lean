import Core
import DemoCli.Code.DemoMain

/-!
# `DemoCli` Mechanically Translated Code & Public Contract (`DemoCli.Code`)

Showcases:
- Real C source [`projects/demo_cli/src/demo_main.c`](file:///home/moe/oss-proof/projects/demo_cli/src/demo_main.c)
  mechanically lowered via `oss-proof c2lean --core` into `DemoCli.Code.DemoMain.tu`;
- Internal `static` helper `clamp_count(int n)` with NO public contract (0 TCB);
- External public contract `mainContract` on `main(int argc, char **argv)`
  (`requires argc >= 0 && posix_argv(argc, argv); ensures ret >= 0 && ret <= 100;`).

Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace DemoCli.Code

open Core

/-- Mechanically translated `demo_main.c` translation unit. -/
noncomputable def demoTU : TranslationUnit := DemoCli.Code.DemoMain.tu

/-- Linked translation units for `DemoCli`. -/
noncomputable def tus : List TranslationUnit := [demoTU]

/-- Public entry contract for `main(int argc, char **argv)`:
`requires argc >= 0 && posix_argv(argc, argv); ensures ret >= 0 && ret <= 100;`. -/
def mainContract : FnContract where
  fnSym := ⟨none, "main"⟩
  paramNames := ["argc", "argv"]
  paramTys := [.int .i32, .ptr (.ptr (.int .i8))]
  retTy := .int .i32
  pre := .and (.ge (.param 0 "argc") (.intLit 0))
    (.posixArgv (.param 0 "argc") (.param 1 "argv"))
  post := .and (.ge .ret (.intLit 0)) (.le .ret (.intLit 100))

/-- All public contracts verified for `DemoCli`. -/
def contracts : List FnContract := [mainContract]

end DemoCli.Code
