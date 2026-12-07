import Core

/-!
# `DemoCli` Translated Code & Unified DSL Contract (`DemoCli.Code`)

Uses the Verus-style C DSL (`c_tu` / `c_fn ... requires ... ensures ...`)
directly on `main(int argc, char **argv)`. No special-case Lean `MainSafety`
template is needed: `main` is just a `c_fn` carrying a DSL contract!
Notice: this module NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace DemoCli.Code

open Core Core.DSL

c_tu demoTU "demo_main.c" {
  c_fn int main(int argc, char **argv)
    requires argc >= 0 && posix_argv(argc, argv);
    ensures  true;
  {
    ;
    return 0;
  }
}

def tus : List TranslationUnit := [demoTU]

end DemoCli.Code
