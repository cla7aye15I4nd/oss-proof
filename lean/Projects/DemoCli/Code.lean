import Core

/-!
# `DemoCli` Translated Code & Unified DSL Contract (`DemoCli.Code`)

Showcases:
- Internal `static` helper `clamp_count(int n)` with NO public DSL contract (0 TCB);
- Whole-program entry `main(int argc, char **argv)` carrying a unified DSL contract
  (`requires` / `ensures`) directly on `c_fn` — no special-case Lean `MainSafety` template;
- Function call (`clamp_count(argc)`) + bounded `while` accumulation loop;
- Valid C emission via `Core.EmitC.emitTU`.

Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace DemoCli.Code

open Core Core.DSL

c_tu demoTU "demo_main.c" {
  c_fn static int clamp_count(int n) {
    if (n < 0) {
      return 0;
    }
    if (n > 10) {
      return 10;
    }
    return n;
  }

  c_fn int main(int argc, char **argv)
    requires argc >= 0 && posix_argv(argc, argv);
    ensures  ret >= 0 && ret <= 100;
  {
    int limit = clamp_count(argc);
    int i = 0;
    int acc = 0;
    while (i < limit) {
      acc = acc + i;
      i = i + 1;
    }
    return acc;
  }
}

def tus : List TranslationUnit := [demoTU]

end DemoCli.Code
