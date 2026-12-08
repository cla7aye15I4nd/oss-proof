import Core

/-!
# Auto-translated Core-IR unit: `ub_11_cerberus_end_of_lifetime.c` (`Tests.SemDiff.C_ub_11_cerberus_end_of_lifetime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_11_cerberus_end_of_lifetime

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_11_cerberus_end_of_lifetime.c"
  cFile := "ub_11_cerberus_end_of_lifetime.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.scope [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }]
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (42 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "p" (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)))
                (Core.Stmt.setLocal "__t0" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))))))
          (Core.Stmt.seq
            (Core.Stmt.load "__t1" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt (some (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_11_cerberus_end_of_lifetime
