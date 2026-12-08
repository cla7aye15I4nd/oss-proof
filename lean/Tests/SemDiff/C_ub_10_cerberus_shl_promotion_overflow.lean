import Core

/-!
# Auto-translated Core-IR unit: `ub_10_cerberus_shl_promotion_overflow.c` (`Tests.SemDiff.C_ub_10_cerberus_shl_promotion_overflow`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_10_cerberus_shl_promotion_overflow

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_10_cerberus_shl_promotion_overflow.c"
  cFile := "ub_10_cerberus_shl_promotion_overflow.c"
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
      locals := [{ name := "c", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "c" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t0" (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "c" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (31 : Int)) (Core.CTy.int Core.IntKind.i32)))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_10_cerberus_shl_promotion_overflow
