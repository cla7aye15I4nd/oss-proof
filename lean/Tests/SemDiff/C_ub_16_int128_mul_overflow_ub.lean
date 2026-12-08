import Core

/-!
# Auto-translated Core-IR unit: `ub_16_int128_mul_overflow_ub.c` (`Tests.SemDiff.C_ub_16_int128_mul_overflow_ub`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_16_int128_mul_overflow_ub

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_16_int128_mul_overflow_ub.c"
  cFile := "ub_16_int128_mul_overflow_ub.c"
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
      locals := [{ name := "a", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "b", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "c", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "a" (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.Expr.intLit Core.IntKind.i32 (80 : Int)) (Core.CTy.int Core.IntKind.i128)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "b" (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.Expr.intLit Core.IntKind.i32 (60 : Int)) (Core.CTy.int Core.IntKind.i128)))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "c" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.var "b" (Core.CTy.int Core.IntKind.i128)) (Core.CTy.int Core.IntKind.i128)))
              (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "c" (Core.CTy.int Core.IntKind.i128))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_16_int128_mul_overflow_ub
