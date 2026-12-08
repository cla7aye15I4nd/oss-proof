import Core

/-!
# Auto-translated Core-IR unit: `ub_09_cerberus_int128_signed_overflow.c` (`Tests.SemDiff.C_ub_09_cerberus_int128_signed_overflow`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_09_cerberus_int128_signed_overflow

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_09_cerberus_int128_signed_overflow.c"
  cFile := "ub_09_cerberus_int128_signed_overflow.c"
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
      locals := [{ name := "max", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "x", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "max" (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.binary Core.BinOp.shr (Core.Expr.unary Core.UnOp.bitNot (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.u128))))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "x" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "max" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i128)))
            (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i128)))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_09_cerberus_int128_signed_overflow
