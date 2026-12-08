import Core

/-!
# Auto-translated Core-IR unit: `ub_12_cerberus_int128_div_min_neg1.c` (`Tests.SemDiff.C_ub_12_cerberus_int128_div_min_neg1`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_12_cerberus_int128_div_min_neg1

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_12_cerberus_int128_div_min_neg1.c"
  cFile := "ub_12_cerberus_int128_div_min_neg1.c"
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
      locals := [{ name := "imin", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "d", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "q", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "imin" (Core.Expr.binary Core.BinOp.sub (Core.Expr.unary Core.UnOp.neg (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.binary Core.BinOp.shr (Core.Expr.unary Core.UnOp.bitNot (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.u128))) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i128)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "d" (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "q" (Core.Expr.binary Core.BinOp.div (Core.Expr.var "imin" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.var "d" (Core.CTy.int Core.IntKind.i128)) (Core.CTy.int Core.IntKind.i128)))
              (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "q" (Core.CTy.int Core.IntKind.i128))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_12_cerberus_int128_div_min_neg1
