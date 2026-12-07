import Core

/-!
# Auto-translated Core-IR unit: `ub_02_intmin_mod_neg1.c` (`Tests.SemDiff.C_ub_02_intmin_mod_neg1`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_02_intmin_mod_neg1

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_02_intmin_mod_neg1.c"
  cFile := "ub_02_intmin_mod_neg1.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "ub_02_intmin_mod_neg1.c", "id"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "a", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "b", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "ub_02_intmin_mod_neg1.c", "id"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.binary Core.BinOp.sub (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))])
            (Core.Stmt.setLocal "a" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "ub_02_intmin_mod_neg1.c", "id"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))])
              (Core.Stmt.setLocal "b" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
            (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.mod (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "b" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_02_intmin_mod_neg1
