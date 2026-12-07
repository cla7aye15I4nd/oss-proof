import Core

/-!
# Auto-translated Core-IR unit: `14_generic_selection_and_cond.c` (`Tests.SemDiff.C_14_generic_selection_and_cond`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_14_generic_selection_and_cond

open Core

def tu : Core.TranslationUnit where
  tuId := "14_generic_selection_and_cond.c"
  cFile := "14_generic_selection_and_cond.c"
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
      locals := [{ name := "a", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "b", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "buf", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 2), isAddressTaken := true }, { name := "side", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "v", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "t", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "g", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "a" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "b" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 2)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)))
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 2)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "side" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.intLit Core.IntKind.i32 (0 : Int))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t1" (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "side" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.setLocal "__t0" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                    (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (99 : Int))))
                      Core.Stmt.skip))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                        (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t3" (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "side" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "__t2" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                      (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                        Core.Stmt.skip
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "side" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "v" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i32))) (Core.Expr.var "b" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (10 : Int)))
                            (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (20 : Int))))
                          (Core.Stmt.setLocal "t" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "g" (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))
                          (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "v" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "t" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "g" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "side" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_14_generic_selection_and_cond
