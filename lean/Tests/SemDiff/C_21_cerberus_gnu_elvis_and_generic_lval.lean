import Core

/-!
# Auto-translated Core-IR unit: `21_cerberus_gnu_elvis_and_generic_lval.c` (`Tests.SemDiff.C_21_cerberus_gnu_elvis_and_generic_lval`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_21_cerberus_gnu_elvis_and_generic_lval

open Core

def tu : Core.TranslationUnit where
  tuId := "21_cerberus_gnu_elvis_and_generic_lval.c"
  cFile := "21_cerberus_gnu_elvis_and_generic_lval.c"
  includes := []
  tags := []
  globals := [
    { sym := ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "calls"⟩, ty := (Core.CTy.int Core.IntKind.i32), isConst := false, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) }
  ]
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "bump"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("v", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.addrOfGlobal ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "calls"⟩ (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t1" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
              (Core.Stmt.store (Core.Expr.addrOfGlobal ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "calls"⟩ (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))
          (Core.Stmt.returnStmt (some (Core.Expr.var "v" (Core.CTy.int Core.IntKind.i32)))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "arr", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "pa", ty := (Core.CTy.ptr (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)), isAddressTaken := false }, { name := "r1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "r2", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "c", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "x" (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (20 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (30 : Int)))
                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (40 : Int))))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (12 : Int)))
                (Core.Stmt.store (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "pa" (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "bump"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (5 : Int))])
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t2" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "__t4" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "bump"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (99 : Int))])
                            (Core.Stmt.setLocal "__t4" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)))))
                        (Core.Stmt.setLocal "r1" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)))))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "bump"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (0 : Int))])
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t6" (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t8" (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "bump"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (42 : Int))])
                              (Core.Stmt.setLocal "__t8" (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)))))
                          (Core.Stmt.setLocal "r2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)))))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "c" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t9" (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (12 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t10" (Core.Expr.ptrAdd (Core.Expr.var "pa" (Core.CTy.ptr (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (30 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "r1" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (5 : Int))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t11" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                (Core.Stmt.setLocal "__t11" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "r2" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (42 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                              (Core.Stmt.ifElse (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t12" (Core.Expr.addrOfGlobal ⟨some "21_cerberus_gnu_elvis_and_generic_lval.c", "calls"⟩ (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "c" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                                  Core.Stmt.skip)
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_21_cerberus_gnu_elvis_and_generic_lval
