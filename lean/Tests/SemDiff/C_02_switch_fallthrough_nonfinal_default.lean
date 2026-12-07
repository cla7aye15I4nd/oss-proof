import Core

/-!
# Auto-translated Core-IR unit: `02_switch_fallthrough_nonfinal_default.c` (`Tests.SemDiff.C_02_switch_fallthrough_nonfinal_default`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_02_switch_fallthrough_nonfinal_default

open Core

def tu : Core.TranslationUnit where
  tuId := "02_switch_fallthrough_nonfinal_default.c"
  cFile := "02_switch_fallthrough_nonfinal_default.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "02_switch_fallthrough_nonfinal_default.c", "eval_sw"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "acc", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "acc" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.switchStmt (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.switchCase (some (1 : Int))
                Core.Stmt.skip
                (Core.Stmt.switchCase (some (2 : Int))
                  (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.switchCase none
                    (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.switchCase (some (3 : Int))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.seq
                          (Core.Stmt.scope [{ name := "inner", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "inner" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "inner" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  Core.Stmt.breakStmt
                                  Core.Stmt.skip))))
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                            Core.Stmt.breakStmt)))
                      (Core.Stmt.switchCase (some (4 : Int))
                        (Core.Stmt.seq
                          (Core.Stmt.switchStmt (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.switchCase (some (2 : Int))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "acc" (Core.Expr.intLit Core.IntKind.i32 (77 : Int)))
                                Core.Stmt.breakStmt)
                              (Core.Stmt.switchCase none
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "acc" (Core.Expr.intLit Core.IntKind.i32 (99 : Int)))
                                  Core.Stmt.breakStmt)
                                Core.Stmt.skip)))
                          Core.Stmt.breakStmt)
                        Core.Stmt.skip))))))
            (Core.Stmt.returnStmt (some (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "s", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "s" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "02_switch_fallthrough_nonfinal_default.c", "eval_sw"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (1 : Int))])
              (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "02_switch_fallthrough_nonfinal_default.c", "eval_sw"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (3 : Int))])
                (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨some "02_switch_fallthrough_nonfinal_default.c", "eval_sw"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (9 : Int))])
                  (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨some "02_switch_fallthrough_nonfinal_default.c", "eval_sw"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (4 : Int))])
                    (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                    (Core.Stmt.seq
                      (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t4" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                          (Core.Stmt.switchStmt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.switchCase (some (2 : Int))
                              Core.Stmt.skip
                              (Core.Stmt.switchCase (some (4 : Int))
                                Core.Stmt.continueStmt
                                (Core.Stmt.switchCase none
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                    Core.Stmt.breakStmt)
                                  Core.Stmt.skip))))))
                      (Core.Stmt.returnStmt (some (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_02_switch_fallthrough_nonfinal_default
