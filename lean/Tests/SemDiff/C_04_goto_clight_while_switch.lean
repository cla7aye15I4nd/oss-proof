import Core

/-!
# Auto-translated Core-IR unit: `04_goto_clight_while_switch.c` (`Tests.SemDiff.C_04_goto_clight_while_switch`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_04_goto_clight_while_switch

open Core

def tu : Core.TranslationUnit where
  tuId := "04_goto_clight_while_switch.c"
  cFile := "04_goto_clight_while_switch.c"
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
      locals := [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "acc", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "sw", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "x" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "acc" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.seq
              (Core.Stmt.gotoStmt "enter_loop")
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (100 : Int)) (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.seq
                      (Core.Stmt.labelStmt "enter_loop" (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t0" (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.setLocal "x" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                          Core.Stmt.continueStmt
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                            Core.Stmt.breakStmt
                            Core.Stmt.skip))))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (200 : Int)) (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "sw" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                    (Core.Stmt.seq
                      (Core.Stmt.gotoStmt "inside_case")
                      (Core.Stmt.seq
                        (Core.Stmt.switchStmt (Core.Expr.var "sw" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.switchCase (some (0 : Int))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (50 : Int)) (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.labelStmt "inside_case" (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)))))
                            (Core.Stmt.switchCase (some (1 : Int))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (20 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                Core.Stmt.breakStmt)
                              (Core.Stmt.switchCase none
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (99 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                  Core.Stmt.breakStmt)
                                Core.Stmt.skip))))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.returnStmt (some (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_04_goto_clight_while_switch
