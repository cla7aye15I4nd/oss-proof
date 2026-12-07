import Core

/-!
# Auto-translated Core-IR unit: `03_for_dowhile_continue.c` (`Tests.SemDiff.C_03_for_dowhile_continue`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_03_for_dowhile_continue

open Core

def tu : Core.TranslationUnit where
  tuId := "03_for_dowhile_continue.c"
  cFile := "03_for_dowhile_continue.c"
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
      locals := [{ name := "sum", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "j", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "sum" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          Core.Stmt.breakStmt
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                            Core.Stmt.continueStmt
                            Core.Stmt.skip)
                          (Core.Stmt.setLocal "sum" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "sum" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "j" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          Core.Stmt.breakStmt
                          Core.Stmt.skip)
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t2" (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "j" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                              Core.Stmt.continueStmt
                              Core.Stmt.skip)
                            (Core.Stmt.setLocal "sum" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "sum" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))))
                (Core.Stmt.returnStmt (some (Core.Expr.var "sum" (Core.CTy.int Core.IntKind.i32))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_03_for_dowhile_continue
