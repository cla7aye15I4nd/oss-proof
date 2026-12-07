import Core

/-!
# Auto-translated Core-IR unit: `18_string_escapes_and_const_folding.c` (`Tests.SemDiff.C_18_string_escapes_and_const_folding`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_18_string_escapes_and_const_folding

open Core

def tu : Core.TranslationUnit where
  tuId := "18_string_escapes_and_const_folding.c"
  cFile := "18_string_escapes_and_const_folding.c"
  includes := ["<stddef.h>", "<stdint.h>", "<limits.h>"]
  tags := []
  globals := [
    { sym := ⟨some "18_string_escapes_and_const_folding.c", "g_max_nodes"⟩, ty := (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (23 : Int))) },
    { sym := ⟨some "18_string_escapes_and_const_folding.c", "g_logic"⟩, ty := (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) }
  ]
  extProtos := []
  constAsserts := [("sizeof(long)", (8 : Int))]
  fns := [
    {
      sym := ⟨some "18_string_escapes_and_const_folding.c", "sw_sizeof"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("sz", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := []
      body := (Core.Stmt.switchStmt (Core.Expr.var "sz" (Core.CTy.int Core.IntKind.u64))
          (Core.Stmt.switchCase (some (4 : Int))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
            (Core.Stmt.switchCase (some (8 : Int))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (20 : Int))))
              (Core.Stmt.switchCase none
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                Core.Stmt.skip))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "s", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "ok", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "s" (Core.Expr.strLit [(97 : UInt8), (0 : UInt8), (49 : UInt8), (50 : UInt8), (63 : UInt8), (63 : UInt8), (47 : UInt8), (122 : UInt8)]))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t1" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (97 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      Core.Stmt.skip))
                  Core.Stmt.skip)
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                        Core.Stmt.skip))
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t3" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t3" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (49 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                          Core.Stmt.skip))
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t4" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t4" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (50 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                            Core.Stmt.skip))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t5" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t5" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (63 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                              Core.Stmt.skip))
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t6" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t6" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (63 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                Core.Stmt.skip))
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t7" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (6 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (47 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                  Core.Stmt.skip))
                              Core.Stmt.skip)
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t8" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (122 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                    Core.Stmt.skip))
                                Core.Stmt.skip)
                              (Core.Stmt.setLocal "ok" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))))))))))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.var "ok" (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.load "__t9" (Core.Expr.addrOfGlobal ⟨some "18_string_escapes_and_const_folding.c", "g_max_nodes"⟩ (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t10" (Core.Expr.addrOfGlobal ⟨some "18_string_escapes_and_const_folding.c", "g_logic"⟩ (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨some "18_string_escapes_and_const_folding.c", "sw_sizeof"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                      (Core.Stmt.setLocal "__t12" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.Expr.var "__t10" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                (Core.Stmt.setLocal "__t12" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_18_string_escapes_and_const_folding
