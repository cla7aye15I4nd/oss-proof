import Core

/-!
# Auto-translated Core-IR unit: `05_float_double_arith_casts.c` (`Tests.SemDiff.C_05_float_double_arith_casts`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_05_float_double_arith_casts

open Core

def tu : Core.TranslationUnit where
  tuId := "05_float_double_arith_casts.c"
  cFile := "05_float_double_arith_casts.c"
  includes := ["<stdbool.h>"]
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
      locals := [{ name := "a", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "b", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "c", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "d", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "neg", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "f1", ty := (Core.CTy.flt Core.FloatKind.f32), isAddressTaken := false }, { name := "f2", ty := (Core.CTy.flt Core.FloatKind.f32), isAddressTaken := false }, { name := "up", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "r", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "neg_zero", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "big", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "flag", ty := Core.CTy.bool, isAddressTaken := false }, { name := "zflag", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "a" (Core.Expr.fltLit Core.FloatKind.f64 (4613937818241073152 : UInt64)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "b" (Core.Expr.fltLit Core.FloatKind.f64 (4609434218613702656 : UInt64)))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "c" (Core.Expr.binary Core.BinOp.sub (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.add (Core.Expr.var "a" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "b" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4611686018427387904 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4607182418800017408 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "d" (Core.Expr.binary Core.BinOp.div (Core.Expr.var "c" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4611686018427387904 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "neg" (Core.Expr.unary Core.UnOp.neg (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.flt Core.FloatKind.f64)))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "f1" (Core.Expr.cast (Core.CTy.flt Core.FloatKind.f32) (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "f2" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "f1" (Core.CTy.flt Core.FloatKind.f32)) (Core.Expr.fltLit Core.FloatKind.f32 (1075838976 : UInt64)) (Core.CTy.flt Core.FloatKind.f32)))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "up" (Core.Expr.cast (Core.CTy.flt Core.FloatKind.f64) (Core.Expr.var "f2" (Core.CTy.flt Core.FloatKind.f32))))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "r" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "a" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "b" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                    Core.Stmt.skip)
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "b" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                      Core.Stmt.skip)
                                    Core.Stmt.skip)
                                  (Core.Stmt.seq
                                    (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4616189618054758400 : UInt64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                        Core.Stmt.skip)
                                      Core.Stmt.skip)
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "neg" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (0 : UInt64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                          Core.Stmt.skip)
                                        Core.Stmt.skip)
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ge (Core.Expr.var "up" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4619004367821864960 : UInt64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                            Core.Stmt.skip)
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "up" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4618441417868443648 : UInt64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                              Core.Stmt.skip)
                                            Core.Stmt.skip)
                                          (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                            Core.Stmt.skip))))))))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "neg_zero" (Core.Expr.unary Core.UnOp.neg (Core.Expr.fltLit Core.FloatKind.f64 (0 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.var "neg_zero" (Core.CTy.flt Core.FloatKind.f64))
                                  (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (100 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64))
                                    (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                    Core.Stmt.skip)
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "up" (Core.CTy.flt Core.FloatKind.f64))) (Core.CTy.int Core.IntKind.i32)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "big" (Core.Expr.intLit Core.IntKind.i32 (42 : Int)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "flag" (Core.Expr.cast Core.CTy.bool (Core.Expr.var "big" (Core.CTy.int Core.IntKind.i32))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "zflag" (Core.Expr.cast Core.CTy.bool (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "flag" Core.CTy.bool))
                                                (Core.Stmt.setLocal "__t1" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "zflag" Core.CTy.bool) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                              (Core.Stmt.ifElse (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                Core.Stmt.skip))
                                            (Core.Stmt.returnStmt (some (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32))))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_05_float_double_arith_casts
