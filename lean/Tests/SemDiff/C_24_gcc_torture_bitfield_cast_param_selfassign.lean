import Core

/-!
# Auto-translated Core-IR unit: `24_gcc_torture_bitfield_cast_param_selfassign.c` (`Tests.SemDiff.C_24_gcc_torture_bitfield_cast_param_selfassign`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_24_gcc_torture_bitfield_cast_param_selfassign

open Core

def tu : Core.TranslationUnit where
  tuId := "24_gcc_torture_bitfield_cast_param_selfassign.c"
  cFile := "24_gcc_torture_bitfield_cast_param_selfassign.c"
  includes := ["<stdint.h>", "<stdbool.h>", "<string.h>"]
  tags := [
    { tag := "bf_pad", isUnion := false, size := 4, align := 4, fields := [{ name := "m", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := some (1, 11) }, { name := "u", offset := 1, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (7, 5) }] },
    { tag := "pair_box", isUnion := false, size := 24, align := 8, fields := [{ name := "a", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "b", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tag", offset := 16, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 8), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_narrow_i8"⟩, ty := (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i8 (-1 : Int))) },
    { sym := ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_narrow_i64"⟩, ty := (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64)), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (-1152921504606846976 : Int))) },
    { sym := ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_const_tbl"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 9), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.strLit [(65 : UInt8), (66 : UInt8), (67 : UInt8), (68 : UInt8), (69 : UInt8), (70 : UInt8), (71 : UInt8), (72 : UInt8)])) }
  ]
  extProtos := [
    { sym := ⟨none, "memmove"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "mutate_param"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("__param_x", (Core.CTy.int Core.IntKind.i32)), ("delta", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.store (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__param_x" (Core.CTy.int Core.IntKind.i32)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "p" (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t1" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "delta" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.store (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))
              (Core.Stmt.seq
                (Core.Stmt.load "__t2" (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))))))))
    },
    {
      sym := ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "bump_double"⟩
      retTy := (Core.CTy.flt Core.FloatKind.f64)
      params := [("d", (Core.CTy.flt Core.FloatKind.f64))]
      variadic := false
      locals := [{ name := "a", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "b", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "c", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t0" (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "d" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4607182418800017408 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)))
              (Core.Stmt.setLocal "a" (Core.Expr.var "__t0" (Core.CTy.flt Core.FloatKind.f64)))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t1" (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "d" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4607182418800017408 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)))
                (Core.Stmt.setLocal "b" (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t2" (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "d" (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "__t2" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4607182418800017408 : UInt64)) (Core.CTy.flt Core.FloatKind.f64)))
                  (Core.Stmt.setLocal "c" (Core.Expr.var "__t2" (Core.CTy.flt Core.FloatKind.f64)))))
              (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "a" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "b" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "c" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "d" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.flt Core.FloatKind.f64)))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "s", ty := (Core.CTy.structTy "bf_pad"), isAddressTaken := true }, { name := "rv", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "uv", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "box", ty := (Core.CTy.structTy "pair_box"), isAddressTaken := true }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "r64", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "u64", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := true }, { name := "__t23", ty := (Core.CTy.int Core.IntKind.u128), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "r32", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "__t25", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t26", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t27", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t28", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t29", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t30", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (4 : Int))])
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1081 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad")) "bf_pad" "m" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)))
                (Core.Stmt.seq
                  (Core.Stmt.loadBitfield "__t1" (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad")) "bf_pad" "m")
                  (Core.Stmt.setLocal "rv" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "rv" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (967 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.loadBitfield "__t3" (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad")) "bf_pad" "m")
                    (Core.Stmt.setLocal "__t2" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (967 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (37 : Int))))
                  (Core.Stmt.seq
                    (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad")) "bf_pad" "u" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u32)))
                    (Core.Stmt.seq
                      (Core.Stmt.loadBitfield "__t5" (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad")) "bf_pad" "u")
                      (Core.Stmt.setLocal "uv" (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u32))))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "uv" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (5 : Int))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.loadBitfield "__t7" (Core.Expr.addrOfLocal "s" (Core.CTy.structTy "bf_pad")) "bf_pad" "u")
                        (Core.Stmt.setLocal "__t6" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                    (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                      Core.Stmt.skip))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t8" (Core.Expr.addrOfGlobal ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_narrow_i8"⟩ (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t9" (Core.Expr.addrOfGlobal ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_narrow_i64"⟩ (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64)))
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64)))) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i64 (1152921504606846976 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                          Core.Stmt.skip))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t11" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_const_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 9)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t11" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (65 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                  Core.Stmt.skip))
                              Core.Stmt.skip)
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t12" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_const_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 9)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (72 : Int)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                    Core.Stmt.skip))
                                Core.Stmt.skip)
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t13" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "g_const_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 9)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (8 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t13" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                      Core.Stmt.skip))
                                  Core.Stmt.skip)
                                (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                                  Core.Stmt.skip)))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t14") (Core.Expr.addrOfFn ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "mutate_param"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (19 : Int)), (Core.Expr.intLit Core.IntKind.i32 (23 : Int))])
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (42 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t15") (Core.Expr.addrOfFn ⟨some "24_gcc_torture_bitfield_cast_param_selfassign.c", "bump_double"⟩ (Core.CTy.flt Core.FloatKind.f64) [(Core.CTy.flt Core.FloatKind.f64)] false) [(Core.Expr.fltLit Core.FloatKind.f64 (4609434218613702656 : UInt64))])
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t15" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4622382067542392832 : UInt64)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (7 : Int))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (24 : Int))])
                                (Core.Stmt.seq
                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "b") (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (99 : Int)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "tag") (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i8 (99 : Int)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "tag") (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i8 (117 : Int)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "tag") (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i8 (114 : Int)))
                                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "tag") (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i8 (108 : Int)))))))))
                              (Core.Stmt.seq
                                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memmove"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box"))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box"))), (Core.Expr.intLit Core.IntKind.u64 (24 : Int))])
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t16" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t17" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "a") (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t16" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                            Core.Stmt.skip))
                                        Core.Stmt.skip)
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t18" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "b") (Core.CTy.int Core.IntKind.i64))
                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (99 : Int)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.setLocal "__t16" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                              Core.Stmt.skip))
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.seq
                                              (Core.Stmt.call (some "__t19") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.fieldAddr (Core.Expr.addrOfLocal "box" (Core.CTy.structTy "pair_box")) "pair_box" "tag"), (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)])])
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t19" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.setLocal "__t16" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                Core.Stmt.skip))
                                            Core.Stmt.skip)
                                          (Core.Stmt.ifElse (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (8 : Int))))
                                            Core.Stmt.skip)))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.store (Core.Expr.addrOfLocal "r64" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t20" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (1000000000 : Int)))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (1000 : Int)))) (Core.CTy.int Core.IntKind.i128)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.store (Core.Expr.addrOfLocal "r64" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i128))))
                                          (Core.Stmt.ifElse (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-9223372036854775808 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (9223372036854775807 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (9 : Int))))
                                            Core.Stmt.skip)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t21" (Core.Expr.addrOfLocal "r64" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t21" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (1000000000000 : Int)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
                                            Core.Stmt.skip))
                                        (Core.Stmt.seq
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t22" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (10000000000 : Int)))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (10000000000 : Int)))) (Core.CTy.int Core.IntKind.i128)))
                                            (Core.Stmt.seq
                                              (Core.Stmt.store (Core.Expr.addrOfLocal "r64" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.i128))))
                                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-9223372036854775808 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (9223372036854775807 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (11 : Int))))
                                                Core.Stmt.skip)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.store (Core.Expr.addrOfLocal "u64" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "__t23" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u64 (18446744073709551615 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.u64 (2 : Int)))) (Core.CTy.int Core.IntKind.u128)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.store (Core.Expr.addrOfLocal "u64" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t23" (Core.CTy.int Core.IntKind.u128))))
                                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t23" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.intLit Core.IntKind.u128 (18446744073709551615 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (12 : Int))))
                                                    Core.Stmt.skip)))
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t24" (Core.Expr.addrOfLocal "u64" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64))
                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t24" (Core.CTy.int Core.IntKind.u64))) (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.u64 (18446744073709551615 : Int))) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (13 : Int))))
                                                    Core.Stmt.skip))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.store (Core.Expr.addrOfLocal "r32" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "__t25" (Core.Expr.binary Core.BinOp.add (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i128)))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.store (Core.Expr.addrOfLocal "r32" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t25" (Core.CTy.int Core.IntKind.i128))))
                                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t25" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-2147483648 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t25" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (14 : Int))))
                                                          Core.Stmt.skip)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.load "__t26" (Core.Expr.addrOfLocal "r32" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t26" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.sub (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (15 : Int))))
                                                          Core.Stmt.skip))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.setLocal "__t27" (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.binary Core.BinOp.sub (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i128)))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.store (Core.Expr.addrOfLocal "r32" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t27" (Core.CTy.int Core.IntKind.i128))))
                                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t27" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-2147483648 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t27" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (16 : Int))))
                                                              Core.Stmt.skip)))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.load "__t28" (Core.Expr.addrOfLocal "r32" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t28" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (17 : Int))))
                                                              Core.Stmt.skip))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.seq
                                                              (Core.Stmt.load "__t29" (Core.Expr.addrOfLocal "r32" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.setLocal "__t30" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t29" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int)) (Core.CTy.int Core.IntKind.i32)))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i32))
                                                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (18 : Int))))
                                                                  Core.Stmt.skip)))
                                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_24_gcc_torture_bitfield_cast_param_selfassign
