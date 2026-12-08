import Core

/-!
# Auto-translated Core-IR unit: `30_audit_global_anon_union_narrow_ovf_and_int128.c` (`Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128

open Core

def tu : Core.TranslationUnit where
  tuId := "30_audit_global_anon_union_narrow_ovf_and_int128.c"
  cFile := "30_audit_global_anon_union_narrow_ovf_and_int128.c"
  includes := ["<stdint.h>", "<stdbool.h>", "<string.h>"]
  tags := [
    { tag := "anon_u", isUnion := false, size := 12, align := 4, fields := [{ name := "i", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "c", offset := 0, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 8), bitOffset? := none }, { name := "d", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] },
    { tag := "pad_enum_bf", isUnion := false, size := 8, align := 4, fields := [{ name := "named", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (5, 2) }, { name := "tail", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "30_audit_global_anon_union_narrow_ovf_and_int128.c", "g1"⟩, ty := (Core.CTy.structTy "anon_u"), isConst := false, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (5 : Int))) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) },
    { sym := ⟨some "30_audit_global_anon_union_narrow_ovf_and_int128.c", "g2"⟩, ty := (Core.CTy.structTy "anon_u"), isConst := false, init? := some (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (9 : Int))) Core.GlobalInit.nil))) }
  ]
  extProtos := [
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := [("C_BLUE", (2 : Int))]
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "pb", ty := (Core.CTy.structTy "pad_enum_bf"), isAddressTaken := true }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "sc", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := true }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "sh", ty := (Core.CTy.int Core.IntKind.i16), isAddressTaken := true }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i16), isAddressTaken := false }, { name := "ush", ty := (Core.CTy.int Core.IntKind.u16), isAddressTaken := true }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.u128), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.u16), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "big", ty := (Core.CTy.int Core.IntKind.u128), isAddressTaken := false }, { name := "q", ty := (Core.CTy.int Core.IntKind.u128), isAddressTaken := false }, { name := "r", ty := (Core.CTy.int Core.IntKind.u128), isAddressTaken := false }, { name := "neg", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "dv", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "back", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "30_audit_global_anon_union_narrow_ovf_and_int128.c", "g1"⟩ (Core.CTy.structTy "anon_u")) "anon_u" "i") (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "30_audit_global_anon_union_narrow_ovf_and_int128.c", "g1"⟩ (Core.CTy.structTy "anon_u")) "anon_u" "d") (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.setLocal "__t0" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
              (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                Core.Stmt.skip)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "30_audit_global_anon_union_narrow_ovf_and_int128.c", "g2"⟩ (Core.CTy.structTy "anon_u")) "anon_u" "c"), (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)])])
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t5" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "30_audit_global_anon_union_narrow_ovf_and_int128.c", "g2"⟩ (Core.CTy.structTy "anon_u")) "anon_u" "d") (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.setLocal "__t3" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (9 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                (Core.Stmt.ifElse (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                  Core.Stmt.skip)))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "pb" (Core.CTy.structTy "pad_enum_bf"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                (Core.Stmt.seq
                  (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "pb" (Core.CTy.structTy "pad_enum_bf")) "pad_enum_bf" "named" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "pb" (Core.CTy.structTy "pad_enum_bf")) "pad_enum_bf" "tail") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (77 : Int)))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.loadBitfield "__t7" (Core.Expr.addrOfLocal "pb" (Core.CTy.structTy "pad_enum_bf")) "pad_enum_bf" "named")
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "pb" (Core.CTy.structTy "pad_enum_bf")) "pad_enum_bf" "tail") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.setLocal "__t6" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (77 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                    (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                      Core.Stmt.skip)))
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.addrOfLocal "sc" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t9" (Core.Expr.binary Core.BinOp.add (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (100 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (50 : Int))) (Core.CTy.int Core.IntKind.i128)))
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.addrOfLocal "sc" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i128))))
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-128 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (127 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                          Core.Stmt.skip)))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t10" (Core.Expr.addrOfLocal "sc" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i8))
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (106 : Int)) (Core.CTy.int Core.IntKind.i32)))) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                          Core.Stmt.skip))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t11" (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (20 : Int))) (Core.CTy.int Core.IntKind.i128)))
                          (Core.Stmt.seq
                            (Core.Stmt.store (Core.Expr.addrOfLocal "sc" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i128))))
                            (Core.Stmt.ifElse (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-128 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (127 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
                              Core.Stmt.skip)))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t12" (Core.Expr.addrOfLocal "sc" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i8))
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (7 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.store (Core.Expr.addrOfLocal "sh" (Core.CTy.int Core.IntKind.i16)) (Core.CTy.int Core.IntKind.i16) (Core.Expr.cast (Core.CTy.int Core.IntKind.i16) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t13" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (300 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (200 : Int))) (Core.CTy.int Core.IntKind.i128)))
                                (Core.Stmt.seq
                                  (Core.Stmt.store (Core.Expr.addrOfLocal "sh" (Core.CTy.int Core.IntKind.i16)) (Core.CTy.int Core.IntKind.i16) (Core.Expr.cast (Core.CTy.int Core.IntKind.i16) (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i128))))
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-32768 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (32767 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (8 : Int))))
                                    Core.Stmt.skip)))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t14" (Core.Expr.addrOfLocal "sh" (Core.CTy.int Core.IntKind.i16)) (Core.CTy.int Core.IntKind.i16))
                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i16))) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (5536 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (9 : Int))))
                                    Core.Stmt.skip))
                                (Core.Stmt.seq
                                  (Core.Stmt.store (Core.Expr.addrOfLocal "ush" (Core.CTy.int Core.IntKind.u16)) (Core.CTy.int Core.IntKind.u16) (Core.Expr.cast (Core.CTy.int Core.IntKind.u16) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "__t15" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u32 (300 : Int))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u32 (200 : Int))) (Core.CTy.int Core.IntKind.u128)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.store (Core.Expr.addrOfLocal "ush" (Core.CTy.int Core.IntKind.u16)) (Core.CTy.int Core.IntKind.u16) (Core.Expr.cast (Core.CTy.int Core.IntKind.u16) (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.u128))))
                                        (Core.Stmt.ifElse (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.intLit Core.IntKind.u128 (65535 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
                                          Core.Stmt.skip)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t16" (Core.Expr.addrOfLocal "ush" (Core.CTy.int Core.IntKind.u16)) (Core.CTy.int Core.IntKind.u16))
                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.u16))) (Core.Expr.intLit Core.IntKind.u32 (60000 : Int)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (11 : Int))))
                                          Core.Stmt.skip))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t17" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.u32 (5 : Int))) (Core.CTy.int Core.IntKind.i128)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.store (Core.Expr.addrOfLocal "ush" (Core.CTy.int Core.IntKind.u16)) (Core.CTy.int Core.IntKind.u16) (Core.Expr.cast (Core.CTy.int Core.IntKind.u16) (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i128))))
                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (65535 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (12 : Int))))
                                              Core.Stmt.skip)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "big" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.Expr.intLit Core.IntKind.i32 (100 : Int)) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u64 (123456789 : Int))) (Core.CTy.int Core.IntKind.u128)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "q" (Core.Expr.binary Core.BinOp.div (Core.Expr.var "big" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u64 (1000000000 : Int))) (Core.CTy.int Core.IntKind.u128)))
                                            (Core.Stmt.seq
                                              (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.mod (Core.Expr.var "big" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u64 (1000000000 : Int))) (Core.CTy.int Core.IntKind.u128)))
                                              (Core.Stmt.seq
                                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "q" (Core.CTy.int Core.IntKind.u128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u128) (Core.Expr.intLit Core.IntKind.u64 (1000000000 : Int))) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.var "r" (Core.CTy.int Core.IntKind.u128)) (Core.CTy.int Core.IntKind.u128)) (Core.Expr.var "big" (Core.CTy.int Core.IntKind.u128)) (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (13 : Int))))
                                                  Core.Stmt.skip)
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "neg" (Core.Expr.unary Core.UnOp.neg (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.Expr.intLit Core.IntKind.i32 (40 : Int)) (Core.CTy.int Core.IntKind.i128)) (Core.CTy.int Core.IntKind.i128)))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "dv" (Core.Expr.cast (Core.CTy.flt Core.FloatKind.f64) (Core.Expr.var "neg" (Core.CTy.int Core.IntKind.i128))))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "back" (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "dv" (Core.CTy.flt Core.FloatKind.f64))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "back" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.var "neg" (Core.CTy.int Core.IntKind.i128)) (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (14 : Int))))
                                                          Core.Stmt.skip)
                                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_30_audit_global_anon_union_narrow_ovf_and_int128
