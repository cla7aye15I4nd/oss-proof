import Core

/-!
# Auto-translated Core-IR unit: `01_bitfields_signed_bool_crossbyte.c` (`Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte

open Core

def tu : Core.TranslationUnit where
  tuId := "01_bitfields_signed_bool_crossbyte.c"
  cFile := "01_bitfields_signed_bool_crossbyte.c"
  includes := ["<stdbool.h>", "<stdint.h>"]
  tags := [
    { tag := "bf_cross", isUnion := false, size := 8, align := 4, fields := [{ name := "lo", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 4) }, { name := "mid", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (4, 12) }, { name := "hi", offset := 2, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 8) }, { name := "neg2", offset := 3, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := some (0, 2) }, { name := "flag", offset := 3, ty := Core.CTy.bool, bitOffset? := some (2, 1) }, { name := "aligned_bit", offset := 4, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }] }
  ]
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "b", ty := (Core.CTy.structTy "bf_cross"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "ok", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t0" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
            (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "lo" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u32))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t1" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (3011 : Int))))
              (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "mid" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u32))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (222 : Int))))
                (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "hi" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u32))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
                  (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "neg2" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t4" (Core.Expr.cast Core.CTy.bool (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                    (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "flag" (Core.Expr.var "__t4" Core.CTy.bool)))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t5" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                      (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "aligned_bit" (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u32))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t6" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (1383 : Int))))
                        (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "mid" (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.u32))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.loadBitfield "__t7" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "lo")
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t8" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.u32)))
                            (Core.Stmt.storeBitfield (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "lo" (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u32)))))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.loadBitfield "__t9" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "lo")
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.intLit Core.IntKind.i32 (11 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.loadBitfield "__t10" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "mid")
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.intLit Core.IntKind.i32 (1383 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.loadBitfield "__t11" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "hi")
                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.intLit Core.IntKind.i32 (222 : Int)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                    Core.Stmt.skip))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.loadBitfield "__t12" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "neg2")
                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                      Core.Stmt.skip))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.loadBitfield "__t13" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "flag")
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t13" Core.CTy.bool)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                        Core.Stmt.skip))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.loadBitfield "__t14" (Core.Expr.addrOfLocal "b" (Core.CTy.structTy "bf_cross")) "bf_cross" "aligned_bit")
                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.setLocal "ok" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                          Core.Stmt.skip))
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.var "ok" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.setLocal "__t15" (Core.Expr.intLit Core.IntKind.i32 (42 : Int)))
                                          (Core.Stmt.setLocal "__t15" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                        (Core.Stmt.returnStmt (some (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_01_bitfields_signed_bool_crossbyte
