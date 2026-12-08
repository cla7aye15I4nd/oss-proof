import Core

/-!
# Auto-translated Core-IR unit: `26_curl_cli_tool1623_rate_and_timeout.c` (`Tests.SemDiff.C_26_curl_cli_tool1623_rate_and_timeout`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_26_curl_cli_tool1623_rate_and_timeout

open Core

def tu : Core.TranslationUnit where
  tuId := "26_curl_cli_tool1623_rate_and_timeout.c"
  cFile := "26_curl_cli_tool1623_rate_and_timeout.c"
  includes := ["<stdint.h>", "<stddef.h>", "<string.h>"]
  tags := [
    { tag := "sec_vec", isUnion := false, size := 24, align := 8, fields := [{ name := "in", offset := 0, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }, { name := "ms", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "err", offset := 16, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] },
    { tag := "size_vec", isUnion := false, size := 24, align := 8, fields := [{ name := "in", offset := 0, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }, { name := "out", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "err", offset := 16, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_sv_0"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "size_vec")) 20), isConst := true, init? := some (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(48 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (48 : UInt8), (49 : UInt8), (48 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (10 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(57 : UInt8), (57 : UInt8), (66 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (99 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(49 : UInt8), (107 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (1024 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(50 : UInt8), (48 : UInt8), (77 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (20971520 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(51 : UInt8), (48 : UInt8), (71 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (32212254720 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(52 : UInt8), (48 : UInt8), (84 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (43980465111040 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(53 : UInt8), (48 : UInt8), (80 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (56294995342131200 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(49 : UInt8), (46 : UInt8), (49 : UInt8), (107 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (1126 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(50 : UInt8), (50 : UInt8), (46 : UInt8), (49 : UInt8), (109 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (23173529 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(56 : UInt8), (49 : UInt8), (57 : UInt8), (49 : UInt8), (80 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (9222246136947933184 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(56 : UInt8), (49 : UInt8), (57 : UInt8), (50 : UInt8), (80 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(57 : UInt8), (50 : UInt8), (50 : UInt8), (51 : UInt8), (51 : UInt8), (55 : UInt8), (50 : UInt8), (48 : UInt8), (51 : UInt8), (54 : UInt8), (56 : UInt8), (53 : UInt8), (52 : UInt8), (55 : UInt8), (55 : UInt8), (53 : UInt8), (56 : UInt8), (48 : UInt8), (55 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (9223372036854775807 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(57 : UInt8), (50 : UInt8), (50 : UInt8), (51 : UInt8), (51 : UInt8), (55 : UInt8), (50 : UInt8), (48 : UInt8), (51 : UInt8), (54 : UInt8), (56 : UInt8), (53 : UInt8), (52 : UInt8), (55 : UInt8), (55 : UInt8), (53 : UInt8), (56 : UInt8), (48 : UInt8), (56 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(51 : UInt8), (46 : UInt8), (52 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(51 : UInt8), (46 : UInt8), (49 : UInt8), (52 : UInt8), (98 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(50 : UInt8), (44 : UInt8), (50 : UInt8), (107 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(45 : UInt8), (50 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(97 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) Core.GlobalInit.nil)))))))))))))))))))) },
    { sym := ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_tv_1"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) 13), isConst := true, init? := some (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(48 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(49 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (1000 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(49 : UInt8), (46 : UInt8), (53 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (1500 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(48 : UInt8), (46 : UInt8), (50 : UInt8), (53 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (250 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(48 : UInt8), (46 : UInt8), (48 : UInt8), (48 : UInt8), (49 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(57 : UInt8), (50 : UInt8), (50 : UInt8), (51 : UInt8), (51 : UInt8), (55 : UInt8), (50 : UInt8), (48 : UInt8), (51 : UInt8), (54 : UInt8), (56 : UInt8), (53 : UInt8), (52 : UInt8), (55 : UInt8), (55 : UInt8), (52 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i64 (9223372036854774000 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(57 : UInt8), (50 : UInt8), (50 : UInt8), (51 : UInt8), (51 : UInt8), (55 : UInt8), (50 : UInt8), (48 : UInt8), (51 : UInt8), (54 : UInt8), (56 : UInt8), (53 : UInt8), (52 : UInt8), (55 : UInt8), (55 : UInt8), (53 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(50 : UInt8), (109 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(49 : UInt8), (46 : UInt8), (53 : UInt8), (97 : UInt8), (98 : UInt8), (99 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(49 : UInt8), (46 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(45 : UInt8), (52 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [])) (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) Core.GlobalInit.nil))) Core.GlobalInit.nil))))))))))))) }
  ]
  extProtos := []
  constAsserts := [("P_BAD_NUM", (2 : Int)), ("P_BAD_USE", (1 : Int)), ("P_OK", (0 : Int)), ("P_TOO_LARGE", (3 : Int))]
  fns := [
    {
      sym := ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "parse_u64_prefix"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("sp", (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), ("out", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))), ("maxv", (Core.CTy.int Core.IntKind.i64))]
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "acc", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.var "sp" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
            (Core.Stmt.setLocal "p" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t2" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t3" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.setLocal "__t1" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t3" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                (Core.Stmt.ifElse (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                  Core.Stmt.skip)))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "acc" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t5" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t5" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t6" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.setLocal "__t4" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.le (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t6" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                        (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          Core.Stmt.breakStmt
                          Core.Stmt.skip)
                        (Core.Stmt.scope [{ name := "d", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t7" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.setLocal "d" (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.binary Core.BinOp.div (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "maxv" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "d" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                Core.Stmt.skip)
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "d" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i64)))
                                  (Core.Stmt.setLocal "__t8" (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i64))))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t9" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                  (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))))))))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t10" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                    (Core.Stmt.store (Core.Expr.var "sp" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t11" (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i64)))
                      (Core.Stmt.store (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i64))))
                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))
    },
    {
      sym := ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "get_size_param"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("arg", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("val", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)))]
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := true }, { name := "whole", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "err", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "frac", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "frac_scale", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "has_frac", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "mult", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "u", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t25", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t26", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t27", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t28", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t29", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t30", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t31", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t32", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "total", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "__t33", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t34", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t35", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t36", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t37", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t38", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t39", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "arg" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.addrOfLocal "whole" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "parse_u64_prefix"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)), (Core.CTy.int Core.IntKind.i64)] false) [(Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.addrOfLocal "whole" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.intLit Core.IntKind.i64 (9223372036854775807 : Int))])
                (Core.Stmt.setLocal "err" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "err" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.var "err" (Core.CTy.int Core.IntKind.i32))))
                  Core.Stmt.skip)
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "frac" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "frac_scale" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "has_frac" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t1" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t2" (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (46 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "has_frac" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                  (Core.Stmt.setLocal "__t3" (Core.Expr.var "has_frac" (Core.CTy.int Core.IntKind.i32))))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t4" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "__t5" (Core.Expr.ptrAdd (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                      (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t7" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t8" (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t9" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t10" (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.setLocal "__t6" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t10" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                          (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                            Core.Stmt.skip))))
                                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t12" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t13" (Core.Expr.var "__t12" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t13" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t14" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t15" (Core.Expr.var "__t14" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                  (Core.Stmt.setLocal "__t11" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.le (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t15" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                              (Core.Stmt.setLocal "__t11" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                Core.Stmt.breakStmt
                                                Core.Stmt.skip)
                                              (Core.Stmt.seq
                                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "frac_scale" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (1000000000 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t16" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.load "__t17" (Core.Expr.var "__t16" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.setLocal "frac" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "frac" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t17" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i64)))
                                                          (Core.Stmt.setLocal "__t18" (Core.Expr.var "frac" (Core.CTy.int Core.IntKind.i64))))))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "frac_scale" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "frac_scale" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.CTy.int Core.IntKind.i64)))
                                                      (Core.Stmt.setLocal "__t19" (Core.Expr.var "frac_scale" (Core.CTy.int Core.IntKind.i64)))))
                                                  Core.Stmt.skip)
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t20" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "__t21" (Core.Expr.ptrAdd (Core.Expr.var "__t20" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                    (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))))))))))))
                              Core.Stmt.skip)))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t22" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t23" (Core.Expr.var "__t22" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.setLocal "u" (Core.Expr.var "__t23" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "u" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t24" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t25" (Core.Expr.ptrAdd (Core.Expr.var "__t24" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t25" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                        Core.Stmt.skip)))
                                  (Core.Stmt.switchStmt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "u" (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.switchCase (some (98 : Int))
                                      Core.Stmt.skip
                                      (Core.Stmt.switchCase (some (66 : Int))
                                        (Core.Stmt.seq
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                            (Core.Stmt.setLocal "__t26" (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))))
                                          Core.Stmt.breakStmt)
                                        (Core.Stmt.switchCase (some (107 : Int))
                                          Core.Stmt.skip
                                          (Core.Stmt.switchCase (some (75 : Int))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int))))
                                                (Core.Stmt.setLocal "__t27" (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))))
                                              Core.Stmt.breakStmt)
                                            (Core.Stmt.switchCase (some (109 : Int))
                                              Core.Stmt.skip
                                              (Core.Stmt.switchCase (some (77 : Int))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.mul (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64))))
                                                    (Core.Stmt.setLocal "__t28" (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))))
                                                  Core.Stmt.breakStmt)
                                                (Core.Stmt.switchCase (some (103 : Int))
                                                  Core.Stmt.skip
                                                  (Core.Stmt.switchCase (some (71 : Int))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mul (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64))))
                                                        (Core.Stmt.setLocal "__t29" (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))))
                                                      Core.Stmt.breakStmt)
                                                    (Core.Stmt.switchCase (some (116 : Int))
                                                      Core.Stmt.skip
                                                      (Core.Stmt.switchCase (some (84 : Int))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mul (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64))))
                                                            (Core.Stmt.setLocal "__t30" (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))))
                                                          Core.Stmt.breakStmt)
                                                        (Core.Stmt.switchCase (some (112 : Int))
                                                          Core.Stmt.skip
                                                          (Core.Stmt.switchCase (some (80 : Int))
                                                            (Core.Stmt.seq
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.setLocal "mult" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mul (Core.Expr.binary Core.BinOp.mul (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1024 : Int)) (Core.CTy.int Core.IntKind.i64))))
                                                                (Core.Stmt.setLocal "__t31" (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))))
                                                              Core.Stmt.breakStmt)
                                                            (Core.Stmt.switchCase none
                                                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                                              Core.Stmt.skip)))))))))))))))
                                Core.Stmt.skip)
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.var "has_frac" (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t32" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                    (Core.Stmt.setLocal "__t32" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                  (Core.Stmt.ifElse (Core.Expr.var "__t32" (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                    Core.Stmt.skip))
                                (Core.Stmt.seq
                                  (Core.Stmt.store (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t33" (Core.Expr.addrOfLocal "whole" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t34" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "__t33" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i128)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.store (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t34" (Core.CTy.int Core.IntKind.i128))))
                                          (Core.Stmt.ifElse (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t34" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-9223372036854775808 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t34" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (9223372036854775807 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                            Core.Stmt.skip))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.var "has_frac" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.scope [{ name := "add", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }]
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "add" (Core.Expr.binary Core.BinOp.div (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "frac" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "mult" (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "frac_scale" (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i128)))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t35" (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "add" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.binary Core.BinOp.sub (Core.Expr.intLit Core.IntKind.i64 (9223372036854775807 : Int)) (Core.Expr.var "__t35" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                                  Core.Stmt.skip))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t36" (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "__t37" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t36" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "add" (Core.CTy.int Core.IntKind.i128))) (Core.CTy.int Core.IntKind.i64)))
                                                  (Core.Stmt.store (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t37" (Core.CTy.int Core.IntKind.i64))))))))
                                        Core.Stmt.skip)
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t38" (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t39" (Core.Expr.var "__t38" (Core.CTy.int Core.IntKind.i64)))
                                            (Core.Stmt.store (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t39" (Core.CTy.int Core.IntKind.i64)))))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))))))))))
    },
    {
      sym := ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "secs2ms"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("ms", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))), ("arg", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := true }, { name := "sec", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "err", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "frac_ms", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t25", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "arg" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.addrOfLocal "sec" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "parse_u64_prefix"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)), (Core.CTy.int Core.IntKind.i64)] false) [(Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.addrOfLocal "sec" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.div (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i64 (9223372036854775807 : Int))) (Core.Expr.intLit Core.IntKind.i64 (999 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.intLit Core.IntKind.i64 (1000 : Int)) (Core.CTy.int Core.IntKind.i64)))])
                (Core.Stmt.setLocal "err" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "err" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                  Core.Stmt.skip)
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "frac_ms" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t2" (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (46 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.scope [{ name := "place", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t3" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t4" (Core.Expr.ptrAdd (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                  (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t6" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t7" (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t5" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t8" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t9" (Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                            (Core.Stmt.setLocal "__t5" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                      (Core.Stmt.ifElse (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                        Core.Stmt.skip))))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "place" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (100 : Int))))
                                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t11" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t12" (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t13" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t14" (Core.Expr.var "__t13" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.setLocal "__t10" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.le (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t14" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                            (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                              Core.Stmt.breakStmt
                                              Core.Stmt.skip)
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.var "place" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t15" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t16" (Core.Expr.var "__t15" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "frac_ms" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "frac_ms" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t16" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.Expr.var "place" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64)))
                                                        (Core.Stmt.setLocal "__t17" (Core.Expr.var "frac_ms" (Core.CTy.int Core.IntKind.i64))))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "place" (Core.Expr.binary Core.BinOp.div (Core.Expr.var "place" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.CTy.int Core.IntKind.i64)))
                                                    (Core.Stmt.setLocal "__t18" (Core.Expr.var "place" (Core.CTy.int Core.IntKind.i64)))))
                                                Core.Stmt.skip)
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t19" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "__t20" (Core.Expr.ptrAdd (Core.Expr.var "__t19" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                  (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t20" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))))))))))))
                          Core.Stmt.skip)))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t21" (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t22" (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t22" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                            Core.Stmt.skip)))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t23" (Core.Expr.addrOfLocal "sec" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t23" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.binary Core.BinOp.div (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.sub (Core.Expr.intLit Core.IntKind.i64 (9223372036854775807 : Int)) (Core.Expr.var "frac_ms" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (1000 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t24" (Core.Expr.addrOfLocal "sec" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t25" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t24" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (1000 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "frac_ms" (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i64))))
                              (Core.Stmt.store (Core.Expr.var "ms" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t25" (Core.CTy.int Core.IntKind.i64)))))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_sv_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "size_vec")) 20)) (Core.CTy.const_ (Core.CTy.structTy "size_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "size_vec" "in") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.scope [{ name := "out", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "e", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_sv_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "size_vec")) 20)) (Core.CTy.const_ (Core.CTy.structTy "size_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "size_vec" "in") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "get_size_param"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))] false) [(Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i64))])
                              (Core.Stmt.setLocal "e" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)))))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_sv_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "size_vec")) 20)) (Core.CTy.const_ (Core.CTy.structTy "size_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "size_vec" "err") (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "e" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t4" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "e" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t6" (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_sv_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "size_vec")) 20)) (Core.CTy.const_ (Core.CTy.structTy "size_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "size_vec" "out") (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64)))
                                    (Core.Stmt.setLocal "__t5" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                (Core.Stmt.setLocal "__t5" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                              (Core.Stmt.ifElse (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (30 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                Core.Stmt.skip))))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t1" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                      (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.seq
                  (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_tv_1"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) 13)) (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "sec_vec" "in") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.int Core.IntKind.i32))
                      Core.Stmt.breakStmt
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.scope [{ name := "ms", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "e", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                        (Core.Stmt.seq
                          (Core.Stmt.store (Core.Expr.addrOfLocal "ms" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_tv_1"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) 13)) (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "sec_vec" "in") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "secs2ms"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.addrOfLocal "ms" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.var "__t10" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))])
                                (Core.Stmt.setLocal "e" (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_tv_1"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) 13)) (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "sec_vec" "err") (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "e" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t12" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (60 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "e" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t14" (Core.Expr.addrOfLocal "ms" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t15" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "26_curl_cli_tool1623_rate_and_timeout.c", "__static_main_tv_1"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) 13)) (Core.CTy.const_ (Core.CTy.structTy "sec_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "sec_vec" "ms") (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64)))
                                      (Core.Stmt.setLocal "__t13" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.var "__t15" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                  (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                (Core.Stmt.ifElse (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (90 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                  Core.Stmt.skip))))))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t9" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_26_curl_cli_tool1623_rate_and_timeout
