import Core

/-!
# Auto-translated Core-IR unit: `12_openssl_curl_builtins.c` (`Tests.SemDiff.C_12_openssl_curl_builtins`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_12_openssl_curl_builtins

open Core

def tu : Core.TranslationUnit where
  tuId := "12_openssl_curl_builtins.c"
  cFile := "12_openssl_curl_builtins.c"
  includes := ["<stdint.h>", "<stdbool.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "__builtin_add_overflow"⟩, retTy := Core.CTy.bool, params := [], variadic := false },
    { sym := ⟨none, "__builtin_bswap64"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "__builtin_clz"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.u32)], variadic := false },
    { sym := ⟨none, "__builtin_ctz"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.u32)], variadic := false },
    { sym := ⟨none, "__builtin_ctzl"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "__builtin_expect"⟩, retTy := (Core.CTy.int Core.IntKind.i64), params := [(Core.CTy.int Core.IntKind.i64), (Core.CTy.int Core.IntKind.i64)], variadic := false },
    { sym := ⟨none, "__builtin_mul_overflow"⟩, retTy := Core.CTy.bool, params := [], variadic := false },
    { sym := ⟨none, "__builtin_popcountl"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "__builtin_prefetch"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))], variadic := true },
    { sym := ⟨none, "__builtin_sub_overflow"⟩, retTy := Core.CTy.bool, params := [], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "s", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "sw", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "out", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "ov1", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t6", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "ov2", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t9", ty := Core.CTy.bool, isAddressTaken := false }, { name := "ov3", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t10", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "ov4", ty := Core.CTy.bool, isAddressTaken := false }, { name := "__t13", ty := Core.CTy.bool, isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "s" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "__builtin_expect"⟩ (Core.CTy.int Core.IntKind.i64) [(Core.CTy.int Core.IntKind.i64), (Core.CTy.int Core.IntKind.i64)] false) [(Core.Expr.intLit Core.IntKind.i64 (1 : Int)), (Core.Expr.intLit Core.IntKind.i64 (1 : Int))])
              (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i64))
                (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "__builtin_ctz"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u32)] false) [(Core.Expr.intLit Core.IntKind.u32 (8 : Int))])
                (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "__builtin_ctzl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.intLit Core.IntKind.u64 (16 : Int))])
                  (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "__builtin_clz"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u32)] false) [(Core.Expr.binary Core.BinOp.shl (Core.Expr.intLit Core.IntKind.u32 (1 : Int)) (Core.Expr.intLit Core.IntKind.i32 (28 : Int)) (Core.CTy.int Core.IntKind.u32))])
                    (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "__builtin_popcountl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.intLit Core.IntKind.u64 (85 : Int))])
                      (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "__builtin_bswap64"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.u64 (72623859790382856 : Int)))])
                        (Core.Stmt.setLocal "sw" (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u64))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "sw" (Core.CTy.int Core.IntKind.u64))) (Core.Expr.intLit Core.IntKind.u64 (578437695752307201 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)))
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.store (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t6") (Core.Expr.addrOfFn ⟨none, "__builtin_add_overflow"⟩ Core.CTy.bool [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))] false) [(Core.Expr.intLit Core.IntKind.i32 (10 : Int)), (Core.Expr.intLit Core.IntKind.i32 (20 : Int)), (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32))])
                              (Core.Stmt.setLocal "ov1" (Core.Expr.var "__t6" Core.CTy.bool)))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "ov1" Core.CTy.bool) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t8" (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t7" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (30 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                  (Core.Stmt.setLocal "__t7" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                (Core.Stmt.ifElse (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.call (some "__t9") (Core.Expr.addrOfFn ⟨none, "__builtin_add_overflow"⟩ Core.CTy.bool [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))] false) [(Core.Expr.intLit Core.IntKind.i32 (2147483647 : Int)), (Core.Expr.intLit Core.IntKind.i32 (1 : Int)), (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32))])
                                  (Core.Stmt.setLocal "ov2" (Core.Expr.var "__t9" Core.CTy.bool)))
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.var "ov2" Core.CTy.bool)
                                    (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                    Core.Stmt.skip)
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨none, "__builtin_sub_overflow"⟩ Core.CTy.bool [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))] false) [(Core.Expr.intLit Core.IntKind.i32 (50 : Int)), (Core.Expr.intLit Core.IntKind.i32 (8 : Int)), (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32))])
                                      (Core.Stmt.setLocal "ov3" (Core.Expr.var "__t10" Core.CTy.bool)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "ov3" Core.CTy.bool) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t12" (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t11" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (42 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                          (Core.Stmt.setLocal "__t11" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                        (Core.Stmt.ifElse (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                          Core.Stmt.skip))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.call (some "__t13") (Core.Expr.addrOfFn ⟨none, "__builtin_mul_overflow"⟩ Core.CTy.bool [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))] false) [(Core.Expr.intLit Core.IntKind.i32 (100000 : Int)), (Core.Expr.intLit Core.IntKind.i32 (100000 : Int)), (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32))])
                                          (Core.Stmt.setLocal "ov4" (Core.Expr.var "__t13" Core.CTy.bool)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.var "ov4" Core.CTy.bool)
                                            (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (6 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                            Core.Stmt.skip)
                                          (Core.Stmt.seq
                                            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "__builtin_prefetch"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))] true) [(Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "out" (Core.CTy.int Core.IntKind.i32)))])
                                            (Core.Stmt.returnStmt (some (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32))))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_12_openssl_curl_builtins
