import Core

/-!
# Auto-translated Core-IR unit: `16_libc_mem_str_snprintf.c` (`Tests.SemDiff.C_16_libc_mem_str_snprintf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_16_libc_mem_str_snprintf

open Core

def tu : Core.TranslationUnit where
  tuId := "16_libc_mem_str_snprintf.c"
  cFile := "16_libc_mem_str_snprintf.c"
  includes := ["<stdlib.h>", "<string.h>", "<stdio.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "calloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "memcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memmove"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "snprintf"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := true },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strncmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "buf", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "l", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "c1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "c2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "c3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "out", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 8), isAddressTaken := true }, { name := "n0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "n1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "ok", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "calloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))])
            (Core.Stmt.setLocal "buf" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void)))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.strLit [(97 : UInt8), (98 : UInt8), (99 : UInt8), (100 : UInt8), (101 : UInt8), (102 : UInt8)])), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))])
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "memmove"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)))])
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))])
                    (Core.Stmt.setLocal "l" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64)))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "memcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.strLit [(97 : UInt8), (98 : UInt8), (97 : UInt8), (98 : UInt8), (99 : UInt8), (100 : UInt8), (101 : UInt8)])), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))])
                      (Core.Stmt.setLocal "c1" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "memcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.nullPtr (Core.CTy.const_ Core.CTy.void)), (Core.Expr.nullPtr (Core.CTy.const_ Core.CTy.void)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))])
                        (Core.Stmt.setLocal "c2" (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t6") (Core.Expr.addrOfFn ⟨none, "strncmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.strLit [(97 : UInt8)]), (Core.Expr.strLit [(98 : UInt8)]), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (100 : Int)))])
                          (Core.Stmt.setLocal "c3" (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "snprintf"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] true) [(Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))), (Core.Expr.strLit [(104 : UInt8), (101 : UInt8), (108 : UInt8), (108 : UInt8), (111 : UInt8)])])
                            (Core.Stmt.setLocal "n0" (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32))))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "snprintf"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] true) [(Core.Expr.addrOfLocal "out" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 8)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int)), (Core.Expr.strLit [(104 : UInt8), (101 : UInt8), (108 : UInt8), (108 : UInt8), (111 : UInt8)])])
                              (Core.Stmt.setLocal "n1" (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32))))
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t9") (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (122 : Int)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)))])
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "l" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                        Core.Stmt.skip)
                                      Core.Stmt.skip)
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "c1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                          Core.Stmt.skip)
                                        Core.Stmt.skip)
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "c2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                            Core.Stmt.skip)
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "c3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                              Core.Stmt.skip)
                                            Core.Stmt.skip)
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "n0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                Core.Stmt.skip)
                                              Core.Stmt.skip)
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "n1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                  Core.Stmt.skip)
                                                Core.Stmt.skip)
                                              (Core.Stmt.seq
                                                (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t11" (Core.Expr.ptrAdd (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i8))
                                                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i32 (122 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                      Core.Stmt.skip))
                                                  Core.Stmt.skip)
                                                (Core.Stmt.seq
                                                  (Core.Stmt.ifElse (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t12" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "out" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 8)) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i8))
                                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i32 (104 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                        (Core.Stmt.setLocal "__t10" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                        Core.Stmt.skip))
                                                    Core.Stmt.skip)
                                                  (Core.Stmt.setLocal "ok" (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))))))))))))
                                (Core.Stmt.seq
                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])
                                  (Core.Stmt.seq
                                    (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.nullPtr Core.CTy.void)])
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.var "ok" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (55 : Int)))
                                        (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                      (Core.Stmt.returnStmt (some (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_16_libc_mem_str_snprintf
