import Core

/-!
# Auto-translated Core-IR unit: `23_deps_builtin_memops_and_ptr_memcmp.c` (`Tests.SemDiff.C_23_deps_builtin_memops_and_ptr_memcmp`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_23_deps_builtin_memops_and_ptr_memcmp

open Core

def tu : Core.TranslationUnit where
  tuId := "23_deps_builtin_memops_and_ptr_memcmp.c"
  cFile := "23_deps_builtin_memops_and_ptr_memcmp.c"
  includes := ["<string.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "__builtin_memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "__builtin_memmove"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "__builtin_memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "buf", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16), isAddressTaken := true }, { name := "dst", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16), isAddressTaken := true }, { name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "y", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "p1", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := true }, { name := "p2", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := true }, { name := "p3", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (11 : Int)))
            (Core.Stmt.store (Core.Expr.addrOfLocal "y" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (22 : Int))))
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.addrOfLocal "p1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)))
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.addrOfLocal "p2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) (Core.Expr.addrOfLocal "x" (Core.CTy.int Core.IntKind.i32)))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.addrOfLocal "p3" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) (Core.Expr.addrOfLocal "y" (Core.CTy.int Core.IntKind.i32)))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "__builtin_memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16))), (Core.Expr.intLit Core.IntKind.i32 (65 : Int)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int)))])
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t1" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (90 : Int))))
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16)) (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.int Core.IntKind.u8) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u8))))
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "__builtin_memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "dst" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int)))])
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "__builtin_memmove"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "dst" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16)) (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "dst" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (8 : Int)))])
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t5" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "dst" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16)) (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.u8))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (65 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t6" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "dst" (Core.CTy.array (Core.CTy.int Core.IntKind.u8) 16)) (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (5 : Int))) (Core.CTy.int Core.IntKind.u8))
                                  (Core.Stmt.setLocal "__t4" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (90 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                              (Core.Stmt.ifElse (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                Core.Stmt.skip)))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "memcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "p1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "p2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "memcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "p1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "p3" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                  Core.Stmt.skip))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_23_deps_builtin_memops_and_ptr_memcmp
