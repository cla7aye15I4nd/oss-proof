import Core

/-!
# Auto-translated Core-IR unit: `ub_08_heap_uaf_read.c` (`Tests.SemDiff.C_ub_08_heap_uaf_read`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_08_heap_uaf_read

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_08_heap_uaf_read.c"
  cFile := "ub_08_heap_uaf_read.c"
  includes := ["<stdlib.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "malloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := [("sizeof(int)", (4 : Int))]
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.intLit Core.IntKind.u64 (4 : Int))])
            (Core.Stmt.setLocal "p" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void)))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))
                (Core.Stmt.store (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))))])
                (Core.Stmt.seq
                  (Core.Stmt.load "__t2" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_08_heap_uaf_read
