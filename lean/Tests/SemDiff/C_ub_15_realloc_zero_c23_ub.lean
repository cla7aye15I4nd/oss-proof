import Core

/-!
# Auto-translated Core-IR unit: `ub_15_realloc_zero_c23_ub.c` (`Tests.SemDiff.C_ub_15_realloc_zero_c23_ub`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_15_realloc_zero_c23_ub

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_15_realloc_zero_c23_ub.c"
  cFile := "ub_15_realloc_zero_c23_ub.c"
  includes := ["<stdlib.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "malloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "realloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "q", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int)))])
            (Core.Stmt.setLocal "p" (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p" (Core.CTy.ptr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "realloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "p" (Core.CTy.ptr Core.CTy.void)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))])
                (Core.Stmt.setLocal "q" (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void))))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "q" (Core.CTy.ptr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.var "p" (Core.CTy.ptr Core.CTy.void))])
                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.var "q" (Core.CTy.ptr Core.CTy.void))]))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_15_realloc_zero_c23_ub
