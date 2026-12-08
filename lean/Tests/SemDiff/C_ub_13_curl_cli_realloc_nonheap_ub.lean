import Core

/-!
# Auto-translated Core-IR unit: `ub_13_curl_cli_realloc_nonheap_ub.c` (`Tests.SemDiff.C_ub_13_curl_cli_realloc_nonheap_ub`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_13_curl_cli_realloc_nonheap_ub

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_13_curl_cli_realloc_nonheap_ub.c"
  cFile := "ub_13_curl_cli_realloc_nonheap_ub.c"
  includes := ["<stdlib.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "realloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "local_buf", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4), isAddressTaken := true }, { name := "p", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "local_buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "local_buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "local_buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "local_buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "realloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "local_buf" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (64 : Int)))])
              (Core.Stmt.setLocal "p" (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void))))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.var "p" (Core.CTy.ptr Core.CTy.void))
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_13_curl_cli_realloc_nonheap_ub
