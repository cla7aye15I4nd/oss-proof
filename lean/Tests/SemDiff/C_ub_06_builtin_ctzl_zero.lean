import Core

/-!
# Auto-translated Core-IR unit: `ub_06_builtin_ctzl_zero.c` (`Tests.SemDiff.C_ub_06_builtin_ctzl_zero`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_06_builtin_ctzl_zero

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_06_builtin_ctzl_zero.c"
  cFile := "ub_06_builtin_ctzl_zero.c"
  includes := []
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "__builtin_ctzl"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "ub_06_builtin_ctzl_zero.c", "idul"⟩
      retTy := (Core.CTy.int Core.IntKind.u64)
      params := [("x", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.var "x" (Core.CTy.int Core.IntKind.u64))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "z", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "ub_06_builtin_ctzl_zero.c", "idul"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.intLit Core.IntKind.u64 (0 : Int))])
            (Core.Stmt.setLocal "z" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))))
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "__builtin_ctzl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "z" (Core.CTy.int Core.IntKind.u64))])
            (Core.Stmt.returnStmt (some (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_06_builtin_ctzl_zero
