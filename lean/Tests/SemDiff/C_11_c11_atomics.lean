import Core

/-!
# Auto-translated Core-IR unit: `11_c11_atomics.c` (`Tests.SemDiff.C_11_c11_atomics`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_11_c11_atomics

open Core

def tu : Core.TranslationUnit where
  tuId := "11_c11_atomics.c"
  cFile := "11_c11_atomics.c"
  includes := ["<stdatomic.h>"]
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "ref", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := true }, { name := "prev1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "prev2", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "cur", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "__c11_atomic_init"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.int Core.IntKind.u32)), (Core.CTy.int Core.IntKind.u32)] false) [(Core.Expr.addrOfLocal "ref" (Core.CTy.int Core.IntKind.u32)), (Core.Expr.intLit Core.IntKind.u32 (10 : Int))])
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "__c11_atomic_fetch_add"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.ptr (Core.CTy.int Core.IntKind.u32)), (Core.CTy.int Core.IntKind.u32), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "ref" (Core.CTy.int Core.IntKind.u32)), (Core.Expr.intLit Core.IntKind.u32 (5 : Int)), (Core.Expr.intLit Core.IntKind.i32 (0 : Int))])
              (Core.Stmt.setLocal "prev1" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u32))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "__c11_atomic_fetch_sub"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.ptr (Core.CTy.int Core.IntKind.u32)), (Core.CTy.int Core.IntKind.u32), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "ref" (Core.CTy.int Core.IntKind.u32)), (Core.Expr.intLit Core.IntKind.u32 (3 : Int)), (Core.Expr.intLit Core.IntKind.i32 (4 : Int))])
                (Core.Stmt.setLocal "prev2" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u32))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "__c11_atomic_load"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.ptr (Core.CTy.int Core.IntKind.u32)), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "ref" (Core.CTy.int Core.IntKind.u32)), (Core.Expr.intLit Core.IntKind.i32 (2 : Int))])
                  (Core.Stmt.setLocal "cur" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u32))))
                (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "prev1" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.var "prev2" (Core.CTy.int Core.IntKind.u32)) (Core.CTy.int Core.IntKind.u32)) (Core.Expr.var "cur" (Core.CTy.int Core.IntKind.u32)) (Core.CTy.int Core.IntKind.u32)))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_11_c11_atomics
