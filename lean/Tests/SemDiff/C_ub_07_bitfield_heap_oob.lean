import Core

/-!
# Auto-translated Core-IR unit: `ub_07_bitfield_heap_oob.c` (`Tests.SemDiff.C_ub_07_bitfield_heap_oob`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_07_bitfield_heap_oob

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_07_bitfield_heap_oob.c"
  cFile := "ub_07_bitfield_heap_oob.c"
  includes := ["<stdlib.h>"]
  tags := [
    { tag := "bf", isUnion := false, size := 4, align := 4, fields := [{ name := "a", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 4) }, { name := "b", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (4, 4) }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "calloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false }
  ]
  constAsserts := [("sizeof(struct bf)", (4 : Int))]
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.structTy "bf")), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "calloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))), (Core.Expr.intLit Core.IntKind.u64 (4 : Int))])
            (Core.Stmt.setLocal "p" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.structTy "bf")) (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void)))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.structTy "bf"))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t1" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                (Core.Stmt.storeBitfield (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.structTy "bf"))) (Core.CTy.structTy "bf") (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) "bf" "a" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u32))))
              (Core.Stmt.seq
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.structTy "bf"))))])
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_07_bitfield_heap_oob
