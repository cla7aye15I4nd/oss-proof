import Core

/-!
# Auto-translated Core-IR unit: `ub_14_const_array_ro_write_ub.c` (`Tests.SemDiff.C_ub_14_const_array_ro_write_ub`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_14_const_array_ro_write_ub

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_14_const_array_ro_write_ub.c"
  cFile := "ub_14_const_array_ro_write_ub.c"
  includes := []
  tags := []
  globals := [
    { sym := ⟨some "ub_14_const_array_ro_write_ub.c", "ro_table"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.strLit [(65 : UInt8), (66 : UInt8), (67 : UInt8), (68 : UInt8), (69 : UInt8), (70 : UInt8), (71 : UInt8)])) }
  ]
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "p" (Core.Expr.addrOfGlobal ⟨some "ub_14_const_array_ro_write_ub.c", "ro_table"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t0" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (90 : Int))))
              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i8))))
            (Core.Stmt.seq
              (Core.Stmt.load "__t1" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "ub_14_const_array_ro_write_ub.c", "ro_table"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
              (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_14_const_array_ro_write_ub
