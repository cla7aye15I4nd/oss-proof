import Core

/-!
# Auto-translated Core-IR unit: `ub_05_float_to_int_overflow.c` (`Tests.SemDiff.C_ub_05_float_to_int_overflow`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_05_float_to_int_overflow

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_05_float_to_int_overflow.c"
  cFile := "ub_05_float_to_int_overflow.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "ub_05_float_to_int_overflow.c", "idd"⟩
      retTy := (Core.CTy.flt Core.FloatKind.f64)
      params := [("x", (Core.CTy.flt Core.FloatKind.f64))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.var "x" (Core.CTy.flt Core.FloatKind.f64))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "a", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "ub_05_float_to_int_overflow.c", "idd"⟩ (Core.CTy.flt Core.FloatKind.f64) [(Core.CTy.flt Core.FloatKind.f64)] false) [(Core.Expr.fltLit Core.FloatKind.f64 (4906019910204099648 : UInt64))])
            (Core.Stmt.setLocal "a" (Core.Expr.var "__t0" (Core.CTy.flt Core.FloatKind.f64))))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "x" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "a" (Core.CTy.flt Core.FloatKind.f64))))
            (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_05_float_to_int_overflow
