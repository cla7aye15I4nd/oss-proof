import Core

/-!
# Auto-translated Core-IR unit: `ub_04_float_div_zero.c` (`Tests.SemDiff.C_ub_04_float_div_zero`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_ub_04_float_div_zero

open Core

def tu : Core.TranslationUnit where
  tuId := "ub_04_float_div_zero.c"
  cFile := "ub_04_float_div_zero.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "ub_04_float_div_zero.c", "idd"⟩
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
      locals := [{ name := "a", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "b", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "c", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "ub_04_float_div_zero.c", "idd"⟩ (Core.CTy.flt Core.FloatKind.f64) [(Core.CTy.flt Core.FloatKind.f64)] false) [(Core.Expr.fltLit Core.FloatKind.f64 (4607182418800017408 : UInt64))])
            (Core.Stmt.setLocal "a" (Core.Expr.var "__t0" (Core.CTy.flt Core.FloatKind.f64))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "ub_04_float_div_zero.c", "idd"⟩ (Core.CTy.flt Core.FloatKind.f64) [(Core.CTy.flt Core.FloatKind.f64)] false) [(Core.Expr.fltLit Core.FloatKind.f64 (0 : UInt64))])
              (Core.Stmt.setLocal "b" (Core.Expr.var "__t1" (Core.CTy.flt Core.FloatKind.f64))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "c" (Core.Expr.binary Core.BinOp.div (Core.Expr.var "a" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.var "b" (Core.CTy.flt Core.FloatKind.f64)) (Core.CTy.flt Core.FloatKind.f64)))
              (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "c" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (0 : UInt64)) (Core.CTy.int Core.IntKind.i32)))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_ub_04_float_div_zero
