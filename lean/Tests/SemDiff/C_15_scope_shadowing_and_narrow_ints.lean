import Core

/-!
# Auto-translated Core-IR unit: `15_scope_shadowing_and_narrow_ints.c` (`Tests.SemDiff.C_15_scope_shadowing_and_narrow_ints`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_15_scope_shadowing_and_narrow_ints

open Core

def tu : Core.TranslationUnit where
  tuId := "15_scope_shadowing_and_narrow_ints.c"
  cFile := "15_scope_shadowing_and_narrow_ints.c"
  includes := ["<stdint.h>"]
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
      locals := [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "outer_upd", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "uc", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "sc", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "promo", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "u", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "x" (Core.Expr.intLit Core.IntKind.i32 (100 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "outer_upd" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.seq
              (Core.Stmt.scope [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "x" (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "outer_upd" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.seq
                      (Core.Stmt.scope [{ name := "x", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "x" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                          (Core.Stmt.setLocal "outer_upd" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "outer_upd" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.setLocal "outer_upd" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "outer_upd" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "uc" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (260 : Int))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "sc" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "promo" (Core.Expr.binary Core.BinOp.add (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "sc" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "u" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "u" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "u" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (3 : Int)) (Core.CTy.int Core.IntKind.u64)))
                        (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "outer_upd" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "uc" (Core.CTy.int Core.IntKind.u8))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "promo" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "u" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i32))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_15_scope_shadowing_and_narrow_ints
