import Core

/-!
# Auto-translated Core-IR unit: `17_stmt_expr_and_predefined.c` (`Tests.SemDiff.C_17_stmt_expr_and_predefined`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_17_stmt_expr_and_predefined

open Core

def tu : Core.TranslationUnit where
  tuId := "17_stmt_expr_and_predefined.c"
  cFile := "17_stmt_expr_and_predefined.c"
  includes := ["<string.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "17_stmt_expr_and_predefined.c", "compute"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "y", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "t", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "fn", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "t" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32)))
            (Core.Stmt.setLocal "y" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "t" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.setLocal "y" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "y" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32)))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.setLocal "fn" (Core.Expr.strLit [(99 : UInt8), (111 : UInt8), (109 : UInt8), (112 : UInt8), (117 : UInt8), (116 : UInt8), (101 : UInt8)]))
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "fn" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "y" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i32))))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "17_stmt_expr_and_predefined.c", "compute"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (5 : Int))])
          (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_17_stmt_expr_and_predefined
