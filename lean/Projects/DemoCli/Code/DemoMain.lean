import Core

/-!
# Auto-translated Core-IR unit: `demo_main.c` (`DemoCli.Code.DemoMain`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace DemoCli.Code.DemoMain

open Core

def tu : Core.TranslationUnit where
  tuId := "demo_main.c"
  cFile := "demo_main.c"
  includes := []
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "demo_main.c", "clamp_count"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("n", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "n" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "n" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.returnStmt (some (Core.Expr.var "n" (Core.CTy.int Core.IntKind.i32))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("argc", (Core.CTy.int Core.IntKind.i32)), ("argv", (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "limit", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "acc", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "__t0" (Core.Expr.var "argv" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "demo_main.c", "clamp_count"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "argc" (Core.CTy.int Core.IntKind.i32))])
              (Core.Stmt.setLocal "limit" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "acc" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "limit" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "acc" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "__t2" (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32))))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "__t3" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))))))
                  (Core.Stmt.returnStmt (some (Core.Expr.var "acc" (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]

end DemoCli.Code.DemoMain
