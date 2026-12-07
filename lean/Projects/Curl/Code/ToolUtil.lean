import Core

/-!
# Auto-translated Core-IR unit: `tool_util.c` (`Curl.Code.ToolUtil`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolUtil

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_util.c"
  cFile := "tool_util.c"
  includes := ["\"tool_setup.h\"", "\"tool_util.h\""]
  tags := [
    { tag := "timeval", isUnion := false, size := 16, align := 8, fields := [{ name := "tv_sec", offset := 0, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tv_usec", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "gettimeofday"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.structTy "timeval")), (Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "strcasecmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "struplocompare"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "tvrealnow"⟩
      retTy := (Core.CTy.structTy "timeval")
      params := []
      variadic := false
      locals := [{ name := "now", ty := (Core.CTy.structTy "timeval"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.structTy "timeval"), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "gettimeofday"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "timeval")), (Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.addrOfLocal "now" (Core.CTy.structTy "timeval")), (Core.Expr.nullPtr Core.CTy.void)])
          (Core.Stmt.seq
            (Core.Stmt.load "__t1" (Core.Expr.addrOfLocal "now" (Core.CTy.structTy "timeval")) (Core.CTy.structTy "timeval"))
            (Core.Stmt.returnStmt (some (Core.Expr.var "__t1" (Core.CTy.structTy "timeval"))))))
    },
    {
      sym := ⟨none, "struplocompare"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("p1", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("p2", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p1" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.var "p2" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                (Core.Stmt.setLocal "__t0" (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)))))
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p2" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "strcasecmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "p1" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "p2" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))))
    },
    {
      sym := ⟨none, "struplocompare4sort"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("p1", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), ("p2", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.load "__t0" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "p1" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)))) (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
          (Core.Stmt.seq
            (Core.Stmt.load "__t1" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "p2" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)))) (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "struplocompare"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)))))))
    }
  ]
  contracts := []

end Curl.Code.ToolUtil
