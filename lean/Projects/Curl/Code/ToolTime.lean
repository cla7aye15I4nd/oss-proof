import Core

/-!
# Auto-translated Core-IR unit: `tool_time.c` (`Curl.Code.ToolTime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolTime

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_time.c"
  cFile := "tool_time.c"
  includes := ["\"toolx/tool_time.h\""]
  tags := [
    { tag := "tm", isUnion := false, size := 56, align := 8, fields := [{ name := "tm_sec", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_min", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_hour", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_mday", offset := 12, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_mon", offset := 16, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_year", offset := 20, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_wday", offset := 24, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_yday", offset := 28, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_isdst", offset := 32, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "tm_gmtoff", offset := 40, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tm_zone", offset := 48, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "localtime_r"⟩, retTy := (Core.CTy.ptr (Core.CTy.structTy "tm")), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64))), (Core.CTy.ptr (Core.CTy.structTy "tm"))], variadic := false }
  ]
  constAsserts := [("CURLE_BAD_FUNCTION_ARGUMENT", (43 : Int)), ("CURLE_OK", (0 : Int))]
  fns := [
    {
      sym := ⟨none, "toolx_localtime"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("intime", (Core.CTy.int Core.IntKind.i64)), ("store", (Core.CTy.ptr (Core.CTy.structTy "tm")))]
      variadic := false
      locals := [{ name := "tm", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "tm"))), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "tm")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "localtime_r"⟩ (Core.CTy.ptr (Core.CTy.structTy "tm")) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i64))), (Core.CTy.ptr (Core.CTy.structTy "tm"))] false) [(Core.Expr.addrOfLocal "intime" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.var "store" (Core.CTy.ptr (Core.CTy.structTy "tm")))])
            (Core.Stmt.setLocal "tm" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "tm")))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "tm" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "tm")))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (43 : Int)))))
              Core.Stmt.skip)
            (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))
    }
  ]
  contracts := []

end Curl.Code.ToolTime
