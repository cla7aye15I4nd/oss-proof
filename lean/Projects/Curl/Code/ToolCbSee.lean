import Core

/-!
# Auto-translated Core-IR unit: `tool_cb_see.c` (`Curl.Code.ToolCbSee`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolCbSee

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_cb_see.c"
  cFile := "tool_cb_see.c"
  includes := ["\"tool_setup.h\"", "\"tool_cfgable.h\"", "\"tool_operate.h\"", "\"tool_cb_see.h\""]
  tags := [
    { tag := "per_transfer", isUnion := false, size := 728, align := 8, fields := [{ name := "errorbuffer", offset := 0, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 256), bitOffset? := none }, { name := "next", offset := 256, ty := (Core.CTy.ptr (Core.CTy.structTy "per_transfer")), bitOffset? := none }, { name := "prev", offset := 264, ty := (Core.CTy.ptr (Core.CTy.structTy "per_transfer")), bitOffset? := none }, { name := "config", offset := 272, ty := (Core.CTy.ptr (Core.CTy.structTy "OperationConfig")), bitOffset? := none }, { name := "certinfo", offset := 280, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "curl_certinfo"))), bitOffset? := none }, { name := "curl", offset := 288, ty := (Core.CTy.ptr Core.CTy.void), bitOffset? := none }, { name := "uploadfile", offset := 296, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "retry_remaining", offset := 304, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "num_retries", offset := 312, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "start", offset := 320, ty := (Core.CTy.structTy "curltime"), bitOffset? := none }, { name := "retrystart", offset := 336, ty := (Core.CTy.structTy "curltime"), bitOffset? := none }, { name := "url", offset := 352, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "urlnum", offset := 360, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "outfile", offset := 368, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "out_scheme", offset := 376, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }, { name := "infd", offset := 384, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "progressbar", offset := 392, ty := (Core.CTy.structTy "ProgressData"), bitOffset? := none }, { name := "outs", offset := 464, ty := (Core.CTy.structTy "OutStruct"), bitOffset? := none }, { name := "heads", offset := 504, ty := (Core.CTy.structTy "OutStruct"), bitOffset? := none }, { name := "etag_save", offset := 544, ty := (Core.CTy.structTy "OutStruct"), bitOffset? := none }, { name := "etag", offset := 584, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "hdrcbdata", offset := 592, ty := (Core.CTy.structTy "HdrCbData"), bitOffset? := none }, { name := "num_headers", offset := 640, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "startat", offset := 648, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "dltotal", offset := 656, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "dlnow", offset := 664, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "dlretry", offset := 672, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "ultotal", offset := 680, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "ulnow", offset := 688, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "uploadfilesize", offset := 696, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "uploadedsofar", offset := 704, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "retry_sleep_default", offset := 712, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "retry_sleep", offset := 716, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "infdopen", offset := 720, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }, { name := "noprogress", offset := 720, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }, { name := "was_last_header_empty", offset := 720, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }, { name := "added", offset := 720, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }, { name := "abort", offset := 720, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }, { name := "skip", offset := 720, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 1) }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "lseek"⟩, retTy := (Core.CTy.int Core.IntKind.i64), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i64), (Core.CTy.int Core.IntKind.i32)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "tool_seek_cb"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("userdata", (Core.CTy.ptr Core.CTy.void)), ("offset", (Core.CTy.int Core.IntKind.i64)), ("whence", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "per", ty := (Core.CTy.ptr (Core.CTy.structTy "per_transfer")), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "per" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.structTy "per_transfer")) (Core.Expr.var "userdata" (Core.CTy.ptr Core.CTy.void))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "per" (Core.CTy.ptr (Core.CTy.structTy "per_transfer"))) "per_transfer" "infd") (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "lseek"⟩ (Core.CTy.int Core.IntKind.i64) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i64), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.var "offset" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.var "whence" (Core.CTy.int Core.IntKind.i32))])
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                  Core.Stmt.skip)))
            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))
    }
  ]
  contracts := []

end Curl.Code.ToolCbSee
