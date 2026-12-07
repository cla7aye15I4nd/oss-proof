import Core

/-!
# Auto-translated Core-IR unit: `tool_cb_soc.c` (`Curl.Code.ToolCbSoc`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolCbSoc

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_cb_soc.c"
  cFile := "tool_cb_soc.c"
  includes := ["\"tool_setup.h\"", "<netinet/in.h>", "\"tool_cb_soc.h\""]
  tags := [
    { tag := "curl_sockaddr", isUnion := false, size := 32, align := 4, fields := [{ name := "family", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "socktype", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "protocol", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "addrlen", offset := 12, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "addr", offset := 16, ty := (Core.CTy.structTy "sockaddr"), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "socket"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)], variadic := false }
  ]
  constAsserts := [("IPPROTO_MPTCP", (262 : Int)), ("IPPROTO_TCP", (6 : Int))]
  fns := [
    {
      sym := ⟨none, "tool_socket_open_mptcp_cb"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("clientp", (Core.CTy.ptr Core.CTy.void)), ("purpose", (Core.CTy.int Core.IntKind.u32)), ("addr", (Core.CTy.ptr (Core.CTy.structTy "curl_sockaddr")))]
      variadic := false
      locals := [{ name := "protocol", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "addr" (Core.CTy.ptr (Core.CTy.structTy "curl_sockaddr"))) "curl_sockaddr" "protocol") (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.setLocal "protocol" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "protocol" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (6 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.setLocal "protocol" (Core.Expr.intLit Core.IntKind.i32 (262 : Int)))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "addr" (Core.CTy.ptr (Core.CTy.structTy "curl_sockaddr"))) "curl_sockaddr" "family") (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.seq
                (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "addr" (Core.CTy.ptr (Core.CTy.structTy "curl_sockaddr"))) "curl_sockaddr" "socktype") (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "socket"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.var "protocol" (Core.CTy.int Core.IntKind.i32))])
                  (Core.Stmt.returnStmt (some (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]
  contracts := []

end Curl.Code.ToolCbSoc
