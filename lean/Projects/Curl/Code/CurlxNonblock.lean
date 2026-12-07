import Core

/-!
# Auto-translated Core-IR unit: `nonblock.c` (`Curl.Code.CurlxNonblock`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.CurlxNonblock

open Core

def tu : Core.TranslationUnit where
  tuId := "nonblock.c"
  cFile := "nonblock.c"
  includes := ["\"curl_setup.h\"", "<sys/ioctl.h>", "<fcntl.h>", "\"curlx/nonblock.h\""]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "fcntl"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)], variadic := true }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "curlx_nonblock"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("sockfd", (Core.CTy.int Core.IntKind.i32)), ("nonblock", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "flags", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "fcntl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.var "sockfd" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.intLit Core.IntKind.i32 (3 : Int)), (Core.Expr.intLit Core.IntKind.i32 (0 : Int))])
            (Core.Stmt.setLocal "flags" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "flags" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.var "flags" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2048 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "nonblock" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.var "nonblock" (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.setLocal "flags" (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.var "flags" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2048 : Int)) (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.setLocal "flags" (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.var "flags" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.bitNot (Core.Expr.intLit Core.IntKind.i32 (2048 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "fcntl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.var "sockfd" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.intLit Core.IntKind.i32 (4 : Int)), (Core.Expr.var "flags" (Core.CTy.int Core.IntKind.i32))])
                  (Core.Stmt.returnStmt (some (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]
  contracts := []

end Curl.Code.CurlxNonblock
