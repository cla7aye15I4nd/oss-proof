import Core

/-!
# Auto-translated Core-IR unit: `strcopy.c` (`Curl.Code.CurlxStrcopy`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.CurlxStrcopy

open Core

def tu : Core.TranslationUnit where
  tuId := "strcopy.c"
  cFile := "strcopy.c"
  includes := ["\"curl_setup.h\"", "\"curlx/strcopy.h\""]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "curlx_strcopy"⟩
      retTy := Core.CTy.void
      params := [("dest", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), ("dsize", (Core.CTy.int Core.IntKind.u64)), ("src", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("slen", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "slen" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "dsize" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.scope [{ name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "dest" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "src" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "slen" (Core.CTy.int Core.IntKind.u64))])
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t1" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "dest" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "slen" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i8))))))
            (Core.Stmt.ifElse (Core.Expr.var "dsize" (Core.CTy.int Core.IntKind.u64))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "dest" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i8))))
              Core.Stmt.skip)))
    }
  ]
  contracts := []

end Curl.Code.CurlxStrcopy
