import Core

/-!
# Auto-translated Core-IR unit: `strdup.c` (`Curl.Code.CurlxStrdup`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.CurlxStrdup

open Core

def tu : Core.TranslationUnit where
  tuId := "strdup.c"
  cFile := "strdup.c"
  includes := ["\"curl_setup.h\"", "\"curlx/strdup.h\""]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "explicit_bzero"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "curlx_memdup"⟩
      retTy := (Core.CTy.ptr Core.CTy.void)
      params := [("src", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), ("length", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "buffer", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.addrOfGlobal ⟨none, "Curl_cmalloc"⟩ (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false)) (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false))
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.var "__t0" (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false)) [(Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64))])
              (Core.Stmt.setLocal "buffer" (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void)))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "buffer" (Core.CTy.ptr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.nullPtr Core.CTy.void)))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "buffer" (Core.CTy.ptr Core.CTy.void)), (Core.Expr.var "src" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), (Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64))])
              (Core.Stmt.returnStmt (some (Core.Expr.var "buffer" (Core.CTy.ptr Core.CTy.void)))))))
    },
    {
      sym := ⟨none, "curlx_memdup0"⟩
      retTy := (Core.CTy.ptr Core.CTy.void)
      params := [("src", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("length", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "buf", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (18446744073709551615 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.addrOfGlobal ⟨none, "Curl_cmalloc"⟩ (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false)) (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t1") (Core.Expr.var "__t0" (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false)) [(Core.Expr.binary Core.BinOp.add (Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
                  (Core.Stmt.setLocal "__t2" (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void)))))
              (Core.Stmt.setLocal "__t2" (Core.Expr.nullPtr Core.CTy.void)))
            (Core.Stmt.setLocal "buf" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t2" (Core.CTy.ptr Core.CTy.void)))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.nullPtr Core.CTy.void)))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64))
                (Core.Stmt.scope [{ name := "__t3", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                        Core.Stmt.breakStmt
                        Core.Stmt.skip))
                    (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "src" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64))])))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "length" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i8))))
                (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))))
    },
    {
      sym := ⟨none, "curlx_memzero"⟩
      retTy := Core.CTy.void
      params := [("buf", (Core.CTy.ptr Core.CTy.void)), ("size", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := []
      body := (Core.Stmt.ifElse (Core.Expr.var "buf" (Core.CTy.ptr Core.CTy.void))
          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "explicit_bzero"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "buf" (Core.CTy.ptr Core.CTy.void)), (Core.Expr.var "size" (Core.CTy.int Core.IntKind.u64))])
          Core.Stmt.skip)
    },
    {
      sym := ⟨none, "curlx_strzero"⟩
      retTy := Core.CTy.void
      params := [("buf", (Core.CTy.ptr Core.CTy.void))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.ifElse (Core.Expr.var "buf" (Core.CTy.ptr Core.CTy.void))
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "buf" (Core.CTy.ptr Core.CTy.void)))])
            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "explicit_bzero"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "buf" (Core.CTy.ptr Core.CTy.void)), (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))]))
          Core.Stmt.skip)
    }
  ]
  contracts := []

end Curl.Code.CurlxStrdup
