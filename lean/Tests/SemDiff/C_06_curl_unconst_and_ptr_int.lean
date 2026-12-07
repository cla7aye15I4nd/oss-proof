import Core

/-!
# Auto-translated Core-IR unit: `06_curl_unconst_and_ptr_int.c` (`Tests.SemDiff.C_06_curl_unconst_and_ptr_int`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_06_curl_unconst_and_ptr_int

open Core

def tu : Core.TranslationUnit where
  tuId := "06_curl_unconst_and_ptr_int.c"
  cFile := "06_curl_unconst_and_ptr_int.c"
  includes := ["<stdint.h>", "<stddef.h>"]
  tags := []
  globals := []
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "06_curl_unconst_and_ptr_int.c", "unconst_ptr"⟩
      retTy := (Core.CTy.ptr Core.CTy.void)
      params := [("p", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "arr", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4), isAddressTaken := true }, { name := "cp", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))), isAddressTaken := false }, { name := "mp", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "end", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "d", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "z", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "addr", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "ok", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)))
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (20 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (30 : Int)))
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (40 : Int))))))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "cp" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "06_curl_unconst_and_ptr_int.c", "unconst_ptr"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))] false) [(Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "cp" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))))])
                (Core.Stmt.setLocal "mp" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void)))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (25 : Int)))
                  (Core.Stmt.store (Core.Expr.var "mp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "end" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "d" (Core.Expr.ptrDiff (Core.Expr.var "end" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.Expr.var "mp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "z" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.nullPtr Core.CTy.void)))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "addr" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "mp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "z" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                  Core.Stmt.skip)
                                Core.Stmt.skip)
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "addr" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                    Core.Stmt.skip)
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "d" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                      Core.Stmt.skip)
                                    Core.Stmt.skip)
                                  (Core.Stmt.setLocal "ok" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)))))))
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.var "ok" (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t3" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t4" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "d" (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i32))))
                              (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                            (Core.Stmt.returnStmt (some (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_06_curl_unconst_and_ptr_int
