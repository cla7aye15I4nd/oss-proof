import Core

/-!
# Auto-translated Core-IR unit: `28_curl_cli_tool1720_dirhie_and_url_parse.c` (`Tests.SemDiff.C_28_curl_cli_tool1720_dirhie_and_url_parse`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_28_curl_cli_tool1720_dirhie_and_url_parse

open Core

def tu : Core.TranslationUnit where
  tuId := "28_curl_cli_tool1720_dirhie_and_url_parse.c"
  cFile := "28_curl_cli_tool1720_dirhie_and_url_parse.c"
  includes := ["<stdlib.h>", "<string.h>", "<stdint.h>"]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "malloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strchr"⟩, retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "count_dir_components"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("path", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("out_joined", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), ("out_cap", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "len", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "buf", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "count", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "pos", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "path" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
            (Core.Stmt.setLocal "len" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.binary Core.BinOp.add (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
              (Core.Stmt.setLocal "buf" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void)))))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "path" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.binary Core.BinOp.add (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "count" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "pos" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "p" (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                      (Core.Stmt.seq
                        (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t3" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i32))
                                Core.Stmt.breakStmt
                                Core.Stmt.skip)
                              (Core.Stmt.scope [{ name := "slash", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "seglen", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
                                (Core.Stmt.seq
                                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t4" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8))
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i32 (47 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                          Core.Stmt.breakStmt
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t5" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                          (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t6" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i32))
                                        Core.Stmt.breakStmt
                                        Core.Stmt.skip))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "strchr"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.Expr.intLit Core.IntKind.i32 (47 : Int))])
                                        (Core.Stmt.setLocal "slash" (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                          Core.Stmt.breakStmt
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "seglen" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.ptrDiff (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "pos" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "seglen" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "out_cap" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.seq
                                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "count" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "__t8" (Core.Expr.var "pos" (Core.CTy.int Core.IntKind.u64)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "pos" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "__t9" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (124 : Int))))
                                                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out_joined" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i8))))))
                                                  Core.Stmt.skip)
                                                (Core.Stmt.seq
                                                  (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.var "out_joined" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "pos" (Core.CTy.int Core.IntKind.u64)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "seglen" (Core.CTy.int Core.IntKind.u64))])
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "pos" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "pos" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "seglen" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)))
                                                      (Core.Stmt.setLocal "__t11" (Core.Expr.var "pos" (Core.CTy.int Core.IntKind.u64))))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "__t12" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out_joined" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "pos" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i8)))))))
                                              Core.Stmt.skip)
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "__t13" (Core.Expr.var "count" (Core.CTy.int Core.IntKind.i32)))
                                                (Core.Stmt.setLocal "count" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                                (Core.Stmt.setLocal "__t14" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))))))))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "count" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t15" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "out_cap" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.setLocal "__t15" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                            (Core.Stmt.ifElse (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t16" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out_joined" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i8))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "buf" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])
                            (Core.Stmt.returnStmt (some (Core.Expr.var "count" (Core.CTy.int Core.IntKind.i32))))))))))))))
    },
    {
      sym := ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "find_scheme_sep"⟩
      retTy := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
      params := [("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.seq
              (Core.Stmt.load "__t0" (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip)
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t3" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t3" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (58 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                            Core.Stmt.skip))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t4" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t4" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (47 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                              Core.Stmt.skip))
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t5" (Core.Expr.ptrAdd (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t5" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (47 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                Core.Stmt.skip))
                            Core.Stmt.skip)
                          (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                            Core.Stmt.skip)))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t1" (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                    (Core.Stmt.setLocal "s" (Core.Expr.ptrAdd (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))))))
          (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
    },
    {
      sym := ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "strip_credentials"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("url", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("out", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), ("cap", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "scheme_end", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "auth", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "path", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "at", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "n", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "find_scheme_sep"⟩ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
            (Core.Stmt.setLocal "scheme_end" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "scheme_end" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.setLocal "auth" (Core.Expr.ptrAdd (Core.Expr.var "scheme_end" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "strchr"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "auth" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (47 : Int))])
                  (Core.Stmt.setLocal "path" (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "strchr"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "auth" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (64 : Int))])
                    (Core.Stmt.setLocal "at" (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.var "at" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "path" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t4" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                            (Core.Stmt.setLocal "__t4" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "at" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "path" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                          (Core.Stmt.setLocal "__t3" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                        (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.ifElse (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.scope [{ name := "pre", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "tail", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "pre" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.ptrDiff (Core.Expr.var "auth" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.ptrAdd (Core.Expr.var "at" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))])
                                (Core.Stmt.setLocal "tail" (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u64))))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "pre" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "tail" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "cap" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.call (some "__t6") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "pre" (Core.CTy.int Core.IntKind.u64))])
                                  (Core.Stmt.seq
                                    (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "pre" (Core.CTy.int Core.IntKind.u64)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.ptrAdd (Core.Expr.var "at" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))), (Core.Expr.binary Core.BinOp.add (Core.Expr.var "tail" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))))))))
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                        (Core.Stmt.setLocal "n" (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u64))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.binary Core.BinOp.add (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "cap" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t9") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.binary Core.BinOp.add (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))
    },
    {
      sym := ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "validate_url"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("url", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "c", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "sep", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "host", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "slash", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "colon", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "c" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))) (Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.var "c" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t3" (Core.Expr.var "c" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t3" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.Expr.intLit Core.IntKind.i32 (32 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t4" (Core.Expr.var "c" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
                            (Core.Stmt.setLocal "__t2" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t4" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.Expr.intLit Core.IntKind.i32 (127 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                        (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                          Core.Stmt.skip)))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t1" (Core.Expr.var "c" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))))
                      (Core.Stmt.setLocal "c" (Core.Expr.ptrAdd (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "find_scheme_sep"⟩ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
              (Core.Stmt.setLocal "sep" (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "sep" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                  (Core.Stmt.setLocal "__t6" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "sep" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "url" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "host" (Core.Expr.ptrAdd (Core.Expr.var "sep" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t8" (Core.Expr.var "host" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.setLocal "__t7" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t9" (Core.Expr.var "host" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.setLocal "__t7" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (47 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.ifElse (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                        Core.Stmt.skip)))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨none, "strchr"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "host" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (47 : Int))])
                      (Core.Stmt.setLocal "slash" (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨none, "strchr"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.var "host" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (58 : Int))])
                        (Core.Stmt.setLocal "colon" (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.var "colon" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                (Core.Stmt.setLocal "__t13" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "colon" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                              (Core.Stmt.setLocal "__t12" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                            (Core.Stmt.setLocal "__t12" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                          (Core.Stmt.ifElse (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.scope [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "port", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "colon" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t15" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t15" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                        (Core.Stmt.setLocal "__t14" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                      (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                        Core.Stmt.skip)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "port" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t17" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t17" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                              (Core.Stmt.setLocal "__t16" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "slash" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                              (Core.Stmt.setLocal "__t16" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                Core.Stmt.breakStmt
                                                Core.Stmt.skip)
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t19" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t19" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.setLocal "__t18" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.load "__t20" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                        (Core.Stmt.setLocal "__t18" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t20" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                    (Core.Stmt.ifElse (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                                      Core.Stmt.skip)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t21" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "port" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "port" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t21" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                                      (Core.Stmt.setLocal "__t22" (Core.Expr.var "port" (Core.CTy.int Core.IntKind.i32)))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "port" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (65535 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                                      Core.Stmt.skip)
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "__t23" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                      (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))))))))))
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "port" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                        Core.Stmt.skip))))))
                            Core.Stmt.skip))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "joined", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 64), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "clean", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 128), isAddressTaken := true }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "count_dir_components"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.strLit [(97 : UInt8), (47 : UInt8), (98 : UInt8), (47 : UInt8), (99 : UInt8), (47 : UInt8), (102 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (116 : UInt8), (120 : UInt8), (116 : UInt8)]), (Core.Expr.addrOfLocal "joined" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 64)), (Core.Expr.intLit Core.IntKind.u64 (64 : Int))])
            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.addrOfLocal "joined" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 64)), (Core.Expr.strLit [(97 : UInt8), (124 : UInt8), (98 : UInt8), (124 : UInt8), (99 : UInt8)])])
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "count_dir_components"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.strLit [(47 : UInt8), (118 : UInt8), (97 : UInt8), (114 : UInt8), (47 : UInt8), (47 : UInt8), (116 : UInt8), (109 : UInt8), (112 : UInt8), (47 : UInt8), (111 : UInt8), (117 : UInt8), (116 : UInt8), (46 : UInt8), (98 : UInt8), (105 : UInt8), (110 : UInt8)]), (Core.Expr.addrOfLocal "joined" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 64)), (Core.Expr.intLit Core.IntKind.u64 (64 : Int))])
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.addrOfLocal "joined" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 64)), (Core.Expr.strLit [(118 : UInt8), (97 : UInt8), (114 : UInt8), (124 : UInt8), (116 : UInt8), (109 : UInt8), (112 : UInt8)])])
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "count_dir_components"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.strLit [(112 : UInt8), (108 : UInt8), (97 : UInt8), (105 : UInt8), (110 : UInt8), (46 : UInt8), (116 : UInt8), (120 : UInt8), (116 : UInt8)]), (Core.Expr.addrOfLocal "joined" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 64)), (Core.Expr.intLit Core.IntKind.u64 (64 : Int))])
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                      Core.Stmt.skip))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "strip_credentials"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (115 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (117 : UInt8), (115 : UInt8), (101 : UInt8), (114 : UInt8), (58 : UInt8), (115 : UInt8), (101 : UInt8), (99 : UInt8), (114 : UInt8), (101 : UInt8), (116 : UInt8), (64 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (47 : UInt8), (97 : UInt8), (64 : UInt8), (98 : UInt8)]), (Core.Expr.addrOfLocal "clean" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 128)), (Core.Expr.intLit Core.IntKind.u64 (128 : Int))])
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t6") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.addrOfLocal "clean" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 128)), (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (115 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (47 : UInt8), (97 : UInt8), (64 : UInt8), (98 : UInt8)])])
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (7 : Int))))
                          Core.Stmt.skip))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "strip_credentials"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (47 : UInt8), (112 : UInt8), (97 : UInt8), (116 : UInt8), (104 : UInt8), (64 : UInt8), (120 : UInt8)]), (Core.Expr.addrOfLocal "clean" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 128)), (Core.Expr.intLit Core.IntKind.u64 (128 : Int))])
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (8 : Int))))
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.addrOfLocal "clean" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 128)), (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (47 : UInt8), (112 : UInt8), (97 : UInt8), (116 : UInt8), (104 : UInt8), (64 : UInt8), (120 : UInt8)])])
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (9 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t9") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "validate_url"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (58 : UInt8), (56 : UInt8), (48 : UInt8), (56 : UInt8), (48 : UInt8), (47 : UInt8), (111 : UInt8), (107 : UInt8)])])
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "validate_url"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (58 : UInt8), (54 : UInt8), (53 : UInt8), (53 : UInt8), (51 : UInt8), (54 : UInt8), (47 : UInt8), (98 : UInt8), (97 : UInt8), (100 : UInt8), (112 : UInt8), (111 : UInt8), (114 : UInt8), (116 : UInt8)])])
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (11 : Int))))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "validate_url"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (58 : UInt8), (97 : UInt8), (98 : UInt8), (99 : UInt8), (47 : UInt8), (98 : UInt8), (97 : UInt8), (100 : UInt8), (112 : UInt8), (111 : UInt8), (114 : UInt8), (116 : UInt8)])])
                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (12 : Int))))
                                    Core.Stmt.skip))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.call (some "__t12") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "validate_url"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8), (47 : UInt8), (98 : UInt8), (97 : UInt8), (100 : UInt8), (13 : UInt8), (10 : UInt8)])])
                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (13 : Int))))
                                      Core.Stmt.skip))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.call (some "__t13") (Core.Expr.addrOfFn ⟨some "28_curl_cli_tool1720_dirhie_and_url_parse.c", "validate_url"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.strLit [(58 : UInt8), (47 : UInt8), (47 : UInt8), (110 : UInt8), (111 : UInt8), (104 : UInt8), (111 : UInt8), (115 : UInt8), (116 : UInt8)])])
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (14 : Int))))
                                        Core.Stmt.skip))
                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_28_curl_cli_tool1720_dirhie_and_url_parse
