import Core

/-!
# Auto-translated Core-IR unit: `25_curl_cli_tool1394_cert_parser.c` (`Tests.SemDiff.C_25_curl_cli_tool1394_cert_parser`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_25_curl_cli_tool1394_cert_parser

open Core

def tu : Core.TranslationUnit where
  tuId := "25_curl_cli_tool1394_cert_parser.c"
  cFile := "25_curl_cli_tool1394_cert_parser.c"
  includes := ["<stdlib.h>", "<string.h>", "<stddef.h>"]
  tags := [
    { tag := "cert_vec", isUnion := false, size := 24, align := 8, fields := [{ name := "param", offset := 0, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }, { name := "cert", offset := 8, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }, { name := "passwd", offset := 16, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "25_curl_cli_tool1394_cert_parser.c", "__static_main_values_0"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) 17), isConst := true, init? := some (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (122 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (92 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (92 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (92 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (98 : UInt8), (97 : UInt8), (122 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (92 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (92 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (58 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (92 : UInt8), (58 : UInt8), (58 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (58 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(102 : UInt8), (111 : UInt8), (111 : UInt8), (58 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(98 : UInt8), (97 : UInt8), (114 : UInt8), (92 : UInt8), (58 : UInt8)])) Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(112 : UInt8), (107 : UInt8), (99 : UInt8), (115 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8), (102 : UInt8), (111 : UInt8), (111 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(112 : UInt8), (107 : UInt8), (99 : UInt8), (115 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8), (102 : UInt8), (111 : UInt8), (111 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(80 : UInt8), (75 : UInt8), (67 : UInt8), (83 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8), (102 : UInt8), (111 : UInt8), (111 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(80 : UInt8), (75 : UInt8), (67 : UInt8), (83 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8), (102 : UInt8), (111 : UInt8), (111 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(80 : UInt8), (107 : UInt8), (67 : UInt8), (115 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8), (102 : UInt8), (111 : UInt8), (111 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(80 : UInt8), (107 : UInt8), (67 : UInt8), (115 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8), (102 : UInt8), (111 : UInt8), (111 : UInt8), (98 : UInt8), (97 : UInt8), (114 : UInt8)])) (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) (Core.GlobalInit.cons (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons Core.GlobalInit.zero (Core.GlobalInit.cons Core.GlobalInit.zero Core.GlobalInit.nil))) Core.GlobalInit.nil))))))))))))))))) }
  ]
  extProtos := [
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "malloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strcspn"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "25_curl_cli_tool1394_cert_parser.c", "ascii_strncaseeq"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("a", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("b", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("n", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "i", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "i" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
            (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.seq
                (Core.Stmt.scope [{ name := "ca", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "cb", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.ptrAdd (Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.setLocal "ca" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t2" (Core.Expr.ptrAdd (Core.Expr.var "b" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                        (Core.Stmt.setLocal "cb" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "ca" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (65 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t3" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.le (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "ca" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (90 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                          (Core.Stmt.ifElse (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "ca" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "ca" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (65 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (97 : Int)) (Core.CTy.int Core.IntKind.i32))))
                              (Core.Stmt.setLocal "__t4" (Core.Expr.var "ca" (Core.CTy.int Core.IntKind.u8))))
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "cb" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (65 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t5" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.le (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "cb" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (90 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.setLocal "__t5" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                            (Core.Stmt.ifElse (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "cb" (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "cb" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (65 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (97 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                (Core.Stmt.setLocal "__t6" (Core.Expr.var "cb" (Core.CTy.int Core.IntKind.u8))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "ca" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "cb" (Core.CTy.int Core.IntKind.u8))) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                              Core.Stmt.skip)
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "ca" (Core.CTy.int Core.IntKind.u8))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                              Core.Stmt.skip)))))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)))
                  (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))))))
          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))))
    },
    {
      sym := ⟨some "25_curl_cli_tool1394_cert_parser.c", "dup_str"⟩
      retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))
      params := [("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "n", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
            (Core.Stmt.setLocal "n" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64))])
              (Core.Stmt.setLocal "p" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t1" (Core.CTy.ptr Core.CTy.void)))))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64))])
                Core.Stmt.skip)
              (Core.Stmt.returnStmt (some (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))
    },
    {
      sym := ⟨some "25_curl_cli_tool1394_cert_parser.c", "parse_cert_parameter"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("cert_parameter", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("certname", (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), ("passphrase", (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "param_length", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "span", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "param_place", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "certname_place", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t25", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t26", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t27", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t28", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t29", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t30", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t31", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t32", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t33", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t34", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t35", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t36", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t37", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t38", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t39", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t40", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t41", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t42", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t43", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t44", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "cert_parameter" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
            (Core.Stmt.setLocal "param_length" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "param_place" (Core.Expr.nullPtr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "certname_place" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t1" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                  (Core.Stmt.store (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t2" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.store (Core.Expr.var "passphrase" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "param_length" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨some "25_curl_cli_tool1394_cert_parser.c", "ascii_strncaseeq"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "cert_parameter" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(112 : UInt8), (107 : UInt8), (99 : UInt8), (115 : UInt8), (49 : UInt8), (49 : UInt8), (58 : UInt8)]), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)))])
                        (Core.Stmt.ifElse (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨some "25_curl_cli_tool1394_cert_parser.c", "dup_str"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "cert_parameter" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t5" (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                (Core.Stmt.store (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t6" (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                  (Core.Stmt.setLocal "__t7" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                  (Core.Stmt.setLocal "__t7" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                (Core.Stmt.returnStmt (some (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)))))))
                          Core.Stmt.skip))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.binary Core.BinOp.add (Core.Expr.var "param_length" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t9" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t8" (Core.CTy.ptr Core.CTy.void))))
                            (Core.Stmt.store (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t10" (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t11" (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "certname_place" (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                (Core.Stmt.setLocal "__t12" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "param_place" (Core.Expr.var "cert_parameter" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                (Core.Stmt.setLocal "__t13" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                              (Core.Stmt.seq
                                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t14" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t14" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                        Core.Stmt.breakStmt
                                        Core.Stmt.skip)
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.call (some "__t15") (Core.Expr.addrOfFn ⟨none, "strcspn"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(58 : UInt8), (92 : UInt8)])])
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "span" (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.u64)))
                                            (Core.Stmt.setLocal "__t16" (Core.Expr.var "span" (Core.CTy.int Core.IntKind.u64)))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.call (some "__t17") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "span" (Core.CTy.int Core.IntKind.u64))])
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.setLocal "param_place" (Core.Expr.ptrAdd (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "span" (Core.CTy.int Core.IntKind.u64))))
                                              (Core.Stmt.setLocal "__t18" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "certname_place" (Core.Expr.ptrAdd (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "span" (Core.CTy.int Core.IntKind.u64))))
                                                (Core.Stmt.setLocal "__t19" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t20" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.switchStmt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t20" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                  (Core.Stmt.switchCase (some (0 : Int))
                                                    Core.Stmt.breakStmt
                                                    (Core.Stmt.switchCase (some (92 : Int))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.setLocal "__t21" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                          (Core.Stmt.setLocal "param_place" (Core.Expr.ptrAdd (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.load "__t22" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                            (Core.Stmt.switchStmt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t22" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                              (Core.Stmt.switchCase (some (0 : Int))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.setLocal "__t23" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.setLocal "certname_place" (Core.Expr.ptrAdd (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.setLocal "__t24" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (92 : Int))))
                                                                        (Core.Stmt.store (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t24" (Core.CTy.int Core.IntKind.i8))))))
                                                                  Core.Stmt.breakStmt)
                                                                (Core.Stmt.switchCase (some (92 : Int))
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.setLocal "__t25" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.setLocal "certname_place" (Core.Expr.ptrAdd (Core.Expr.var "__t25" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.setLocal "__t26" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (92 : Int))))
                                                                          (Core.Stmt.store (Core.Expr.var "__t25" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t26" (Core.CTy.int Core.IntKind.i8))))))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.setLocal "__t27" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                        (Core.Stmt.setLocal "param_place" (Core.Expr.ptrAdd (Core.Expr.var "__t27" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                                      Core.Stmt.breakStmt))
                                                                  (Core.Stmt.switchCase (some (58 : Int))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.setLocal "__t28" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.setLocal "certname_place" (Core.Expr.ptrAdd (Core.Expr.var "__t28" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.setLocal "__t29" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (58 : Int))))
                                                                            (Core.Stmt.store (Core.Expr.var "__t28" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t29" (Core.CTy.int Core.IntKind.i8))))))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.setLocal "__t30" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                          (Core.Stmt.setLocal "param_place" (Core.Expr.ptrAdd (Core.Expr.var "__t30" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                                        Core.Stmt.breakStmt))
                                                                    (Core.Stmt.switchCase none
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.setLocal "__t31" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.setLocal "certname_place" (Core.Expr.ptrAdd (Core.Expr.var "__t31" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.setLocal "__t32" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (92 : Int))))
                                                                              (Core.Stmt.store (Core.Expr.var "__t31" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t32" (Core.CTy.int Core.IntKind.i8))))))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.load "__t33" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.setLocal "__t34" (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.setLocal "certname_place" (Core.Expr.ptrAdd (Core.Expr.var "__t34" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))
                                                                                (Core.Stmt.seq
                                                                                  (Core.Stmt.setLocal "__t35" (Core.Expr.var "__t33" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                                                  (Core.Stmt.store (Core.Expr.var "__t34" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t35" (Core.CTy.int Core.IntKind.i8)))))))
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.setLocal "__t36" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                              (Core.Stmt.setLocal "param_place" (Core.Expr.ptrAdd (Core.Expr.var "__t36" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                                            Core.Stmt.breakStmt)))
                                                                      Core.Stmt.skip))))))
                                                          Core.Stmt.breakStmt))
                                                      (Core.Stmt.switchCase (some (58 : Int))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.setLocal "__t37" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                            (Core.Stmt.setLocal "param_place" (Core.Expr.ptrAdd (Core.Expr.var "__t37" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.seq
                                                              (Core.Stmt.load "__t38" (Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                              (Core.Stmt.ifElse (Core.Expr.var "__t38" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.call (some "__t39") (Core.Expr.addrOfFn ⟨some "25_curl_cli_tool1394_cert_parser.c", "dup_str"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "param_place" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.setLocal "__t40" (Core.Expr.var "__t39" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                      (Core.Stmt.store (Core.Expr.var "passphrase" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t40" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.load "__t41" (Core.Expr.var "passphrase" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t41" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.load "__t42" (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t42" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.setLocal "__t43" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                                                                            (Core.Stmt.store (Core.Expr.var "certname" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t43" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                                                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))))
                                                                      Core.Stmt.skip)))
                                                                Core.Stmt.skip))
                                                            (Core.Stmt.gotoStmt "done")))
                                                        Core.Stmt.skip))))))))))))
                                (Core.Stmt.seq
                                  (Core.Stmt.labelStmt "done" (Core.Stmt.seq
                                      (Core.Stmt.setLocal "__t44" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                      (Core.Stmt.store (Core.Expr.var "certname_place" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t44" (Core.CTy.int Core.IntKind.i8)))))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t25", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "25_curl_cli_tool1394_cert_parser.c", "__static_main_values_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) 17)) (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "cert_vec" "param") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.nullPtr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.scope [{ name := "cert", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := true }, { name := "pass", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := true }, { name := "err", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                        (Core.Stmt.seq
                          (Core.Stmt.store (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "25_curl_cli_tool1394_cert_parser.c", "__static_main_values_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) 17)) (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "cert_vec" "param") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨some "25_curl_cli_tool1394_cert_parser.c", "parse_cert_parameter"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))])
                                (Core.Stmt.setLocal "err" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)))))
                            (Core.Stmt.seq
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "err" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t4" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t5" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                    (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                Core.Stmt.skip)
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t7" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t8" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "25_curl_cli_tool1394_cert_parser.c", "__static_main_values_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) 17)) (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "cert_vec" "cert") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))])
                                            (Core.Stmt.setLocal "__t6" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))
                                    (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t11" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                        (Core.Stmt.seq
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t12" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t12" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                          (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (30 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                      Core.Stmt.skip)))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t13" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "25_curl_cli_tool1394_cert_parser.c", "__static_main_values_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) 17)) (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "cert_vec" "passwd") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                    (Core.Stmt.ifElse (Core.Expr.var "__t13" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t15" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t15" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t16" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t17" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "25_curl_cli_tool1394_cert_parser.c", "__static_main_values_0"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) 17)) (Core.CTy.const_ (Core.CTy.structTy "cert_vec")) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "cert_vec" "passwd") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.call (some "__t18") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "__t16" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.Expr.var "__t17" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))])
                                                  (Core.Stmt.setLocal "__t14" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))
                                          (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t19" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t19" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t20" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t20" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                                (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (50 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                            Core.Stmt.skip)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t21" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.nullPtr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t22" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t22" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t23" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                              (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (70 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                          Core.Stmt.skip))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t24" (Core.Expr.addrOfLocal "cert" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t24" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t25" (Core.Expr.addrOfLocal "pass" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t25" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))))))))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t1" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                      (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))))
          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_25_curl_cli_tool1394_cert_parser
