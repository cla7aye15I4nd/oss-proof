import Core

/-!
# Auto-translated Core-IR unit: `29_curl_cli_argv_dispatch_and_exitcodes.c` (`Tests.SemDiff.C_29_curl_cli_argv_dispatch_and_exitcodes`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_29_curl_cli_argv_dispatch_and_exitcodes

open Core

def tu : Core.TranslationUnit where
  tuId := "29_curl_cli_argv_dispatch_and_exitcodes.c"
  cFile := "29_curl_cli_argv_dispatch_and_exitcodes.c"
  includes := ["<stdlib.h>", "<string.h>", "<stdint.h>"]
  tags := [
    { tag := "CliCfg", isUnion := false, size := 72, align := 8, fields := [{ name := "verbose", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "silent", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "fail_early", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "max_time_ms", offset := 16, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "output_file", offset := 24, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }, { name := "urls", offset := 32, ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4), bitOffset? := none }, { name := "nurls", offset := 64, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_tbl"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 65), isConst := true, init? := some (Core.GlobalInit.expr (Core.Expr.strLit [(65 : UInt8), (66 : UInt8), (67 : UInt8), (68 : UInt8), (69 : UInt8), (70 : UInt8), (71 : UInt8), (72 : UInt8), (73 : UInt8), (74 : UInt8), (75 : UInt8), (76 : UInt8), (77 : UInt8), (78 : UInt8), (79 : UInt8), (80 : UInt8), (81 : UInt8), (82 : UInt8), (83 : UInt8), (84 : UInt8), (85 : UInt8), (86 : UInt8), (87 : UInt8), (88 : UInt8), (89 : UInt8), (90 : UInt8), (97 : UInt8), (98 : UInt8), (99 : UInt8), (100 : UInt8), (101 : UInt8), (102 : UInt8), (103 : UInt8), (104 : UInt8), (105 : UInt8), (106 : UInt8), (107 : UInt8), (108 : UInt8), (109 : UInt8), (110 : UInt8), (111 : UInt8), (112 : UInt8), (113 : UInt8), (114 : UInt8), (115 : UInt8), (116 : UInt8), (117 : UInt8), (118 : UInt8), (119 : UInt8), (120 : UInt8), (121 : UInt8), (122 : UInt8), (48 : UInt8), (49 : UInt8), (50 : UInt8), (51 : UInt8), (52 : UInt8), (53 : UInt8), (54 : UInt8), (55 : UInt8), (56 : UInt8), (57 : UInt8), (43 : UInt8), (47 : UInt8)])) }
  ]
  extProtos := [
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := [("EXIT_BAD_OPTION", (2 : Int)), ("EXIT_FAILED_INIT", (2 : Int)), ("EXIT_OK", (0 : Int)), ("EXIT_URL_MALFORMAT", (3 : Int))]
  fns := [
    {
      sym := ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("argc", (Core.CTy.int Core.IntKind.i32)), ("argv", (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), ("cfg", (Core.CTy.ptr (Core.CTy.structTy "CliCfg")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "end_of_opts", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t25", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t26", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t27", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t28", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t29", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t30", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t31", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t32", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t33", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t34", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t35", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t36", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t37", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t38", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t39", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t40", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t41", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t42", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t43", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t44", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t45", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t46", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t47", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t48", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t49", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t50", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t51", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t52", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t53", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t54", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t55", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t56", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t57", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t58", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t59", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg")))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (72 : Int))])
          (Core.Stmt.seq
            (Core.Stmt.setLocal "end_of_opts" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t54" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t54" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t1" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t54" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "argc" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            Core.Stmt.breakStmt
                            Core.Stmt.skip)
                          (Core.Stmt.scope [{ name := "a", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t2" (Core.Expr.ptrAdd (Core.Expr.var "argv" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                (Core.Stmt.setLocal "a" (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "end_of_opts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (45 : UInt8)])])
                                      (Core.Stmt.setLocal "__t3" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                    (Core.Stmt.setLocal "__t3" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                  (Core.Stmt.ifElse (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "end_of_opts" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                        (Core.Stmt.setLocal "__t5" (Core.Expr.var "end_of_opts" (Core.CTy.int Core.IntKind.i32))))
                                      Core.Stmt.continueStmt)
                                    Core.Stmt.skip))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "end_of_opts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                        Core.Stmt.skip)
                                      Core.Stmt.skip)
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t7" (Core.Expr.ptrAdd (Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (45 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                            Core.Stmt.skip))
                                        Core.Stmt.skip)
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t8" (Core.Expr.ptrAdd (Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                              Core.Stmt.skip))
                                          Core.Stmt.skip)
                                        (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (118 : UInt8)])])
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.setLocal "__t9" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (118 : UInt8), (101 : UInt8), (114 : UInt8), (98 : UInt8), (111 : UInt8), (115 : UInt8), (101 : UInt8)])])
                                                  (Core.Stmt.setLocal "__t9" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                              (Core.Stmt.ifElse (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "__t12" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "verbose") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.call (some "__t14") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (115 : UInt8)])])
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.call (some "__t15") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (115 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (110 : UInt8), (116 : UInt8)])])
                                                        (Core.Stmt.setLocal "__t13" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                    (Core.Stmt.ifElse (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "__t16" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "silent") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.call (some "__t17") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (102 : UInt8), (97 : UInt8), (105 : UInt8), (108 : UInt8), (45 : UInt8), (101 : UInt8), (97 : UInt8), (114 : UInt8), (108 : UInt8), (121 : UInt8)])])
                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.setLocal "__t18" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "fail_early") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i32))))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.call (some "__t20") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (111 : UInt8)])])
                                                            (Core.Stmt.seq
                                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                (Core.Stmt.setLocal "__t19" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.call (some "__t21") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (111 : UInt8), (117 : UInt8), (116 : UInt8), (112 : UInt8), (117 : UInt8), (116 : UInt8)])])
                                                                  (Core.Stmt.setLocal "__t19" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t21" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                              (Core.Stmt.ifElse (Core.Expr.var "__t19" (Core.CTy.int Core.IntKind.i32))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "argc" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                                    Core.Stmt.skip)
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.setLocal "__t22" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.load "__t23" (Core.Expr.ptrAdd (Core.Expr.var "argv" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.setLocal "__t24" (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "output_file") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t24" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))))))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.call (some "__t26") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (109 : UInt8)])])
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t26" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                      (Core.Stmt.setLocal "__t25" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.call (some "__t27") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (109 : UInt8), (97 : UInt8), (120 : UInt8), (45 : UInt8), (116 : UInt8), (105 : UInt8), (109 : UInt8), (101 : UInt8)])])
                                                                        (Core.Stmt.setLocal "__t25" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t27" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                                    (Core.Stmt.ifElse (Core.Expr.var "__t25" (Core.CTy.int Core.IntKind.i32))
                                                                      (Core.Stmt.scope [{ name := "val", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "sec", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "argc" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                                            Core.Stmt.skip)
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.setLocal "__t28" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t28" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                                                (Core.Stmt.seq
                                                                                  (Core.Stmt.load "__t29" (Core.Expr.ptrAdd (Core.Expr.var "argv" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                                                  (Core.Stmt.setLocal "val" (Core.Expr.var "__t29" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))))
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.load "__t31" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                (Core.Stmt.seq
                                                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t31" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                                    (Core.Stmt.setLocal "__t30" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                                                    (Core.Stmt.seq
                                                                                      (Core.Stmt.load "__t32" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                      (Core.Stmt.setLocal "__t30" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t32" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                                                  (Core.Stmt.ifElse (Core.Expr.var "__t30" (Core.CTy.int Core.IntKind.i32))
                                                                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                                                    Core.Stmt.skip)))
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.setLocal "sec" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                                                                (Core.Stmt.seq
                                                                                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                                                                    (Core.Stmt.seq
                                                                                      (Core.Stmt.load "__t34" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                      (Core.Stmt.seq
                                                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t34" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                                          (Core.Stmt.seq
                                                                                            (Core.Stmt.load "__t35" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                            (Core.Stmt.setLocal "__t33" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.le (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t35" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                                                                          (Core.Stmt.setLocal "__t33" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                                                                        (Core.Stmt.seq
                                                                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t33" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                                                            Core.Stmt.breakStmt
                                                                                            Core.Stmt.skip)
                                                                                          (Core.Stmt.seq
                                                                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "sec" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (9000000000 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                                                              Core.Stmt.skip)
                                                                                            (Core.Stmt.seq
                                                                                              (Core.Stmt.seq
                                                                                                (Core.Stmt.load "__t36" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                                (Core.Stmt.seq
                                                                                                  (Core.Stmt.setLocal "sec" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "sec" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t36" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i64)))
                                                                                                  (Core.Stmt.setLocal "__t37" (Core.Expr.var "sec" (Core.CTy.int Core.IntKind.i64)))))
                                                                                              (Core.Stmt.seq
                                                                                                (Core.Stmt.setLocal "__t38" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                                                (Core.Stmt.setLocal "val" (Core.Expr.ptrAdd (Core.Expr.var "__t38" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))))))))
                                                                                  (Core.Stmt.seq
                                                                                    (Core.Stmt.seq
                                                                                      (Core.Stmt.load "__t39" (Core.Expr.var "val" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t39" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                                                        Core.Stmt.skip))
                                                                                    (Core.Stmt.seq
                                                                                      (Core.Stmt.setLocal "__t40" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "sec" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (1000 : Int)) (Core.CTy.int Core.IntKind.i64))))
                                                                                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "max_time_ms") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t40" (Core.CTy.int Core.IntKind.i64)))))))))))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.load "__t42" (Core.Expr.ptrAdd (Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t42" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (45 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.call (some "__t43") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                                                                              (Core.Stmt.setLocal "__t41" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t43" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                                                            (Core.Stmt.setLocal "__t41" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                                                          (Core.Stmt.ifElse (Core.Expr.var "__t41" (Core.CTy.int Core.IntKind.i32))
                                                                            (Core.Stmt.scope [{ name := "f", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.setLocal "f" (Core.Expr.ptrAdd (Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                                                                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                                                                  (Core.Stmt.seq
                                                                                    (Core.Stmt.load "__t44" (Core.Expr.var "f" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                    (Core.Stmt.seq
                                                                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t44" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                                                                        Core.Stmt.breakStmt
                                                                                        Core.Stmt.skip)
                                                                                      (Core.Stmt.seq
                                                                                        (Core.Stmt.seq
                                                                                          (Core.Stmt.load "__t46" (Core.Expr.var "f" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t46" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (118 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                                            (Core.Stmt.seq
                                                                                              (Core.Stmt.setLocal "__t47" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                                                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "verbose") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t47" (Core.CTy.int Core.IntKind.i32))))
                                                                                            (Core.Stmt.seq
                                                                                              (Core.Stmt.load "__t48" (Core.Expr.var "f" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t48" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (115 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                                                (Core.Stmt.seq
                                                                                                  (Core.Stmt.setLocal "__t49" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                                                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "silent") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t49" (Core.CTy.int Core.IntKind.i32))))
                                                                                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))))))
                                                                                        (Core.Stmt.seq
                                                                                          (Core.Stmt.setLocal "__t45" (Core.Expr.var "f" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                                          (Core.Stmt.setLocal "f" (Core.Expr.ptrAdd (Core.Expr.var "__t45" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))))))))
                                                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))))))))))))))))))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t50" (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "nurls") (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.var "__t50" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                Core.Stmt.skip))
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t51" (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "nurls") (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "__t52" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t51" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "nurls") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t52" (Core.CTy.int Core.IntKind.i32)))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "__t53" (Core.Expr.var "a" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "urls") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t51" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t53" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))))))))))))))))))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t55" (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "nurls") (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t55" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t56" (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "nurls") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t56" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            Core.Stmt.breakStmt
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t58" (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.var "cfg" (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))) "CliCfg" "urls") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t59" (Core.Expr.ptrAdd (Core.Expr.var "__t58" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t59" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                  Core.Stmt.skip)))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t57" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t57" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))
    },
    {
      sym := ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_encode"⟩
      retTy := (Core.CTy.int Core.IntKind.u64)
      params := [("in", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))), ("n", (Core.CTy.int Core.IntKind.u64)), ("out", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))]
      variadic := false
      locals := [{ name := "oi", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "i", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u8), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "oi" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "i" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.scope [{ name := "v", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t1" (Core.Expr.ptrAdd (Core.Expr.var "in" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
                        (Core.Stmt.setLocal "v" (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.Expr.intLit Core.IntKind.i32 (16 : Int)) (Core.CTy.int Core.IntKind.u32))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t2" (Core.Expr.ptrAdd (Core.Expr.var "in" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "v" (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.binary Core.BinOp.shl (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.Expr.intLit Core.IntKind.i32 (8 : Int)) (Core.CTy.int Core.IntKind.u32)) (Core.CTy.int Core.IntKind.u32)))
                              (Core.Stmt.setLocal "__t3" (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)))))
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t4" (Core.Expr.ptrAdd (Core.Expr.var "in" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "v" (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t4" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))) (Core.CTy.int Core.IntKind.u32)))
                                (Core.Stmt.setLocal "__t5" (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)))))
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t6" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 65)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.i32 (18 : Int)) (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.u32 (63 : Int)) (Core.CTy.int Core.IntKind.u32))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t7" (Core.Expr.var "oi" (Core.CTy.int Core.IntKind.u64)))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "oi" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t8" (Core.Expr.var "__t6" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i8)))))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t9" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 65)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.i32 (12 : Int)) (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.u32 (63 : Int)) (Core.CTy.int Core.IntKind.u32))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t10" (Core.Expr.var "oi" (Core.CTy.int Core.IntKind.u64)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "oi" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "__t11" (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i8)))))))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t12" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 65)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.binary Core.BinOp.shr (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.i32 (6 : Int)) (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.u32 (63 : Int)) (Core.CTy.int Core.IntKind.u32))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.setLocal "__t13" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                                    (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (61 : Int))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t14" (Core.Expr.var "oi" (Core.CTy.int Core.IntKind.u64)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "oi" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t15" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32))))
                                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i8)))))))
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t16" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_tbl"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 65)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.binary Core.BinOp.bitAnd (Core.Expr.var "v" (Core.CTy.int Core.IntKind.u32)) (Core.Expr.intLit Core.IntKind.u32 (63 : Int)) (Core.CTy.int Core.IntKind.u32))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.setLocal "__t17" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t16" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))
                                    (Core.Stmt.setLocal "__t17" (Core.Expr.intLit Core.IntKind.i32 (61 : Int))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t18" (Core.Expr.var "oi" (Core.CTy.int Core.IntKind.u64)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "oi" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.intLit Core.IntKind.u64 (1 : Int)) (Core.CTy.int Core.IntKind.u64)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t19" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i32))))
                                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t19" (Core.CTy.int Core.IntKind.i8))))))))))))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.int Core.IntKind.u64)))
                    (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.u64)))))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t20" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "oi" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i8))))
              (Core.Stmt.returnStmt (some (Core.Expr.var "oi" (Core.CTy.int Core.IntKind.u64)))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "cfg", ty := (Core.CTy.structTy "CliCfg"), isAddressTaken := true }, { name := "a1", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "a2", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 3), isAddressTaken := true }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "a3", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4), isAddressTaken := true }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "a4", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2), isAddressTaken := true }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "a5", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2), isAddressTaken := true }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "a6", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2), isAddressTaken := true }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "b64", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 16), isAddressTaken := true }, { name := "msg", ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 4), isAddressTaken := true }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)]))
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (118 : UInt8), (115 : UInt8)]))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (109 : UInt8), (97 : UInt8), (120 : UInt8), (45 : UInt8), (116 : UInt8), (105 : UInt8), (109 : UInt8), (101 : UInt8)]))
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(49 : UInt8), (53 : UInt8)]))
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (4 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (111 : UInt8)]))
                    (Core.Stmt.seq
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (5 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(111 : UInt8), (117 : UInt8), (116 : UInt8), (46 : UInt8), (98 : UInt8), (105 : UInt8), (110 : UInt8)]))
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (6 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (45 : UInt8)]))
                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (7 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8)])))))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))] false) [(Core.Expr.intLit Core.IntKind.i32 (8 : Int)), (Core.Expr.addrOfLocal "a1" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 8)), (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg"))])
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "verbose") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                        Core.Stmt.skip))
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "silent") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                          Core.Stmt.skip))
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "max_time_ms") (Core.CTy.int Core.IntKind.i64))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.intLit Core.IntKind.i64 (15000 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                            Core.Stmt.skip))
                        Core.Stmt.skip)
                      (Core.Stmt.ifElse (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                        Core.Stmt.skip)))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "output_file") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.setLocal "__t5" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "output_file") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(111 : UInt8), (117 : UInt8), (116 : UInt8), (46 : UInt8), (98 : UInt8), (105 : UInt8), (110 : UInt8)])])
                          (Core.Stmt.setLocal "__t5" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                    (Core.Stmt.ifElse (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                      Core.Stmt.skip)))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "nurls") (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.setLocal "__t9" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t11" (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg")) "CliCfg" "urls") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t12") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8)])])
                            (Core.Stmt.setLocal "__t9" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                      (Core.Stmt.ifElse (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                        Core.Stmt.skip)))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a2" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 3)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)]))
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a2" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 3)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (110 : UInt8), (111 : UInt8), (45 : UInt8), (115 : UInt8), (117 : UInt8), (99 : UInt8), (104 : UInt8), (45 : UInt8), (102 : UInt8), (108 : UInt8), (97 : UInt8), (103 : UInt8)]))
                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a2" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 3)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8)]))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t13") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))] false) [(Core.Expr.intLit Core.IntKind.i32 (3 : Int)), (Core.Expr.addrOfLocal "a2" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 3)), (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg"))])
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                          Core.Stmt.skip))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a3" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)]))
                          (Core.Stmt.seq
                            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a3" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (45 : UInt8), (109 : UInt8), (97 : UInt8), (120 : UInt8), (45 : UInt8), (116 : UInt8), (105 : UInt8), (109 : UInt8), (101 : UInt8)]))
                            (Core.Stmt.seq
                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a3" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (53 : UInt8)]))
                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a3" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (101 : UInt8), (120 : UInt8), (97 : UInt8), (109 : UInt8), (112 : UInt8), (108 : UInt8), (101 : UInt8), (46 : UInt8), (99 : UInt8), (111 : UInt8), (109 : UInt8)])))))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t14") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))] false) [(Core.Expr.intLit Core.IntKind.i32 (4 : Int)), (Core.Expr.addrOfLocal "a3" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 4)), (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg"))])
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a4" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)]))
                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a4" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (111 : UInt8)])))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t15") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))] false) [(Core.Expr.intLit Core.IntKind.i32 (2 : Int)), (Core.Expr.addrOfLocal "a4" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)), (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg"))])
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (7 : Int))))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a5" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)]))
                                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a5" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [])))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.call (some "__t16") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))] false) [(Core.Expr.intLit Core.IntKind.i32 (2 : Int)), (Core.Expr.addrOfLocal "a5" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)), (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg"))])
                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (8 : Int))))
                                      Core.Stmt.skip))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a6" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(99 : UInt8), (117 : UInt8), (114 : UInt8), (108 : UInt8)]))
                                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "a6" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(45 : UInt8), (115 : UInt8)])))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.call (some "__t17") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "parse_cli_argv"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.structTy "CliCfg"))] false) [(Core.Expr.intLit Core.IntKind.i32 (2 : Int)), (Core.Expr.addrOfLocal "a6" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 2)), (Core.Expr.addrOfLocal "cfg" (Core.CTy.structTy "CliCfg"))])
                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (9 : Int))))
                                          Core.Stmt.skip))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "msg" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.u8) (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (99 : Int))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "msg" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.u8) (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (117 : Int))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "msg" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.int Core.IntKind.u8) (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (114 : Int))))
                                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "msg" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.int Core.IntKind.u8) (Core.Expr.cast (Core.CTy.int Core.IntKind.u8) (Core.Expr.intLit Core.IntKind.i32 (108 : Int)))))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.seq
                                            (Core.Stmt.call (some "__t19") (Core.Expr.addrOfFn ⟨some "29_curl_cli_argv_dispatch_and_exitcodes.c", "b64_encode"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))), (Core.CTy.int Core.IntKind.u64), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))] false) [(Core.Expr.addrOfLocal "msg" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)) 4)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (4 : Int))), (Core.Expr.addrOfLocal "b64" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 16))])
                                            (Core.Stmt.seq
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t19" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (8 : Int))) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.setLocal "__t18" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.call (some "__t20") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.addrOfLocal "b64" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 16)), (Core.Expr.strLit [(89 : UInt8), (51 : UInt8), (86 : UInt8), (121 : UInt8), (98 : UInt8), (65 : UInt8), (61 : UInt8), (61 : UInt8)])])
                                                  (Core.Stmt.setLocal "__t18" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                              (Core.Stmt.ifElse (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
                                                Core.Stmt.skip)))
                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_29_curl_cli_argv_dispatch_and_exitcodes
