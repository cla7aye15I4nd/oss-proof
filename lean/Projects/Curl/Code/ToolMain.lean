import Core

/-!
# Auto-translated Core-IR unit: `tool_main.c` (`Curl.Code.ToolMain`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolMain

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_main.c"
  cFile := "tool_main.c"
  includes := ["\"tool_setup.h\"", "<signal.h>", "<fcntl.h>", "\"tool_cfgable.h\"", "\"tool_doswin.h\"", "\"tool_msgs.h\"", "\"tool_operate.h\"", "\"tool_vms.h\"", "\"tool_main.h\"", "\"tool_stderr.h\""]
  tags := []
  globals := []
  extProtos := [
    { sym := ⟨none, "errorf"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := true },
    { sym := ⟨none, "fcntl"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)], variadic := true },
    { sym := ⟨none, "globalconf_free"⟩, retTy := Core.CTy.void, params := [], variadic := false },
    { sym := ⟨none, "globalconf_init"⟩, retTy := (Core.CTy.int Core.IntKind.u32), params := [], variadic := false },
    { sym := ⟨none, "open"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)], variadic := true },
    { sym := ⟨none, "operate"⟩, retTy := (Core.CTy.int Core.IntKind.u32), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "signal"⟩, retTy := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.int Core.IntKind.i32)] false), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.int Core.IntKind.i32)] false)], variadic := false },
    { sym := ⟨none, "tool_init_stderr"⟩, retTy := Core.CTy.void, params := [], variadic := false }
  ]
  constAsserts := [("CURLE_FAILED_INIT", (2 : Int)), ("CURLE_OK", (0 : Int))]
  fns := [
    {
      sym := ⟨some "tool_main.c", "main_checkfds"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "devnull", ty := (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), isAddressTaken := false }, { name := "fd", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "devnull" (Core.Expr.strLit [(47 : UInt8), (100 : UInt8), (101 : UInt8), (118 : UInt8), (47 : UInt8), (110 : UInt8), (117 : UInt8), (108 : UInt8), (108 : UInt8)]))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "fcntl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.i32 (1 : Int))])
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "open"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.var "devnull" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int))])
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "fd" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "__t2" (Core.Expr.var "fd" (Core.CTy.int Core.IntKind.i32)))))
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "fd" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                      Core.Stmt.skip)))))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "fcntl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.intLit Core.IntKind.i32 (1 : Int)), (Core.Expr.intLit Core.IntKind.i32 (1 : Int))])
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                      Core.Stmt.breakStmt
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "open"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.var "devnull" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (1 : Int))])
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "fd" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.setLocal "__t5" (Core.Expr.var "fd" (Core.CTy.int Core.IntKind.i32)))))
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "fd" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                        Core.Stmt.skip)))))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t6") (Core.Expr.addrOfFn ⟨none, "fcntl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.intLit Core.IntKind.i32 (2 : Int)), (Core.Expr.intLit Core.IntKind.i32 (1 : Int))])
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        Core.Stmt.breakStmt
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "open"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.i32)] true) [(Core.Expr.var "devnull" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.intLit Core.IntKind.i32 (1 : Int))])
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "fd" (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "__t8" (Core.Expr.var "fd" (Core.CTy.int Core.IntKind.i32)))))
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "fd" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                          Core.Stmt.skip)))))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("argc", (Core.CTy.int Core.IntKind.i32)), ("argv", (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "result", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "result" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "tool_init_stderr"⟩ Core.CTy.void [] false) [])
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "tool_main.c", "main_checkfds"⟩ (Core.CTy.int Core.IntKind.i32) [] false) [])
                  (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "errorf"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] true) [(Core.Expr.strLit [(111 : UInt8), (117 : UInt8), (116 : UInt8), (32 : UInt8), (111 : UInt8), (102 : UInt8), (32 : UInt8), (102 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (32 : UInt8), (100 : UInt8), (101 : UInt8), (115 : UInt8), (99 : UInt8), (114 : UInt8), (105 : UInt8), (112 : UInt8), (116 : UInt8), (111 : UInt8), (114 : UInt8), (115 : UInt8)])])
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))))
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "signal"⟩ (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.int Core.IntKind.i32)] false) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.int Core.IntKind.i32)] false)] false) [(Core.Expr.intLit Core.IntKind.i32 (13 : Int)), (Core.Expr.cast (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))])
                  (Core.Stmt.seq
                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                        Core.Stmt.breakStmt
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "globalconf_init"⟩ (Core.CTy.int Core.IntKind.u32) [] false) [])
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "result" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u32)))
                          (Core.Stmt.setLocal "__t3" (Core.Expr.var "result" (Core.CTy.int Core.IntKind.u32)))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "result" (Core.CTy.int Core.IntKind.u32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "operate"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "argc" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.var "argv" (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "result" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u32)))
                                (Core.Stmt.setLocal "__t5" (Core.Expr.var "result" (Core.CTy.int Core.IntKind.u32)))))
                            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "globalconf_free"⟩ Core.CTy.void [] false) []))
                          Core.Stmt.skip)
                        (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "result" (Core.CTy.int Core.IntKind.u32)))))))))))))
    }
  ]

end Curl.Code.ToolMain
