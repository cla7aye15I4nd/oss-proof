import Core

/-!
# Auto-translated Core-IR unit: `terminal.c` (`Curl.Code.Terminal`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.Terminal

open Core

def tu : Core.TranslationUnit where
  tuId := "terminal.c"
  cFile := "terminal.c"
  includes := ["\"tool_setup.h\"", "<sys/ioctl.h>", "\"terminal.h\"", "<termios.h>"]
  tags := [
    { tag := "winsize", isUnion := false, size := 8, align := 2, fields := [{ name := "ws_row", offset := 0, ty := (Core.CTy.int Core.IntKind.u16), bitOffset? := none }, { name := "ws_col", offset := 2, ty := (Core.CTy.int Core.IntKind.u16), bitOffset? := none }, { name := "ws_xpixel", offset := 4, ty := (Core.CTy.int Core.IntKind.u16), bitOffset? := none }, { name := "ws_ypixel", offset := 6, ty := (Core.CTy.int Core.IntKind.u16), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "curl_free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "curl_getenv"⟩, retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "curlx_str_number"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)), (Core.CTy.int Core.IntKind.i64)], variadic := false },
    { sym := ⟨none, "ioctl"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := true }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "get_terminal_columns"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := []
      variadic := false
      locals := [{ name := "width", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "colp", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "width" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "curl_getenv"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.strLit [(67 : UInt8), (79 : UInt8), (76 : UInt8), (85 : UInt8), (77 : UInt8), (78 : UInt8), (83 : UInt8)])])
              (Core.Stmt.setLocal "colp" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.var "colp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                (Core.Stmt.scope [{ name := "num", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "p", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := true }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "colp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨none, "curlx_str_number"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)), (Core.CTy.int Core.IntKind.i64)] false) [(Core.Expr.addrOfLocal "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.addrOfLocal "num" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (10000 : Int)))])
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t3" (Core.Expr.addrOfLocal "num" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                              (Core.Stmt.setLocal "__t1" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (20 : Int))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                            (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                          (Core.Stmt.ifElse (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t4" (Core.Expr.addrOfLocal "num" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                              (Core.Stmt.setLocal "width" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i64)))))
                            Core.Stmt.skip)))
                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "curl_free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "colp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "width" (Core.CTy.int Core.IntKind.u32)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.scope [{ name := "cols", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "ts", ty := (Core.CTy.structTy "winsize"), isAddressTaken := true }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u16), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u16), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.u16), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "cols" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "ioctl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] true) [(Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (21523 : Int))), (Core.Expr.addrOfLocal "ts" (Core.CTy.structTy "winsize"))])
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "ts" (Core.CTy.structTy "winsize")) "winsize" "ws_col") (Core.CTy.int Core.IntKind.u16))
                              (Core.Stmt.setLocal "cols" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.u16)))))
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "ioctl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] true) [(Core.Expr.intLit Core.IntKind.i32 (1 : Int)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (21523 : Int))), (Core.Expr.addrOfLocal "ts" (Core.CTy.structTy "winsize"))])
                              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "ts" (Core.CTy.structTy "winsize")) "winsize" "ws_col") (Core.CTy.int Core.IntKind.u16))
                                  (Core.Stmt.setLocal "cols" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u16)))))
                                (Core.Stmt.seq
                                  (Core.Stmt.call (some "__t9") (Core.Expr.addrOfFn ⟨none, "ioctl"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] true) [(Core.Expr.intLit Core.IntKind.i32 (2 : Int)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (21523 : Int))), (Core.Expr.addrOfLocal "ts" (Core.CTy.structTy "winsize"))])
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "ts" (Core.CTy.structTy "winsize")) "winsize" "ws_col") (Core.CTy.int Core.IntKind.u16))
                                      (Core.Stmt.setLocal "cols" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.u16)))))
                                    Core.Stmt.skip))))))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.var "cols" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "__t11" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "cols" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (10000 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "__t11" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                          (Core.Stmt.ifElse (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.setLocal "width" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "cols" (Core.CTy.int Core.IntKind.i32))))
                            Core.Stmt.skip)))))
                  Core.Stmt.skip)
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "width" (Core.CTy.int Core.IntKind.u32)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.setLocal "width" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (79 : Int))))
                    Core.Stmt.skip)
                  (Core.Stmt.returnStmt (some (Core.Expr.var "width" (Core.CTy.int Core.IntKind.u32)))))))))
    }
  ]
  contracts := []

end Curl.Code.Terminal
