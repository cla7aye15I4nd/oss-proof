import Core

/-!
# Auto-translated Core-IR unit: `tool_stderr.c` (`Curl.Code.ToolStderr`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolStderr

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_stderr.c"
  cFile := "tool_stderr.c"
  includes := ["\"tool_setup.h\"", "\"tool_stderr.h\"", "\"tool_msgs.h\""]
  tags := [
    { tag := "_IO_FILE", isUnion := false, size := 216, align := 8, fields := [{ name := "_flags", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "_IO_read_ptr", offset := 8, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_read_end", offset := 16, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_read_base", offset := 24, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_write_base", offset := 32, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_write_ptr", offset := 40, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_write_end", offset := 48, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_buf_base", offset := 56, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_buf_end", offset := 64, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_save_base", offset := 72, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_backup_base", offset := 80, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_IO_save_end", offset := 88, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "_markers", offset := 96, ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_marker")), bitOffset? := none }, { name := "_chain", offset := 104, ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), bitOffset? := none }, { name := "_fileno", offset := 112, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "_flags2", offset := 116, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := some (0, 24) }, { name := "_short_backupbuf", offset := 119, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 1), bitOffset? := none }, { name := "_old_offset", offset := 120, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "_cur_column", offset := 128, ty := (Core.CTy.int Core.IntKind.u16), bitOffset? := none }, { name := "_vtable_offset", offset := 130, ty := (Core.CTy.int Core.IntKind.i8), bitOffset? := none }, { name := "_shortbuf", offset := 131, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 1), bitOffset? := none }, { name := "_lock", offset := 136, ty := (Core.CTy.ptr Core.CTy.void), bitOffset? := none }, { name := "_offset", offset := 144, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "_codecvt", offset := 152, ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_codecvt")), bitOffset? := none }, { name := "_wide_data", offset := 160, ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_wide_data")), bitOffset? := none }, { name := "_freeres_list", offset := 168, ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), bitOffset? := none }, { name := "_freeres_buf", offset := 176, ty := (Core.CTy.ptr Core.CTy.void), bitOffset? := none }, { name := "_prevchain", offset := 184, ty := (Core.CTy.ptr (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))), bitOffset? := none }, { name := "_mode", offset := 192, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "_unused3", offset := 196, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "_total_written", offset := 200, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "_unused2", offset := 208, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 8), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨none, "tool_stderr"⟩, ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isConst := false }
  ]
  extProtos := [
    { sym := ⟨none, "fclose"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))], variadic := false },
    { sym := ⟨none, "fopen"⟩, retTy := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "freopen"⟩, retTy := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "warnf"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := true }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "tool_init_stderr"⟩
      retTy := Core.CTy.void
      params := []
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.load "__t0" (Core.Expr.addrOfGlobal ⟨none, "stderr"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t1" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))
            (Core.Stmt.store (Core.Expr.addrOfGlobal ⟨none, "tool_stderr"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")) (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))))
    },
    {
      sym := ⟨none, "tool_set_stderr_file"⟩
      retTy := Core.CTy.void
      params := [("filename", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "fp", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt none)
            Core.Stmt.skip)
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(45 : UInt8)])])
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t1" (Core.Expr.addrOfGlobal ⟨none, "stdout"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t2" (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))
                      (Core.Stmt.store (Core.Expr.addrOfGlobal ⟨none, "tool_stderr"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")) (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))))
                  (Core.Stmt.returnStmt none))
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "fopen"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(119 : UInt8)])])
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "fp" (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))
                  (Core.Stmt.setLocal "__t4" (Core.Expr.var "fp" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))))
              (Core.Stmt.seq
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "fp" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.seq
                    (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "warnf"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] true) [(Core.Expr.strLit [(87 : UInt8), (97 : UInt8), (114 : UInt8), (110 : UInt8), (105 : UInt8), (110 : UInt8), (103 : UInt8), (58 : UInt8), (32 : UInt8), (70 : UInt8), (97 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (100 : UInt8), (32 : UInt8), (116 : UInt8), (111 : UInt8), (32 : UInt8), (111 : UInt8), (112 : UInt8), (101 : UInt8), (110 : UInt8), (32 : UInt8), (37 : UInt8), (115 : UInt8)]), (Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                    (Core.Stmt.returnStmt none))
                  Core.Stmt.skip)
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "fclose"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))] false) [(Core.Expr.var "fp" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))])
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t6" (Core.Expr.addrOfGlobal ⟨none, "stderr"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "freopen"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))] false) [(Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(119 : UInt8)]), (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))])
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "fp" (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))
                          (Core.Stmt.setLocal "__t8" (Core.Expr.var "fp" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))))))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "fp" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              Core.Stmt.breakStmt
                              Core.Stmt.skip))
                          (Core.Stmt.returnStmt none))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t9" (Core.Expr.addrOfGlobal ⟨none, "stderr"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t10" (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))))
                          (Core.Stmt.store (Core.Expr.addrOfGlobal ⟨none, "tool_stderr"⟩ (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE"))) (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")) (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.structTy "_IO_FILE")))))))))))))
    }
  ]

end Curl.Code.ToolStderr
