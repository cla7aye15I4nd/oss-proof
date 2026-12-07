import Core

/-!
# Auto-translated Core-IR unit: `tool_filetime.c` (`Curl.Code.ToolFiletime`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.ToolFiletime

open Core

def tu : Core.TranslationUnit where
  tuId := "tool_filetime.c"
  cFile := "tool_filetime.c"
  includes := ["\"tool_filetime.h\"", "\"tool_cfgable.h\"", "\"tool_msgs.h\"", "<utime.h>"]
  tags := [
    { tag := "stat", isUnion := false, size := 144, align := 8, fields := [{ name := "st_dev", offset := 0, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "st_ino", offset := 8, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "st_nlink", offset := 16, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "st_mode", offset := 24, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "st_uid", offset := 28, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "st_gid", offset := 32, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "__pad0", offset := 36, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "st_rdev", offset := 40, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "st_size", offset := 48, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "st_blksize", offset := 56, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "st_blocks", offset := 64, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "st_atim", offset := 72, ty := (Core.CTy.structTy "timespec"), bitOffset? := none }, { name := "st_mtim", offset := 88, ty := (Core.CTy.structTy "timespec"), bitOffset? := none }, { name := "st_ctim", offset := 104, ty := (Core.CTy.structTy "timespec"), bitOffset? := none }, { name := "__glibc_reserved", offset := 120, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i64) 3), bitOffset? := none }] },
    { tag := "timespec", isUnion := false, size := 16, align := 8, fields := [{ name := "tv_sec", offset := 0, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tv_nsec", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }] },
    { tag := "timeval", isUnion := false, size := 16, align := 8, fields := [{ name := "tv_sec", offset := 0, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }, { name := "tv_usec", offset := 8, ty := (Core.CTy.int Core.IntKind.i64), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "__errno_location"⟩, retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), params := [], variadic := false },
    { sym := ⟨none, "curlx_strerror"⟩, retTy := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), params := [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "stat"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "stat"))], variadic := false },
    { sym := ⟨none, "utimes"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "timeval")))], variadic := false },
    { sym := ⟨none, "warnf"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := true }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "getfiletime"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("filename", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("stamp", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)))]
      variadic := false
      locals := [{ name := "rc", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "statbuf", ty := (Core.CTy.structTy "stat"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "rc" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "stat"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "stat"))] false) [(Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.addrOfLocal "statbuf" (Core.CTy.structTy "stat"))])
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.scope [{ name := "__t1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "statbuf" (Core.CTy.structTy "stat")) "stat" "st_mtim") "timespec" "tv_sec") (Core.CTy.int Core.IntKind.i64))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t2" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i64)))
                        (Core.Stmt.store (Core.Expr.var "stamp" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i64)))))
                    (Core.Stmt.setLocal "rc" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))
                (Core.Stmt.scope [{ name := "errbuf", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 256), isAddressTaken := true }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t3") (Core.Expr.addrOfFn ⟨none, "__errno_location"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) [] false) [])
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t4" (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "curlx_strerror"⟩ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.addrOfLocal "errbuf" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 256)), (Core.Expr.intLit Core.IntKind.u64 (256 : Int))])
                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "warnf"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] true) [(Core.Expr.strLit [(70 : UInt8), (97 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (100 : UInt8), (32 : UInt8), (116 : UInt8), (111 : UInt8), (32 : UInt8), (103 : UInt8), (101 : UInt8), (116 : UInt8), (32 : UInt8), (102 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (116 : UInt8), (105 : UInt8), (109 : UInt8), (101 : UInt8), (58 : UInt8), (32 : UInt8), (37 : UInt8), (115 : UInt8)]), (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])))))))
            (Core.Stmt.returnStmt (some (Core.Expr.var "rc" (Core.CTy.int Core.IntKind.i32))))))
    },
    {
      sym := ⟨none, "setfiletime"⟩
      retTy := Core.CTy.void
      params := [("filetime", (Core.CTy.int Core.IntKind.i64)), ("filename", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "times", ty := (Core.CTy.array (Core.CTy.structTy "timeval") 2), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t0" (Core.Expr.var "filetime" (Core.CTy.int Core.IntKind.i64)))
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "times" (Core.CTy.array (Core.CTy.structTy "timeval") 2)) (Core.CTy.structTy "timeval") (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) "timeval" "tv_sec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i64)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t1" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i64)))
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "times" (Core.CTy.array (Core.CTy.structTy "timeval") 2)) (Core.CTy.structTy "timeval") (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) "timeval" "tv_sec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i64))))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "times" (Core.CTy.array (Core.CTy.structTy "timeval") 2)) (Core.CTy.structTy "timeval") (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) "timeval" "tv_usec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i64)))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t3" (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i64)))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "times" (Core.CTy.array (Core.CTy.structTy "timeval") 2)) (Core.CTy.structTy "timeval") (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) "timeval" "tv_usec") (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i64))))))
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t4") (Core.Expr.addrOfFn ⟨none, "utimes"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "timeval")))] false) [(Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.addrOfLocal "times" (Core.CTy.array (Core.CTy.structTy "timeval") 2))])
              (Core.Stmt.ifElse (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.scope [{ name := "errbuf", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 256), isAddressTaken := true }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "__errno_location"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)) [] false) [])
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t6" (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨none, "curlx_strerror"⟩ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.addrOfLocal "errbuf" (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 256)), (Core.Expr.intLit Core.IntKind.u64 (256 : Int))])
                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "warnf"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] true) [(Core.Expr.strLit [(70 : UInt8), (97 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (100 : UInt8), (32 : UInt8), (116 : UInt8), (111 : UInt8), (32 : UInt8), (115 : UInt8), (101 : UInt8), (116 : UInt8), (32 : UInt8), (102 : UInt8), (105 : UInt8), (108 : UInt8), (101 : UInt8), (116 : UInt8), (105 : UInt8), (109 : UInt8), (101 : UInt8), (32 : UInt8), (37 : UInt8), (108 : UInt8), (100 : UInt8), (32 : UInt8), (111 : UInt8), (110 : UInt8), (32 : UInt8), (39 : UInt8), (37 : UInt8), (115 : UInt8), (39 : UInt8), (58 : UInt8), (32 : UInt8), (37 : UInt8), (115 : UInt8)]), (Core.Expr.var "filetime" (Core.CTy.int Core.IntKind.i64)), (Core.Expr.var "filename" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])))))
                Core.Stmt.skip))))
    }
  ]
  contracts := []

end Curl.Code.ToolFiletime
