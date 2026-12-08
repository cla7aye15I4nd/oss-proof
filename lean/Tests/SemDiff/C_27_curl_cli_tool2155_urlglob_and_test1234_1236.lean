import Core

/-!
# Auto-translated Core-IR unit: `27_curl_cli_tool2155_urlglob_and_test1234_1236.c` (`Tests.SemDiff.C_27_curl_cli_tool2155_urlglob_and_test1234_1236`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_27_curl_cli_tool2155_urlglob_and_test1234_1236

open Core

def tu : Core.TranslationUnit where
  tuId := "27_curl_cli_tool2155_urlglob_and_test1234_1236.c"
  cFile := "27_curl_cli_tool2155_urlglob_and_test1234_1236.c"
  includes := ["<stdlib.h>", "<stdint.h>", "<string.h>"]
  tags := [
    { tag := "DynBuf", isUnion := false, size := 24, align := 8, fields := [{ name := "buf", offset := 0, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "len", offset := 8, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "cap", offset := 16, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }] },
    { tag := "GlobPart", isUnion := false, size := 88, align := 8, fields := [{ name := "kind", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "items", offset := 8, ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) 8), bitOffset? := none }, { name := "count", offset := 72, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "idx", offset := 76, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "lo", offset := 80, ty := (Core.CTy.int Core.IntKind.i8), bitOffset? := none }, { name := "hi", offset := 81, ty := (Core.CTy.int Core.IntKind.i8), bitOffset? := none }, { name := "step", offset := 84, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr Core.CTy.void)], variadic := false },
    { sym := ⟨none, "malloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "realloc"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strcmp"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false },
    { sym := ⟨none, "strpbrk"⟩, retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := [("GK_CHAR_RANGE", (2 : Int)), ("GK_LIT", (0 : Int)), ("GK_SET", (1 : Int))]
  fns := [
    {
      sym := ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "db_append"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("db", (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))), ("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("n", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64))
            (Core.Stmt.seq
              (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "cap") (Core.CTy.int Core.IntKind.u64))
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.scope [{ name := "ncap", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "nb", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "cap") (Core.CTy.int Core.IntKind.u64))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u64))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "cap") (Core.CTy.int Core.IntKind.u64))
                            (Core.Stmt.setLocal "__t4" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64))))
                          (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (16 : Int)))))
                        (Core.Stmt.setLocal "ncap" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u64)))))
                    (Core.Stmt.seq
                      (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t5" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64))
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "ncap" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              Core.Stmt.breakStmt
                              Core.Stmt.skip)
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "ncap" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "ncap" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64)))
                              (Core.Stmt.setLocal "__t6" (Core.Expr.var "ncap" (Core.CTy.int Core.IntKind.u64)))))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "realloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "ncap" (Core.CTy.int Core.IntKind.u64))])
                            (Core.Stmt.setLocal "nb" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t8" (Core.CTy.ptr Core.CTy.void))))))
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "nb" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t9" (Core.Expr.var "nb" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "__t10" (Core.Expr.var "ncap" (Core.CTy.int Core.IntKind.u64)))
                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "cap") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.u64))))))))))
                Core.Stmt.skip)))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t11" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
              (Core.Stmt.seq
                (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64))
                (Core.Stmt.call (some "__t13") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.u64)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64))])))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.load "__t14" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t15" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.u64)))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t16" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t17" (Core.Expr.fieldAddr (Core.Expr.var "db" (Core.CTy.ptr (Core.CTy.structTy "DynBuf"))) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t18" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "__t16" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i8))))))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))
    },
    {
      sym := ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "dup_n"⟩
      retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))
      params := [("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("n", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "malloc"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.binary Core.BinOp.add (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))])
            (Core.Stmt.setLocal "p" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t0" (Core.CTy.ptr Core.CTy.void)))))
          (Core.Stmt.seq
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8))))
              Core.Stmt.skip)
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64))])
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i8))))
                (Core.Stmt.returnStmt (some (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))))))
    },
    {
      sym := ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "parse_glob"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("pat", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("parts", (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))), ("nparts", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))), ("total", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64)))]
      variadic := false
      locals := [{ name := "np", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "mult", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "p", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t24", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t25", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t26", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t27", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t28", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t29", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t30", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t31", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t32", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t33", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t34", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t35", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t36", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t37", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t38", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t39", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t40", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t41", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t42", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t43", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t44", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t45", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t46", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t47", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t48", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t49", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t50", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t51", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t52", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t53", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t54", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t55", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t56", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t57", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t58", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t59", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t60", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t61", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t62", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t63", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t64", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t65", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t66", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t67", ty := (Core.CTy.int Core.IntKind.i128), isAddressTaken := false }, { name := "__t68", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t69", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t70", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t71", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t72", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t73", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t74", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t75", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t76", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t77", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t78", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t79", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t80", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t81", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t82", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "np" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.addrOfLocal "mult" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "p" (Core.Expr.var "pat" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t1" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                        (Core.Stmt.setLocal "__t0" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (8 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          Core.Stmt.breakStmt
                          Core.Stmt.skip)
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t2" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (123 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.scope [{ name := "cur", ty := (Core.CTy.structTy "DynBuf"), isAddressTaken := true }, { name := "closed", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "__t3" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                  (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "kind") (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u32))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "__t5" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (24 : Int))])
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "closed" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t7" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                                    Core.Stmt.breakStmt
                                                    Core.Stmt.skip)
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t9" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (92 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.load "__t10" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                          (Core.Stmt.setLocal "__t8" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t10" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                                        (Core.Stmt.setLocal "__t8" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                                      (Core.Stmt.ifElse (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "db_append"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "DynBuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")), (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))])
                                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t12" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                                                (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))
                                                              Core.Stmt.skip))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                            (Core.Stmt.setLocal "__t13" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.load "__t15" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t15" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (44 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                              (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.load "__t16" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                (Core.Stmt.setLocal "__t14" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t16" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (125 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                            (Core.Stmt.ifElse (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.load "__t17" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ge (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (8 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.load "__t18" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t18" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                                                      (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))
                                                                    Core.Stmt.skip))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.load "__t19" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.ifElse (Core.Expr.var "__t19" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.load "__t20" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                          (Core.Stmt.setLocal "__t21" (Core.Expr.var "__t20" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                                                                        (Core.Stmt.setLocal "__t21" (Core.Expr.strLit [])))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.load "__t22" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64))
                                                                        (Core.Stmt.seq
                                                                          (Core.Stmt.call (some "__t23") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "dup_n"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.u64))])
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.load "__t24" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.setLocal "__t25" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t24" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t25" (Core.CTy.int Core.IntKind.i32)))
                                                                                (Core.Stmt.seq
                                                                                  (Core.Stmt.setLocal "__t26" (Core.Expr.var "__t23" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                                                                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "items") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t24" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t26" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))))))
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.setLocal "__t27" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                                                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "len") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t27" (Core.CTy.int Core.IntKind.u64))))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.load "__t28" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t28" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (125 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                          (Core.Stmt.seq
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.setLocal "closed" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                                              (Core.Stmt.setLocal "__t29" (Core.Expr.var "closed" (Core.CTy.int Core.IntKind.i32))))
                                                                            (Core.Stmt.seq
                                                                              (Core.Stmt.seq
                                                                                (Core.Stmt.setLocal "__t30" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                                (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t30" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                                              Core.Stmt.breakStmt))
                                                                          Core.Stmt.skip))
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.setLocal "__t31" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                        (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t31" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))))))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.call (some "__t32") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "db_append"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "DynBuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")), (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))])
                                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t32" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                                    (Core.Stmt.seq
                                                                      (Core.Stmt.seq
                                                                        (Core.Stmt.load "__t33" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t33" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                                                      (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))
                                                                    Core.Stmt.skip))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.setLocal "__t34" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                                  (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "__t34" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))))))))))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t35" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t35" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "closed" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.setLocal "__t36" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t37" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.setLocal "__t36" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t37" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                  (Core.Stmt.ifElse (Core.Expr.var "__t36" (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                    Core.Stmt.skip))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t38" (Core.Expr.addrOfLocal "mult" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t39" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "__t40" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "__t38" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t39" (Core.CTy.int Core.IntKind.i32)))) (Core.CTy.int Core.IntKind.i128)))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.store (Core.Expr.addrOfLocal "mult" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t40" (Core.CTy.int Core.IntKind.i128))))
                                                          (Core.Stmt.ifElse (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t40" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-9223372036854775808 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t40" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (9223372036854775807 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                                            (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                            Core.Stmt.skip)))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "__t41" (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32)))
                                                    (Core.Stmt.setLocal "np" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t41" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))))))))))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t42" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t42" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (91 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.scope [{ name := "lo", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "hi", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "step", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "q", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.setLocal "__t43" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t43" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t44" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t44" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.setLocal "__t43" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                              Core.Stmt.skip))
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t43" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t45" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t45" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (45 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.setLocal "__t43" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                Core.Stmt.skip))
                                            Core.Stmt.skip)
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t43" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t46" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t46" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.setLocal "__t43" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                  Core.Stmt.skip))
                                              Core.Stmt.skip)
                                            (Core.Stmt.ifElse (Core.Expr.var "__t43" (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                              Core.Stmt.skip)))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t47" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "lo" (Core.Expr.var "__t47" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t48" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                            (Core.Stmt.setLocal "hi" (Core.Expr.var "__t48" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "step" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "q" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t49" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t49" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (58 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "__t50" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                    (Core.Stmt.setLocal "q" (Core.Expr.ptrAdd (Core.Expr.var "__t50" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int)))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t52" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t52" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (49 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.setLocal "__t51" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.load "__t53" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                            (Core.Stmt.setLocal "__t51" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t53" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (57 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                                        (Core.Stmt.ifElse (Core.Expr.var "__t51" (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                          Core.Stmt.skip)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.load "__t54" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.setLocal "step" (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t54" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (48 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                          (Core.Stmt.setLocal "__t55" (Core.Expr.var "step" (Core.CTy.int Core.IntKind.i32)))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "__t56" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                                        (Core.Stmt.setLocal "q" (Core.Expr.ptrAdd (Core.Expr.var "__t56" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))))))))
                                                Core.Stmt.skip))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t58" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t58" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (93 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.setLocal "__t57" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                                    (Core.Stmt.setLocal "__t57" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "lo" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "hi" (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                                                  (Core.Stmt.ifElse (Core.Expr.var "__t57" (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                    Core.Stmt.skip)))
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "__t59" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "kind") (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t59" (Core.CTy.int Core.IntKind.u32))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.setLocal "__t60" (Core.Expr.var "lo" (Core.CTy.int Core.IntKind.i8)))
                                                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "lo") (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t60" (Core.CTy.int Core.IntKind.i8))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "__t61" (Core.Expr.var "hi" (Core.CTy.int Core.IntKind.i8)))
                                                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "hi") (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t61" (Core.CTy.int Core.IntKind.i8))))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.setLocal "__t62" (Core.Expr.var "step" (Core.CTy.int Core.IntKind.i32)))
                                                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "step") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t62" (Core.CTy.int Core.IntKind.i32))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.setLocal "__t63" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.div (Core.Expr.binary Core.BinOp.sub (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "hi" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "lo" (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "step" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t63" (Core.CTy.int Core.IntKind.i32))))
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.setLocal "__t64" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t64" (Core.CTy.int Core.IntKind.i32))))
                                                          (Core.Stmt.seq
                                                            (Core.Stmt.seq
                                                              (Core.Stmt.load "__t65" (Core.Expr.addrOfLocal "mult" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.load "__t66" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                                                                (Core.Stmt.seq
                                                                  (Core.Stmt.setLocal "__t67" (Core.Expr.binary Core.BinOp.mul (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.var "__t65" (Core.CTy.int Core.IntKind.i64))) (Core.Expr.cast (Core.CTy.int Core.IntKind.i128) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t66" (Core.CTy.int Core.IntKind.i32)))) (Core.CTy.int Core.IntKind.i128)))
                                                                  (Core.Stmt.seq
                                                                    (Core.Stmt.store (Core.Expr.addrOfLocal "mult" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t67" (Core.CTy.int Core.IntKind.i128))))
                                                                    (Core.Stmt.ifElse (Core.Expr.cast Core.CTy.bool (Core.Expr.binary Core.BinOp.bitOr (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t67" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (-9223372036854775808 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "__t67" (Core.CTy.int Core.IntKind.i128)) (Core.Expr.intLit Core.IntKind.i128 (9223372036854775807 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                                                      (Core.Stmt.returnStmt (some (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                                      Core.Stmt.skip)))))
                                                            (Core.Stmt.seq
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.setLocal "__t68" (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32)))
                                                                (Core.Stmt.setLocal "np" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t68" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                              (Core.Stmt.seq
                                                                (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                                                                (Core.Stmt.setLocal "__t69" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))))))))))))))))
                                (Core.Stmt.scope [{ name := "next", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "span", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.call (some "__t70") (Core.Expr.addrOfFn ⟨none, "strpbrk"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.strLit [(123 : UInt8), (91 : UInt8)])])
                                      (Core.Stmt.setLocal "next" (Core.Expr.var "__t70" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.var "next" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                          (Core.Stmt.setLocal "__t72" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.ptrDiff (Core.Expr.var "next" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.call (some "__t71") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                                            (Core.Stmt.setLocal "__t72" (Core.Expr.var "__t71" (Core.CTy.int Core.IntKind.u64)))))
                                        (Core.Stmt.setLocal "span" (Core.Expr.var "__t72" (Core.CTy.int Core.IntKind.u64))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t73" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "kind") (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t73" (Core.CTy.int Core.IntKind.u32))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.seq
                                            (Core.Stmt.call (some "__t74") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "dup_n"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "span" (Core.CTy.int Core.IntKind.u64))])
                                            (Core.Stmt.seq
                                              (Core.Stmt.setLocal "__t75" (Core.Expr.var "__t74" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "items") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t75" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.setLocal "__t76" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t76" (Core.CTy.int Core.IntKind.i32))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.setLocal "__t77" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t77" (Core.CTy.int Core.IntKind.i32))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "__t78" (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32)))
                                                  (Core.Stmt.setLocal "np" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t78" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "p" (Core.Expr.ptrAdd (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "span" (Core.CTy.int Core.IntKind.u64))))
                                                  (Core.Stmt.setLocal "__t79" (Core.Expr.var "p" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))))))))))))))))))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t80" (Core.Expr.var "np" (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.store (Core.Expr.var "nparts" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t80" (Core.CTy.int Core.IntKind.i32))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t81" (Core.Expr.addrOfLocal "mult" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t82" (Core.Expr.var "__t81" (Core.CTy.int Core.IntKind.i64)))
                        (Core.Stmt.store (Core.Expr.var "total" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))) (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "__t82" (Core.CTy.int Core.IntKind.i64)))))
                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))
    },
    {
      sym := ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩
      retTy := Core.CTy.void
      params := [("parts", (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))), ("nparts", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "kind") (Core.CTy.int Core.IntKind.u32))
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.scope [{ name := "j", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "j" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              Core.Stmt.breakStmt
                              Core.Stmt.skip)
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t4" (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "items") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t4" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t3" (Core.Expr.var "j" (Core.CTy.int Core.IntKind.i32)))
                                (Core.Stmt.setLocal "j" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))))))))
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
    },
    {
      sym := ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "render_cur"⟩
      retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))
      params := [("parts", (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))), ("nparts", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "db", ty := (Core.CTy.structTy "DynBuf"), isAddressTaken := true }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "db" (Core.CTy.structTy "DynBuf"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (24 : Int))])
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "kind") (Core.CTy.int Core.IntKind.u32))
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.scope [{ name := "c", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := true }]
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "lo") (Core.CTy.int Core.IntKind.i8))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "step") (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.store (Core.Expr.addrOfLocal "c" (Core.CTy.int Core.IntKind.i8)) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.binary Core.BinOp.add (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i8))) (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "db_append"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "DynBuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.addrOfLocal "db" (Core.CTy.structTy "DynBuf")), (Core.Expr.addrOfLocal "c" (Core.CTy.int Core.IntKind.i8)), (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))])
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "db" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t6" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))))
                              Core.Stmt.skip))))
                      (Core.Stmt.scope [{ name := "s", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }]
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t8" (Core.Expr.ptrAdd (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "items") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.setLocal "s" (Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t9") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t10") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "db_append"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "DynBuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.addrOfLocal "db" (Core.CTy.structTy "DynBuf")), (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.u64))])
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t11" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "db" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))]))
                                  (Core.Stmt.returnStmt (some (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))))
                                Core.Stmt.skip)))))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
            (Core.Stmt.seq
              (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "db" (Core.CTy.structTy "DynBuf")) "DynBuf" "buf") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
              (Core.Stmt.returnStmt (some (Core.Expr.var "__t12" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))
    },
    {
      sym := ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "advance"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("parts", (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))), ("nparts", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
            (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.ge (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t2" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "count") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                          Core.Stmt.skip)))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t5" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.ptrAdd (Core.Expr.var "parts" (Core.CTy.ptr (Core.CTy.structTy "GlobPart"))) (Core.CTy.structTy "GlobPart") (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) "GlobPart" "idx") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32))))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t0" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                  (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "parts", ty := (Core.CTy.array (Core.CTy.structTy "GlobPart") 8), isAddressTaken := true }, { name := "nparts", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "total", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "exp", ty := (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6), isAddressTaken := true }, { name := "i", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.store (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
          (Core.Stmt.seq
            (Core.Stmt.store (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "parse_glob"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (123 : UInt8), (97 : UInt8), (92 : UInt8), (44 : UInt8), (98 : UInt8), (44 : UInt8), (99 : UInt8), (125 : UInt8), (47 : UInt8), (91 : UInt8), (97 : UInt8), (45 : UInt8), (101 : UInt8), (58 : UInt8), (50 : UInt8), (93 : UInt8)]), (Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64))])
                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t1" (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i64))
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (6 : Int))) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t2" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))]))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))))
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (97 : UInt8), (44 : UInt8), (98 : UInt8), (47 : UInt8), (97 : UInt8)]))
                    (Core.Stmt.seq
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (97 : UInt8), (44 : UInt8), (98 : UInt8), (47 : UInt8), (99 : UInt8)]))
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (97 : UInt8), (44 : UInt8), (98 : UInt8), (47 : UInt8), (101 : UInt8)]))
                        (Core.Stmt.seq
                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (99 : UInt8), (47 : UInt8), (97 : UInt8)]))
                          (Core.Stmt.seq
                            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (4 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (99 : UInt8), (47 : UInt8), (99 : UInt8)]))
                            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.intLit Core.IntKind.i64 (5 : Int))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (99 : UInt8), (47 : UInt8), (101 : UInt8)])))))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "i" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                      (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (6 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.scope [{ name := "u", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "more", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t4" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "render_cur"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))])
                                  (Core.Stmt.setLocal "u" (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "u" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.setLocal "__t6" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t7" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "exp" (Core.CTy.array (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) 6)) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨none, "strcmp"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "u" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))), (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                                        (Core.Stmt.setLocal "__t6" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                  (Core.Stmt.ifElse (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "u" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t9" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32))]))
                                        (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (10 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                                    Core.Stmt.skip))
                                (Core.Stmt.seq
                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "free"⟩ Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "u" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t10" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.seq
                                        (Core.Stmt.call (some "__t11") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "advance"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.i32))])
                                        (Core.Stmt.setLocal "more" (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.setLocal "__t13" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "more" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                        (Core.Stmt.setLocal "__t13" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.setLocal "__t12" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.setLocal "__t14" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "more" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))
                                              (Core.Stmt.setLocal "__t14" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                            (Core.Stmt.setLocal "__t12" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                        (Core.Stmt.ifElse (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t15" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32))]))
                                            (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.intLit Core.IntKind.i32 (20 : Int)) (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                                          Core.Stmt.skip))))))))
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "__t3" (Core.Expr.var "i" (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "i" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t16" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t16" (Core.CTy.int Core.IntKind.i32))]))
                      (Core.Stmt.seq
                        (Core.Stmt.call (some "__t17") (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (704 : Int))])
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t18") (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "parse_glob"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.ptr (Core.CTy.int Core.IntKind.i64))] false) [(Core.Expr.strLit [(104 : UInt8), (116 : UInt8), (116 : UInt8), (112 : UInt8), (58 : UInt8), (47 : UInt8), (47 : UInt8), (104 : UInt8), (47 : UInt8), (123 : UInt8), (97 : UInt8), (44 : UInt8), (98 : UInt8)]), (Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.addrOfLocal "total" (Core.CTy.int Core.IntKind.i64))])
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t18" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.seq
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t19" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t19" (Core.CTy.int Core.IntKind.i32))]))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (30 : Int)))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t20" (Core.Expr.addrOfLocal "nparts" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "27_curl_cli_tool2155_urlglob_and_test1234_1236.c", "free_parts"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "GlobPart")), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.addrOfLocal "parts" (Core.CTy.array (Core.CTy.structTy "GlobPart") 8)), (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.i32))]))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_27_curl_cli_tool2155_urlglob_and_test1234_1236
