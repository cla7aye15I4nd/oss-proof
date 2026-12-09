import Core

/-!
# Auto-translated Core-IR unit: `curlx/dynbuf.c` (`Curl.Code.CurlxDynbuf`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Code.CurlxDynbuf

open Core

def tu : Core.TranslationUnit where
  tuId := "curlx/dynbuf.c"
  cFile := "curlx/dynbuf.c"
  includes := ["\"curl_setup.h\"", "\"curlx/dynbuf.h\"", "\"curl_printf.h\""]
  tags := [
    { tag := "dynbuf", isUnion := false, size := 32, align := 8, fields := [{ name := "bufr", offset := 0, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), bitOffset? := none }, { name := "leng", offset := 8, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "allc", offset := 16, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }, { name := "toobig", offset := 24, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "__builtin_va_end"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))], variadic := false },
    { sym := ⟨none, "__builtin_va_start"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))], variadic := true },
    { sym := ⟨none, "curlx_dyn_free"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.structTy "dynbuf"))], variadic := false },
    { sym := ⟨none, "curlx_dyn_reset"⟩, retTy := Core.CTy.void, params := [(Core.CTy.ptr (Core.CTy.structTy "dynbuf"))], variadic := false },
    { sym := ⟨none, "curlx_dyn_vaddf"⟩, retTy := (Core.CTy.int Core.IntKind.u32), params := [(Core.CTy.ptr (Core.CTy.structTy "dynbuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))], variadic := false },
    { sym := ⟨none, "curlx_dyn_vprintf"⟩, retTy := (Core.CTy.int Core.IntKind.i32), params := [(Core.CTy.ptr (Core.CTy.structTy "dynbuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))], variadic := false },
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memmove"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "strlen"⟩, retTy := (Core.CTy.int Core.IntKind.u64), params := [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))], variadic := false }
  ]
  constAsserts := [("CURLE_BAD_FUNCTION_ARGUMENT", (43 : Int)), ("CURLE_OK", (0 : Int)), ("CURLE_OUT_OF_MEMORY", (27 : Int)), ("CURLE_TOO_LARGE", (100 : Int))]
  fns := [
    {
      sym := ⟨none, "curlx_dyn_init"⟩
      retTy := Core.CTy.void
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("toobig", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t0" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t1" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u64))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "allc") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u64))))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t3" (Core.Expr.var "toobig" (Core.CTy.int Core.IntKind.u64)))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "toobig") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_free"⟩
      retTy := Core.CTy.void
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t0" (Core.Expr.addrOfGlobal ⟨none, "Curl_cfree"⟩ (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false)) (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                        (Core.Stmt.call none (Core.Expr.var "__t0" (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr Core.CTy.void)] false)) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))])))
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t2" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip)))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t3" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                (Core.Stmt.seq
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "allc") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64)))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t4" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u64)))))))))
    },
    {
      sym := ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("mem", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8)))), ("len", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "idx", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "a", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "fit", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t19", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t20", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t21", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t22", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t23", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
            (Core.Stmt.setLocal "idx" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "allc") (Core.CTy.int Core.IntKind.u64))
              (Core.Stmt.setLocal "a" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u64))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "fit" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "idx" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64)))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                      Core.Stmt.breakStmt
                      Core.Stmt.skip))
                  (Core.Stmt.seq
                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                        Core.Stmt.breakStmt
                        Core.Stmt.skip))
                    (Core.Stmt.seq
                      (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                          Core.Stmt.breakStmt
                          Core.Stmt.skip))
                      (Core.Stmt.seq
                        (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                          (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                            Core.Stmt.breakStmt
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                              Core.Stmt.breakStmt
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "toobig") (Core.CTy.int Core.IntKind.u64))
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "fit" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.seq
                                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "curlx_dyn_free"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "dynbuf"))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf")))])
                                  (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (100 : Int))))))
                                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.seq
                                    (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                                      (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        Core.Stmt.breakStmt
                                        Core.Stmt.skip))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "toobig") (Core.CTy.int Core.IntKind.u64))
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (32 : Int))) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "toobig") (Core.CTy.int Core.IntKind.u64))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "a" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u64)))
                                            (Core.Stmt.setLocal "__t5" (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)))))
                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "fit" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (32 : Int))) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "a" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (32 : Int))))
                                            (Core.Stmt.setLocal "__t6" (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "a" (Core.Expr.var "fit" (Core.CTy.int Core.IntKind.u64)))
                                            (Core.Stmt.setLocal "__t7" (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64))))))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.whileLoop (Core.Expr.binary Core.BinOp.lt (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "fit" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.seq
                                        (Core.Stmt.setLocal "a" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.u64)))
                                        (Core.Stmt.setLocal "__t8" (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)))))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "toobig") (Core.CTy.int Core.IntKind.u64))
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "toobig") (Core.CTy.int Core.IntKind.u64))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "a" (Core.Expr.var "__t10" (Core.CTy.int Core.IntKind.u64)))
                                            (Core.Stmt.setLocal "__t11" (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)))))
                                        Core.Stmt.skip))))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "allc") (Core.CTy.int Core.IntKind.u64))
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.scope [{ name := "p", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }]
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t13" (Core.Expr.addrOfGlobal ⟨none, "Curl_crealloc"⟩ (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false)) (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t14" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                          (Core.Stmt.seq
                                            (Core.Stmt.call (some "__t15") (Core.Expr.var "__t13" (Core.CTy.fnPtr (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.u64)] false)) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "__t14" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64))])
                                            (Core.Stmt.setLocal "p" (Core.Expr.var "__t15" (Core.CTy.ptr Core.CTy.void))))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "p" (Core.CTy.ptr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
                                          (Core.Stmt.seq
                                            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "curlx_dyn_free"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "dynbuf"))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf")))])
                                            (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (27 : Int))))))
                                          Core.Stmt.skip)
                                        (Core.Stmt.seq
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t16" (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "p" (Core.CTy.ptr Core.CTy.void))))
                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t16" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "__t17" (Core.Expr.var "a" (Core.CTy.int Core.IntKind.u64)))
                                            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "allc") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t17" (Core.CTy.int Core.IntKind.u64))))))))
                                  Core.Stmt.skip))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t18" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                    (Core.Stmt.call (some "__t19") (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.var "__t18" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "idx" (Core.CTy.int Core.IntKind.u64)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.var "mem" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))))), (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64))]))
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t20" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "idx" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)))
                                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t20" (Core.CTy.int Core.IntKind.u64))))
                                  (Core.Stmt.seq
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t21" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t22" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "__t23" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "__t21" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t22" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t23" (Core.CTy.int Core.IntKind.i8))))))
                                    (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_reset"⟩
      retTy := Core.CTy.void
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf")))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                  (Core.Stmt.ifElse (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                        (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "__t1" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i8)))))
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "__t3" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_tail"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("trail", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "trail" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (43 : Int)))))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "trail" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))
                        (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "trail" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "curlx_dyn_reset"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "dynbuf"))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf")))])
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                                  (Core.Stmt.call (some "__t5") (Core.Expr.addrOfFn ⟨none, "memmove"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.ptrAdd (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.ptrAdd (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "trail" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.u64)))), (Core.Expr.var "trail" (Core.CTy.int Core.IntKind.u64))]))))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.setLocal "__t6" (Core.Expr.var "trail" (Core.CTy.int Core.IntKind.u64)))
                                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.u64))))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                                  (Core.Stmt.seq
                                    (Core.Stmt.setLocal "__t9" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i8)))))))))))))
                (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_addn"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("mem", (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void))), ("len", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.ptr (Core.CTy.structTy "dynbuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))) (Core.Expr.var "mem" (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)))), (Core.Expr.var "len" (Core.CTy.int Core.IntKind.u64))])
                (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u32))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_add"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("str", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := false
      locals := [{ name := "n", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "strlen"⟩ (Core.CTy.int Core.IntKind.u64) [(Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))] false) [(Core.Expr.var "str" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "n" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)))
                      (Core.Stmt.setLocal "__t1" (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64)))))
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t2") (Core.Expr.addrOfFn ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.ptr (Core.CTy.structTy "dynbuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.u8))) (Core.Expr.var "str" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))), (Core.Expr.var "n" (Core.CTy.int Core.IntKind.u64))])
                    (Core.Stmt.returnStmt (some (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u32))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_vaddf"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("fmt", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), ("ap", (Core.CTy.ptr (Core.CTy.structTy "__va_list_tag")))]
      variadic := false
      locals := [{ name := "rc", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "curlx_dyn_vprintf"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.ptr (Core.CTy.structTy "dynbuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), (Core.Expr.var "fmt" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.var "ap" (Core.CTy.ptr (Core.CTy.structTy "__va_list_tag")))])
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "rc" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)))
                      (Core.Stmt.setLocal "__t1" (Core.Expr.var "rc" (Core.CTy.int Core.IntKind.i32)))))
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.var "rc" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "rc" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (100 : Int)))))
                        Core.Stmt.skip))
                    (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (27 : Int)))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_addf"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("fmt", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))]
      variadic := true
      locals := [{ name := "result", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "ap", ty := (Core.CTy.array (Core.CTy.structTy "__va_list_tag") 1), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                  (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                    Core.Stmt.breakStmt
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "__builtin_va_start"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))] true) [(Core.Expr.addrOfLocal "ap" (Core.CTy.array (Core.CTy.structTy "__va_list_tag") 1)), (Core.Expr.var "fmt" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))])
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨none, "curlx_dyn_vaddf"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.ptr (Core.CTy.structTy "dynbuf")), (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), (Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))] false) [(Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), (Core.Expr.var "fmt" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))), (Core.Expr.addrOfLocal "ap" (Core.CTy.array (Core.CTy.structTy "__va_list_tag") 1))])
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "result" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u32)))
                        (Core.Stmt.setLocal "__t1" (Core.Expr.var "result" (Core.CTy.int Core.IntKind.u32)))))
                    (Core.Stmt.seq
                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "__builtin_va_end"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.structTy "__va_list_tag"))] false) [(Core.Expr.addrOfLocal "ap" (Core.CTy.array (Core.CTy.structTy "__va_list_tag") 1))])
                      (Core.Stmt.returnStmt (some (Core.Expr.var "result" (Core.CTy.int Core.IntKind.u32)))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_ptr"⟩
      retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))
      params := [("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "dynbuf"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "dynbuf")))) "dynbuf" "bufr") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_take"⟩
      retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("plen", (Core.CTy.ptr (Core.CTy.int Core.IntKind.u64)))]
      variadic := false
      locals := [{ name := "ptr", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
            (Core.Stmt.setLocal "ptr" (Core.Expr.var "__t0" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t2" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u64)))
                    (Core.Stmt.store (Core.Expr.var "plen" (Core.CTy.ptr (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.u64)))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t3" (Core.Expr.nullPtr (Core.CTy.int Core.IntKind.i8)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.u64))))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.setLocal "__t5" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "allc") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.u64))))
                      (Core.Stmt.returnStmt (some (Core.Expr.var "ptr" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_uptr"⟩
      retTy := (Core.CTy.ptr (Core.CTy.int Core.IntKind.u8))
      params := [("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "dynbuf"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "dynbuf")))) "dynbuf" "bufr") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))))
                (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.ptr (Core.CTy.int Core.IntKind.u8)) (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_len"⟩
      retTy := (Core.CTy.int Core.IntKind.u64)
      params := [("s", (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "dynbuf"))))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.structTy "dynbuf")))) "dynbuf" "leng") (Core.CTy.const_ (Core.CTy.int Core.IntKind.u64)))
                (Core.Stmt.returnStmt (some (Core.Expr.var "__t0" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u64)))))))))
    },
    {
      sym := ⟨none, "curlx_dyn_setlen"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("s", (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))), ("set", (Core.CTy.int Core.IntKind.u64))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
            (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
              Core.Stmt.breakStmt
              Core.Stmt.skip))
          (Core.Stmt.seq
            (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
              (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                Core.Stmt.breakStmt
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.whileLoop (Core.Expr.intLit Core.IntKind.i32 (1 : Int))
                (Core.Stmt.ifElse (Core.Expr.unary Core.UnOp.logNot (Core.Expr.intLit Core.IntKind.i32 (0 : Int)) (Core.CTy.int Core.IntKind.i32))
                  Core.Stmt.breakStmt
                  Core.Stmt.skip))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t0" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.gt (Core.Expr.var "set" (Core.CTy.int Core.IntKind.u64)) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.u64)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (43 : Int)))))
                    Core.Stmt.skip))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t1" (Core.Expr.var "set" (Core.CTy.int Core.IntKind.u64)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.u64))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "bufr") (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.var "s" (Core.CTy.ptr (Core.CTy.structTy "dynbuf"))) "dynbuf" "leng") (Core.CTy.int Core.IntKind.u64))
                        (Core.Stmt.seq
                          (Core.Stmt.setLocal "__t4" (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.var "__t2" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i8))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i8))))))
                    (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))))))))))
    }
  ]

end Curl.Code.CurlxDynbuf
