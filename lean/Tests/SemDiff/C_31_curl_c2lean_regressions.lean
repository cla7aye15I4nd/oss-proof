import Core

/-!
# Auto-translated Core-IR unit: `31_curl_c2lean_regressions.c` (`Tests.SemDiff.C_31_curl_c2lean_regressions`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_31_curl_c2lean_regressions

open Core

def tu : Core.TranslationUnit where
  tuId := "31_curl_c2lean_regressions.c"
  cFile := "31_curl_c2lean_regressions.c"
  includes := ["<stddef.h>", "<stdint.h>"]
  tags := [
    { tag := "Cursor", isUnion := false, size := 8, align := 8, fields := [{ name := "ptr", offset := 0, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := [("RC_DONE", (2 : Int)), ("RC_ERR", (1 : Int)), ("RC_OK", (0 : Int)), ("S_NEG", (-1 : Int))]
  fns := [
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "inc1"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "inc2"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "apply_cb"⟩
      retTy := Core.CTy.void
      params := [("out", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))), ("x", (Core.CTy.int Core.IntKind.i32)), ("cb", (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.int Core.IntKind.i32)] false))]
      variadic := false
      locals := []
      body := (Core.Stmt.call none (Core.Expr.var "cb" (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))), (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32))])
    },
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "store_double"⟩
      retTy := Core.CTy.void
      params := [("out", (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))), ("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "__t0" (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)))
          (Core.Stmt.store (Core.Expr.var "out" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "local_td_a"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "f", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "f" (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "inc1"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.var "f" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32))])
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))))))
    },
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "local_td_b"⟩
      retTy := (Core.CTy.int Core.IntKind.u32)
      params := [("x", (Core.CTy.int Core.IntKind.i32)), ("y", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := [{ name := "f", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "f" (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "internal_add"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false))
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.var "f" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.var "y" (Core.CTy.int Core.IntKind.i32))])
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "y" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (2 : Int)))
                (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
              (Core.Stmt.returnStmt (some (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))))))
    },
    {
      sym := ⟨some "31_curl_c2lean_regressions.c", "internal_add"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("a", (Core.CTy.int Core.IntKind.i32)), ("b", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "b" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "op", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "doubled", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := true }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "tbl", ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) 2), isAddressTaken := true }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "sc", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "sc_wide", ty := (Core.CTy.int Core.IntKind.i64), isAddressTaken := false }, { name := "df", ty := (Core.CTy.flt Core.FloatKind.f64), isAddressTaken := false }, { name := "buf", ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8), isAddressTaken := true }, { name := "cur", ty := (Core.CTy.structTy "Cursor"), isAddressTaken := true }, { name := "step", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "back", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "q", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t18", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "op" (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "inc2"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t0") (Core.Expr.var "op" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.intLit Core.IntKind.i32 (5 : Int))])
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (7 : Int)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                Core.Stmt.skip))
            (Core.Stmt.seq
              (Core.Stmt.store (Core.Expr.addrOfLocal "doubled" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
              (Core.Stmt.seq
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "apply_cb"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.int Core.IntKind.i32), (Core.CTy.fnPtr Core.CTy.void [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.int Core.IntKind.i32)] false)] false) [(Core.Expr.addrOfLocal "doubled" (Core.CTy.int Core.IntKind.i32)), (Core.Expr.intLit Core.IntKind.i32 (9 : Int)), (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "store_double"⟩ Core.CTy.void [(Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), (Core.CTy.int Core.IntKind.i32)] false)])
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t1" (Core.Expr.addrOfLocal "doubled" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (18 : Int)) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                      Core.Stmt.skip))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "tbl" (Core.CTy.array (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) 2)) (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "inc1"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))
                      (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "tbl" (Core.CTy.array (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) 2)) (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "inc2"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)))
                    (Core.Stmt.seq
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t3" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "tbl" (Core.CTy.array (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) 2)) (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)))
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t4") (Core.Expr.var "__t3" (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))) [(Core.Expr.intLit Core.IntKind.i32 (10 : Int))])
                          (Core.Stmt.seq
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (11 : Int)) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (1 : Int)))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t5" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "tbl" (Core.CTy.array (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) 2)) (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)))
                                (Core.Stmt.seq
                                  (Core.Stmt.call (some "__t6") (Core.Expr.var "__t5" (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))) [(Core.Expr.intLit Core.IntKind.i32 (10 : Int))])
                                  (Core.Stmt.setLocal "__t2" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (12 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                            (Core.Stmt.ifElse (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                              Core.Stmt.skip))))
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call (some "__t7") (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "local_td_a"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (4 : Int))])
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                            Core.Stmt.skip))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t8") (Core.Expr.addrOfFn ⟨some "31_curl_c2lean_regressions.c", "local_td_b"⟩ (Core.CTy.int Core.IntKind.u32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) [(Core.Expr.intLit Core.IntKind.i32 (3 : Int)), (Core.Expr.intLit Core.IntKind.i32 (4 : Int))])
                            (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t8" (Core.CTy.int Core.IntKind.u32))) (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32))
                              (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                              Core.Stmt.skip))
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "sc" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (-1 : Int))))
                            (Core.Stmt.seq
                              (Core.Stmt.setLocal "sc_wide" (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "sc" (Core.CTy.int Core.IntKind.i32))))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "sc_wide" (Core.CTy.int Core.IntKind.i64)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i64 (1 : Int)) (Core.CTy.int Core.IntKind.i64)) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (9 : Int))))
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.setLocal "df" (Core.Expr.fltLit Core.FloatKind.f64 (4612811918334230528 : UInt64)))
                                  (Core.Stmt.seq
                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.binary Core.BinOp.mul (Core.Expr.var "df" (Core.CTy.flt Core.FloatKind.f64)) (Core.Expr.fltLit Core.FloatKind.f64 (4611686018427387904 : UInt64)) (Core.CTy.flt Core.FloatKind.f64))) (Core.Expr.intLit Core.IntKind.i32 (5 : Int)) (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
                                      Core.Stmt.skip)
                                    (Core.Stmt.seq
                                      (Core.Stmt.seq
                                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                                        (Core.Stmt.seq
                                          (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (97 : Int))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (1 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (98 : Int))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (2 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (99 : Int))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (3 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (100 : Int))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (4 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (101 : Int))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (5 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (102 : Int))))
                                                    (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i64 (6 : Int))) (Core.CTy.int Core.IntKind.i8) (Core.Expr.cast (Core.CTy.int Core.IntKind.i8) (Core.Expr.intLit Core.IntKind.i32 (103 : Int)))))))))))
                                      (Core.Stmt.seq
                                        (Core.Stmt.seq
                                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.addrOfLocal "buf" (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 8))))
                                        (Core.Stmt.seq
                                          (Core.Stmt.setLocal "step" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                                          (Core.Stmt.seq
                                            (Core.Stmt.setLocal "back" (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                            (Core.Stmt.seq
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.setLocal "__t10" (Core.Expr.ptrAdd (Core.Expr.var "__t9" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.var "step" (Core.CTy.int Core.IntKind.u64))))
                                                  (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))
                                              (Core.Stmt.seq
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t11" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t12" (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t12" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (102 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                      (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (6 : Int))))
                                                      Core.Stmt.skip)))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.load "__t13" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.setLocal "__t14" (Core.Expr.ptrAdd (Core.Expr.var "__t13" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "back" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i64))))
                                                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))) (Core.Expr.var "__t14" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))))
                                                  (Core.Stmt.seq
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.load "__t15" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.load "__t16" (Core.Expr.var "__t15" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t16" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (100 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                          (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (7 : Int))))
                                                          Core.Stmt.skip)))
                                                    (Core.Stmt.seq
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.load "__t17" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "cur" (Core.CTy.structTy "Cursor")) "Cursor" "ptr") (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))
                                                        (Core.Stmt.setLocal "q" (Core.Expr.ptrAdd (Core.Expr.var "__t17" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.var "back" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i64)))))
                                                      (Core.Stmt.seq
                                                        (Core.Stmt.seq
                                                          (Core.Stmt.load "__t18" (Core.Expr.var "q" (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                                                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t18" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (98 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (8 : Int))))
                                                            Core.Stmt.skip))
                                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (42 : Int))))))))))))))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_31_curl_c2lean_regressions
