import Core

/-!
# Auto-translated Core-IR unit: `22_cerberus_fnptr_deref_void_cast_and_global_clit.c` (`Tests.SemDiff.C_22_cerberus_fnptr_deref_void_cast_and_global_clit`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_22_cerberus_fnptr_deref_void_cast_and_global_clit

open Core

def tu : Core.TranslationUnit where
  tuId := "22_cerberus_fnptr_deref_void_cast_and_global_clit.c"
  cFile := "22_cerberus_fnptr_deref_void_cast_and_global_clit.c"
  includes := []
  tags := [
    { tag := "__anon_19_3", isUnion := false, size := 12, align := 4, fields := [{ name := "xs", offset := 0, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 3), bitOffset? := none }] },
    { tag := "t1", isUnion := false, size := 8, align := 4, fields := [{ name := "x", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "y", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] },
    { tag := "t2", isUnion := false, size := 8, align := 8, fields := [{ name := "a", offset := 0, ty := (Core.CTy.ptr (Core.CTy.structTy "t1")), bitOffset? := none }] },
    { tag := "t3", isUnion := false, size := 16, align := 8, fields := [{ name := "u", offset := 0, ty := (Core.CTy.ptr (Core.CTy.structTy "t1")), bitOffset? := none }, { name := "v", offset := 8, ty := (Core.CTy.ptr (Core.CTy.structTy "t2")), bitOffset? := none }] },
    { tag := "u2", isUnion := true, size := 4, align := 4, fields := [{ name := "a", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "b", offset := 0, ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i8) 4), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "__glit_g_clit_0"⟩, ty := (Core.CTy.structTy "t1"), isConst := false, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (100 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (20 : Int))) Core.GlobalInit.nil)) },
    { sym := ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "__glit_g_clit_1"⟩, ty := (Core.CTy.structTy "t1"), isConst := false, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (4 : Int))) Core.GlobalInit.nil)) },
    { sym := ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "__glit_g_clit_2"⟩, ty := (Core.CTy.structTy "t2"), isConst := false, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "__glit_g_clit_1"⟩ (Core.CTy.structTy "t1"))) Core.GlobalInit.nil) },
    { sym := ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "g_clit"⟩, ty := (Core.CTy.structTy "t3"), isConst := false, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "__glit_g_clit_0"⟩ (Core.CTy.structTy "t1"))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "__glit_g_clit_2"⟩ (Core.CTy.structTy "t2"))) Core.GlobalInit.nil)) }
  ]
  extProtos := [
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "add1"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("n", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "n" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "f", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "vp", ty := (Core.CTy.ptr Core.CTy.void), isAddressTaken := false }, { name := "f2", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "local_arr", ty := (Core.CTy.array (Core.CTy.structTy "__anon_19_3") 4), isAddressTaken := true }, { name := "s1", ty := (Core.CTy.structTy "t1"), isAddressTaken := true }, { name := "s2", ty := (Core.CTy.structTy "t1"), isAddressTaken := true }, { name := "ua", ty := (Core.CTy.unionTy "u2"), isAddressTaken := true }, { name := "ub", ty := (Core.CTy.unionTy "u2"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.ptr (Core.CTy.structTy "t1")), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.ptr (Core.CTy.structTy "t1")), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.ptr (Core.CTy.structTy "t2")), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.ptr (Core.CTy.structTy "t1")), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.structTy "t2")), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.ptr (Core.CTy.structTy "t1")), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "f" (Core.Expr.addrOfFn ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "add1"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "vp" (Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.var "f" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "f2" (Core.Expr.cast (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.var "vp" (Core.CTy.ptr Core.CTy.void))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "s1" (Core.CTy.structTy "t1"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "s1" (Core.CTy.structTy "t1")) "t1" "x") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)))
                    (Core.Stmt.seq
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "s1" (Core.CTy.structTy "t1")) "t1" "y") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (20 : Int)))
                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "s2" (Core.CTy.structTy "t1"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))]))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "ua" (Core.CTy.unionTy "u2")) "u2" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (77 : Int)))
                      (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "ub" (Core.CTy.unionTy "u2")) "u2" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
                    (Core.Stmt.seq
                      (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "s2" (Core.CTy.structTy "t1"))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "s1" (Core.CTy.structTy "t1"))), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                      (Core.Stmt.seq
                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "ua" (Core.CTy.unionTy "u2"))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "ub" (Core.CTy.unionTy "u2"))), (Core.Expr.intLit Core.IntKind.u64 (4 : Int))])
                        (Core.Stmt.seq
                          (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.eq (Core.Expr.intLit Core.IntKind.i32 (-1 : Int)) (Core.Expr.unary Core.UnOp.neg (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32))
                            (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (1 : Int))))
                            Core.Stmt.skip)
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.call (some "__t2") (Core.Expr.var "f2" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.intLit Core.IntKind.i32 (41 : Int))])
                              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (42 : Int)) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (2 : Int))))
                                Core.Stmt.skip))
                            (Core.Stmt.seq
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "g_clit"⟩ (Core.CTy.structTy "t3")) "t3" "u") (Core.CTy.ptr (Core.CTy.structTy "t1")))
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.var "__t3" (Core.CTy.ptr (Core.CTy.structTy "t1"))) "t1" "x") (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t5" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "g_clit"⟩ (Core.CTy.structTy "t3")) "t3" "u") (Core.CTy.ptr (Core.CTy.structTy "t1")))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.var "__t5" (Core.CTy.ptr (Core.CTy.structTy "t1"))) "t1" "y") (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.seq
                                        (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "g_clit"⟩ (Core.CTy.structTy "t3")) "t3" "v") (Core.CTy.ptr (Core.CTy.structTy "t2")))
                                        (Core.Stmt.seq
                                          (Core.Stmt.load "__t8" (Core.Expr.fieldAddr (Core.Expr.var "__t7" (Core.CTy.ptr (Core.CTy.structTy "t2"))) "t2" "a") (Core.CTy.ptr (Core.CTy.structTy "t1")))
                                          (Core.Stmt.seq
                                            (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.var "__t8" (Core.CTy.ptr (Core.CTy.structTy "t1"))) "t1" "x") (Core.CTy.int Core.IntKind.i32))
                                            (Core.Stmt.seq
                                              (Core.Stmt.load "__t10" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "22_cerberus_fnptr_deref_void_cast_and_global_clit.c", "g_clit"⟩ (Core.CTy.structTy "t3")) "t3" "v") (Core.CTy.ptr (Core.CTy.structTy "t2")))
                                              (Core.Stmt.seq
                                                (Core.Stmt.load "__t11" (Core.Expr.fieldAddr (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.structTy "t2"))) "t2" "a") (Core.CTy.ptr (Core.CTy.structTy "t1")))
                                                (Core.Stmt.seq
                                                  (Core.Stmt.load "__t12" (Core.Expr.fieldAddr (Core.Expr.var "__t11" (Core.CTy.ptr (Core.CTy.structTy "t1"))) "t1" "y") (Core.CTy.int Core.IntKind.i32))
                                                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t9" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (127 : Int)) (Core.CTy.int Core.IntKind.i32))
                                                    (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (3 : Int))))
                                                    Core.Stmt.skip)))))))))))
                              (Core.Stmt.seq
                                (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.ptrDiff (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "local_arr" (Core.CTy.array (Core.CTy.structTy "__anon_19_3") 4)) (Core.CTy.structTy "__anon_19_3") (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "local_arr" (Core.CTy.array (Core.CTy.structTy "__anon_19_3") 4)) (Core.CTy.structTy "__anon_19_3") (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.structTy "__anon_19_3")) (Core.Expr.cast (Core.CTy.int Core.IntKind.i64) (Core.Expr.intLit Core.IntKind.i32 (2 : Int))) (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (4 : Int))))
                                  Core.Stmt.skip)
                                (Core.Stmt.seq
                                  (Core.Stmt.load "__t13" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "s2" (Core.CTy.structTy "t1")) "t1" "x") (Core.CTy.int Core.IntKind.i32))
                                  (Core.Stmt.seq
                                    (Core.Stmt.load "__t14" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "s2" (Core.CTy.structTy "t1")) "t1" "y") (Core.CTy.int Core.IntKind.i32))
                                    (Core.Stmt.seq
                                      (Core.Stmt.load "__t15" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "ua" (Core.CTy.unionTy "u2")) "u2" "a") (Core.CTy.int Core.IntKind.i32))
                                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t13" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t14" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t15" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (107 : Int)) (Core.CTy.int Core.IntKind.i32))
                                        (Core.Stmt.returnStmt (some (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                                        Core.Stmt.skip))))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_22_cerberus_fnptr_deref_void_cast_and_global_clit
