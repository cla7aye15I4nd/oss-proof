import Core

/-!
# Auto-translated Core-IR unit: `10_global_init_and_local_static.c` (`Tests.SemDiff.C_10_global_init_and_local_static`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_10_global_init_and_local_static

open Core

def tu : Core.TranslationUnit where
  tuId := "10_global_init_and_local_static.c"
  cFile := "10_global_init_and_local_static.c"
  includes := ["<stdint.h>"]
  tags := [
    { tag := "cfg_g", isUnion := false, size := 24, align := 8, fields := [{ name := "a", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := some (0, 3) }, { name := "b", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := some (3, 3) }, { name := "fn", offset := 8, ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), bitOffset? := none }, { name := "label", offset := 16, ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), bitOffset? := none }] },
    { tag := "g_u", isUnion := true, size := 8, align := 8, fields := [{ name := "x", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "y", offset := 0, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "10_global_init_and_local_static.c", "g_target"⟩, ty := (Core.CTy.int Core.IntKind.i32), isConst := false, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (12 : Int))) },
    { sym := ⟨some "10_global_init_and_local_static.c", "g_fwd_ptr"⟩, ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isConst := false, init? := some (Core.GlobalInit.expr (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_target"⟩ (Core.CTy.int Core.IntKind.i32))) },
    { sym := ⟨some "10_global_init_and_local_static.c", "g_arr"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) 4), isConst := true, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (4 : Int))) Core.GlobalInit.nil)) },
    { sym := ⟨some "10_global_init_and_local_static.c", "g_cfg"⟩, ty := (Core.CTy.const_ (Core.CTy.structTy "cfg_g")), isConst := true, init? := some (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.u32 (5 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (-2 : Int))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.addrOfFn ⟨some "10_global_init_and_local_static.c", "helper_val"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.strLit [(111 : UInt8), (107 : UInt8)])) Core.GlobalInit.nil)))) },
    { sym := ⟨some "10_global_init_and_local_static.c", "g_un"⟩, ty := (Core.CTy.const_ (Core.CTy.unionTy "g_u")), isConst := true, init? := some (Core.GlobalInit.unionField "x" (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (9 : Int)))) },
    { sym := ⟨some "10_global_init_and_local_static.c", "__static_next_count_counter_0"⟩, ty := (Core.CTy.int Core.IntKind.i32), isConst := false, init? := some (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (10 : Int))) }
  ]
  extProtos := []
  constAsserts := []
  fns := [
    {
      sym := ⟨some "10_global_init_and_local_static.c", "helper_val"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("x", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "x" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨some "10_global_init_and_local_static.c", "next_count"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.load "__t0" (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "__static_next_count_counter_0"⟩ (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t1" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
              (Core.Stmt.store (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "__static_next_count_counter_0"⟩ (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)))))
          (Core.Stmt.seq
            (Core.Stmt.load "__t2" (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "__static_next_count_counter_0"⟩ (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))
            (Core.Stmt.returnStmt (some (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "c1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "c2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "fv", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "s", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t8", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t9", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t10", ty := (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)), isAddressTaken := false }, { name := "__t11", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t12", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t13", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t14", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t15", ty := (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))), isAddressTaken := false }, { name := "__t16", ty := (Core.CTy.int Core.IntKind.i8), isAddressTaken := false }, { name := "__t17", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call (some "__t0") (Core.Expr.addrOfFn ⟨some "10_global_init_and_local_static.c", "next_count"⟩ (Core.CTy.int Core.IntKind.i32) [] false) [])
            (Core.Stmt.setLocal "c1" (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call (some "__t1") (Core.Expr.addrOfFn ⟨some "10_global_init_and_local_static.c", "next_count"⟩ (Core.CTy.int Core.IntKind.i32) [] false) [])
              (Core.Stmt.setLocal "c2" (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_cfg"⟩ (Core.CTy.const_ (Core.CTy.structTy "cfg_g"))) "cfg_g" "fn") (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false)))
                (Core.Stmt.seq
                  (Core.Stmt.call (some "__t3") (Core.Expr.var "__t2" (Core.CTy.const_ (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32)] false))) [(Core.Expr.intLit Core.IntKind.i32 (3 : Int))])
                  (Core.Stmt.setLocal "fv" (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.loadBitfield "__t4" (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_cfg"⟩ (Core.CTy.const_ (Core.CTy.structTy "cfg_g"))) "cfg_g" "a")
                  (Core.Stmt.seq
                    (Core.Stmt.loadBitfield "__t5" (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_cfg"⟩ (Core.CTy.const_ (Core.CTy.structTy "cfg_g"))) "cfg_g" "b")
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t6" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_arr"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t7" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_arr"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t8" (Core.Expr.ptrAdd (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_arr"⟩ (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) 4)) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t9" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_un"⟩ (Core.CTy.const_ (Core.CTy.unionTy "g_u"))) "g_u" "x") (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t10" (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_fwd_ptr"⟩ (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32)))
                              (Core.Stmt.seq
                                (Core.Stmt.load "__t11" (Core.Expr.var "__t10" (Core.CTy.ptr (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32))
                                (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "c1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "c2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "fv" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t4" (Core.CTy.const_ (Core.CTy.int Core.IntKind.u32)))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t5" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t6" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t8" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t9" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t11" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))))))))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t13" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_cfg"⟩ (Core.CTy.const_ (Core.CTy.structTy "cfg_g"))) "cfg_g" "label") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t14" (Core.Expr.ptrAdd (Core.Expr.var "__t13" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                      (Core.Stmt.seq
                        (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t14" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (111 : Int)) (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.load "__t15" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "10_global_init_and_local_static.c", "g_cfg"⟩ (Core.CTy.const_ (Core.CTy.structTy "cfg_g"))) "cfg_g" "label") (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))))
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t16" (Core.Expr.ptrAdd (Core.Expr.var "__t15" (Core.CTy.const_ (Core.CTy.ptr (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8))))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))
                              (Core.Stmt.setLocal "__t12" (Core.Expr.unary Core.UnOp.logNot (Core.Expr.unary Core.UnOp.logNot (Core.Expr.binary Core.BinOp.eq (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t16" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)))) (Core.Expr.intLit Core.IntKind.i32 (107 : Int)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                          (Core.Stmt.setLocal "__t12" (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))
                        (Core.Stmt.ifElse (Core.Expr.var "__t12" (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.seq
                            (Core.Stmt.setLocal "s" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)))
                            (Core.Stmt.setLocal "__t17" (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32))))
                          Core.Stmt.skip))))
                  (Core.Stmt.returnStmt (some (Core.Expr.var "s" (Core.CTy.int Core.IntKind.i32)))))))))
    }
  ]

end Tests.SemDiff.C_10_global_init_and_local_static
