import Core

/-!
# Auto-translated Core-IR unit: `09_local_initlist_compound_lit.c` (`Tests.SemDiff.C_09_local_initlist_compound_lit`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_09_local_initlist_compound_lit

open Core

def tu : Core.TranslationUnit where
  tuId := "09_local_initlist_compound_lit.c"
  cFile := "09_local_initlist_compound_lit.c"
  includes := ["<stddef.h>"]
  tags := [
    { tag := "s_pair", isUnion := false, size := 8, align := 4, fields := [{ name := "a", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "b", offset := 4, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] },
    { tag := "s_uwrap", isUnion := false, size := 16, align := 8, fields := [{ name := "u", offset := 0, ty := (Core.CTy.unionTy "s_uwrap__anon_9_3"), bitOffset? := none }, { name := "tag", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] },
    { tag := "s_uwrap__anon_9_3", isUnion := true, size := 8, align := 8, fields := [{ name := "d", offset := 0, ty := (Core.CTy.flt Core.FloatKind.f64), bitOffset? := none }, { name := "i", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := [
    { sym := ⟨some "09_local_initlist_compound_lit.c", "g_msg"⟩, ty := (Core.CTy.array (Core.CTy.const_ (Core.CTy.int Core.IntKind.i8)) 6), isConst := false, init? := some (Core.GlobalInit.expr (Core.Expr.strLit [(104 : UInt8), (101 : UInt8), (108 : UInt8), (108 : UInt8), (111 : UInt8)])) },
    { sym := ⟨some "09_local_initlist_compound_lit.c", "g_uwrap"⟩, ty := (Core.CTy.const_ (Core.CTy.structTy "s_uwrap")), isConst := true, init? := some (Core.GlobalInit.cons (Core.GlobalInit.unionField "d" (Core.GlobalInit.expr (Core.Expr.cast (Core.CTy.flt Core.FloatKind.f64) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))))) (Core.GlobalInit.cons (Core.GlobalInit.expr (Core.Expr.intLit Core.IntKind.i32 (7 : Int))) Core.GlobalInit.nil)) }
  ]
  extProtos := [
    { sym := ⟨none, "memcpy"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)], variadic := false },
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "arr", ty := (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4), isAddressTaken := true }, { name := "p", ty := (Core.CTy.structTy "s_pair"), isAddressTaken := true }, { name := "q", ty := (Core.CTy.structTy "s_pair"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.structTy "s_pair"), isAddressTaken := true }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "diff", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "len1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "len2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (16 : Int))])
            (Core.Stmt.store (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i64 (0 : Int))) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (10 : Int))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "p" (Core.CTy.structTy "s_pair"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
              (Core.Stmt.seq
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "p" (Core.CTy.structTy "s_pair")) "s_pair" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "p" (Core.CTy.structTy "s_pair")) "s_pair" "b") (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (10 : Int)))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "__t0" (Core.CTy.structTy "s_pair"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                (Core.Stmt.seq
                  (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "p" (Core.CTy.structTy "s_pair")) "s_pair" "a") (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.seq
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "__t0" (Core.CTy.structTy "s_pair")) "s_pair" "a") (Core.CTy.int Core.IntKind.i32) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t2" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "p" (Core.CTy.structTy "s_pair")) "s_pair" "b") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "__t0" (Core.CTy.structTy "s_pair")) "s_pair" "b") (Core.CTy.int Core.IntKind.i32) (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)))
                        (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memcpy"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "q" (Core.CTy.structTy "s_pair"))), (Core.Expr.cast (Core.CTy.ptr (Core.CTy.const_ Core.CTy.void)) (Core.Expr.addrOfLocal "__t0" (Core.CTy.structTy "s_pair"))), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))]))))))
              (Core.Stmt.seq
                (Core.Stmt.seq
                  (Core.Stmt.load "__t3" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "q" (Core.CTy.structTy "s_pair")) "s_pair" "b") (Core.CTy.int Core.IntKind.i32))
                  (Core.Stmt.seq
                    (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "q" (Core.CTy.structTy "s_pair")) "s_pair" "a") (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.setLocal "diff" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))))
                (Core.Stmt.seq
                  (Core.Stmt.setLocal "len1" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.binary Core.BinOp.sub (Core.Expr.intLit Core.IntKind.u64 (6 : Int)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))))
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "len2" (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.binary Core.BinOp.sub (Core.Expr.intLit Core.IntKind.u64 (6 : Int)) (Core.Expr.cast (Core.CTy.int Core.IntKind.u64) (Core.Expr.intLit Core.IntKind.i32 (1 : Int))) (Core.CTy.int Core.IntKind.u64))))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t5" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (0 : Int))) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t6" (Core.Expr.ptrAdd (Core.Expr.addrOfLocal "arr" (Core.CTy.array (Core.CTy.int Core.IntKind.i32) 4)) (Core.CTy.int Core.IntKind.i32) (Core.Expr.intLit Core.IntKind.i32 (3 : Int))) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.addrOfGlobal ⟨some "09_local_initlist_compound_lit.c", "g_uwrap"⟩ (Core.CTy.const_ (Core.CTy.structTy "s_uwrap"))) "s_uwrap" "tag") (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32)))
                          (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "diff" (Core.CTy.int Core.IntKind.u32))) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "len1" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "len2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t7" (Core.CTy.const_ (Core.CTy.int Core.IntKind.i32))) (Core.CTy.int Core.IntKind.i32)))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_09_local_initlist_compound_lit
