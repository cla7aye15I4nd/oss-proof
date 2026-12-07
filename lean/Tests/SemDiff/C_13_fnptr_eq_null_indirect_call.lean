import Core

/-!
# Auto-translated Core-IR unit: `13_fnptr_eq_null_indirect_call.c` (`Tests.SemDiff.C_13_fnptr_eq_null_indirect_call`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_13_fnptr_eq_null_indirect_call

open Core

def tu : Core.TranslationUnit where
  tuId := "13_fnptr_eq_null_indirect_call.c"
  cFile := "13_fnptr_eq_null_indirect_call.c"
  includes := ["<stddef.h>"]
  tags := [
    { tag := "ops", isUnion := false, size := 8, align := 8, fields := [{ name := "f", offset := 0, ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false), bitOffset? := none }] }
  ]
  globals := []
  extProtos := [
    { sym := ⟨none, "memset"⟩, retTy := (Core.CTy.ptr Core.CTy.void), params := [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)], variadic := false }
  ]
  constAsserts := []
  fns := [
    {
      sym := ⟨some "13_fnptr_eq_null_indirect_call.c", "add_fn"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("a", (Core.CTy.int Core.IntKind.i32)), ("b", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "b" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨some "13_fnptr_eq_null_indirect_call.c", "sub_fn"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := [("a", (Core.CTy.int Core.IntKind.i32)), ("b", (Core.CTy.int Core.IntKind.i32))]
      variadic := false
      locals := []
      body := (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.sub (Core.Expr.var "a" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "b" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
    },
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "p", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "r", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "o", ty := (Core.CTy.structTy "ops"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.setLocal "p" (Core.Expr.nullPtr Core.CTy.void))
          (Core.Stmt.seq
            (Core.Stmt.setLocal "r" (Core.Expr.intLit Core.IntKind.i32 (0 : Int)))
            (Core.Stmt.seq
              (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "p" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.cast (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.nullPtr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
                (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (1 : Int)) (Core.CTy.int Core.IntKind.i32)))
                Core.Stmt.skip)
              (Core.Stmt.seq
                (Core.Stmt.setLocal "p" (Core.Expr.addrOfFn ⟨some "13_fnptr_eq_null_indirect_call.c", "add_fn"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false))
                (Core.Stmt.seq
                  (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "p" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.cast (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.nullPtr Core.CTy.void)) (Core.CTy.int Core.IntKind.i32))
                    (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (2 : Int)) (Core.CTy.int Core.IntKind.i32)))
                    Core.Stmt.skip)
                  (Core.Stmt.seq
                    (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.eq (Core.Expr.var "p" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.addrOfFn ⟨some "13_fnptr_eq_null_indirect_call.c", "add_fn"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (4 : Int)) (Core.CTy.int Core.IntKind.i32)))
                      Core.Stmt.skip)
                    (Core.Stmt.seq
                      (Core.Stmt.ifElse (Core.Expr.binary Core.BinOp.ne (Core.Expr.var "p" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) (Core.Expr.addrOfFn ⟨some "13_fnptr_eq_null_indirect_call.c", "sub_fn"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.intLit Core.IntKind.i32 (8 : Int)) (Core.CTy.int Core.IntKind.i32)))
                        Core.Stmt.skip)
                      (Core.Stmt.seq
                        (Core.Stmt.seq
                          (Core.Stmt.call none (Core.Expr.addrOfFn ⟨none, "memset"⟩ (Core.CTy.ptr Core.CTy.void) [(Core.CTy.ptr Core.CTy.void), (Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.u64)] false) [(Core.Expr.cast (Core.CTy.ptr Core.CTy.void) (Core.Expr.addrOfLocal "o" (Core.CTy.structTy "ops"))), (Core.Expr.intLit Core.IntKind.i32 (0 : Int)), (Core.Expr.intLit Core.IntKind.u64 (8 : Int))])
                          (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "o" (Core.CTy.structTy "ops")) "ops" "f") (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false) (Core.Expr.addrOfFn ⟨some "13_fnptr_eq_null_indirect_call.c", "sub_fn"⟩ (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)))
                        (Core.Stmt.seq
                          (Core.Stmt.seq
                            (Core.Stmt.call (some "__t0") (Core.Expr.var "p" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.intLit Core.IntKind.i32 (10 : Int)), (Core.Expr.intLit Core.IntKind.i32 (7 : Int))])
                            (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32))))
                          (Core.Stmt.seq
                            (Core.Stmt.seq
                              (Core.Stmt.load "__t1" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "o" (Core.CTy.structTy "ops")) "ops" "f") (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false))
                              (Core.Stmt.seq
                                (Core.Stmt.call (some "__t2") (Core.Expr.var "__t1" (Core.CTy.fnPtr (Core.CTy.int Core.IntKind.i32) [(Core.CTy.int Core.IntKind.i32), (Core.CTy.int Core.IntKind.i32)] false)) [(Core.Expr.intLit Core.IntKind.i32 (20 : Int)), (Core.Expr.intLit Core.IntKind.i32 (6 : Int))])
                                (Core.Stmt.setLocal "r" (Core.Expr.binary Core.BinOp.add (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)))))
                            (Core.Stmt.returnStmt (some (Core.Expr.var "r" (Core.CTy.int Core.IntKind.i32))))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_13_fnptr_eq_null_indirect_call
