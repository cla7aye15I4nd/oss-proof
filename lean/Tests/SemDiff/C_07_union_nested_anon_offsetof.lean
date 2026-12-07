import Core

/-!
# Auto-translated Core-IR unit: `07_union_nested_anon_offsetof.c` (`Tests.SemDiff.C_07_union_nested_anon_offsetof`)
Generated mechanically by `oss-proof c2lean --core`.
Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Tests.SemDiff.C_07_union_nested_anon_offsetof

open Core

def tu : Core.TranslationUnit where
  tuId := "07_union_nested_anon_offsetof.c"
  cFile := "07_union_nested_anon_offsetof.c"
  includes := ["<stddef.h>", "<stdint.h>"]
  tags := [
    { tag := "gz_like_state", isUnion := false, size := 16, align := 8, fields := [{ name := "mode", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "lo", offset := 8, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "hi", offset := 12, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }, { name := "full", offset := 8, ty := (Core.CTy.int Core.IntKind.u64), bitOffset? := none }] },
    { tag := "u_pun", isUnion := true, size := 4, align := 4, fields := [{ name := "u", offset := 0, ty := (Core.CTy.int Core.IntKind.u32), bitOffset? := none }, { name := "s", offset := 0, ty := (Core.CTy.int Core.IntKind.i32), bitOffset? := none }] }
  ]
  globals := []
  extProtos := []
  constAsserts := [("__builtin_offsetof(gz_like_state, hi)", (12 : Int))]
  fns := [
    {
      sym := ⟨none, "main"⟩
      retTy := (Core.CTy.int Core.IntKind.i32)
      params := []
      variadic := false
      locals := [{ name := "st", ty := (Core.CTy.structTy "gz_like_state"), isAddressTaken := true }, { name := "__t0", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t1", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t2", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "off_hi", ty := (Core.CTy.int Core.IntKind.u64), isAddressTaken := false }, { name := "p", ty := (Core.CTy.unionTy "u_pun"), isAddressTaken := true }, { name := "__t3", ty := (Core.CTy.int Core.IntKind.u32), isAddressTaken := false }, { name := "v", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t4", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t5", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t6", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }, { name := "__t7", ty := (Core.CTy.int Core.IntKind.i32), isAddressTaken := false }]
      body := (Core.Stmt.seq
          (Core.Stmt.seq
            (Core.Stmt.setLocal "__t0" (Core.Expr.intLit Core.IntKind.i32 (3 : Int)))
            (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "st" (Core.CTy.structTy "gz_like_state")) "gz_like_state" "mode") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t0" (Core.CTy.int Core.IntKind.i32))))
          (Core.Stmt.seq
            (Core.Stmt.seq
              (Core.Stmt.setLocal "__t1" (Core.Expr.intLit Core.IntKind.i32 (11 : Int)))
              (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "st" (Core.CTy.structTy "gz_like_state")) "gz_like_state" "lo") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t1" (Core.CTy.int Core.IntKind.i32))))
            (Core.Stmt.seq
              (Core.Stmt.seq
                (Core.Stmt.setLocal "__t2" (Core.Expr.intLit Core.IntKind.i32 (17 : Int)))
                (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "st" (Core.CTy.structTy "gz_like_state")) "gz_like_state" "hi") (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "__t2" (Core.CTy.int Core.IntKind.i32))))
              (Core.Stmt.seq
                (Core.Stmt.setLocal "off_hi" (Core.Expr.intLit Core.IntKind.u64 (12 : Int)))
                (Core.Stmt.seq
                  (Core.Stmt.seq
                    (Core.Stmt.setLocal "__t3" (Core.Expr.cast (Core.CTy.int Core.IntKind.u32) (Core.Expr.intLit Core.IntKind.i32 (5 : Int))))
                    (Core.Stmt.store (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "p" (Core.CTy.unionTy "u_pun")) "u_pun" "u") (Core.CTy.int Core.IntKind.u32) (Core.Expr.var "__t3" (Core.CTy.int Core.IntKind.u32))))
                  (Core.Stmt.seq
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t4" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "p" (Core.CTy.unionTy "u_pun")) "u_pun" "s") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.setLocal "v" (Core.Expr.var "__t4" (Core.CTy.int Core.IntKind.i32))))
                    (Core.Stmt.seq
                      (Core.Stmt.load "__t5" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "st" (Core.CTy.structTy "gz_like_state")) "gz_like_state" "mode") (Core.CTy.int Core.IntKind.i32))
                      (Core.Stmt.seq
                        (Core.Stmt.load "__t6" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "st" (Core.CTy.structTy "gz_like_state")) "gz_like_state" "lo") (Core.CTy.int Core.IntKind.i32))
                        (Core.Stmt.seq
                          (Core.Stmt.load "__t7" (Core.Expr.fieldAddr (Core.Expr.addrOfLocal "st" (Core.CTy.structTy "gz_like_state")) "gz_like_state" "hi") (Core.CTy.int Core.IntKind.i32))
                          (Core.Stmt.returnStmt (some (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.binary Core.BinOp.add (Core.Expr.var "__t5" (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t6" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "__t7" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.var "v" (Core.CTy.int Core.IntKind.i32)) (Core.CTy.int Core.IntKind.i32)) (Core.Expr.cast (Core.CTy.int Core.IntKind.i32) (Core.Expr.var "off_hi" (Core.CTy.int Core.IntKind.u64))) (Core.CTy.int Core.IntKind.i32)))))))))))))
    }
  ]
  contracts := []

end Tests.SemDiff.C_07_union_nested_anon_offsetof
