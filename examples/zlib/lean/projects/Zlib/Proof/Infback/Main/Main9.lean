import Zlib.Proof.Infback.Main.Main8

/-!
# `Zlib.Proof.InfbackMain9` — `inflateBack` prologue, statements 0..12 (local declarations)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_hsz {tags : TypeEnv} {ty : CTy} (h : sizeofTy tags ty ≤ 8) :
    max 1 (sizeofTy tags ty) < ptrDiffLimit := by
  unfold ptrDiffLimit; omega

theorem ib_hal {tags : TypeEnv} {ty : CTy} : 0 < max 1 (alignofTy tags ty) :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)

/-- `T x, y;` (two registers, no initialisers). -/
theorem wpMode_reg_decls2 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {os : OSState} (hos : s.os = os)
    {d1 d2 : VarDecl} {cs2 : List CStmt}
    (hs1 : d1.isStatic = false) (hi1 : d1.init? = none)
    (hs2 : d2.isStatic = false) (hi2 : d2.init? = none)
    (hsz1 : max 1 (sizeofTy prog.tags d1.ty) < ptrDiffLimit)
    (hsz2 : max 1 (sizeofTy prog.tags d2.ty) < ptrDiffLimit)
    (hstk1 : s.stack.lookup d1.name = none) (hstk2 : s.stack.lookup d2.name = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hrest : ∀ cur1 env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer
        { s with regs := (d2.name, .undef, d2.ty) :: (d1.name, .undef, d1.ty) :: s.regs }
        env1 blks1 m1 →
      W Q (.running (.stmt .nop) env1 blks1 m1 s.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m os (.stmts (.decls [d1, d2] :: cs2) k)) := by
  subst hos
  refine wpMode_cons_nogoto hm specs (.decls [d1, d2]) cs2
    (fun s' => s' = { s with regs := (d2.name, .undef, d2.ty) :: (d1.name, .undef, d1.ty) :: s.regs })
    hk hr ?_ ?_
  · rcases s with ⟨r, st, mm, os⟩
    rw [vcStmtGen_decls_mk]
    simp only [List.map_cons, List.map_nil]
    unfold vcDeclList
    simp only [hs1, hi1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz1, ib_hal, hstk1, ?_⟩
    unfold vcDeclList
    simp only [hs2, hi2, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz2, ib_hal, hstk2, ?_⟩
    unfold vcDeclList
    rfl
  · rintro cur1 s' env1 blks1 m1 hr1 rfl
    exact hrest cur1 env1 blks1 m1 hr1

/-- `static const T x[] = {...};` (no runtime effect). -/
theorem wpMode_static_decl {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {os : OSState} (hos : s.os = os)
    {d : VarDecl} {cs2 : List CStmt}
    (hstat : d.isStatic = true)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hrest : ∀ cur1 env1 blks1 m1, Refines prog.tags baseEnv cur1 outer s env1 blks1 m1 →
      W Q (.running (.stmt .nop) env1 blks1 m1 s.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m os (.stmts (.decl d :: cs2) k)) := by
  subst hos
  refine wpMode_cons_nogoto hm specs (.decl d) cs2 (fun s' => s' = s) hk hr ?_ ?_
  · rcases s with ⟨r, st, mm, os⟩
    rw [vcStmtGen_decl_mk]
    unfold vcDeclList
    simp only [hstat, ↓reduceIte]
    unfold vcDeclList
    rfl
  · rintro cur1 s' env1 blks1 m1 hr1 rfl
    exact hrest cur1 env1 blks1 m1 hr1

end Zlib.Proof.Infback
