import Zlib.Proof.Infback.Main.Main7

/-!
# `Zlib.Proof.InfbackMain8` — generic `ModeW` steps for goto-free prologue statements
(register / stack declarations without initialisers, arbitrary goto-free annotated statements)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Run one goto-free annotated statement in front of raw statements (labels in `cs2` allowed). -/
theorem wpMode_cons_nogoto {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    (s1 : AnnStmt) (cs2 : List CStmt) (P : SymState → Prop)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hvc1 : vcStmtGen strict prog cfg (contractsFor strict specs) baseEnv retTy
      { kp with normal := P, onGoto := fun _ _ => False } s s1)
    (hrest : ∀ cur1 s' env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer s' env1 blks1 m1 →
      P s' →
      W Q (.running (.stmt .nop) env1 blks1 m1 s'.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (s1.erase :: cs2) k)) := by
  refine hm.rules.of_det_state rfl ?_
  have hkRest : ContOKGen prog cfg W baseEnv Q retTy outer
      { kp with normal := P, onGoto := fun _ _ => False } (.stmts cs2 k) :=
    hk.stmts_prepend cs2 P (fun _ _ => False) hrest (fun _ _ _ _ _ _ _ h => h.elim)
  exact vcStmtGen_mode_sound hm specs hkRest hr hvc1

/-- `T x;` (register, no initialiser). -/
theorem wpMode_reg_decl {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {os : OSState} (hos : s.os = os)
    {d : VarDecl} {cs2 : List CStmt}
    (hstat : d.isStatic = false) (hinit : d.init? = none)
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hstk : s.stack.lookup d.name = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hrest : ∀ cur1 env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer { s with regs := (d.name, .undef, d.ty) :: s.regs }
        env1 blks1 m1 →
      W Q (.running (.stmt .nop) env1 blks1 m1 s.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m os (.stmts (.decl d :: cs2) k)) := by
  subst hos
  refine wpMode_cons_nogoto hm specs (.decl d) cs2
    (fun s' => s' = { s with regs := (d.name, .undef, d.ty) :: s.regs }) hk hr ?_ ?_
  · rcases s with ⟨r, st, mm, os⟩
    rw [vcStmtGen_decl_mk]
    unfold vcDeclList
    simp only [hstat, hinit, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hal, hstk, ?_⟩
    unfold vcDeclList
    rfl
  · rintro cur1 s' env1 blks1 m1 hr1 rfl
    exact hrest cur1 env1 blks1 m1 hr1

/-- `T x;` (address-taken stack slot, no initialiser). -/
theorem wpMode_stk_decl {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W)
    (specs : SafeSpecEnv prog cfg ext) {baseEnv : Env} {Q : Val → Mem → OSState → Prop}
    {retTy : CTy} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem}
    {os : OSState} (hos : s.os = os)
    {d : VarDecl} {cs2 : List CStmt}
    (hstat : d.isStatic = false) (hinit : d.init? = none)
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hreg : s.regs.lookup d.name = none)
    (hk : ContOKGen prog cfg W baseEnv Q retTy outer kp k)
    (hr : Refines prog.tags baseEnv cur outer s env blks m)
    (hrest : ∀ (bid : BlockId) (hle : s.mem.nextBlock ≤ bid) (base : UInt64)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0) cur1 env1 blks1 m1,
      Refines prog.tags baseEnv cur1 outer
        { s with stack := (d.name, bid, d.ty) :: s.stack,
                 mem := allocAt s.mem bid hle (max 1 (sizeofTy prog.tags d.ty))
                   (max 1 (alignofTy prog.tags d.ty)) .rw .stack base (fun _ => .undef) hsz hal hba }
        env1 blks1 m1 →
      W Q (.running (.stmt .nop) env1 blks1 m1 s.os (.stmts cs2 k))) :
    W Q (.running (.stmt .nop) env blks m os (.stmts (.decl d :: cs2) k)) := by
  subst hos
  refine wpMode_cons_nogoto hm specs (.stackDecl d) cs2
    (fun s' => ∃ (bid : BlockId) (hle : s.mem.nextBlock ≤ bid) (base : UInt64)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      s' = { s with stack := (d.name, bid, d.ty) :: s.stack,
                    mem := allocAt s.mem bid hle (max 1 (sizeofTy prog.tags d.ty))
                      (max 1 (alignofTy prog.tags d.ty)) .rw .stack base (fun _ => .undef) hsz hal hba })
    hk hr ?_ ?_
  · rcases s with ⟨r, st, mm, os⟩
    rw [vcStmtGen_stackDecl_mk]
    unfold vcDeclList
    simp only [hstat, hinit, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hal, hreg, fun bid hle base hba => ?_⟩
    unfold vcDeclList
    exact ⟨bid, hle, base, hba, rfl⟩
  · rintro cur1 s' env1 blks1 m1 hr1 ⟨bid, hle, base, hba, rfl⟩
    exact hrest bid hle base hba cur1 env1 blks1 m1 hr1

end Zlib.Proof.Infback
