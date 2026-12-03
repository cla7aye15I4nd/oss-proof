import Zlib.Proof.Gzread.Pub.Close.R3

/-! # `gzclose_r` semantics: the accumulated effect and the final frozen post (`Zlib.Proof.GzreadPubCloseR9`) -/

namespace Zlib.Proof.GzreadPub
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The effect accumulated so far by `gzclose_r`: only the handle's blocks are mutated or freed. -/
def GzrpEff (gw : GzWitness) (m m' : Mem) (os os' : OSState) : Prop :=
  ∃ mr mb al fr, OSLocalEffect m m' os os' mr mb al fr ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList) ∧ (∀ b, fr b → b ∈ gw.ownedList) ∧
    (∀ b, al b → False) ∧ os'.readBudget = os.readBudget ∧ os'.strerrorBlk = os.strerrorBlk

theorem GzrpEff.refl (gw : GzWitness) (m : Mem) (os : OSState) : GzrpEff gw m m os os :=
  ⟨[], fun _ => False, fun _ => False, fun _ => False, OSLocalEffect.refl m os,
    fun b h => h.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim, fun _ h => h.elim, fun _ h => h,
    rfl, rfl⟩

theorem GzrpEff.step {gw : GzWitness} {m m1 m2 : Mem} {os os1 os2 : OSState}
    {mr2 : List (BlockId × Nat × Nat)} {mb2 al2 fr2 : BlockId → Prop}
    (E : GzrpEff gw m m1 os os1) (h12 : OSLocalEffect m1 m2 os1 os2 mr2 mb2 al2 fr2)
    (hmod : ∀ b, (TouchesBlock mr2 b ∨ mb2 b) → b ∈ gw.ownedList) (hfr : ∀ b, fr2 b → b ∈ gw.ownedList)
    (hal : ∀ b, al2 b → False) (hbud : os2.readBudget = os1.readBudget) (hstr : os2.strerrorBlk = os1.strerrorBlk) :
    GzrpEff gw m m2 os os2 := by
  obtain ⟨mr, mb, al, fr, h01, hm1, hf1, ha1, hb1, hs1⟩ := E
  refine ⟨_, _, _, _, h01.trans h12, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, hbud.trans hb1, hstr.trans hs1⟩
  · rcases hb with ⟨r, hr, hrb⟩ | hb
    · rcases List.mem_append.mp hr with hr | hr
      · exact hm1 b (Or.inl ⟨r, hr, hrb⟩)
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
    · rcases hb with hb | hb | ⟨_, hb⟩
      · exact hm1 b (Or.inr hb)
      · exact hmod b (Or.inr hb)
      · exact (ha1 b hb).elim
  · rcases hb with hb | ⟨hb, _⟩
    · exact hf1 b hb
    · exact hfr b hb
  · rcases hb with ⟨hb, _⟩ | hb
    · exact ha1 b hb
    · exact hal b hb

/-- The frozen post of `gzclose_r` from the accumulated effect, when every block of the handle is gone. -/
theorem gzrp_closeR_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {r : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (E : GzrpEff gw m m' os os') (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    FrozenGzCloseRPostWeak prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m' os' := by
  obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud, hstr⟩ := E
  refine ⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩
  all_goals
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨owned', hsub, retained, hInv'⟩ := gzrp_zlibInv_remove_gz hInv hhas hgw hmode heff (fun b hb => Or.inl (hmod b hb)) hfr hstr
      hgone hmod
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hi0 hgw hb0 (by rw [hb0]; exact hmode)
      subst e; exact ho0
    refine ⟨owned', v.closeGz (.ptr gw.gzBid 0) m', ?_, hInv', ⟨fun b hb => Or.inl (hsub b hb), retained⟩,
      OSLocalEffect.to_osStepPreserved heff, ?_, OSLocalEffect.to_noHeapLeak heff (fun b ha => (hal b ha).elim),
      hInv'.empty_owned, OSLocalEffect.to_stackPostPreserved_lib hInv.toLibGlobalsOk heff hstr
        (fun b blk hb hk => ⟨fun ht => ?_, fun hm => ?_⟩), hbud⟩
    · exact ⟨rfl, fun empty b hb => (retained b hb).resolve_right (hInv'.empty_owned empty b)⟩
    · refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna (Or.inl (hgo b (hmod b (Or.inl ht)))),
        fun hm => hna (Or.inl (hgo b (hmod b (Or.inr hm)))), fun hf => hna (Or.inl (hgo b (hfr b hf))),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => hstr⟩)
        (fun b _ _ ha => hal b ha)
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hmod b (Or.inl ht)))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hmod b (Or.inr hm)))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hi0 hgw hb0 (by rw [hb0]; exact hmode)
      subst e; exact ho0
    exact ⟨mr, mb, al, fr, heff, hbud, fun b hb => Or.inl (by
      rcases hb with hb | hb | hb
      · exact hgo b (hmod b (Or.inl hb))
      · exact hgo b (hmod b (Or.inr hb))
      · exact hgo b (hfr b hb)), hal⟩

/-! ## The corrected `gzclose_r` post -/

/-- The effect `gzclose_r` really has: none (`NULL`, write mode), or, for a read-mode handle `gw`, mutations and
frees of `gw`'s own blocks only (`errno` aside), nothing allocated, every block of `gw` gone, `strerror` and the
read budget unchanged. -/
def GzrpCloseREff (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (file : Val) (m' : Mem) (os' : OSState) : Prop :=
  (OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      os'.strerrorBlk = os.strerrorBlk ∧ os'.readBudget = os.readBudget) ∨
    ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 ∧
      GzrpEff gw m m' os os' ∧ ∀ b ∈ gw.ownedList, m'.blocks b = none

/-- Corrected `gzclose_r` post: `FrozenGzCloseRPostWeak` with the effect restricted to the closed handle. -/
def GzrpCloseRPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzCloseRPostWeak prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ v owned file, args = [file] → ZlibInv prog gEnv m0 os0 v owned m os → GzReady v file →
    GzrpCloseREff prog gEnv m os file m' os'

theorem gzrp_closeRPostC_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzrpCloseRPostC prog gEnv m0 os0 m os args ret m' os') : FrozenGzCloseRPost prog gEnv m0 os0 m os args ret m' os' :=
  ⟨h.1.1, h.2⟩

theorem gzrp_closeR_finalC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {r : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (E : GzrpEff gw m m' os os') (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    GzrpCloseRPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m' os' :=
  ⟨gzrp_closeR_final hgw hmode E hgone, fun _ _ _ hargs _ _ => by
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs
    exact Or.inr ⟨gw, rfl, hgw, hmode, E, hgone⟩⟩

/-- An effect-free `gzclose_r` run (`NULL` handle or write mode). -/
theorem gzrp_closeR_noopC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {file : Val} {r : BitVec 32}
    (heff : OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False))
    (hstr : os'.strerrorBlk = os.strerrorBlk) (hbud : os'.readBudget = os.readBudget)
    (hlive : ∀ b, PtrBlock file = some b → (m.blocks b).isSome = true → (m'.blocks b).isSome = true) :
    GzrpCloseRPostC prog gEnv m0 os0 m os [file] (.int .i32 r) m' os' := by
  refine ⟨⟨fun v owned file' hargs hInv hrdy => ?_, fun v owned file' hargs hInv hrdy => ?_⟩, fun _ _ _ _ _ _ =>
    Or.inl ⟨heff, hstr, hbud⟩⟩
  · simp only [List.cons.injEq, and_true] at hargs; subst hargs
    have hInv' := hInv.os_ro heff hstr
    have hc : v.closeGz file m' = v := by
      unfold ClientView.closeGz
      split
      · rename_i b hb
        rcases hrdy with rfl | ⟨_, gb, hpb, hhas⟩
        · simp [PtrBlock] at hb
        rw [hpb] at hb; cases hb
        obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, _, _⟩ := hInv.lookup_gz hhas
        obtain ⟨blk, hblk, _⟩ := hgwinv.2.1
        have := hlive b hpb (by rw [← hgb, hblk]; rfl)
        cases hmb : m'.blocks b with
        | none => rw [hmb] at this; cases this
        | some _ => simp
      · rfl
    refine ⟨owned, v, ?_, hInv', C99.Proof.ownershipStep_same, OSLocalEffect.to_osStepPreserved heff,
      OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id,
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => hstr⟩) (fun _ _ _ h => h),
      OSLocalEffect.to_noHeapLeak heff (fun _ h => h.elim), hInv'.empty_owned,
      OSLocalEffect.to_stackPostPreserved_lib hInv.toLibGlobalsOk heff hstr
        (fun b _ _ _ => ⟨touchesBlock_nil b, id⟩), hbud⟩
    exact ⟨hc.symm, fun empty b hb => (hInv.empty_owned empty b hb).elim⟩
  · exact ⟨[], fun _ => False, fun _ => False, fun _ => False, heff, hbud,
      fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) (fun h => h.elim False.elim False.elim),
      fun _ h => h⟩

end Zlib.Proof.GzreadPub
