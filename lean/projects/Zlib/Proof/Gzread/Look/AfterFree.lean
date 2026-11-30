import Zlib.Proof.Gzread.Look.AllocFailC
import Zlib.Proof.Gzread.Look.InvS0
import Zlib.Proof.Gzread.Avail.OkInv

/-! # `gz_look`, allocation failure: state after the two `free`s (`Zlib.Proof.GzreadLookAfterFree`)

`GzLookAfterFree`: relative to the entry memory only bytes `[48, 64)` (`state->in`, `state->out`) of the
`gz_state` block changed (the fresh buffers are gone again), and the step precondition holds there. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzLookAfterFree (m : Mem) (os : OSState) (gz : BlockId) (m2 : Mem) (os2 : OSState) : Prop :=
  os2 = os ∧ MemMutRange m m2 gz 48 64

theorem gzL_freePost_none {m m' : Mem} {os os' : OSState} {v rv : Val} {x : BlockId}
    (hpo : FreePost m os [v] rv m' os') (hv : v = .null ∨ ∃ b, v = .ptr b 0) (hx : m.blocks x = none) :
    m'.blocks x = none := by
  rcases hv with rfl | ⟨b, rfl⟩
  · rw [hpo.2.2.2.1 rfl x, hx]
  · by_cases hb : x = b
    · subst hb; exact (hpo.2.2.2.2 x rfl).1
    · rw [(hpo.2.2.2.2 b rfl).2 x hb, hx]

theorem gzLook_afterFree {tags : TypeEnv} {m : Mem} {os : OSState} {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    {rv1 rv2 : Val} {m4 : Mem} {os4 : OSState} {r1 r2 : Val} {m1 m2 : Mem} {os1 os2 : OSState}
    (hgz : (m.blocks gz).isSome = true) (hA : GzLookAfterAlloc tags m os gz vals w rv1 rv2 m4 os4)
    (hp1 : FreePost m4 os4 [rv2] r1 m1 os1) (hp2 : FreePost m1 os1 [rv1] r2 m2 os2) :
    GzLookAfterFree m os gz m2 os2 := by
  obtain ⟨hos4, hle4, _, hframe, hf1, hf2, hdist, hnew, hgzb, _⟩ := hA
  have sh1 := gzL_freshHeap_shape hf1
  have sh2 := gzL_freshHeap_shape hf2
  -- a fresh pointer is not an old block
  have hfo : ∀ {rv : Val} {n : Nat}, GzFreshHeap m m4 rv n → ∀ x, (m.blocks x).isSome = true →
      rv = .null ∨ ∃ b, rv = .ptr b 0 ∧ b ≠ x := by
    intro rv n hf x hx
    rcases hf with h0 | ⟨b, _, hr, hn, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, hr, fun he => by subst he; rw [hn] at hx; cases hx⟩
  refine ⟨hp2.2.1.trans (hp1.2.1.trans hos4),
    Nat.le_trans hle4 (Nat.le_trans hp1.2.2.1 hp2.2.2.1), fun x hxg => ?_, fun blk hb => ?_⟩
  · cases hmx : m.blocks x with
    | some blk =>
      have hs : (m.blocks x).isSome = true := by simp [hmx]
      rw [gzL_freePost_keep hp2 (hfo hf1 x hs), gzL_freePost_keep hp1 (hfo hf2 x hs), hframe x hxg hs]; exact hmx
    | none =>
      cases h4 : m4.blocks x with
      | none => exact gzL_freePost_none hp2 sh1 (gzL_freePost_none hp1 sh2 h4)
      | some blk4 =>
        rcases hnew x hmx (by simp [h4]) with h1 | h2
        · have hk1 : m1.blocks x = m4.blocks x := by
            refine gzL_freePost_keep hp1 ?_
            rcases sh2 with h0 | ⟨b2, rfl⟩
            · exact Or.inl h0
            · exact Or.inr ⟨b2, rfl, fun he => hdist x b2 h1 rfl he.symm⟩
          rw [h1] at hp2
          exact (hp2.2.2.2.2 x rfl).1
        · rw [h2] at hp1
          exact gzL_freePost_none hp2 sh1 (hp1.2.2.2.2 x rfl).1
  · have hs : (m.blocks gz).isSome = true := hgz
    obtain ⟨blk4, hb4, hmeta, hbytes⟩ := hgzb blk hb
    refine ⟨blk4, ?_, hmeta, fun i hi => hbytes i (by omega)⟩
    rw [gzL_freePost_keep hp2 ?_, gzL_freePost_keep hp1 ?_, hb4]
    · rcases hf2 with h0 | ⟨b, _, hr, hn, _⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, hr, fun he => by subst he; rw [hn] at hb; cases hb⟩
    · rcases hf1 with h0 | ⟨b, _, hr, hn, _⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, hr, fun he => by subst he; rw [hn] at hb; cases hb⟩

/-- The `GZ_READ` step precondition holds again after the failed allocations were freed. -/
theorem gzLook_stepPre_afterFree {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {gw : GzWitness} {m2 : Mem} {os2 : OSState}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hAF : GzLookAfterFree m os gw.gzBid m2 os2) :
    GzReadStepPre prog gEnv m0 os0 m2 os2 gw := by
  obtain ⟨hos2, hmut⟩ := hAF
  subst hos2
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hgz0 := hstep.2.2.2.1 gw.gzBid hgzmem
  have hne : gw.gzBid ≠ os2.errnoBlk := by rw [hstep.1.2.2.errnoBlkEq]; exact hgz0.2
  have E : OSLocalEffect m m2 os2 os2 [(gw.gzBid, 48, 64)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m os2).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hgb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hGS : ∀ fld, fld ≠ "in" → fld ≠ "out" → fld ≠ "strm" →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld h1 h2 _
    refine gzAv_readField_pres E hgb hne id (fun _ => rfl) rfl (gzStateSchemaComplete_of_init h)
      (gzStateLayoutOK_of_init h) (off := 0) (base := 0) rfl (by decide) (fun fd hmem hname => ?_)
    have hall : gzStateSchema.fields.all
        (fun f => f.name == "in" || f.name == "out" || decide (64 ≤ f.off ∨ f.off + f.sz ≤ 48)) = true := by decide
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with (h3 | h3) | h3
    · exact absurd (hname.symm.trans h3) h1
    · exact absurd (hname.symm.trans h3) h2
    · omega
  have hGF : ∀ fld, readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := by
    intro fld
    refine gzAv_readField_pres E hgb hne id (fun _ => rfl) rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete)
      (h.base.prog_tags_eq ▸ gzFileLayoutOK) (off := 0) (base := 0) rfl (by decide) (fun fd hmem _ => ?_)
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 48)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
    exact Or.inr (by omega)
  have hZS : ∀ fld, readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld := by
    intro fld
    exact gzAv_readField_pres E hgb hne id (fun _ => rfl) rfl (zStreamSchemaComplete_of_init h)
      (zStreamLayoutOK_of_init h) (off := 136) (base := 136) rfl (by decide) (fun fd _ _ => Or.inl (by omega))
  have hinv := GzStateInvBase.of_gzMut_size0 hmut.2.1
    (fun blk hb => let ⟨b', h1, h2, _⟩ := hmut.2.2 blk hb; ⟨b', h1, h2⟩) hGS hGF hZS hs0 hstep.2.1
  have hnt : ∀ b, (m0.blocks b).isSome = true → ¬ TouchesBlock [(gw.gzBid, 48, 64)] b := by
    intro b hm0 ⟨r, hr, hrb⟩
    simp only [List.mem_singleton] at hr; subst hr; subst hrb
    have h1 := hgz0.1; rw [Option.isNone_iff_eq_none] at h1; dsimp only at hm0; rw [h1] at hm0; cases hm0
  refine ⟨OSLocalEffect.to_libGlobalsOk hstep.1 E (fun b hm0 _ => ⟨hnt b hm0, id, id, fun _ => rfl⟩) (fun _ => rfl),
    hinv, readIntField?_of_field_eq (hGS "mode" (by decide) (by decide) (by decide)) hstep.2.2.1, hstep.2.2.2.1,
    fun b hb => ?_, gzStrmMsgSafe_of_osLocalEffect h E hgb hne id rfl
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega) hstep.2.2.2.2.2⟩
  obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstep.2.2.2.2.1 b hb
  exact ⟨h1, h2, h3, blk, (hmut.2.1 b (fun he => h1 (he ▸ hgzmem))).trans hblk, hk, hpm⟩

end Zlib.Proof
