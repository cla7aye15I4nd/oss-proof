import Zlib.Proof.Gzwrite.Comp.MainC3
import Zlib.Proof.Gzwrite.Comp.RD

/-! # `gz_comp`: the `reset` handling and the loop-entry predicate (`Zlib.Proof.GzwriteCompResetC`)

`GzwCompLoopEntry` is the state at the head of the compressed `do … while (have)` loop relative to the function
entry `(mE, osE)`.  Proved here: the state without a pending reset satisfies it, and `deflateReset`'s
precondition holds.  The compressed loop from `GzwCompLoopEntry` and the post-`deflateReset` state are the
remaining hypotheses (`GzwCompMainHyp4`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwCompLoopEntry (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mE : Mem) (osE : OSState)
    (gz : BlockId) (_flush : BitVec 32) (mm : Mem) (osm : OSState) : Prop :=
  ∃ gwE gwX, gwE.gzBid = gz ∧ gwX.gzBid = gz ∧
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 mE osE gwE mm osm gwX ∧
    (∀ sz, readNatField? prog.tags mE (.ptr gz 0) "gz_state" "size" = some sz → 0 < sz →
      GzWriteStepPreCore false prog gEnv m0 os0 mE osE gwE ∧ gwX.in? = gwE.in? ∧
      (∀ ib, gwE.in? = some ib → mm.blocks ib = mE.blocks ib) ∧
      readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some sz ∧
      readField? prog.tags mm (.ptr gz 0) "gz_state" "in" = readField? prog.tags mE (.ptr gz 0) "gz_state" "in" ∧
      readField? prog.tags mm (.ptr gz 136) "z_stream_s" "next_in" = readField? prog.tags mE (.ptr gz 136) "z_stream_s" "next_in" ∧
      readNatField? prog.tags mm (.ptr gz 136) "z_stream_s" "avail_in" =
        readNatField? prog.tags mE (.ptr gz 136) "z_stream_s" "avail_in") ∧
    (readNatField? prog.tags mE (.ptr gz 0) "gz_state" "size" = some 0 →
      GzStateInvBase true true true prog.tags gEnv mm gwX) ∧
    readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" = readIntField? prog.tags mE (.ptr gz 0) "gzFile_s" "pos" ∧
    (∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
      readField? prog.tags mm (.ptr gz 0) "gz_state" fld = readField? prog.tags mE (.ptr gz 0) "gz_state" fld) ∧
    readIntField? prog.tags mm (.ptr gz 0) "gz_state" "direct" = some 0 ∧
    readIntField? prog.tags mm (.ptr gz 0) "gz_state" "reset" = some 0 ∧ GzwRD prog os0 gz mm gwX ∧ GzwRDS prog gz mm osm ∧
    ∃ s, readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some s ∧ 0 < s

theorem gzw_comp_after_init_size {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) :
    ∃ s, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some s ∧ 0 < s := by
  rcases hc1 with ⟨hne, hm1, _⟩ | ⟨_, rv, hpo, hrv⟩
  · subst hm1; exact ⟨sz, hsz, Nat.pos_of_ne_zero hne⟩
  · obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, _, _, _, hok⟩, _⟩ := hpo
    have hga : gwa.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hr0 : r.toInt = 0 := by
      rcases hr with e | e
      · exact e
      · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (e.trans (by decide))) hrv
    obtain ⟨_, s, hs, h8⟩ := hok hr0
    rw [hsta.2.2.2.1.trans hga] at hs
    exact ⟨s, hs, by omega⟩

/-- After the optional `gz_init`, with `direct = 0` and no pending reset: the loop entry. -/
theorem gzw_loopEntry_noreset {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1))))
    (hd : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0)
    (hr : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "reset" = some 0) :
    GzwCompLoopEntry prog gEnv m0 os0 m os gw.gzBid flush m1 os1 := by
  have hpre0 := hpre
  obtain ⟨gwP, flP, hargsP, hpP, _, _, _⟩ := hpre0
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
  have hS1 := gzw_comp_after_init_size hpre hsz hc1
  rcases hc1 with ⟨hne, hm1, hos1⟩ | ⟨h0, rv, hpo, hrv⟩
  · subst hm1 hos1
    refine ⟨gwP, gwP, hgP, hgP, gzw_frozenStep_refl hpP, fun sz' _ _ => ⟨hpP, rfl, fun _ _ => rfl, by assumption, rfl,
      rfl, rfl⟩,
      fun h0 => ?_, rfl, fun _ _ => rfl, hd, hr, ?_, ?_, hS1⟩
    · rw [hsz] at h0; cases h0; exact absurd rfl hne
    · obtain ⟨gwQ, hgQ, hpQ, hRD⟩ := gzw_rd_of_pre hpre hsz (Nat.pos_of_ne_zero hne)
      have e : gwQ = gwP := gzw_gw_unique hpQ.2.1 hpP.2.1 (hgQ.trans hgP.symm) hpQ.2.2.1
      subst e; rw [← hgP]; rw [← hgP] at hRD; exact hRD
    · exact gzw_rds_of_pre hpre hsz (Nat.pos_of_ne_zero hne)
  · obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr', hsta, hflds, hposa, _, _⟩, gwb, gwb', hargsb, hfz⟩ := hpo
    have hga : gwa.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hgb : gwb.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsb; exact hargsb.symm
    have hga' : gwa'.gzBid = gw.gzBid := hsta.2.2.2.1.trans hga
    rw [h0] at hsz
    refine ⟨gwb, gwb', hgb, hfz.1.2.2.2.1.trans hgb, ⟨hfz.1.weaken_in, hfz.2⟩, fun sz' hs hp => ?_,
      fun _ => hfz.1.2.2.2.2.2.1, ?_, fun fld hf => ?_, hd, hr, ?_, ?_, hS1⟩
    · rw [hsz] at hs; cases hs; omega
    · rw [hga', hga] at hposa; exact hposa
    · have := hflds fld hf; rw [hga', hga] at this; exact this
    · have hgb' : gwb'.gzBid = gw.gzBid := hfz.1.2.2.2.1.trans hgb
      obtain ⟨s1, hs1, hs1p⟩ := hS1
      have := gzw_rd_of_inv hfz.1.2.2.2.2.2.1 hfz.1.2.2.2.2.2.2.1 (by rw [hgb']; exact hs1) hs1p
        hfz.1.2.2.2.2.2.2.2.1
      rw [hgb'] at this; exact this
    · have hgb' : gwb'.gzBid = gw.gzBid := hfz.1.2.2.2.1.trans hgb
      obtain ⟨s1, hs1, hs1p⟩ := hS1
      have := gzw_rds_of_inv hfz.1.2.2.2.2.2.1 hfz.1.2.2.2.2.2.2.1 (by rw [hgb']; exact hs1) hs1p
        hfz.1.2.2.2.2.2.2.2.2.2.1
      rw [hgb'] at this; exact this

/-- `deflateReset(strm)` precondition with `direct = 0`. -/
theorem gzw_resetPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1))))
    (hd : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0) :
    DeflateResetPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136] := by
  obtain ⟨gwX, a, hgX, inv, hmode, _⟩ := gzw_comp_after_init hpre hsz hc1
  obtain ⟨gwY, hgY, hpY⟩ := gzw_comp_after_init_pre hpre hc1
  have hYX : gwY = gwX := gzw_gw_unique hpY.2.1 inv (hgY.trans hgX.symm) hpY.2.2.1
  subst hYX
  obtain ⟨hlib, _, _, hfresh, _, _⟩ := hpY
  rw [← hgX] at hd hmode
  have inv0 := inv
  obtain ⟨hnd, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, _, _, _, _, _, _, _, hsz0, _,
    hwrite⟩ := inv0
  rw [hmode] at f1; cases f1
  rw [hd] at f5; cases f5
  obtain ⟨s1, hs1, hs1p⟩ := gzw_comp_after_init_size hpre hsz hc1
  rw [← hgX] at hs1; rw [hs1] at f3; cases f3
  obtain ⟨_, _, inBid, _, _, _, _, _, _, _, _, _, _, hdir0⟩ := hwrite ⟨hs1p, rfl⟩
  obtain ⟨_, dw, _, _, _, _, _, hstrw, _, _, _, _, _, _, hdw, _⟩ := hdir0 rfl
  have hown_dw : ∀ b ∈ dw.ownedList, b ∈ gwY.ownedList ∧ b ≠ gwY.gzBid := fun b hb =>
    let h := gw_owned_other_ne hnd (b := b) (by simp [hstrw, GzWitness.streamOwnedList, hb]); ⟨h.1, h.2.1⟩
  refine Or.inr ⟨hlib, .ptr gwY.gzBid 136, gwY.gzBid, 136, dw, by rw [hgX], rfl, ?_, hdw.1.toAllocInv,
    fun hm => (hown_dw _ hm).2 rfl, fun b hb => hfresh b (hown_dw b hb).1⟩
  have hZ := gzw_strm_structAt h inv
  exact hZ.toTypedCell

/-- The compressed loop from the loop entry (remaining hypothesis). -/
def GzwCompLoopHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) : Prop :=
  ∀ m os (gw : GzWitness) (flush : BitVec 32), GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 m os gw.gzBid flush mm osm →
    GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI
      (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
        [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush mm osm

/-- `deflateReset(strm); state->reset = 0;` reaches the loop entry (remaining hypothesis). -/
def GzwCompResetHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) (flush : BitVec 32), GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
  ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
      (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
        rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 →
    ∀ rv m2 os2, FrozenDeflateResetPost prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136] rv m2 os2 →
      StructAt prog.tags m2 gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
      ∀ m3, MemMutRange m2 m3 gw.gzBid 104 108 →
        readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "reset" = some 0 →
        GzwCompLoopEntry prog gEnv m0 os0 m os gw.gzBid flush m3 os2

theorem gzwCompMainHyp3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HL : GzwCompLoopHyp prog gEnv m0 os0 userExt cfg contracts LI) (HR : GzwCompResetHyp prog gEnv m0 os0) :
    GzwCompMainHyp3 prog gEnv m0 os0 userExt cfg contracts LI := by
  intro m os gw flush hpre sz hsz m1 os1 hc1 d rr a hd hr _ hd0
  subst hd0
  have hdI : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 := by
    unfold readIntField?; rw [hd]; rfl
  refine ⟨fun _ _ => ⟨gzw_resetPre h hpre hsz hc1 hdI, fun rv m2 os2 hpo => ?_⟩, fun hr0 => ?_⟩
  · obtain ⟨hS, H⟩ := HR m os gw flush hpre sz hsz m1 os1 hc1 hdI rv m2 os2 hpo
    exact ⟨hS, fun m3 hm hr3 => HL m os gw flush hpre m3 os2 (H m3 hm hr3)⟩
  · subst hr0
    exact HL m os gw flush hpre m1 os1 (gzw_loopEntry_noreset hpre hsz hc1 hdI (by unfold readIntField?; rw [hr]; rfl))

/-- **`gz_comp`** against `GzCompPostC` with the remaining hypotheses: the compressed loop from its entry
(`GzwCompLoopHyp`), the post-`deflateReset` state (`GzwCompResetHyp`) and termination (`GzCompTermHyp`). -/
noncomputable def gzCompSpec4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (HL : GzwCompLoopHyp prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT))
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts LI)
    (HR : GzwCompResetHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec3 h userExt hInit2 D R A2 LI HT (gzwCompMainHyp3_of h userExt _ _ LI HL HR)

end Zlib.Proof
