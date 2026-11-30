import Zlib.Proof.Gzread.Avail.Trans
import Zlib.Proof.Gzread.Avail.OStep2

/-! # `gz_avail`: the `gz_load` failure exit, `GzAvailOFail` (`Zlib.Proof.GzreadAvailFail`)

The frozen `FrozenGzLoadPost` quantifies its `OSLocalEffect` witnesses separately from the
`GzLoadPost` witnesses, so the caller cannot rebuild a `FrozenGzReadStepPost` (core and effect for
one witness pair).  `GzLoadPostCoh` is the single-witness form the `gz_load` proof establishes. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAv_in_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    {inBid : BlockId} (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hin : readField? tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0)) : gw.in? = some inBid := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hsz] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hmode] at f1; cases f1; rfl
  obtain ⟨_, inBid0, _, _, _, _, hinw, _, _, _, _, _, _, _, hin_f0, _⟩ := hread ⟨hpos, hm7⟩
  rw [hin] at hin_f0; cases hin_f0; exact hinw

theorem gzAv_in_ne_out {gw : GzWitness} (hnd : gw.ownedList.Nodup) {i o : BlockId} (hi : gw.in? = some i)
    (ho : gw.out? = some o) : i ≠ o := by
  intro he; subst he
  simp [GzWitness.ownedList, hi, ho, List.nodup_append] at hnd

theorem gzAvail_ofail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (HC : ∀ mm os1 args r m' os', FrozenGzLoadPostCoh prog gEnv m0 os0 mm os1 args r m' os' →
      GzLoadPostCoh prog gEnv m0 os0 mm os1 args m' os') :
    GzAvailOFail prog gEnv m0 os0 m os gz := by
  intro bid inBid A sz mm m' os' hcop hin0 hpo
  obtain ⟨gw2, gw2', bufP, len2, hb2, hoff2, hargs2, hst2, P, hin2, hout2, hstr2, hob2⟩ := HC _ _ _ _ _ _ hpo
  obtain ⟨⟨gw1, bufPtr, len, havePtr, hb, hoff, r1, have', gw1', hargs, hhp, hret1, _, hrd, _, _, _, _, _, _, _,
    herr, _, _, hbudle, hflds, hsflds, hbudS, hstepP⟩, hextra, _⟩ := hpo.1
  subst hhp
  simp only [gzAvailLoadArgs, List.cons.injEq, Val.ptr.injEq, and_true] at hargs hargs2
  obtain ⟨hgz1, -, -, ⟨rfl, rfl⟩⟩ := hargs
  obtain ⟨hgz2, rfl, -, ⟨rfl, rfl⟩⟩ := hargs2
  cases hret1
  obtain ⟨gw, sz0, hargs0, hstep, hszf, hszpos, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs0
  subst hargs0
  have hin : gw.in? = some inBid := gzAv_in_of_inv hstep.2.1 hszf hszpos hstep.2.2.1 hin0
  have hcop0 := hcop
  obtain ⟨hle, base, hba, hmut, _⟩ := hcop0
  obtain ⟨_, hing, _⟩ := gw_owned_other_ne hstep.2.1.1 (b := inBid) (by simp [hin])
  have hgzb : (m.blocks gw.gzBid).isSome = true := by
    obtain ⟨b0, hb0, _⟩ := hstep.2.1.2.1; simp [hb0]
  have hgzne : gw.gzBid ≠ bid := fun he => by rw [he, m.fresh bid hle] at hgzb; cases hgzb
  have hbne : bid ≠ inBid := fun he => by
    obtain ⟨b0, hb0, _⟩ := hstep.2.1.owned_heap inBid (by simp [GzWitness.ownedList, hin])
    rw [← he, m.fresh bid hle] at hb0; cases hb0
  have hgzmm : mm.blocks gw.gzBid = m.blocks gw.gzBid :=
    (hmut.2.1 _ (Ne.symm hing)).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hgzne)
  have hfs : (m'.freeStack [bid]).blocks gw.gzBid = m'.blocks gw.gzBid := by
    simp [Mem.freeStack, hgzne]
  have hbid1' : gw1'.gzBid = gw.gzBid := hstepP.2.2.1.trans hgz1.symm
  have hb2' : gw2'.gzBid = gw.gzBid := P.1.2.2.1.trans hgz2.symm
  have hF : ∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld hf
    have := hflds fld hf; rw [hbid1', ← hgz1] at this; rw [this, readField?_congr_block prog.tags hgzmm]
  have hszm' := readNatField?_of_field_eq (hF "size" (by simp)) hszf
  have hinm' := (hF "in" (by simp)).trans hin0
  have hinv2' := P.1.2.2.2.2.1
  have hin2' : gw2'.in? = some inBid :=
    gzAv_in_of_inv hinv2' (by rw [hb2']; exact hszm') hszpos P.1.2.2.2.2.2.1 (by rw [hb2']; exact hinm')
  have hinS : inBid ∈ gw2.ownedList ∨ inBid ∈ gw2'.ownedList := Or.inr (by simp [GzWitness.ownedList, hin2'])
  have T := gzAvail_transport hstep hin hcop hinS (fun b hb => by
    rcases hb with h1 | h1
    · exact Or.inl h1.2
    · have := h1.2; simp [PtrBlock] at this; exact Or.inr this.symm) P
  have B : GzrAvailPostW prog gEnv m0 os0 m os gw2 (BitVec.ofInt 32 (-1)) gw2' (m'.freeStack [bid]) os' := by
    refine ⟨Or.inr (by decide), hin2, hout2, hstr2,
      fun ob hob => ?_, fun fld hf => ?_, fun fld hf => ?_, fun fld hf => ?_, fun _ => ?_,
      fun h0 => absurd h0 (by decide), hbudle, hbudS, T.1⟩
    · have hne : inBid ≠ ob := gzAv_in_ne_out hinv2'.1 hin2' (by rw [hout2]; exact hob)
      have h1 := hob2 ob hob (Or.inr (fun h => hne (by simp [PtrBlock] at h; exact h)))
      have hobne : ob ≠ bid := fun he => by
        subst he
        obtain ⟨blk, hblk, hk, _⟩ := hinv2'.owned_heap ob (by simp [GzWitness.ownedList, hout2, hob])
        rw [h1, (hmut.2.1 _ hbne).trans (allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _)] at hblk
        cases hblk; cases hk
      have e1 : mm.blocks ob = m.blocks ob :=
        (hmut.2.1 ob (Ne.symm hne)).trans (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hobne)
      have e2 : (m'.freeStack [bid]).blocks ob = m'.blocks ob := by simp [Mem.freeStack, hobne]
      rw [e2, h1, e1]
    · rw [hb2', ← hgz2, readField?_congr_block prog.tags hfs]; exact hF fld hf
    · rw [hb2', ← hgz2, readField?_congr_block prog.tags hfs]
      obtain ⟨hnp, hhave, _⟩ := hextra _ _ _ _ _ rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [hhave (Ne.symm hgzne), readField?_congr_block prog.tags hgzmm]
      · rw [hnp "next" (by simp), readField?_congr_block prog.tags hgzmm]
      · rw [hnp "pos" (by simp), readField?_congr_block prog.tags hgzmm]
    · rw [hb2', ← hgz2, readField?_congr_block prog.tags hfs]
      have := hsflds fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      rw [hbid1', ← hgz1] at this; rw [this, readField?_congr_block prog.tags hgzmm]
    · obtain ⟨e, he, hne⟩ := herr (by decide)
      refine ⟨e, ?_, hne⟩
      rw [hb2', readIntField?_congr_block prog.tags hfs, ← hbid1']; exact he
  have hmm := (gzAvail_ostep gw bid inBid A mm hstep ⟨sz0, hszf, hszpos⟩ hin0 hcop).1
  have hgw2 : gw2 = gw := GzStateInvBase.gzr_witness_unique hst2.2.1 hmm.2.1 hgz2.symm hst2.2.2.1
  refine ⟨⟨⟨gw2, _, gw2', by rw [← hgz2], rfl, B⟩, gw2, _, gw2', by rw [← hgz2], rfl, T⟩, ?eofc,
    gw2, _, gw2', by rw [← hgz2], rfl, by rw [hgw2]; exact hstep, B, T⟩

  case eofc =>
    intro _ r' _ _ hr' hr0 _ _
    cases hr'; exact absurd hr0 (by decide)

end Zlib.Proof
