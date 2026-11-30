import Zlib.Proof.Gzwrite.Vacate.W

/-! # `gz_vacate`: the semantic post obligation (`Zlib.Proof.GzwriteVacateWPost`)

Proves `GzVacatePostHypW` and hence `gzVacateSpecW`, the `gz_vacate` field of `FrozenGzwriteSpecs`
(frozen `GzVacatePre` / `FrozenGzVacatePost`), parameterised only by the `gz_comp` spec against `GzCompPostW`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwStepPost_restore_at {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m1 m2 m3 : Mem} {os os1 : OSState} {gA gB : GzWitness}
    {gz ib : BlockId} {sz a : Nat} (hb : gB.gzBid = gz)
    (P : GzWriteStepPostCore false prog gEnv m0 os0 m os gA m1 os1 gB)
    (hsz : readNatField? prog.tags m1 (.ptr gz 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin1 : readField? prog.tags m1 (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hav1 : readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a) (ha : a ≤ 2 * sz)
    (hmut12 : MemMutRange m1 m2 ib 0 a)
    (hbytes2 : ∀ blk2, m2.blocks ib = some blk2 → ∀ j < a, ∃ u : UInt8, blk2.bytes j = .byte u)
    (hmut23 : MemMutRange m2 m3 gz 136 144)
    (hni3 : readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0)) :
    GzWriteStepPostCore true prog gEnv m0 os0 m os gA m3 os1 gB ∧
    (FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gA m1 os1 gB →
      FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gA m3 os1 gB) ∧
    (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gz 0) "gz_state" fld = readField? prog.tags m1 (.ptr gz 0) "gz_state" fld) ∧
    (∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m3 (.ptr gz 0) "gzFile_s" fld = readField? prog.tags m1 (.ptr gz 0) "gzFile_s" fld) ∧
    (∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off →
      readField? prog.tags m3 (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m1 (.ptr gz 136) "z_stream_s" fld) := by
  subst hb
  exact gzwStepPost_restore h P hsz hpos hin1 hav1 ha hmut12 hbytes2 hmut23 hni3

private theorem gzwv_int64_ofNat_inj_lt {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (h : Int64.ofNat x = Int64.ofNat y) : x = y := by
  have := congrArg Int64.toInt h
  rw [int64_ofNat_toInt_of_lt hx, int64_ofNat_toInt_of_lt hy] at this; omega

theorem gzVacatePostHypW_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : GzVacatePostHypW prog gEnv m0 os0 := by
  intro m os gw hp sz ib o availIn hsz hin hni hav hgt hle rv m1 os1 hpo
  obtain ⟨⟨hC, hCF⟩, hW⟩ := hpo
  obtain ⟨g0, fl, r, g1, hargs0, hrv, hr, hposE, hflds, herr, _, hcase, hstep⟩ := hC
  simp only [List.cons.injEq, and_true] at hargs0
  obtain ⟨hb0, hfl0⟩ := hargs0
  cases hfl0
  have hg0 : g0.gzBid = gw.gzBid := by injection hb0 with h1; exact h1.symm
  have hg1 : g1.gzBid = gw.gzBid := hstep.2.2.2.1.trans hg0
  have hpos : 0 < sz := by omega
  obtain ⟨hin01, hsz1, hblk01, nextIn', a, hni1, hav1, hle', heq', hlt', hzero⟩ :=
    hcase sz _ availIn (by rw [hg0]; exact hsz) hpos (by rw [hg0]; exact hni) (by rw [hg0]; exact hav)
  rw [hg1] at hsz1 hni1 hav1
  have hin1 : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hW gw.gzBid sz rfl hsz hpos]; exact hin
  have hinv1 := hstep.2.2.2.2.2.1
  have hmode1 := hstep.2.2.2.2.2.2.1
  obtain ⟨hinw1, blk, hblk_m, _, hblk_p, hblk_sz⟩ :=
    gzw_in_of_field hinv1 hmode1 (by rw [hg1]; exact hsz1) hpos (by rw [hg1]; exact hin1)
  -- the pre-state: `in` bytes `[o, o + availIn)` initialised
  obtain ⟨gwp, _, hargsp, hstepP, _, _⟩ := hp
  have hgp : gwp.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsp; exact hargsp.symm
  have hblk0 : m1.blocks ib = m.blocks ib := hblk01 ib (by rw [← hin01]; exact hinw1)
  have hbytesM : ∀ j < availIn, ∃ u : UInt8, blk.bytes (o + j) = .byte u := by
    have hinvP := hstepP.2.1
    rcases hinvP with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
      f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
    rw [hstepP.2.2.1] at f1; cases f1
    rw [hgp, hsz] at f3; cases f3
    obtain ⟨_, _, inBid, inBlk, _, hin_m, _, _, hin_sz, _, hin_f, hwi, _⟩ := hwrite ⟨hpos, rfl⟩
    rw [hgp, hin] at hin_f; cases hin_f
    rw [← hblk0, hblk_m] at hin_m; cases hin_m
    obtain ⟨nI, aI, hnI, haI, hc⟩ := hwi rfl
    rw [hgp, hni] at hnI; cases hnI
    rw [hgp, hav] at haI; cases haI
    intro j hj
    rcases hc with ⟨h0, _⟩ | ⟨o', ho', hle'', hb'⟩
    · omega
    · injection ho' with _ ho''
      have := gzwv_int64_ofNat_inj_lt (Nat.lt_of_le_of_lt (by omega : o ≤ blk.size) (block_size_lt_2_63 blk))
        (Nat.lt_of_le_of_lt (by omega : o' ≤ blk.size) (block_size_lt_2_63 blk)) ho''
      subst this; exact hb' j hj
  -- the post-call `next_in`
  let q := o + (availIn - a)
  have hqa : q + a = o + availIn := by omega
  have hni1' : readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat q)) := by
    rcases Nat.lt_or_ge a availIn with hlt | hge
    · obtain ⟨ib', ioff, hnI, hnI', _⟩ := hlt' hlt
      injection hnI with h1 h2; subst h1 h2
      rw [hni1, hnI']
      have hoT := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : o ≤ blk.size) (block_size_lt_2_63 blk))
      rw [hoT]
      have hc : (o : Int) + ((availIn : Int) - (a : Int)) = ((o + (availIn - a) : Nat) : Int) := by omega
      rw [hc]; exact congrArg (fun x => some (Val.ptr ib x)) (congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _))
    · have hae : a = availIn := by omega
      rw [hni1, heq' hae]
      show some (Val.ptr ib (Int64.ofNat o)) = some (Val.ptr ib (Int64.ofNat (o + (availIn - a))))
      rw [show availIn - a = 0 by omega, Nat.add_zero]
  have hbytesQ : ∀ j < a, ∃ u : UInt8, blk.bytes (q + j) = .byte u := fun j hj => by
    have := hbytesM (availIn - a + j) (by omega)
    rwa [show o + (availIn - a + j) = q + j by omega] at this
  have hqT := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega : q ≤ blk.size) (block_size_lt_2_63 blk))
  have hgz_ne : ib ≠ gw.gzBid := fun e => (gzw_ne_in hinv1.1 hinw1 (b := g1.gzBid) (by simp [GzWitness.ownedList]))
    (hg1.trans e.symm)
  -- the `GzVacateMid` facts
  obtain ⟨plen, _, _, hpath1⟩ := hinv1.2.2.1
  have hgzblk1 := hinv1.2.1
  rw [hg1] at hgzblk1 hpath1
  have hsat0 := gzState_to_structAt_empty h hgzblk1 hpath1
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hst0 : StructAt prog.tags m1 gw.gzBid 136 zStreamSchema true FieldVals.empty := by
    have := gzState_strm_member hsat0 (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  have hmid : GzVacateMid prog m1 gw.gzBid ib sz a q blk :=
    ⟨hsat0, hst0, hsz1, hin1, hni1', hav1, hblk_m, hblk_p, by omega, hblk_sz, hgz_ne⟩
  -- shared assembly of `FrozenGzVacatePost`
  have hflds_skip : readIntField? prog.tags m1 (.ptr g1.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr g0.gzBid 0) "gz_state" "skip" := by
    unfold readIntField?; rw [hflds "skip" (by simp)]
  obtain ⟨g0', fl', g1', hargs', hF⟩ := hCF
  have hg0' : g0'.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs'; exact hargs'.1.symm
  have hg1' : g1'.gzBid = gw.gzBid := hF.1.2.2.2.1.trans hg0'
  have assemble : ∀ (m2 m3 : Mem) (rr : BitVec 32),
      MemMutRange m1 m2 ib 0 a →
      (∀ blk2, m2.blocks ib = some blk2 → ∀ j < a, ∃ u : UInt8, blk2.bytes j = .byte u) →
      MemMutRange m2 m3 gw.gzBid 136 144 →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
      (rr = 0 ∧ a ≤ sz) ∨ (rr = 1 ∧ sz < a) →
      FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 rr) m3 os1 := by
    intro m2 m3 rr hmut12 hbytes2 hmut23 hni3 hrr
    obtain ⟨Pst, _, hG, hX, hS⟩ := gzwStepPost_restore_at h hg1 hstep hsz1 hpos hin1 hav1 (by omega) hmut12 hbytes2 hmut23 hni3
    obtain ⟨_, Pfro', _, _, _⟩ := gzwStepPost_restore_at h hg1' hF.1 hsz1 hpos hin1 hav1 (by omega) hmut12 hbytes2 hmut23 hni3
    have hsz3 : readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
      unfold readNatField? at hsz1 ⊢; rw [hG "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz1
    have hav3 : readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a := by
      unfold readNatField? at hav1 ⊢; rw [hS "avail_in" _ (by gz_schema_field_tac) (by decide)]; exact hav1
    refine ⟨⟨g0, rr, g1, by rw [hg0], rfl, ?_, Pst, ?_, ?_, ?_, fun _ _ _ => hin01, ?_, ?_⟩,
      g0', g1', by rw [hg0'], Pfro' hF⟩
    · rcases hrr with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
    · rw [hg1, hsz3, hg0, hsz]
    · rw [← hflds_skip, hg1]; unfold readIntField?; rw [hG "skip" _ (by gz_schema_field_tac) (by decide)]
    · rw [← hposE, hg1]; unfold readIntField?; rw [hX "pos" (Or.inr (Or.inr rfl))]
    · intro hr0 sz' hsz' _
      rw [hg1, hsz3] at hsz'; cases hsz'
      refine ⟨.ptr ib 0, a, by rw [hg1]; exact hni3, by rw [hg1]; exact hav3, Or.inr ⟨0, ib, hinw1, rfl, ?_⟩⟩
      rcases hrr with ⟨_, hle0⟩ | ⟨rfl, _⟩
      · omega
      · exact absurd hr0 (by decide)
    · intro hr1
      rcases hrr with ⟨rfl, _⟩ | ⟨_, hlt⟩
      · exact absurd hr1 (by decide)
      have hr_comp : r.toInt = -1 := by
        rcases hr with h0 | h1
        · exact absurd (hzero (by decide) h0) (by omega)
        · exact h1
      obtain ⟨err', herr1, herr_ne⟩ := herr hr_comp
      refine ⟨err', sz, ib, a, ?_, herr_ne, by rw [hg1]; exact hsz3, hinw1, by rw [hg1]; exact hni3,
        by rw [hg1]; exact hav3, hlt⟩
      rw [hg1] at herr1 ⊢; unfold readIntField? at herr1 ⊢; rw [hG "err" _ (by gz_schema_field_tac) (by decide)]; exact herr1
  refine ⟨a, q, blk, hmid, fun ha0 m2 hmut hni2 => ?_, fun ha0 m2 m3 blk1 hle12 hoth12 hb1 hwa hmut23 hni3 rr hrr => ?_⟩
  · exact assemble m1 m2 0 (MemMutRange.refl m1 ib 0 a) (fun blk2 _ j hj => absurd hj (by omega)) hmut hni2
      (Or.inl ⟨rfl, by omega⟩)
  · have hlen : ((List.range a).map fun i => blk.bytes ((Int64.ofNat q).toInt.toNat + i)).length = a := by simp
    have hmut12 : MemMutRange m1 m2 ib 0 a := by
      refine ⟨hle12, hoth12, fun blk' hb' => ?_⟩
      rw [hblk_m] at hb'; cases hb'
      refine ⟨blk1, hb1, hwa.1, fun i hi => ?_⟩
      rw [hwa.2 i, ite_eq_right]
      rw [hlen]; simp only [Int64.toInt_zero, Int.toNat_zero]; omega
    have hbytes2 : ∀ blk2, m2.blocks ib = some blk2 → ∀ j < a, ∃ u : UInt8, blk2.bytes j = .byte u := by
      intro blk2 hb2 j hj
      rw [hb1] at hb2; cases hb2
      rw [hwa.2 j, ite_eq_left (by rw [hlen]; simp only [Int64.toInt_zero, Int.toNat_zero]; omega)]
      simp only [Int64.toInt_zero, Int.toNat_zero, Nat.sub_zero, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, hqT, Int.toNat_natCast]
      exact hbytesQ j hj
    exact assemble m2 m3 rr hmut12 hbytes2 hmut23 hni3
      (hrr.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h1, by omega⟩))

/-- **`gz_vacate`**, the `gz_vacate` field of `FrozenGzwriteSpecs` (frozen `GzVacatePre` / `FrozenGzVacatePost`),
from the `gz_comp` spec against `GzCompPostW`. -/
noncomputable def gzVacateSpecW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpecOfPostW h userExt C (gzVacatePostHypW_holds h)

end Zlib.Proof
