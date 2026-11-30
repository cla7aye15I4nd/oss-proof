import Zlib.Proof.Deflate.Fill.WindowInsLoop

/-!
# `fill_window` insertion-loop invariant data (`Zlib.Proof.DeflateFillWindowInsData`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Facts fixed for the whole insertion loop (memory at loop entry `m0`). -/
def FwInsStatic (_tags : TypeEnv) (m0 : Mem) (dw : DeflateWitness) (S L I0 hsh hm wk : Nat)
    (vals0 : FieldVals) (wblk pblk hblk : Block) : Prop :=
  vals0 "lookahead" = some (.int .u32 (BitVec.ofNat 32 L)) ∧
  vals0 "strstart" = some (.int .u32 (BitVec.ofNat 32 S)) ∧
  vals0 "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
  vals0 "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
  vals0 "window" = some (.ptr dw.winBid 0) ∧
  vals0 "prev" = some (.ptr dw.prevBid 0) ∧
  vals0 "head" = some (.ptr dw.headBid 0) ∧
  vals0 "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wk - 1))) ∧
  hsh ≤ 16 ∧ hm + 1 ≤ 65536 ∧ wk ≤ 15 ∧ I0 ≤ S ∧ S + L ≤ 65536 ∧ S + 263 ≤ 2 * 2 ^ wk ∧
  m0.blocks dw.winBid = some wblk ∧ S + L ≤ wblk.size ∧ (∀ j < S + L, ∃ u : UInt8, wblk.bytes j = .byte u) ∧
  m0.blocks dw.prevBid = some pblk ∧ pblk.perm = .rw ∧ 2 * 2 ^ wk ≤ pblk.size ∧ pblk.baseAddr.toNat % 2 = 0 ∧
  m0.blocks dw.headBid = some hblk ∧ hblk.perm = .rw ∧ 2 * (hm + 1) ≤ hblk.size ∧ hblk.baseAddr.toNat % 2 = 0 ∧
  dw.stBid ≠ dw.winBid ∧ dw.stBid ≠ dw.prevBid ∧ dw.stBid ≠ dw.headBid ∧
  dw.winBid ≠ dw.prevBid ∧ dw.winBid ≠ dw.headBid ∧ dw.prevBid ≠ dw.headBid

/-- Facts relating the loop-entry memory `m0` to the current memory `m1` (`ins` positions left). -/
def FwInsData (tags : TypeEnv) (m0 m1 : Mem) (os : OSState) (dw : DeflateWitness) (S I0 ins hm wk : Nat)
    (vals0 vals1 : FieldVals) : Prop :=
  StructAt tags m1 dw.stBid 0 internalStateSchema true vals1 ∧
  (∀ f, f ≠ "insert" → f ≠ "ins_h" → vals1 f = vals0 f) ∧
  vals1 "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) ∧
  (∃ H : BitVec 32, vals1 "ins_h" = some (.int .u32 H) ∧ H.toNat ≤ hm) ∧
  (∃ w : List String, (∀ f ∈ w, f = "insert" ∨ f = "ins_h") ∧
    StBytesOutside m0 m1 dw.stBid 0 internalStateSchema w) ∧
  LocalEffect m0 m1 os os [] (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid)
    (fun _ => False) (fun _ => False) ∧
  (∀ A B, FwHashState tags m0 dw.headBid dw.prevBid (hm + 1) (2 ^ wk) S I0 A B →
    FwHashState tags m1 dw.headBid dw.prevBid (hm + 1) (2 ^ wk) S ins A B) ∧
  (∀ i < hm + 1, ∃ hv : BitVec 16,
    Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv)) ∧
  (∀ len, NonPtrBytes m0 dw.prevBid len → NonPtrBytes m1 dw.prevBid len) ∧
  (∀ A B T, S + 2 ≤ T + ins → FwHorizon tags m0 dw.headBid (hm + 1) (2 ^ wk) T A B →
    FwHorizon tags m1 dw.headBid (hm + 1) (2 ^ wk) T A B)

/-- A `u16` store into `[lo, lo + 2)` that reads back as an integer keeps the block non-pointer. -/
theorem fw_nonPtr_mut {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk : Block} {lo len : Nat}
    (hb : m.blocks b = some blk) (hlo2 : lo + 2 ≤ blk.size)
    (hmut : MemMutRange m m' b lo (lo + 2))
    (hrd : ∃ hv : BitVec 16, Sem.readVal tags m' b (Int64.ofNat lo) (.int .u16) = some (.int .u16 hv))
    (h : NonPtrBytes m b len) : NonPtrBytes m' b len := by
  obtain ⟨blk0, hb0, hby⟩ := h
  rw [hb] at hb0; cases hb0
  obtain ⟨blk', hb', hmeta, hout⟩ := hmut.2.2 blk hb
  refine ⟨blk', hb', fun j hj => ?_⟩
  by_cases hin : lo ≤ j ∧ j < lo + 2
  · obtain ⟨hv, hrv⟩ := hrd
    have hlim := blk'.sizeLt; rw [ptrDiffLimit_val] at hlim
    have hsz := hmeta.1
    have hoff := int64_ofNat_toInt_dw (n := lo) (by omega)
    have hnat : (Int64.ofNat lo).toInt.toNat = lo := by rw [hoff, Int.toNat_natCast]
    have hin' : Mem.inBounds blk' (Int64.ofNat lo) 2 = true :=
      inBounds_iff.mpr ⟨by omega, by rw [hnat, hmeta.1]; omega⟩
    have hrb := readBytes_of_bounds hb' hin'
    rw [hnat] at hrb
    change m'.readBytes b (Int64.ofNat lo) 2 = some [blk'.bytes (lo + 0), blk'.bytes (lo + 1)] at hrb
    rw [Nat.add_zero] at hrb
    obtain ⟨bs, hrb', v', hdec, _⟩ := readVal_u16_inv_dw hb' hrv
    rw [hrb] at hrb'; cases hrb'
    obtain ⟨h0, h1⟩ := decodeInt_u16_bytes_dw hdec
    rcases (by omega : j = lo ∨ j = lo + 1) with rfl | rfl
    · exact Or.inr h0
    · exact Or.inr h1
  · rw [hout j (by omega)]; exact hby j hj

/-- Block facts transported along a `LocalEffect` that only mutates `st`, `prev`, `head`. -/
theorem fwIns_blocks {tags : TypeEnv} {m0 m1 : Mem} {os : OSState} {dw : DeflateWitness}
    {S L I0 hsh hm wk : Nat} {vals0 : FieldVals} {wblk pblk hblk : Block}
    (hst : FwInsStatic tags m0 dw S L I0 hsh hm wk vals0 wblk pblk hblk)
    (heff : LocalEffect m0 m1 os os [] (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)) :
    m1.blocks dw.winBid = some wblk ∧
    (∃ pblk', m1.blocks dw.prevBid = some pblk' ∧ pblk'.perm = .rw ∧ 2 * 2 ^ wk ≤ pblk'.size ∧
      pblk'.baseAddr.toNat % 2 = 0) ∧
    (∃ hblk', m1.blocks dw.headBid = some hblk' ∧ hblk'.perm = .rw ∧ 2 * (hm + 1) ≤ hblk'.size ∧
      hblk'.baseAddr.toNat % 2 = 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwb, _, _, hpb, hpp, hpsz, hpev, hhb, hhp, hhsz, hhev,
    hne_sw, _, _, hne_wp, hne_wh, _⟩ := hst
  refine ⟨(heff.2.2.1 dw.winBid (by simp [hwb]) (touchesBlock_nil _) ?_ id).trans hwb, ?_, ?_⟩
  · rintro (h | h | h)
    · exact hne_sw h.symm
    · exact hne_wp h
    · exact hne_wh h
  · obtain ⟨pblk', hpb', hmeta, _⟩ := heff.2.2.2.1 dw.prevBid pblk hpb (Or.inr (Or.inr (Or.inl rfl))) id
    exact ⟨pblk', hpb', hmeta.2.2.1.trans hpp, hmeta.1 ▸ hpsz, hmeta.2.2.2.2 ▸ hpev⟩
  · obtain ⟨hblk', hhb', hmeta, _⟩ := heff.2.2.2.1 dw.headBid hblk hhb (Or.inr (Or.inr (Or.inr rfl))) id
    exact ⟨hblk', hhb', hmeta.2.2.1.trans hhp, hmeta.1 ▸ hhsz, hmeta.2.2.2.2 ▸ hhev⟩

/-- One `INSERT_STRING` iteration re-establishes `FwInsData` with `insert` decremented. -/
theorem fwInsData_step {tags : TypeEnv} {m0 m1 mA m1' m2 m3 : Mem} {os : OSState} {dw : DeflateWitness}
    {S L I0 ins hsh hm wk : Nat} {vals0 vals1 : FieldVals} {wblk pblk hblk pblkC hblkC : Block}
    {H' : BitVec 32} {hv : BitVec 16}
    (hst : FwInsStatic tags m0 dw S L I0 hsh hm wk vals0 wblk pblk hblk)
    (hd : FwInsData tags m0 m1 os dw S I0 ins hm wk vals0 vals1)
    (hins1 : 1 ≤ ins) (hinsI : ins ≤ I0)
    (shbA : SymHeap1B tags m1 os mA os dw.stBid 0 internalStateSchema (vals1.set "ins_h" (.int .u32 H')) ["ins_h"])
    (hH' : H'.toNat ≤ hm)
    (hpbC : mA.blocks dw.prevBid = some pblkC) (hpszC : 2 * 2 ^ wk ≤ pblkC.size)
    (hhbC : mA.blocks dw.headBid = some hblkC) (hhszC : 2 * (hm + 1) ≤ hblkC.size)
    (hhv : Sem.readVal tags mA dw.headBid (Int64.ofNat (2 * H'.toNat)) (.int .u16) = some (.int .u16 hv))
    (hmut1 : MemMutRange mA m1' dw.prevBid (2 * ((S - ins) % 2 ^ wk)) (2 * ((S - ins) % 2 ^ wk) + 2))
    (hrd_same1 : Sem.readVal tags m1' dw.prevBid (Int64.ofNat (2 * ((S - ins) % 2 ^ wk))) (.int .u16) =
      some (.int .u16 hv))
    (hrd_oth1 : ∀ j, j ≠ (S - ins) % 2 ^ wk → 2 * j + 2 ≤ pblkC.size →
      Sem.readVal tags m1' dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags mA dw.prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hmut2 : MemMutRange m1' m2 dw.headBid (2 * H'.toNat) (2 * H'.toNat + 2))
    (hrd_same2 : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * H'.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (S - ins))))
    (hrd_oth2 : ∀ j, j ≠ H'.toNat → 2 * j + 2 ≤ hblkC.size →
      Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m1' dw.headBid (Int64.ofNat (2 * j)) (.int .u16))
    (hs3 : StructAt tags m3 dw.stBid 0 internalStateSchema true
      ((vals1.set "ins_h" (.int .u32 H')).set "insert" (.int .u32 (BitVec.ofNat 32 (ins - 1)))))
    (hmut3 : MemMutRange m2 m3 dw.stBid ((0 : Int64).toInt.toNat + 5932) ((0 : Int64).toInt.toNat + 5932 + 4)) :
    FwInsData tags m0 m3 os dw S I0 (ins - 1) hm wk vals0
      ((vals1.set "ins_h" (.int .u32 H')).set "insert" (.int .u32 (BitVec.ofNat 32 (ins - 1)))) := by
  obtain ⟨_, ⟨pblk', hpb', _⟩, ⟨hblk', hhb', _⟩⟩ := fwIns_blocks hst hd.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hIS, _, hS2w, _, _, _, _, _, _, _, _, _, _, _,
    _, hne_sp, hne_sh, _, _, hne_ph⟩ := hst
  obtain ⟨hs1, hfeq, _, _, ⟨w, hw, hbo⟩, heff, hhash, hrd, hnp, hhz⟩ := hd
  have hf_ins : internalStateSchema.field? "insert" = some ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  have hA_hd : mA.blocks dw.headBid = m1.blocks dw.headBid :=
    shbA.sh.eff_block.2.2.1 dw.headBid (by simp [hhb']) (touchesBlock_nil _) (fun h => hne_sh h.symm) id
  have hA_pv : mA.blocks dw.prevBid = m1.blocks dw.prevBid :=
    shbA.sh.eff_block.2.2.1 dw.prevBid (by simp [hpb']) (touchesBlock_nil _) (fun h => hne_sp h.symm) id
  have h1'_hd : m1'.blocks dw.headBid = mA.blocks dw.headBid := hmut1.2.1 dw.headBid (Ne.symm hne_ph)
  have h1'_st : m1'.blocks dw.stBid = mA.blocks dw.stBid := hmut1.2.1 dw.stBid hne_sp
  have h2_pv : m2.blocks dw.prevBid = m1'.blocks dw.prevBid := hmut2.2.1 dw.prevBid hne_ph
  have h2_st : m2.blocks dw.stBid = m1'.blocks dw.stBid := hmut2.2.1 dw.stBid hne_sh
  have h3_hd : m3.blocks dw.headBid = m2.blocks dw.headBid := hmut3.2.1 dw.headBid (Ne.symm hne_sh)
  have h3_pv : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmut3.2.1 dw.prevBid (Ne.symm hne_sp)
  have hm2_st : m2.blocks dw.stBid = mA.blocks dw.stBid := h2_st.trans h1'_st
  have hs2 : StructAt tags m2 dw.stBid 0 internalStateSchema true (vals1.set "ins_h" (.int .u32 H')) :=
    shbA.sh.sAt.of_blocks_eq hm2_st
  have hstr2w : S - ins < 2 * 2 ^ wk := by omega
  have hstr16 : S - ins < 65536 := by omega
  refine ⟨hs3, fun f h1 h2 => ?_, FieldVals.set_self _ _ _,
    ⟨H', by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self], hH'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FieldVals.set_ne _ _ h1, FieldVals.set_ne _ _ h2]; exact hfeq f h1 h2
  · have hbA := StBytesOutside.trans hs1.blk_some hbo shbA.bytesOut
    have hb2 := StBytesOutside.of_blocks_eq hm2_st hbA
    have hb3 := (SymHeap1B.step_writeField (SymHeap1B.init (os := os) hs2) hf_ins hs3 hmut3).bytesOut
    refine ⟨(w ++ ["ins_h"]) ++ ["insert"], fun f hf => ?_, StBytesOutside.trans hs2.blk_some hb2 hb3⟩
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (hf | hf) | hf
    · exact hw f hf
    · exact Or.inr hf
    · exact Or.inl hf
  · have e1 := shbA.sh.eff_block
    have e2 : LocalEffect mA m1' os os [] (fun b => b = dw.prevBid) (fun _ => False) (fun _ => False) :=
      (LocalEffect.of_memMutRange (os := os) hmut1 (by simp [hpbC])).range_to_block1
    have e3 : LocalEffect m1' m2 os os [] (fun b => b = dw.headBid) (fun _ => False) (fun _ => False) :=
      (LocalEffect.of_memMutRange (os := os) hmut2 (by simp [h1'_hd, hhbC])).range_to_block1
    obtain ⟨stb2, hstb2⟩ := hs2.blk_some
    have e4 : LocalEffect m2 m3 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
      (LocalEffect.of_memMutRange (os := os) hmut3 (by simp [hstb2])).range_to_block1
    refine LocalEffect.trans_blocks_noAlloc (LocalEffect.trans_blocks_noAlloc (LocalEffect.trans_blocks_noAlloc
      (LocalEffect.trans_blocks_noAlloc heff e1 (fun _ h => h) (fun _ h => Or.inl h))
      e2 (fun _ h => h) (fun _ h => Or.inr (Or.inl h))) e3 (fun _ h => h) (fun _ h => Or.inr (Or.inr h)))
      e4 (fun _ h => h) (fun _ h => Or.inl h)
  · intro A B h0
    have hA := FwHashState.congr_blocks hA_hd hA_pv (hhash A B h0)
    have h2 := fwHashState_insert_step (insH := H'.toNat) (str := S - ins) (by omega) (Nat.two_pow_pos wk)
      (by omega) hins1 hstr2w hstr16 hhv hrd_same2
      (fun i hi hne => (hrd_oth2 i hne (by omega)).trans (readVal_eq_of_blocks_eq tags h1'_hd _ _))
      ((readVal_eq_of_blocks_eq tags h2_pv _ _).trans hrd_same1)
      (fun j hj hne => (readVal_eq_of_blocks_eq tags h2_pv _ _).trans (hrd_oth1 j hne (by omega))) hA
    exact FwHashState.congr_blocks h3_hd h3_pv h2
  · intro i hi
    by_cases hiH : i = H'.toNat
    · subst hiH; exact ⟨_, (readVal_eq_of_blocks_eq tags h3_hd _ _).trans hrd_same2⟩
    · obtain ⟨hv0, hrv0⟩ := hrd i hi
      exact ⟨hv0, by
        rw [readVal_eq_of_blocks_eq tags h3_hd, hrd_oth2 i hiH (by omega), readVal_eq_of_blocks_eq tags h1'_hd,
          readVal_eq_of_blocks_eq tags hA_hd]
        exact hrv0⟩
  · intro len h0
    have h1 : NonPtrBytes mA dw.prevBid len := NonPtrBytes.congr_block hA_pv (hnp len h0)
    have h2 : NonPtrBytes m1' dw.prevBid len :=
      fw_nonPtr_mut hpbC (by have : (S - ins) % 2 ^ wk < 2 ^ wk := Nat.mod_lt _ (Nat.two_pow_pos wk); omega)
        hmut1 ⟨hv, hrd_same1⟩ h1
    exact NonPtrBytes.congr_block h3_pv (NonPtrBytes.congr_block h2_pv h2)
  · intro A B T hT h0
    have hA := FwHorizon.congr_blocks hA_hd (hhz A B T (by omega) h0)
    have h2 := FwHorizon.insert_step (insH := H'.toNat) (str := S - ins) hstr16 (by omega) hrd_same2
      (fun i hi hne => (hrd_oth2 i hne (by omega)).trans (readVal_eq_of_blocks_eq tags h1'_hd _ _)) hA
    exact FwHorizon.congr_blocks h3_hd h2

end Zlib.Proof
