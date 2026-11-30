import Zlib.Proof.Deflate.Blocks.Fast.InsLoop2
import Zlib.Proof.Deflate.Blocks.Fast.LmPre
import Zlib.Proof.Deflate.Blocks.Fast.MatchGlue

/-!
# `deflate_fast` insert loop: the hash-chain state across the insertions
(`Zlib.Proof.DeflateBlocksFastInsGlue`)

`dbD4_HG m hb pb hs ws b` is the hash-chain part of `DeflateStateInv` at bound `b` with no pending
insert: `ValidPrevChain` at `b`, and every `head` entry is `0` or `< b` and `< 2 * w_size`.
`dbD4_hg_insert` is one `INSERT_STRING` at position `p = b` (bound `p → p + 1`);
`dbD4_hist_hg` iterates it over B3's loop history `dbQ4_Hist`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem dbD4_u16_inj {a b : BitVec 16}
    (h : (some (Val.int IntKind.u16 a) : Option Val) = some (.int .u16 b)) : a = b :=
  eq_of_heq (Val.int.inj (Option.some.inj h)).2

/-- A `u16` read at an even offset outside the mutated range is unchanged. -/
theorem dbD4_mmr_read_u16 {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk : Block} {k j : Nat}
    (hmm : MemMutRange m m' b (2 * k) (2 * k + 2)) (hb : m.blocks b = some blk) (hjk : j ≠ k)
    (hj : 2 * j < 2 ^ 63) :
    Sem.readVal tags m' b (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal tags m b (Int64.ofNat (2 * j)) (.int .u16) := by
  obtain ⟨blk', hb', hme, hby⟩ := hmm.2.2 blk hb
  refine readVal_eq_of_bytes_agree_dw hb hb' hme.1 hme.2.2.2.2 (fun i hi => ?_)
  rw [sizeofTy_int] at hi
  dsimp only [IntKind.bytes, IntKind.bits] at hi
  rw [int64_ofNat_toInt_dw hj, Int.toNat_natCast]
  exact hby _ (by omega)

/-- The `u16` written by `BlockWrittenAt` reads back. -/
theorem dbD4_bwa_read_u16 {tags : TypeEnv} {m m' : Mem} {b : BlockId} {blk blk' : Block} {k : Nat}
    {v : BitVec 16}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk') (hrw : blk.perm = .rw)
    (hev : blk.baseAddr.toNat % 2 = 0) (hk : 2 * k + 2 ≤ blk.size)
    (hbw : BlockWrittenAt blk blk' (Int64.ofNat (2 * k)) (Mem.encodeInt .u16 v)) :
    Sem.readVal tags m' b (Int64.ofNat (2 * k)) (.int .u16) = some (.int .u16 v) := by
  obtain ⟨mW, blkW, _, hbW, hbwW, _, hrdW, _⟩ :=
    writeVal_u16_even_spec (tags := tags) (ty := .int .u16) (val := v) hb hrw hev hk rfl rfl
  rw [← hrdW]
  refine readVal_eq_of_bytes_agree_dw hbW hb' (hbw.1.1.trans hbwW.1.1.symm)
    (hbw.1.2.2.2.2.trans hbwW.1.2.2.2.2.symm) (fun i _ => ?_)
  rw [hbw.2, hbwW.2]

/-- Hash-chain state at bound `b` with no pending insert. -/
def dbD4_HG (tags : TypeEnv) (m : Mem) (hb pb : BlockId) (hs ws b : Nat) : Prop :=
  ValidPrevChain tags m hb pb hs ws b ∧
  ∀ i < hs, ∃ hv : BitVec 16, Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    (hv.toNat = 0 ∨ hv.toNat < b) ∧ hv.toNat < 2 * ws

theorem dbD4_HG.congr {tags : TypeEnv} {m m' : Mem} {hb pb : BlockId} {hs ws b : Nat}
    (hhd : m'.blocks hb = m.blocks hb) (hpv : m'.blocks pb = m.blocks pb)
    (h : dbD4_HG tags m hb pb hs ws b) : dbD4_HG tags m' hb pb hs ws b :=
  ⟨h.1.congr_blocks hhd hpv, fun i hi => by
    obtain ⟨hv, hr, h1, h2⟩ := h.2 i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hr, h1, h2⟩⟩

/-- One `INSERT_STRING` at position `p` (the current bound). -/
theorem dbD4_hg_insert {tags : TypeEnv} {m m' : Mem} {hb pb : BlockId} {hs ws p insH : Nat}
    {oldHv : BitVec 16}
    (hg : dbD4_HG tags m hb pb hs ws p) (hinsH : insH < hs) (hwpos : 0 < ws)
    (hp16 : p < 65536) (hp2w : p < 2 * ws)
    (hold : Sem.readVal tags m hb (Int64.ofNat (2 * insH)) (.int .u16) = some (.int .u16 oldHv))
    (hnew : Sem.readVal tags m' hb (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 p)))
    (hoth : ∀ i < hs, i ≠ insH →
      Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16))
    (hnpv : Sem.readVal tags m' pb (Int64.ofNat (2 * (p % ws))) (.int .u16) = some (.int .u16 oldHv))
    (hopv : ∀ j < ws, j ≠ p % ws →
      Sem.readVal tags m' pb (Int64.ofNat (2 * j)) (.int .u16) = Sem.readVal tags m pb (Int64.ofNat (2 * j)) (.int .u16)) :
    dbD4_HG tags m' hb pb hs ws (p + 1) := by
  obtain ⟨hv, hh⟩ := hg
  have v1 := validPrevChain_add 1 hv (fun i hi x hx => by
    obtain ⟨y, hy, hc, _⟩ := hh i hi
    rw [hy] at hx
    have := dbD4_u16_inj hx
    subst this
    omega)
  obtain ⟨v2, hs2⟩ := validPrevChain_insert_step (str := p) (ins := 1) (strstart := p + 1) hinsH hwpos rfl
    (Nat.le_refl 1) hp16 hold hnew hoth hnpv hopv v1
    (fun i hi => by obtain ⟨y, hy, hc, _⟩ := hh i hi; exact ⟨y, hy, by omega⟩)
  refine ⟨v2, fun i hi => ?_⟩
  obtain ⟨y, hy, hc⟩ := hs2 i hi
  refine ⟨y, hy, by omega, ?_⟩
  by_cases hii : i = insH
  · subst hii
    rw [hnew] at hy
    have := dbD4_u16_inj hy
    subst this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp16]; exact hp2w
  · rw [hoth i hi hii] at hy
    obtain ⟨z, hz, _, hz2⟩ := hh i hi
    rw [hz] at hy
    have := dbD4_u16_inj hy
    subst this
    exact hz2

theorem dbD4_iml_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["ins_h", "match_length", "strstart"] : List String)) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 160)) ||
      (decide (164 ≤ f.off) && decide (f.off + f.sz ≤ 172)) || decide (176 ≤ f.off)) = true := by
  decide

theorem dbD4_iml_field_untouched {fld : String} (hnf : fld ∉ (["ins_h", "match_length", "strstart"] : List String))
    {P : Nat → Prop} (hP : ∀ i, P i → (128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 164) ∨ (172 ≤ i ∧ i < 176)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ P (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbD4_iml_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  have hm := hP _ hmod
  rcases this with (((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h
  · exact hnf h
  all_goals omega

/-- `dbQ4_Step` with the two mask values recorded `< 2^32` (B3's `dbQ4_Step` omits this; without it
the step's `W ≤ hash_mask` does not bound the inserted bucket by `hash_size`). -/
def dbD4_StepB (tags : TypeEnv) (stBid : BlockId) (m : Mem) (c : Nat) (m' : Mem) : Prop :=
  ∃ (hm wm : Nat), hm < 2 ^ 32 ∧ wm < 2 ^ 32 ∧ ∃ (pb hb : BlockId) (pblk hblk blkP blkH : Block) (ma m1 m2 m3 : Mem) (W : BitVec 32)
    (I : Nat) (oldHv : BitVec 16) (j : Nat),
    readField? tags m (.ptr stBid 0) "internal_state" "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) ∧
    readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
    m.blocks pb = some pblk ∧ m.blocks hb = some hblk ∧
    BlkMut m ma stBid (fun i => 172 ≤ i ∧ i < 172 + 4) ∧
    Sem.readVal tags ma stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (c + 1))) ∧
    W.toNat ≤ hm ∧ BlkMut ma m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) ∧
    Sem.readVal tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) ∧
    Sem.readVal tags ma hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) ∧
    I = (c + 1) &&& wm ∧ m2.blocks pb = some blkP ∧
    BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) ∧
    MemMutRange m1 m2 pb (2 * I) (2 * I + 2) ∧
    m3.blocks hb = some blkH ∧
    BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 (c + 1))) ∧
    MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) ∧
    BlkMut m3 m' stBid (fun i => 160 ≤ i ∧ i < 160 + 4) ∧
    Sem.readVal tags m3 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j)) ∧
    Sem.readVal tags m' stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (j - 1)))

/-- `dbQ4_Hist` over `dbD4_StepB`. -/
inductive dbD4_HistB (tags : TypeEnv) (stBid : BlockId) : Mem → Nat → Mem → Nat → Prop where
  | refl (m : Mem) (c : Nat) : dbD4_HistB tags stBid m c m c
  | step {m m' m'' : Mem} {c c' : Nat} :
      dbD4_HistB tags stBid m c m' c' → dbD4_StepB tags stBid m' c' m'' → dbD4_HistB tags stBid m c m'' (c' + 1)

/-- What is carried along the loop history: the pointer / mask fields, the `head` / `prev` blocks'
metadata, `prev`'s non-pointer bytes, and the hash state at bound `c + 1`. -/
def dbD4_P (tags : TypeEnv) (stBid hb pb : BlockId) (hs ws : Nat) (hblk0 pblk0 : Block) (m : Mem) (c : Nat) : Prop :=
  readField? tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) ∧
  readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
  readField? tags m (.ptr stBid 0) "internal_state" "hash_mask" = some (.int .u32 (BitVec.ofNat 32 (hs - 1))) ∧
  readField? tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 (ws - 1))) ∧
  (∃ s, m.blocks stBid = some s) ∧
  (∃ hblk, m.blocks hb = some hblk ∧ BlockMetaEq hblk0 hblk) ∧
  (∃ pblk, m.blocks pb = some pblk ∧ BlockMetaEq pblk0 pblk) ∧
  NonPtrBytes m pb (2 * ws) ∧
  dbD4_HG tags m hb pb hs ws (c + 1) ∧
  (∃ ih, readNatField? tags m (.ptr stBid 0) "internal_state" "ins_h" = some ih ∧ ih < hs)

private theorem dbD4_rf_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) {x : Option Val}
    (h1 : x = some (.int .u32 (BitVec.ofNat 32 a))) (h2 : x = some (.int .u32 (BitVec.ofNat 32 b))) : a = b := by
  rw [h1] at h2
  have h3 := congrArg BitVec.toNat (eq_of_heq (Val.int.inj (Option.some.inj h2)).2)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3

/-- One loop iteration (`dbD4_StepB`) keeps `dbD4_P`, inserting position `c + 1`. -/
theorem dbD4_step_P {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws wbits : Nat} {hblk0 pblk0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hws : ws = 2 ^ wbits) (hwb : wbits ≤ 15) (hhs1 : 1 ≤ hs) (hhs32 : hs ≤ 2 ^ 16)
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hhrw : hblk0.perm = .rw) (hhev : hblk0.baseAddr.toNat % 2 = 0) (hhsz : 2 * hs ≤ hblk0.size)
    (hprw : pblk0.perm = .rw) (hpev : pblk0.baseAddr.toNat % 2 = 0) (hpsz : 2 * ws ≤ pblk0.size)
    {m m' : Mem} {c : Nat} (hp16 : c + 1 < 65536) (hp2w : c + 1 < 2 * ws)
    (hP : dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m c) (hS : dbD4_StepB tags stBid m c m') :
    dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m' (c + 1) := by
  obtain ⟨r_pv, r_hd, r_hm, r_wm, ⟨s, hs0⟩, ⟨hblk, hhb, hhme⟩, ⟨pblk, hpb, hpme⟩, hnp, hg, _⟩ := hP
  obtain ⟨hm, wm, hm32, wm32, pbS, hbS, pblkS, hblkS, blkP, blkH, ma, m1, m2, m3, W, I, oldHv, j,
    s_hm, s_wm, s_pv, s_hd, s_pb, s_hb, hbma, _, hW, hbm1, hrd1, hold, hI, hpb2, hbwP, hmmP,
    hhb3, hbwH, hmmH, hbm3, _, _⟩ := hS
  have hws_pos : 0 < ws := by rw [hws]; exact Nat.two_pow_pos _
  have hws16 : ws ≤ 2 ^ 15 := by rw [hws]; exact Nat.pow_le_pow_right (by decide) hwb
  -- identify the step's pointers / masks with ours
  have epb : pbS = pb := by
    have := Option.some.inj (s_pv.symm.trans r_pv); injection this
  have ehb : hbS = hb := by
    have := Option.some.inj (s_hd.symm.trans r_hd); injection this
  subst pbS hbS
  have ehm : hm = hs - 1 := by
    have h1 := s_hm.symm.trans r_hm
    have := congrArg BitVec.toNat (eq_of_heq (Val.int.inj (Option.some.inj h1)).2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hs - 1 < 2 ^ 32),
      Nat.mod_eq_of_lt hm32] at this
  have ewm : wm = ws - 1 := by
    have h1 := s_wm.symm.trans r_wm
    have := congrArg BitVec.toNat (eq_of_heq (Val.int.inj (Option.some.inj h1)).2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ws - 1 < 2 ^ 32),
      Nat.mod_eq_of_lt wm32] at this
  subst ehm ewm
  rw [hpb, Option.some.injEq] at s_pb; subst pblk
  rw [hhb, Option.some.injEq] at s_hb; subst hblk
  have hWlt : W.toNat < hs := by omega
  have hIeq : I = (c + 1) % ws := by
    rw [hI, hws, Nat.and_two_pow_sub_one_eq_mod]
  have hIlt : I < ws := by rw [hIeq]; exact Nat.mod_lt _ hws_pos
  -- block equalities along `m → ma → m1 → m2 → m3 → m'`
  have e_ma_h : ma.blocks hb = m.blocks hb := hbma.otherEq _ (Ne.symm hne_sh)
  have e_ma_p : ma.blocks pb = m.blocks pb := hbma.otherEq _ (Ne.symm hne_sp)
  have e_m1_h : m1.blocks hb = ma.blocks hb := hbm1.otherEq _ (Ne.symm hne_sh)
  have e_m1_p : m1.blocks pb = ma.blocks pb := hbm1.otherEq _ (Ne.symm hne_sp)
  have e_m2_h : m2.blocks hb = m1.blocks hb := hmmP.2.1 _ (Ne.symm hne_ph)
  have e_m2_s : m2.blocks stBid = m1.blocks stBid := hmmP.2.1 _ hne_sp
  have e_m3_p : m3.blocks pb = m2.blocks pb := hmmH.2.1 _ hne_ph
  have e_m3_s : m3.blocks stBid = m2.blocks stBid := hmmH.2.1 _ hne_sh
  have e_f_h : m'.blocks hb = m3.blocks hb := hbm3.otherEq _ (Ne.symm hne_sh)
  have e_f_p : m'.blocks pb = m3.blocks pb := hbm3.otherEq _ (Ne.symm hne_sp)
  have hhb1 : m1.blocks hb = some hblkS := e_m1_h.trans (e_ma_h.trans hhb)
  have hpb1 : m1.blocks pb = some pblkS := e_m1_p.trans (e_ma_p.trans hpb)
  have hhb2 : m2.blocks hb = some hblkS := e_m2_h.trans hhb1
  have hpb3 : m3.blocks pb = some blkP := e_m3_p.trans hpb2
  -- the new / unchanged reads at `m3`
  have hnew : Sem.readVal tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (c + 1))) :=
    dbD4_bwa_read_u16 hhb2 hhb3 (hhme.2.2.1.trans hhrw) (by rw [hhme.2.2.2.2]; exact hhev)
      (by rw [hhme.1]; omega) hbwH
  have hoth : ∀ i < hs, i ≠ W.toNat →
      Sem.readVal tags m3 hb (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) := fun i hi hne => by
    rw [dbD4_mmr_read_u16 hmmH hhb2 hne (by omega), readVal_eq_of_blocks_eq tags (e_m2_h.trans (e_m1_h.trans e_ma_h))]
  have hold' : Sem.readVal tags m hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) := by
    rw [← readVal_eq_of_blocks_eq tags e_ma_h]; exact hold
  have hnpv : Sem.readVal tags m3 pb (Int64.ofNat (2 * ((c + 1) % ws))) (.int .u16) = some (.int .u16 oldHv) := by
    rw [readVal_eq_of_blocks_eq tags e_m3_p, ← hIeq]
    exact dbD4_bwa_read_u16 hpb1 hpb2 (hpme.2.2.1.trans hprw) (by rw [hpme.2.2.2.2]; exact hpev)
      (by rw [hpme.1]; omega) hbwP
  have hopv : ∀ j < ws, j ≠ (c + 1) % ws →
      Sem.readVal tags m3 pb (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m pb (Int64.ofNat (2 * j)) (.int .u16) := fun j hj hne => by
    rw [readVal_eq_of_blocks_eq tags e_m3_p, dbD4_mmr_read_u16 hmmP hpb1 (by rw [hIeq]; exact hne) (by omega),
      readVal_eq_of_blocks_eq tags (e_m1_p.trans e_ma_p)]
  have hg3 := dbD4_hg_insert hg hWlt hws_pos hp16 hp2w hold' hnew hoth hnpv hopv
  -- field reads at `m'`
  obtain ⟨sa, hsa, _, _⟩ := hbma.blkRel s hs0
  obtain ⟨s1', hs1', _, _⟩ := hbm1.blkRel sa hsa
  have hs3 : m3.blocks stBid = some s1' := e_m3_s.trans (e_m2_s.trans hs1')
  have hrf : ∀ fld, fld ∉ (["ins_h", "match_length", "strstart"] : List String) →
      readField? tags m' (.ptr stBid 0) "internal_state" fld = readField? tags m (.ptr stBid 0) "internal_state" fld :=
    fun fld hnf => by
      rw [hbm3.readField?_unchanged hok hcs hs3 (dbD4_iml_field_untouched hnf (fun i h => Or.inr (Or.inl h))),
        readField?_congr_block tags e_m3_s, readField?_congr_block tags e_m2_s,
        hbm1.readField?_unchanged hok hcs hsa (dbD4_iml_field_untouched hnf (fun i h => Or.inl h)),
        hbma.readField?_unchanged hok hcs hs0 (dbD4_iml_field_untouched hnf (fun i h => Or.inr (Or.inr h)))]
  have hih' : readNatField? tags m' (.ptr stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ W.isLt
    rw [hbm3.readVal_nat_unchanged (off := 128) hs3 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      readVal_eq_of_blocks_eq tags (e_m3_s.trans e_m2_s), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hrd1
  refine ⟨(hrf "prev" (by decide)).trans r_pv, (hrf "head" (by decide)).trans r_hd,
    (hrf "hash_mask" (by decide)).trans r_hm, (hrf "w_mask" (by decide)).trans r_wm, ?_, ?_, ?_, ?_, ?_,
    ⟨W.toNat, hih', hWlt⟩⟩
  · obtain ⟨sf, hsf, _, _⟩ := hbm3.blkRel s1' hs3
    exact ⟨sf, hsf⟩
  · exact ⟨blkH, e_f_h.trans hhb3, hhme.trans hbwH.1⟩
  · exact ⟨blkP, e_f_p.trans hpb3, hpme.trans hbwP.1⟩
  · have hnp1 : NonPtrBytes m1 pb (2 * ws) := hnp.congr_block (e_m1_p.trans e_ma_p)
    have hnp2 := fw_nonPtr_mut (tags := tags) hpb1 (by rw [hpme.1]; omega) hmmP
      ⟨oldHv, by (try rw [hIeq]); rw [← readVal_eq_of_blocks_eq tags e_m3_p]; exact hnpv⟩ hnp1
    exact (hnp2.congr_block e_m3_p).congr_block e_f_p
  · exact dbD4_HG.congr e_f_h e_f_p hg3

/-- The loop history keeps `dbD4_P` (positions inserted stay below `E`). -/
theorem dbD4_hist_P {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws wbits E : Nat} {hblk0 pblk0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hws : ws = 2 ^ wbits) (hwb : wbits ≤ 15) (hhs1 : 1 ≤ hs) (hhs32 : hs ≤ 2 ^ 16)
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hhrw : hblk0.perm = .rw) (hhev : hblk0.baseAddr.toNat % 2 = 0) (hhsz : 2 * hs ≤ hblk0.size)
    (hprw : pblk0.perm = .rw) (hpev : pblk0.baseAddr.toNat % 2 = 0) (hpsz : 2 * ws ≤ pblk0.size)
    (hE16 : E < 65536) (hE2 : E < 2 * ws)
    {m m' : Mem} {c c' : Nat} (hh : dbD4_HistB tags stBid m c m' c') :
    c' ≤ E → dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m c → dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m' c' := by
  induction hh with
  | refl => exact fun _ h => h
  | step _ hS ih =>
    intro hle hP
    exact dbD4_step_P hok hcs hws hwb hhs1 hhs32 hne_sp hne_sh hne_ph hhrw hhev hhsz hprw hpev hpsz
      (by omega) (by omega) (ih (by omega) hP) hS

/-- The hash state at the current `strstart` (no pending insert, `level ≠ 0`) from the invariant. -/
theorem dbD4_hg_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    {lvl : Int} {mt hs ws ss : Nat}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    (hmt : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt)
    (hhs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs)
    (hws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hins : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0) :
    dbD4_HG tags m dw.headBid dw.prevBid hs ws ss := by
  rcases hinv with ⟨hcore, _, hstrict, _⟩
  have hwin := hcore.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchain, _⟩
  obtain ⟨c2, _⟩ := hchain lvl mt ws hs ss 0 hlvl hmt hws hhs hss hins
  obtain ⟨hh1, _⟩ := hstrict.1 lvl mt hs ws ss 0 hlvl hmt hhs hws hss hins
  rcases hwin with ⟨_, ws', _, _, _, r2, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, hs', _, _, _, _, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrd⟩ := hhash
  have e1 : ws' = ws := Option.some.inj (r2.symm.trans hws)
  have e2 : hs' = hs := Option.some.inj (f3.symm.trans hhs)
  subst e1 e2
  refine ⟨c2 (Or.inl hlvl0), fun i hi => ?_⟩
  obtain ⟨hv, hr, hc⟩ := hh1 (Or.inl hlvl0) i hi
  obtain ⟨hv', hr', hlt⟩ := hrd i hi
  rw [hr] at hr'
  have := dbD4_u16_inj hr'
  subst this
  exact ⟨hv, hr, by omega, hlt⟩

/-- Final hash state after the insert loop: from the loop-entry `dbD4_P` (bound `ss + 1`, i.e. after the
first `INSERT_STRING` at `ss`), through the history to `strstart = ss + ml - 1`, then `strstart++`. -/
theorem dbD4_hg_final {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws wbits : Nat} {hblk0 pblk0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hws : ws = 2 ^ wbits) (hwb : wbits ≤ 15) (hhs1 : 1 ≤ hs) (hhs32 : hs ≤ 2 ^ 16)
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hhrw : hblk0.perm = .rw) (hhev : hblk0.baseAddr.toNat % 2 = 0) (hhsz : 2 * hs ≤ hblk0.size)
    (hprw : pblk0.perm = .rw) (hpev : pblk0.baseAddr.toNat % 2 = 0) (hpsz : 2 * ws ≤ pblk0.size)
    {m7 m8 m9 : Mem} {ss ml : Nat} (hml1 : 1 ≤ ml) (hE16 : ss + ml < 65536) (hE2 : ss + ml < 2 * ws)
    (hP7 : dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m7 ss)
    (hH : dbD4_HistB tags stBid m7 ss m8 (ss + (ml - 1)))
    (hbm9 : BlkMut m8 m9 stBid (fun i => 172 ≤ i ∧ i < 172 + 4)) :
    dbD4_HG tags m9 hb pb hs ws (ss + ml) ∧
    (∃ hblk, m9.blocks hb = some hblk ∧ BlockMetaEq hblk0 hblk) ∧
    (∃ pblk, m9.blocks pb = some pblk ∧ BlockMetaEq pblk0 pblk) ∧ NonPtrBytes m9 pb (2 * ws) ∧
    (∃ ih, readNatField? tags m9 (.ptr stBid 0) "internal_state" "ins_h" = some ih ∧ ih < hs) := by
  have hP8 := dbD4_hist_P (E := ss + (ml - 1)) hok hcs hws hwb hhs1 hhs32 hne_sp hne_sh hne_ph hhrw hhev hhsz
    hprw hpev hpsz (by omega) (by omega) hH (Nat.le_refl _) hP7
  obtain ⟨_, _, _, _, ⟨s8, hs8⟩, ⟨hblk, hhb, hhme⟩, ⟨pblk, hpb, hpme⟩, hnp, hg, ⟨ih, hih8, hihlt⟩⟩ := hP8
  have e_h : m9.blocks hb = m8.blocks hb := hbm9.otherEq _ (Ne.symm hne_sh)
  have e_p : m9.blocks pb = m8.blocks pb := hbm9.otherEq _ (Ne.symm hne_sp)
  have hih9 : readNatField? tags m9 (.ptr stBid 0) "internal_state" "ins_h" = some ih := by
    obtain ⟨hih32, hih_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hih8
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ hih32
    rw [hbm9.readVal_nat_unchanged (off := 128) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hih_t
  refine ⟨?_, ⟨hblk, e_h.trans hhb, hhme⟩, ⟨pblk, e_p.trans hpb, hpme⟩, hnp.congr_block e_p, ⟨ih, hih9, hihlt⟩⟩
  have := dbD4_HG.congr e_h e_p hg
  rwa [show ss + (ml - 1) + 1 = ss + ml by omega] at this

/-- The loop-entry `dbD4_P` after the first `INSERT_STRING` at `ss` (`m → m1 → m2 → m3`, the insertion
facts as in `FastInsPost`) and a frame `m3 → m7` that keeps the `head` / `prev` blocks. -/
theorem dbD4_P_init {tags : TypeEnv} {gEnv : Env} {m m1 m2 m3 m7 : Mem} {strmPtr : Val} {dw : DeflateWitness}
    {lvl : Int} {mt hs ws ss : Nat} {hblk pblk blkP blkH : Block} {W : BitVec 32} {I : Nat} {oldHv : BitVec 16}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    (hmt : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt)
    (hhs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs)
    (hws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hins : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hwpos : 0 < ws) (hss16 : ss < 65536) (hss2w : ss < 2 * ws) (hWlt : W.toNat < hs) (hI : I = ss % ws)
    (hne_sp : dw.stBid ≠ dw.prevBid) (hne_sh : dw.stBid ≠ dw.headBid) (hne_ph : dw.prevBid ≠ dw.headBid)
    (_hhb : m.blocks dw.headBid = some hblk) (hhsz : 2 * hs ≤ hblk.size)
    (hpb : m.blocks dw.prevBid = some pblk) (hpsz : 2 * ws ≤ pblk.size)
    (hnp : NonPtrBytes m dw.prevBid (2 * ws))
    (hbm1 : BlkMut m m1 dw.stBid (fun i => 128 ≤ i ∧ i < 128 + 4))
    (hold : Sem.readVal tags m dw.headBid (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv))
    (hpb2 : m2.blocks dw.prevBid = some blkP)
    (hbwP : BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv))
    (hmmP : MemMutRange m1 m2 dw.prevBid (2 * I) (2 * I + 2))
    (hrdP : Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv))
    (hothP : ∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
      Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hhb3 : m3.blocks dw.headBid = some blkH)
    (hbwH : BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 ss)))
    (hmmH : MemMutRange m2 m3 dw.headBid (2 * W.toNat) (2 * W.toNat + 2))
    (hrdH : Sem.readVal tags m3 dw.headBid (Int64.ofNat (2 * W.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 ss)))
    (hothH : ∀ j, j ≠ W.toNat → 2 * j + 2 ≤ hblk.size →
      Sem.readVal tags m3 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * j)) (.int .u16))
    (e_h7 : m7.blocks dw.headBid = m3.blocks dw.headBid) (e_p7 : m7.blocks dw.prevBid = m3.blocks dw.prevBid)
    (r_pv : readField? tags m7 (.ptr dw.stBid 0) "internal_state" "prev" = some (.ptr dw.prevBid 0))
    (r_hd : readField? tags m7 (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0))
    (r_hm : readField? tags m7 (.ptr dw.stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 (hs - 1))))
    (r_wm : readField? tags m7 (.ptr dw.stBid 0) "internal_state" "w_mask" =
      some (.int .u32 (BitVec.ofNat 32 (ws - 1))))
    (hst7 : ∃ s, m7.blocks dw.stBid = some s)
    (r_ih7 : readNatField? tags m7 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat) :
    dbD4_P tags dw.stBid dw.headBid dw.prevBid hs ws hblk pblk m7 ss := by
  have hg := dbD4_hg_of_inv hinv hlvl hlvl0 hmt hhs hws hss hins
  have e_m1_h : m1.blocks dw.headBid = m.blocks dw.headBid := hbm1.otherEq _ (Ne.symm hne_sh)
  have e_m1_p : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm1.otherEq _ (Ne.symm hne_sp)
  have e_m2_h : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
  have e_m3_p : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
  have hoth : ∀ i < hs, i ≠ W.toNat →
      Sem.readVal tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) := fun i hi hne => by
    rw [hothH i hne (by omega), readVal_eq_of_blocks_eq tags (e_m2_h.trans e_m1_h)]
  have hnpv : Sem.readVal tags m3 dw.prevBid (Int64.ofNat (2 * (ss % ws))) (.int .u16) =
      some (.int .u16 oldHv) := by
    rw [readVal_eq_of_blocks_eq tags e_m3_p, ← hI]; exact hrdP
  have hopv : ∀ j < ws, j ≠ ss % ws →
      Sem.readVal tags m3 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) := fun j hj hne => by
    rw [readVal_eq_of_blocks_eq tags e_m3_p, hothP j (by rw [hI]; exact hne) (by omega),
      readVal_eq_of_blocks_eq tags e_m1_p]
  have hg3 := dbD4_hg_insert hg hWlt hwpos hss16 hss2w hold hrdH hoth hnpv hopv
  have hpb1 : m1.blocks dw.prevBid = some pblk := e_m1_p.trans hpb
  refine ⟨r_pv, r_hd, r_hm, r_wm, hst7, ⟨blkH, e_h7.trans hhb3, hbwH.1⟩,
    ⟨blkP, e_p7.trans (e_m3_p.trans hpb2), hbwP.1⟩, ?_, dbD4_HG.congr e_h7 e_p7 hg3, ⟨W.toNat, r_ih7, hWlt⟩⟩
  have hnp2 := fw_nonPtr_mut (tags := tags) hpb1 (by rw [hI]; have := Nat.mod_lt ss hwpos; omega) hmmP
    ⟨oldHv, hrdP⟩ (hnp.congr_block e_m1_p)
  exact (hnp2.congr_block e_m3_p).congr_block e_p7

/-! ## Emission lemmas with an abstract hash-chain effect (copies of `*_emitInsD`) -/

theorem dbD4_deflateStateRestExtra_emitH {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss ml1 k : Nat} {lvl : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hHG : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      dbD4_HG tags m2 dw.headBid dw.prevBid hs ws (ss + k))
    (hA2k : k + 2 ≤ look)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateRestExtra tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, _, _⟩
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2
    exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1
    exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hml2] at f1; rw [hlk2] at f3; rw [hss2] at f8
    rw [hi "match_available" (by decide)] at f2; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "insert" (by decide)] at f9
    have e1 := Option.some.inj f1; have e2 := Option.some.inj (hma.symm.trans f2)
    have e3 := Option.some.inj f3
    subst e1 e2 e3
    refine ⟨fun h3 => absurd h3 (by omega), fun h1' => absurd h1' (by decide), fun h3 => ?_⟩
    exact (hmatch ml1 0 look lv sg lf bs ss ins hml1 hma hlk1 f4 f5 f6 f7 hss1 f9).2.2 (by omega)
  · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hss2] at f5
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "insert" (by decide)] at f6
    have e5 := Option.some.inj f5; subst e5
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    have ei := Option.some.inj (hins0.symm.trans f6); subst ei
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hc, _⟩ := (hHG hs ws f3 f4).2 i hi'
    exact ⟨hv, hrv, by omega⟩
  · intro lv mt hs ws ss' lk' f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hss2] at f5; rw [hlk2] at f6
    have e5 := Option.some.inj f5; have e6 := Option.some.inj f6; subst e5 e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hc, _⟩ := (hHG hs ws f3 f4).2 i hi'
    exact ⟨hv, hrv, by omega⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

theorem dbD4_deflateStateInvCore_emitH {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k sn se lc ml1 : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprvB : ∀ pblk, m1.blocks dw.prevBid = some pblk → ∃ pblk', m2.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhdB : ∀ hblk, m1.blocks dw.headBid = some hblk → ∃ hblk', m2.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hpnp2 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      NonPtrBytes m2 dw.prevBid (2 * ws))
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (_hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 2)
    {ms2 : Nat} (hms2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hsn3 : sn + 3 ≤ se) (hk : k ≤ look)
    (hdiff : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + k : Nat) : Int) - bks ≤ 2 ^ 30)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hpend0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hpb2 : ∀ pblk, m1.blocks dw.pbufBid = some pblk → ∃ pblk', m2.blocks dw.pbufBid = some pblk' ∧
      pblk'.kind = pblk.kind ∧ pblk'.perm = pblk.perm ∧ pblk'.size = pblk.size ∧ pblk'.align = pblk.align ∧
      ∀ lb, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lb →
        ∀ j < sn + 3, ∃ u : UInt8, pblk'.bytes (lb + j) = .byte u)
    (hlc : lc < 573)
    (hrv : ∀ (off : Nat), 2748 ≤ off → off + 8 ≤ 5900 → ∀ (ty : CTy), sizeofTy tags ty ≤ 8 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hrvt : ∀ i < 573, i ≠ lc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hrvd : ∀ i < 573,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16))
    (hfo : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * lc)) (.int .u16) = some (.int .u16 v))
    {dc : Nat} (hdc : dc < 61)
    (hrvtD : ∀ i < 61, i ≠ dc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
    (hrvdD : ∀ i < 61,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16))
    (hfoD : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * dc)) (.int .u16) = some (.int .u16 v))
    (hsym2 : DeflateSymTreeInv tags m2 dw)
    {ih' : Nat}
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hHG : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      dbD4_HG tags m2 dw.headBid dw.prevBid hs ws (ss + k)) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR16 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hR8 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u8) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRi : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .i32) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRp : ∀ off t, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.ptr t) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.ptr t) :=
    fun off t h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_ptr]; decide)
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, _, _⟩
  refine ⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_,
    fun i hi' => by rw [hR16 _ (by omega) (by omega), hR16 _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR16 _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR8 _ (by omega) (by omega)]; exact hdep i hi',
    ?_, hsym2⟩
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, e1, r3, r4, l1, l2, r5, l3, l4⟩
    exact ⟨a1, a2, a3, a4, a5, (hn "gzindex" (by decide)).trans r1, (hn "method" (by decide)).trans r2, e1,
      (hi "last_flush" (by decide)).trans r3, (hi "level" (by decide)).trans r4, l1, l2,
      (hi "strategy" (by decide)).trans r5, l3, l4⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwh, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (hn "w_bits" (by decide)).trans r1, (hn "w_size" (by decide)).trans r2,
      (hn "w_mask" (by decide)).trans r3, (hn "window_size" (by decide)).trans r4,
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, hwh.congr_blocks hwin,
      (hrf "prev" (by decide)).trans r6, ?_, ?_, hpnp2 ws r2, ?_, ?_⟩
    · obtain ⟨pb, hpb1, hpk, hpp, hpsz, hpal⟩ := hpb
      obtain ⟨pb', hpb2', hme⟩ := hprvB pb hpb1
      exact ⟨pb', hpb2', hme.2.2.2.1.trans hpk, hme.2.2.1.trans hpp, by rw [hme.1]; exact hpsz,
        by rw [hme.2.1]; exact hpal⟩
    · intro pb' hpb'
      obtain ⟨pb, hpb1, _⟩ := hpb
      obtain ⟨pb2, hpb2', hme⟩ := hprvB pb hpb1
      rw [hpb2', Option.some.injEq] at hpb'; subst hpb'
      rw [hme.2.2.2.2]; exact hpba pb hpb1
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      obtain ⟨hblk', hmb', hme⟩ := hhdB hblk hmb
      have hlt2 := hhs hs f3
      refine ⟨ih', hb, hs, hm, hsh, hblk', hih2, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, hlt2,
        (hrf "head" (by decide)).trans f6, hmb', hme.2.2.2.1.trans k1, hme.2.2.1.trans k2,
        by rw [hme.1]; exact k3, by rw [hme.2.1]; exact k4, by rw [hme.2.2.2.2]; exact k5, fun i hi' => ?_⟩
      obtain ⟨hv, hr, _, h2⟩ := (hHG hs ws f3 r2).2 i hi'
      exact ⟨hv, hr, h2⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, ml2, p3, p4, p5 + k, ms2, p7 - k, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        hss2, hms2, hlk2, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, c7,
        fun h => by have := c8 h; omega, c9, by omega, c11,
        fun h => absurd h.2 (by omega), hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, pb2, pb3, pb4, pb5, _, _⟩
    have epd : pend = 0 := Option.some.inj (r5.symm.trans hpend0)
    have esn : sn0 = sn := Option.some.inj (r7.symm.trans hsn1)
    have ese : se0 = se := Option.some.inj (r8.symm.trans hse)
    subst epd esn ese
    obtain ⟨pblk', hpb', ek, ep, esz, eal, hby⟩ := hpb2 pblk hmpb
    exact ⟨lb, pbs, poo, 0, sn0 + 3, se0, ol, sl, mt, bb, bv, bu, pblk',
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      hsn2, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, by omega, k6, k7, k8, k9, k10, k11, k12, hpb', ek.trans pb2, ep.trans pb3,
      by rw [esz]; exact pb4, by rw [eal]; exact pb5, fun j hj => absurd hj (by omega), hby lb r1⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hRp 2904 _ (by omega) (by omega)).trans d1, (hRp 2920 _ (by omega) (by omega)).trans d2,
      (hRp 2928 _ (by omega) (by omega)).trans d3, (hRp 2944 _ (by omega) (by omega)).trans d4,
      (hRp 2952 _ (by omega) (by omega)).trans d5, (hRp 2968 _ (by omega) (by omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hRi 2912 (by omega) (by omega)).trans v1, (hRi 2936 (by omega) (by omega)).trans v2,
      (hRi 2960 (by omega) (by omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hlt i hi'
    by_cases hil : i = lc
    · subst hil
      obtain ⟨v, hv⟩ := hfo
      exact ⟨v, dl, hv, by rw [hrvd i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvt i hi' hil]; exact h1, by rw [hrvd i hi']; exact h2⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hdt i hi'
    by_cases hil : i = dc
    · subst hil
      obtain ⟨v, hv⟩ := hfoD
      exact ⟨v, dl, hv, by rw [hrvdD i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvtD i hi' hil]; exact h1, by rw [hrvdD i hi']; exact h2⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hss2] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj f6; subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ => (hHG hs ws f5 f4).1, fun ha => absurd ha.1 (by omega)⟩

theorem dbA2_le_of_sub {a b : Nat} (h : 3 ≤ a - b) : b + 2 ≤ a := by omega

/-- Full `DeflateStateInv` after an emission step whose hash-chain effect is given abstractly (`hHG`). -/
theorem dbD4_deflateStateInv_emitH {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k ml1 : Nat} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hcore : DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h", "match_start"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hHG : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      dbD4_HG tags m2 dw.headBid dw.prevBid hs ws (ss + k))
    (hA2k : k + 2 ≤ look)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 2)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  ⟨hcore, dbD4_deflateStateRestExtra_emitH hinv.2 hrf hins0 hHG hA2k hml1 hml2 hml3 hlk1 hlk2 hss1 hss2 hma hlvl hlvl0 hlf⟩

/-! ## The state-block / other-block frame of the insert loop -/

/-- Bytes of the state block the loop may change: `ins_h`, `match_length`, `strstart`. -/
def dbD4_LoopMod (i : Nat) : Prop := (128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 164) ∨ (172 ≤ i ∧ i < 176)

/-- Frame of a loop segment: only the state block (at `dbD4_LoopMod` bytes) and the `head` / `prev`
blocks may change. -/
def dbD4_STF (stBid hb pb : BlockId) (mB m : Mem) : Prop :=
  mB.nextBlock ≤ m.nextBlock ∧
  (∀ b, b ≠ stBid → b ≠ hb → b ≠ pb → m.blocks b = mB.blocks b) ∧
  (∀ s0, mB.blocks stBid = some s0 → ∃ s1, m.blocks stBid = some s1 ∧ BlockMetaEq s0 s1 ∧
    ∀ i, ¬ dbD4_LoopMod i → s1.bytes i = s0.bytes i)

theorem dbD4_STF.refl (stBid hb pb : BlockId) (m : Mem) : dbD4_STF stBid hb pb m m :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun s0 hs0 => ⟨s0, hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩⟩

theorem dbD4_STF.trans {stBid hb pb : BlockId} {m1 m2 m3 : Mem}
    (h12 : dbD4_STF stBid hb pb m1 m2) (h23 : dbD4_STF stBid hb pb m2 m3) : dbD4_STF stBid hb pb m1 m3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun b h1 h2 h3 => (h23.2.1 b h1 h2 h3).trans (h12.2.1 b h1 h2 h3),
   fun s0 hs0 => by
    obtain ⟨s1, hs1, hm1, hb1⟩ := h12.2.2 s0 hs0
    obtain ⟨s2, hs2, hm2, hb2⟩ := h23.2.2 s1 hs1
    exact ⟨s2, hs2, hm1.trans hm2, fun i hi => (hb2 i hi).trans (hb1 i hi)⟩⟩

theorem dbD4_STF.of_blkMut {stBid hb pb : BlockId} {m m' : Mem} {P : Nat → Prop}
    (h : BlkMut m m' stBid P) (hP : ∀ i, P i → dbD4_LoopMod i) : dbD4_STF stBid hb pb m m' :=
  ⟨h.nextLe, fun b h1 _ _ => h.otherEq b h1, fun s0 hs0 => by
    obtain ⟨s1, hs1, hm, hby⟩ := h.blkRel s0 hs0
    exact ⟨s1, hs1, hm, fun i hi => hby i (fun hp => hi (hP i hp))⟩⟩

theorem dbD4_STF.of_mmr {stBid hb pb b : BlockId} {m m' : Mem} {lo hi : Nat}
    (h : MemMutRange m m' b lo hi) (hb' : b = hb ∨ b = pb) (hst : b ≠ stBid) : dbD4_STF stBid hb pb m m' :=
  ⟨h.1, fun b' h1 h2 h3 => h.2.1 b' (by rcases hb' with e | e <;> (subst e; assumption)),
   fun s0 hs0 => ⟨s0, (h.2.1 _ (Ne.symm hst)).trans hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩⟩

theorem dbD4_step_STF {tags : TypeEnv} {stBid hb pb : BlockId} {m m' : Mem} {c : Nat}
    (hst_p : stBid ≠ pb) (hst_h : stBid ≠ hb)
    (hpv : readField? tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0))
    (hhd : readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hS : dbD4_StepB tags stBid m c m') : dbD4_STF stBid hb pb m m' := by
  obtain ⟨_, _, _, _, pbS, hbS, _, _, _, _, ma, m1, m2, m3, _, _, _, _,
    _, _, s_pv, s_hd, _, _, hbma, _, _, hbm1, _, _, _, _, _, hmmP, _, _, hmmH, hbm3, _, _⟩ := hS
  have epb : pbS = pb := by
    have := Option.some.inj (s_pv.symm.trans hpv); injection this
  have ehb : hbS = hb := by
    have := Option.some.inj (s_hd.symm.trans hhd); injection this
  subst pbS hbS
  exact ((((dbD4_STF.of_blkMut hbma (fun i h => Or.inr (Or.inr h))).trans
    (dbD4_STF.of_blkMut hbm1 (fun i h => Or.inl h))).trans
    (dbD4_STF.of_mmr hmmP (Or.inr rfl) (Ne.symm hst_p))).trans
    (dbD4_STF.of_mmr hmmH (Or.inl rfl) (Ne.symm hst_h))).trans
    (dbD4_STF.of_blkMut hbm3 (fun i h => Or.inr (Or.inl h)))

/-- The loop history's frame (`dbD4_STF`). -/
theorem dbD4_hist_STF {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws wbits E : Nat} {hblk0 pblk0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hws : ws = 2 ^ wbits) (hwb : wbits ≤ 15) (hhs1 : 1 ≤ hs) (hhs32 : hs ≤ 2 ^ 16)
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hhrw : hblk0.perm = .rw) (hhev : hblk0.baseAddr.toNat % 2 = 0) (hhsz : 2 * hs ≤ hblk0.size)
    (hprw : pblk0.perm = .rw) (hpev : pblk0.baseAddr.toNat % 2 = 0) (hpsz : 2 * ws ≤ pblk0.size)
    (hE16 : E < 65536) (hE2 : E < 2 * ws)
    {m m' : Mem} {c c' : Nat} (hh : dbD4_HistB tags stBid m c m' c') :
    c' ≤ E → dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m c → dbD4_STF stBid hb pb m m' := by
  induction hh with
  | refl => exact fun _ _ => dbD4_STF.refl _ _ _ _
  | step hpre hS ih =>
    intro hle hP
    have hP1 := dbD4_hist_P hok hcs hws hwb hhs1 hhs32 hne_sp hne_sh hne_ph hhrw hhev hhsz hprw hpev hpsz
      hE16 hE2 hpre (by omega) hP
    exact (ih (by omega) hP).trans (dbD4_step_STF hne_sp hne_sh hP1.1 hP1.2.1 hS)

/-- A virtual memory that agrees with `m9` except on the `head` / `prev` blocks, which are `m3`'s:
the state / pending-buffer footprint from `m3` then is a `TwoBlkMut`. -/
theorem dbD4_virtual {m3 m7 m9 : Mem} {stBid pbufBid hb pb : BlockId} {P1 P2 : Nat → Prop}
    (T : TwoBlkMut m3 m7 stBid pbufBid P1 P2) (F : dbD4_STF stBid hb pb m7 m9)
    (h1 : stBid ≠ hb) (h2 : stBid ≠ pb) (h3 : pbufBid ≠ hb) (h4 : pbufBid ≠ pb) :
    ∃ mV : Mem, TwoBlkMut m3 mV stBid pbufBid (fun i => P1 i ∨ dbD4_LoopMod i) P2 ∧
      (∀ b, b ≠ hb → b ≠ pb → mV.blocks b = m9.blocks b) ∧
      mV.blocks hb = m3.blocks hb ∧ mV.blocks pb = m3.blocks pb := by
  have hle : m3.nextBlock ≤ m9.nextBlock := Nat.le_trans T.nextLe F.1
  refine ⟨{ nextBlock := m9.nextBlock, blocks := fun b => if b = hb ∨ b = pb then m3.blocks b else m9.blocks b,
            fresh := fun b hb' => by
              by_cases hx : b = hb ∨ b = pb
              · simp only [hx, ↓reduceIte]; exact m3.fresh b (Nat.le_trans hle hb')
              · simp only [hx, ↓reduceIte]; exact m9.fresh b hb' }, ?_, ?_, ?_, ?_⟩
  · refine ⟨T.hne, hle, fun b hn1 hn2 => ?_, fun s0 hs0 => ?_, fun p0 hp0 => ?_⟩
    · dsimp only
      by_cases hx : b = hb ∨ b = pb
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        have hx1 : b ≠ hb := fun e => hx (Or.inl e)
        have hx2 : b ≠ pb := fun e => hx (Or.inr e)
        exact (F.2.1 b hn1 hx1 hx2).trans (T.otherEq b hn1 hn2)
    · have hx : ¬ (stBid = hb ∨ stBid = pb) := fun h => h.elim h1 h2
      obtain ⟨s1, hs1, hm1, hb1⟩ := T.blk1Rel s0 hs0
      obtain ⟨s2, hs2, hm2, hb2⟩ := F.2.2 s1 hs1
      refine ⟨s2, by dsimp only; simp only [hx, ↓reduceIte]; exact hs2, hm1.trans hm2, fun i hi => ?_⟩
      exact (hb2 i (fun h => hi (Or.inr h))).trans (hb1 i (fun h => hi (Or.inl h)))
    · have hx : ¬ (pbufBid = hb ∨ pbufBid = pb) := fun h => h.elim h3 h4
      obtain ⟨p1, hp1, hm1, hb1⟩ := T.blk2Rel p0 hp0
      refine ⟨p1, by dsimp only; simp only [hx, ↓reduceIte]; rw [F.2.1 _ (Ne.symm T.hne) h3 h4]; exact hp1, hm1, hb1⟩
  · intro b hn1 hn2
    have hx : ¬ (b = hb ∨ b = pb) := fun h => h.elim hn1 hn2
    show (if b = hb ∨ b = pb then m3.blocks b else m9.blocks b) = _
    simp only [hx, ↓reduceIte]
  · show (if hb = hb ∨ hb = pb then m3.blocks hb else m9.blocks hb) = _
    simp
  · show (if pb = hb ∨ pb = pb then m3.blocks pb else m9.blocks pb) = _
    simp

theorem dbD4_STF.readVal_st {tags : TypeEnv} {stBid hb pb : BlockId} {mB m : Mem} {s0 : Block}
    (F : dbD4_STF stBid hb pb mB m) (hs0 : mB.blocks stBid = some s0) {off : Nat} {ty : CTy} (hlt : off < 2 ^ 63)
    (hd : ∀ j < sizeofTy tags ty, ¬ dbD4_LoopMod (off + j)) :
    Sem.readVal tags m stBid (Int64.ofNat off) ty = Sem.readVal tags mB stBid (Int64.ofNat off) ty := by
  obtain ⟨s1, hs1, hm, hby⟩ := F.2.2 s0 hs0
  exact readVal_eq_of_bytes_agree_dw hs0 hs1 hm.1 hm.2.2.2.2 (fun i hi => by
    rw [int64_ofNat_toInt_dw hlt, Int.toNat_natCast]; exact hby _ (hd i hi))

/-! ## The glue obligation over the recorded history (`dbD4_HistB`) -/

/-- The loop-exit state (`match_length = 0`, `strstart = c0 + j0`). -/
def dbD4_insExitB (prog : Prog) (s0 s3 : SymState) : Prop :=
  s3.stack = [] ∧ s3.os = s0.os ∧
  s3.regs.length = s0.regs.length ∧ (∀ x, x ≠ "hash_head" → s3.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s3.regs.lookup "hash_head" = some (v, ipTy)) ∧
  ∃ (stBid : BlockId) (c0 j0 B : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    Sem.readVal prog.tags s0.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c0)) ∧
    Sem.readVal prog.tags s0.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j0)) ∧
    Sem.readVal prog.tags s3.mem stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c0 + j0))) ∧
    Sem.readVal prog.tags s3.mem stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 0)) ∧
    dbQ4_Static prog.tags s3.mem stBid B (c0 + j0) ∧ dbD4_HistB prog.tags stBid s0.mem c0 s3.mem (c0 + j0)

/-- `dbQ4_InsLoopGlue` over `dbD4_insExitB` (the history records the mask bounds). -/
def dbD4_InsLoopGlueB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 m7 m9 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits) (s3 : SymState),
    FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD →
    FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) → ml ≤ mlz → 3 ≤ look - ml →
    BlkMut m6 m7 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ml - 1))) →
    dbD4_insExitB prog { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m7, os := os } s3 →
    BlkMut s3.mem m9 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (ss + (ml - 1)) + BitVec.ofNat IntKind.u32.bits 1)) →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n { regs := s3.regs, stack := [], mem := m9, os := os }


private theorem dbD4_meas_lt {a e n b c d : Nat} (h9 : a = b - c + d) (hE : e = b + d) (hn : e = n)
    (hc : 1 ≤ c) (hb : c < b) : a < n := by omega

set_option maxHeartbeats 16000000 in
theorem dbD4_insLoopGlueB_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbD4_InsLoopGlueB prog gEnv m0 os0 := by
  intro s0 n r m4 m6 m7 m9 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv s3 hAL hMid hbfv_prop _ h3lk
    hbm67 hrd7 hex hbm9 hrd9
  obtain ⟨⟨rI, m, flush, look0, oldHv, m3, hctx, hrE, hlook0, hbm34⟩, hA⟩ := hAL
  subst look0
  obtain ⟨hs_r4, _, _, _, _, rml4, rss4, rms4, rlk4, _, rsn4, rse4, hroom4, h3, h258, hmllk, hms1, hdist, hssml,
    hne4, _, hpbB4, hsym4, hrdL4, hL, hrdD4, hD⟩ := hA
  obtain ⟨m5, htbm45, hsn5, hrdL5, hrdD5, hbytes5, hbm56, hlk6⟩ := hMid
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3C, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨lookM, hlk, hlk1⟩, hmeas, _, htyM, hgM⟩ :=
    id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have elkM : lookM = look := Option.some.inj (hlk.symm.trans hlkC)
  subst lookM
  have hs_r : rI.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, mtS, _, _, _, pblkS,
      rlb, _, _, _, _, rsym, r7, r8, _, _, rmt, _, _, _, k1, k2, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ss := Option.some.inj (q5.symm.trans hssC)
  subst ess
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3C
    rw [← this]; exact q13
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, hpba, hpnp, hhash, _⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
  subst hblkS
  have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
  have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
  subst ewm ehm
  obtain ⟨pblkR, hpbR', _, hprwR, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  -- `m4` values equal the `m` values
  have hun4 : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    have hfi : fld ≠ "ins_h" := fun e => hf (by rw [e]; decide)
    unfold readNatField?
    rw [hbm34.readField?_unchanged hok hcs hsA (insml_field_untouched hf),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi)]
  have esn : snS = sn := Option.some.inj (r7.symm.trans ((hun4 _ (by decide)).symm.trans rsn4))
  have ese : seS = se := Option.some.inj (r8.symm.trans ((hun4 _ (by decide)).symm.trans rse4))
  subst esn ese
  have hpb3 : m3.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)
  have hsymm : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf rsym
  have hsym4' := hsym4
  rw [show (5888 : Int64) = Int64.ofNat 5888 from rfl] at hsym4' hsymm
  rw [hbm34.readVal_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_ptr] at hj; omega),
    hfr.readVal_st hsb0 (by omega) (fun j hj hP => by rw [sizeofTy_ptr] at hj; omega), hsymm] at hsym4'
  simp only [Option.some.injEq, Val.ptr.injEq] at hsym4'
  obtain ⟨epbuf, elb⟩ := hsym4'
  subst epbuf
  have elb' : lbS = litBuf := by
    obtain ⟨_, _, _, _, _, hlim4⟩ := hpbB4
    have := congrArg Int64.toInt elb
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), TreesBuild.int64_ofNat_toInt _ (by omega)] at this
    exact_mod_cast this
  subst elb'
  -- blocks along the chain
  obtain ⟨s4, hs4, _, _⟩ := hbm34.blkRel sA hsA
  obtain ⟨s5, hs5, _, _⟩ := htbm45.blk1Rel s4 hs4
  obtain ⟨s6, hs6, _, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s7, hs7, _, _⟩ := hbm67.blkRel s6 hs6
  obtain ⟨hlidx_eq, hlidx⟩ := rlLIdx_eq h3 h258
  have hlc573 : rlLIdx ml < 573 := by omega
  have hd1 : 1 ≤ ssS - ms := by omega
  have hdc30 : fdDCode (ssS - ms) < 30 := fdDCode_lt h hd1 hdist
  have hdc61 : fdDCode (ssS - ms) < 61 := by omega
  have hpwh : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) g2
  have hImod : I = ssS % wsize := by
    rw [hI, wb4, wb3]
    first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
  have hwin2 : ssS + look ≤ 2 * wsize := by
    obtain ⟨wbX, wsX, _, wzX, _, rwsX, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have e8' : wsX = wsize := Option.some.inj (rwsX.symm.trans rws)
    subst e5' e7' e8'
    omega
  have hss16 : ssS < 65536 := by omega
  have T7 := (((TwoBlkMut.of_blkMut1 hne hbm34).trans htbm45).trans (TwoBlkMut.of_blkMut1 hne hbm56)).trans
    (TwoBlkMut.of_blkMut1 hne hbm67)
  have T7g : TwoBlkMut m3 m7 dw.stBid dw.pbufBid (GlueMod (rlLIdx ml) (fdDCode (ssS - ms)))
      (fun i => lbS + snS ≤ i ∧ i < lbS + snS + 3) :=
    T7.mono (fun i hi => by unfold GlueMod; omega) (fun i hi => by simp only [or_false, false_or] at hi; exact hi)
  have hrf7 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hins : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    exact (T7g.readField?1_unchanged hok hcs hsA
      (fun fd hmem hname j hj => glue_field_untouched hlc573 hdc61 hnf fd hmem hname j hj)).trans
      (hfr.readField?_st hok hcs hsb0 (fif_field_untouched hins))
  -- `strstart` at `m7`
  have hss7 : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    obtain ⟨_, hss_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl rss4
    rw [hbm67.readVal_nat_unchanged (off := 172) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 172) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm45.readVal1_nat_unchanged (off := 172) hs4 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hss_t
  -- the loop exit
  have hs_rr : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r4
  obtain ⟨_, _, _, hreg3, hhh3, stB', c0, j0, _, hlsB, hc0, hj0, _, hj3, hstat3, hhist⟩ := hex
  dsimp only at hreg3 hlsB hc0 hj0
  rw [hs_rr] at hlsB
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hlsB
  subst hlsB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc16, _⟩ := hstat3
  have ec0 : c0 = ssS := dbD4_rf_u32 (by omega) (by omega) hc0 hss7
  have ej0 : j0 = ml - 1 := dbD4_rf_u32 (by omega) (by omega) hj0 hrd7
  subst c0 j0
  -- the hash state along the loop
  have hhm' : readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 (hsS - 1))) := by
    rw [hrf7 "hash_mask" (by decide), ← g4]
    exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hhm).2
  have hwm' : readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "w_mask" =
      some (.int .u32 (BitVec.ofNat 32 (wsize - 1))) := by
    rw [hrf7 "w_mask" (by decide), ← wb4]
    exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hwm).2
  have hih7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ W.isLt
    rw [T7.readVal1_nat_unchanged (off := 128) hsA (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; (try dsimp only at hP); omega),
      readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hrd1
  have hP7 := dbD4_P_init (m7 := m7) hinv hlvl (by omega) rmt f3 rws q5 hins0 (by omega) hss16 (by omega)
    (by omega) hImod hne_sp hne_sh hne_ph hhb k3 hpb hpszR hpnp hbm hold hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH
    hothH (T7.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1) (T7.otherEq _ (Ne.symm hne_sp) hnd.2.2.1.2)
    ((hrf7 "prev" (by decide)).trans r6') ((hrf7 "head" (by decide)).trans f6') hhm' hwm' ⟨s7, hs7⟩ hih7
  have hD4ml1 : 1 ≤ ml := by omega
  have F3 := dbD4_hist_STF (E := ssS + (ml - 1)) hok hcs wb3 wb2 (by omega) (by omega) hne_sp hne_sh hne_ph k2 k5 k3
    hprwR (hpba pblk hpb) hpszR (by omega) (by omega) hhist (Nat.le_refl _) hP7
  obtain ⟨hg9, ⟨hblk9, hhb9, hhme9⟩, ⟨pblk9, hpb9, hpme9⟩, hnp9, ⟨ih9, hih9, hihlt⟩⟩ :=
    dbD4_hg_final (ss := ssS) (ml := ml) hok hcs wb3 wb2 (by omega) (by omega) hne_sp hne_sh hne_ph k2 k5 k3 hprwR (hpba pblk hpb)
      hpszR (by omega) (by omega)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le (by decide) h3lk)) ssS) hwin2)
      hP7 hhist hbm9
  have F : dbD4_STF dw.stBid dw.headBid dw.prevBid m7 m9 :=
    F3.trans (dbD4_STF.of_blkMut hbm9 (fun i h => Or.inr (Or.inr h)))
  obtain ⟨s3b, hs3b, _, _⟩ := F3.2.2 s7 hs7
  obtain ⟨mV, TV, hmVo, _, _⟩ := dbD4_virtual T7 F hne_sh hne_sp (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)
  have Tt : TwoBlkMut m3 mV dw.stBid dw.pbufBid (GlueMod (rlLIdx ml) (fdDCode (ssS - ms)))
      (fun i => lbS + snS ≤ i ∧ i < lbS + snS + 3) :=
    TV.mono (fun i hi => by unfold GlueMod; unfold dbD4_LoopMod at hi; omega)
      (fun i hi => by simp only [or_false, false_or] at hi; exact hi)
  have hst9 : m9.blocks dw.stBid = mV.blocks dw.stBid := (hmVo _ hne_sh hne_sp).symm
  have hpbuf9 : m9.blocks dw.pbufBid = mV.blocks dw.pbufBid :=
    (hmVo _ (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).symm
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ GlueMod (rlLIdx ml) (fdDCode (ssS - ms)) (off + j)) →
      Sem.readVal prog.tags m9 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => (readVal_eq_of_blocks_eq prog.tags hst9 _ _).trans ((Tt.readVal1_nat_unchanged hsA hlt hd).trans
      (hfr.readVal_st hsb0 hlt (fun j hj hP => hd j hj (Or.inl hP))))
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hins : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    exact (readField?_congr_block prog.tags hst9).trans ((Tt.readField?1_unchanged hok hcs hsA
      (fun fd hmem hname j hj => glue_field_untouched hlc573 hdc61 hnf fd hmem hname j hj)).trans
      (hfr.readField?_st hok hcs hsb0 (fif_field_untouched hins)))
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hiE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree", "ins_h",
      "match_start"] : List String) →
      readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfE fld hf]
  -- the changed fields at `m9` (`m9 ← s3 ← m7 ← m6 ← m5 ← m4` chains)
  have hml9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0 := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ (by decide)
    rw [hbm9.readVal_nat_unchanged (off := 160) hs3b (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hj3
  have hss9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + ml) := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "strstart")
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ hssml
    rw [hrd9, BitVec.ofNat_add_ofNat, show ssS + (ml - 1) + 1 = ssS + ml by omega]
    rfl
  have hlk9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - ml) := by
    have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk).1
    refine readNatField?_of_readVal_u32_bl hok (fld := "lookahead")
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlk32)
    rw [hbm9.readVal_nat_unchanged (off := 180) hs3b (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      F3.readVal_st (off := 180) hs7 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold dbD4_LoopMod at hP; omega),
      hbm67.readVal_nat_unchanged (off := 180) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlk6
  have hsn9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) := by
    have hsn32 : snS + 3 < 2 ^ 32 := by omega
    refine readNatField?_of_readVal_u32_bl hok fd_sym_next rfl ?_ hsn32
    show Sem.readVal prog.tags m9 dw.stBid (Int64.ofNat 5900) (.int .u32) = _
    rw [hbm9.readVal_nat_unchanged (off := 5900) hs3b (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      F3.readVal_st (off := 5900) hs7 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold dbD4_LoopMod at hP; omega),
      hbm67.readVal_nat_unchanged (off := 5900) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 5900) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn5
  have hms9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms := by
    obtain ⟨hms32, hms_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl rms4
    refine readNatField?_of_readVal_u32_bl hok (fld := "match_start")
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ hms32
    rw [hbm9.readVal_nat_unchanged (off := 176) hs3b (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      F3.readVal_st (off := 176) hs7 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold dbD4_LoopMod at hP; omega),
      hbm67.readVal_nat_unchanged (off := 176) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 176) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm45.readVal1_nat_unchanged (off := 176) hs4 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hms_t
  -- tree slots at `m9`
  have hlslot9 : Sem.readVal prog.tags m9 dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) := by
    rw [hbm9.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hs3b (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      F3.readVal_st (off := (212 + 4 * rlLIdx ml)) hs7 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold dbD4_LoopMod at hP; omega),
      hbm67.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hrdL5
  have hdslot9 : Sem.readVal prog.tags m9 dw.stBid (Int64.ofNat (2504 + 4 * fdDCode (ssS - ms))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) := by
    rw [hbm9.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hs3b (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      F3.readVal_st (off := (2504 + 4 * fdDCode (ssS - ms))) hs7 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold dbD4_LoopMod at hP; omega),
      hbm67.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hs6 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm56.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hrdD5
  have hlslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL)) := by
    have := hrdL4
    rw [Nat.add_zero, hbm34.readVal_nat_unchanged (off := (212 + 4 * rlLIdx ml)) hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hfr.readVal_st (off := (212 + 4 * rlLIdx ml)) hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)] at this
    exact this
  have hdslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (2504 + 4 * fdDCode (ssS - ms))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) := by
    have := hrdD4
    rw [Nat.add_zero, hbm34.readVal_nat_unchanged (off := (2504 + 4 * fdDCode (ssS - ms))) hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hfr.readVal_st (off := (2504 + 4 * fdDCode (ssS - ms))) hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)] at this
    exact this
  -- the symbol-tree invariant at `m9`
  obtain ⟨p10, hp10V, hmp10, hbp10⟩ := Tt.blk2Rel pblkS (hpb3.trans pb1)
  have hp10 : m9.blocks dw.pbufBid = some p10 := hpbuf9.trans hp10V
  have hb5 := hbytes5 p10 ((hbm56.otherEq _ (Ne.symm hne)).symm.trans ((hbm67.otherEq _ (Ne.symm hne)).symm.trans
    ((F3.2.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).symm.trans
    ((hbm9.otherEq _ (Ne.symm hne)).symm.trans hp10))))
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, _, _, _⟩
  rw [rlb, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [pb1, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  obtain ⟨hdcE, hdE⟩ := fdDCode_eq hd1 hdist
  have hsym2 : DeflateSymTreeInv prog.tags m9 dw := by
    refine deflateSymTreeInv_tally_dist (b0 := UInt8.ofNat ((ssS - ms) % 256)) (b1 := UInt8.ofNat ((ssS - ms) / 256))
      (b2 := UInt8.ofNat (ml - 3)) (lcode := rlLIdx ml) (dcode := fdDCode (ssS - ms)) hsym_inv rlb r7 pb1
      ((hnE _ (by decide)).trans rlb) hsn9 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp10
      (fun j hj => hbp10 _ (by omega)) hb5.1 hb5.2.1 hb5.2.2 (by rw [hdE]; exact hd1) (by rw [hdE]; exact hdist)
      hlidx_eq hlidx hdcE hdc30
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun v hv => by
        rw [hlslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hlslot9, bv16_ofNat_succ])
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun v hv => by
        rw [hdslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hdslot9, bv16_ofNat_succ])
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
  have hst2 : HeapRwBlock m9 dw.stBid 5968 8 := by
    obtain ⟨s10', hs10', hme, _⟩ := Tt.blk1Rel sA hsA
    have hm := hmA.trans hme
    exact ⟨s10', hst9.trans hs10', hm.2.2.2.1.trans hk0, hm.2.2.1.trans hrw0, by rw [hm.1]; exact hsz0, by rw [hm.2.1]; exact hal0⟩
  have hsb9 : m9.blocks sb = m.blocks sb :=
    (hmVo sb hsb'.2.2.2.1 hsb'.2.2.1).symm.trans
      ((Tt.otherEq sb hsb'.1 hsb'.2.2.2.2).trans (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1))
  have hwin9 : m9.blocks dw.winBid = m.blocks dw.winBid :=
    (hmVo _ hnd.2.1.2.1 hnd.2.1.1).symm.trans
      ((Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1))
  have hHG : ∀ hs' ws', readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs' →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws' →
      dbD4_HG prog.tags m9 dw.headBid dw.prevBid hs' ws' (ssS + ml) := fun hs' ws' hhs' hws' => by
    have e1 := Option.some.inj (f3.symm.trans hhs'); have e2 := Option.some.inj (rws.symm.trans hws')
    subst e1 e2; exact hg9
  have hcore : DeflateStateInvCore prog.tags gEnv m9 (.ptr sb soff) dw := by
    refine dbD4_deflateStateInvCore_emitH (k := ml) (lc := rlLIdx ml) hinv.1 hsb9 hwin9
      (fun pblk' hp' => by rw [hpb, Option.some.injEq] at hp'; subst hp'; exact ⟨pblk9, hpb9, hpme9⟩)
      (fun hblk' hh' => by rw [hhb, Option.some.injEq] at hh'; subst hh'; exact ⟨hblk9, hhb9, hhme9⟩)
      (fun ws hws => by have e := Option.some.inj (rws.symm.trans hws); subst e; exact hnp9)
      hst2 hrfE q2 hml9 (by decide) hms9 hlk hlk9 q5 hss9 r7 hsn9 r8 hroom hmllk
      (fun bks hb => by obtain ⟨_, hmX, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; have := Option.some.inj (hmX.symm.trans hma); push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hlc573
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold GlueMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      ⟨_, hlslot9⟩ (dc := fdDCode (ssS - ms)) hdc61
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold GlueMod at hP; omega))
      ⟨_, hdslot9⟩ hsym2 (ih' := ih9)
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact hihlt) hih9 hHG
    rw [pb1, Option.some.injEq] at hp; subst hp
    refine ⟨p10, hp10, hmp10.2.2.2.1, hmp10.2.2.1, hmp10.1, hmp10.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans rlb)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp10 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb5.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb5.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb5.2.2⟩
  have hinv9 : DeflateStateInv prog.tags gEnv m9 (.ptr sb soff) dw :=
    dbD4_deflateStateInv_emitH (k := ml) hinv hcore hrfE hins0 hHG (dbA2_le_of_sub h3lk) q2 hml9 (by decide) hlk hlk9 q5 hss9 hma hlvl hlvl0 hx.1
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [pb1, Option.some.injEq] at hpbk; subst hpbk
  obtain ⟨hbk, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pvk, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  have heff : LocalEffect m m9 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) := by
    refine ⟨Nat.le_trans hbm.nextLe (Nat.le_trans hmmP.1 (Nat.le_trans hmmH.1 (Nat.le_trans T7.nextLe F.1))), rfl,
      fun b _ _ hn _ => (hmVo b (fun e => hn (Or.inr (Or.inr (Or.inl e)))) (fun e => hn (Or.inr (Or.inr (Or.inr e))))).symm.trans
        ((Tt.otherEq b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e)))).trans
        (hfr.1 b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inr (Or.inl e))))
          (fun e => hn (Or.inr (Or.inr (Or.inr e)))))), ?_, fun _ hf => False.elim hf, ?_⟩
    · rintro b blk hb (ht | e | e | e | e) _
      · exact False.elim (touchesBlock_nil b ht)
      · subst e
        obtain ⟨s1, hs1, hme1, _⟩ := hfr.2 blk hb
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk1Rel s1 hs1
        exact ⟨s2, hst9.trans hs2, hme1.trans hme2, fun hn => False.elim (hn (Or.inl rfl))⟩
      · subst e
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk2Rel blk (hpb3.trans hb)
        exact ⟨s2, hpbuf9.trans hs2, hme2, fun hn => False.elim (hn (Or.inr (Or.inl rfl)))⟩
      · subst e
        rw [hhb, Option.some.injEq] at hb; subst hb
        exact ⟨hblk9, hhb9, hhme9, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inl rfl))))⟩
      · subst e
        rw [hpb, Option.some.injEq] at hb; subst hb
        exact ⟨pblk9, hpb9, hpme9, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inr rfl))))⟩
    · intro b blk hnone hsome
      have h1 : b ≠ dw.stBid := fun e => by subst e; rw [hsb0] at hnone; cases hnone
      have h2 : b ≠ dw.pbufBid := fun e => by subst e; rw [pb1] at hnone; cases hnone
      have h3' : b ≠ dw.headBid := fun e => by subst e; rw [hhbk] at hnone; cases hnone
      have h4' : b ≠ dw.prevBid := fun e => by subst e; rw [hpvk] at hnone; cases hnone
      rw [(hmVo b h3' h4').symm, Tt.otherEq b h1 h2, hfr.1 b h1 h3' h4', hnone] at hsome; cases hsome
  have hlib9 : LibGlobalsOk prog gEnv m0 os0 m9 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [pb1, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  obtain ⟨hstep, hFP, hP2⟩ := emit_step_and_pre2ID (k := ml) hpre hlib9
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact heff)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv9)
    hrfE hlk hlk9 q5 hss9 r7 hsn9 r8 (by omega) hmllk h258
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  have hai9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hsb9).trans r_ai
  have hmeasE : blockLoopMeas prog.tags { regs := rI, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm_m r_ai
  subst hrE
  have hs_r3 : s3.regs.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hreg3 "s" (by decide)).trans hs_rr
  have hmeas9 : blockLoopMeas prog.tags { regs := s3.regs, stack := [], mem := m9, os := os } = (look - ml) + aI :=
    blockLoopMeas_eq hs_r3 hlk9 ((hrfE _ (by decide)).trans hstrm_m) hai9
  have hbf3 : s3.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) :=
    (hreg3 "bflush" (by decide)).trans (RegEnv.lookup_set_eq _ ((RegEnv.lookup_set_ne rI _ _ (by decide)).trans hbf))
  have hty9 : ScratchTyped fastScratch s0 { regs := s3.regs, stack := [], mem := m9, os := os } := by
    intro x hx'
    simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · obtain ⟨v, t, v0, h1, h2⟩ := htyM "bflush" (by decide)
      dsimp only at h1
      rw [hbf] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl⟩ := h1
      exact ⟨_, _, v0, hbf3, h2⟩
    · obtain ⟨v, t, v0, h1, h2⟩ := htyM "hash_head" (by decide)
      dsimp only at h1
      rw [hhh] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨_, rfl⟩ := h1
      obtain ⟨v3, hv3⟩ := hhh3
      exact ⟨_, _, v0, hv3, h2⟩
  have hos0 : os = s0.os := hos
  refine ⟨hos, hs0, fun x hx' => ?_, dw.stBid, flush, bfv, hl1, hl2, hbf3, hFP,
    blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep),
    dbD4_meas_lt hmeas9 hmeasE hmeas hD4ml1 (Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le (by decide) h3lk)), fun hz => hP2 ?_, fun hnz => ?_, hty9,
    fun _ _ _ => dbK3_m11_of_inv hinv9 ((hiE "level" (by decide)).trans hlvl) (by omega) hlk9 (by omega)⟩
  · have h1 : x ≠ "hash_head" := fun e => hx' (by rw [e]; decide)
    exact (hreg3 x h1).trans ((RegEnv.lookup_set_ne _ _ _ (fun e => hx' (by rw [← e]; decide))).trans
      ((RegEnv.lookup_set_ne rI _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregs x hx')))
  · have : ¬ (snS + 3 = seS) := fun hq => (hbfv_prop.mpr hq) hz
    omega
  · refine ⟨⟨snS + 3, hsn9, by omega⟩, ?_⟩
    obtain ⟨lf, hlf1, hlf2⟩ := hx.1
    exact ⟨⟨lf, (hiE _ (by decide)).trans hlf1, hlf2⟩,
      dbA2_loopX_emit hx.2.2.2.2 (fun fld hm => hrfE fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) r7 hsn9 q5 hss9 (by omega) hma hstatusA2⟩

end Zlib.Proof
