import Zlib.Proof.Deflate.Blocks.Slow.PrevLoop4

/-!
# `deflate_slow` prev-match arm: the insert do-while VC (`Zlib.Proof.DeflateBlocksSlowPrevLoop5`)

`do { if (++s->strstart <= max_insert) INSERT_STRING(s, s->strstart, hash_head); } while (--s->prev_length != 0);`

`dbK2_insInv` strengthens H2's `dbH2_insInv` by (a) the `hash_head` register typing (needed by the
`INSERT_STRING` assignment), (b) the `max_insert` register value of the loop-entry state, (c) the
static entry facts `dbK2_Static` at the loop-entry memory (window bytes initialized below
`B ≥ max_insert + 3`, `hash_shift`, block metadata, `w_size = 2^wbits`, distinctness), and
(d) `c0 + j0 < 2^32`. `dbK2_loop_vc` proves the whole do-while from the loop-entry facts to
`dbH2_LoopExit`: per iteration `++strstart` (H3's `dbH3_guard_vc`), the insert branch
(`dbP3_insert_expr_vc` + `dbK2_ins_P`, a copy of `dbD4_step_P` without the fast loop's
`match_length` decrement), resp. the no-insert branch (hash-state bound monotonicity, `dbK2_P_lift`),
then `--prev_length` (`dbH3_cond_vc`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## Frame and field helpers -/

theorem dbK2_lm_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["ins_h", "strstart", "prev_length"] : List String)) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 172)) ||
      (decide (176 ≤ f.off) && decide (f.off + f.sz ≤ 184)) || decide (188 ≤ f.off)) = true := by
  decide

theorem dbK2_lm_field_untouched {fld : String}
    (hnf : fld ∉ (["ins_h", "strstart", "prev_length"] : List String))
    {P : Nat → Prop} (hP : ∀ i, P i → dbH2_LoopMod i) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ P (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbK2_lm_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  have hm := hP _ hmod
  unfold dbH2_LoopMod at hm
  rcases this with (((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h
  · exact hnf h
  all_goals omega

theorem dbK2_Frame_refl (stBid hb pb : BlockId) (m : Mem) : dbH2_Frame stBid hb pb m m :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun s0 hs0 => ⟨s0, hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩⟩

theorem dbK2_Frame_trans {stBid hb pb : BlockId} {m1 m2 m3 : Mem}
    (h12 : dbH2_Frame stBid hb pb m1 m2) (h23 : dbH2_Frame stBid hb pb m2 m3) : dbH2_Frame stBid hb pb m1 m3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun b h1 h2 h3 => (h23.2.1 b h1 h2 h3).trans (h12.2.1 b h1 h2 h3),
   fun s0 hs0 => by
    obtain ⟨s1, hs1, hm1, hb1⟩ := h12.2.2 s0 hs0
    obtain ⟨s2, hs2, hm2, hb2⟩ := h23.2.2 s1 hs1
    exact ⟨s2, hs2, hm1.trans hm2, fun i hi => (hb2 i hi).trans (hb1 i hi)⟩⟩

theorem dbK2_Frame_of_blkMut {stBid hb pb : BlockId} {m m' : Mem} {P : Nat → Prop}
    (h : BlkMut m m' stBid P) (hP : ∀ i, P i → dbH2_LoopMod i) : dbH2_Frame stBid hb pb m m' :=
  ⟨h.nextLe, fun b h1 _ _ => h.otherEq b h1, fun s0 hs0 => by
    obtain ⟨s1, hs1, hm, hby⟩ := h.blkRel s0 hs0
    exact ⟨s1, hs1, hm, fun i hi => hby i (fun hp => hi (hP i hp))⟩⟩

theorem dbK2_Frame_of_mmr {stBid hb pb b : BlockId} {m m' : Mem} {lo hi : Nat}
    (h : MemMutRange m m' b lo hi) (hb' : b = hb ∨ b = pb) (hst : b ≠ stBid) : dbH2_Frame stBid hb pb m m' :=
  ⟨h.1, fun b' h1 h2 h3 => h.2.1 b' (by rcases hb' with e | e <;> (subst e; assumption)),
   fun s0 hs0 => ⟨s0, (h.2.1 _ (Ne.symm hst)).trans hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩⟩

/-- A frame on the state block factors through a `BlkMut` (virtual memory with `m`'s state block). -/
theorem dbK2_frame_virt {stBid hb pb : BlockId} {mB m : Mem} {s0 : Block}
    (F : dbH2_Frame stBid hb pb mB m) (hs0 : mB.blocks stBid = some s0) :
    ∃ mV : Mem, BlkMut mB mV stBid dbH2_LoopMod ∧ mV.blocks stBid = m.blocks stBid := by
  obtain ⟨s1, hs1, hme, hby⟩ := F.2.2 s0 hs0
  have hlt : stBid < mB.nextBlock := by
    rcases Nat.lt_or_ge stBid mB.nextBlock with h | h
    · exact h
    · rw [mB.fresh stBid h] at hs0; cases hs0
  refine ⟨{ nextBlock := mB.nextBlock, blocks := fun b => if b = stBid then some s1 else mB.blocks b,
            fresh := fun b hb' => by
              by_cases hx : b = stBid
              · have : mB.nextBlock ≤ stBid := hx ▸ hb'
                exact absurd (Nat.lt_of_lt_of_le hlt this) (Nat.lt_irrefl _)
              · simp only [hx, ↓reduceIte]; exact mB.fresh b hb' },
    ⟨Nat.le_refl _, fun b hne => ?_, fun s0' hs0' => ?_⟩, ?_⟩
  · show (if b = stBid then some s1 else mB.blocks b) = _
    simp only [hne, ↓reduceIte]
  · rw [hs0, Option.some.injEq] at hs0'
    subst hs0'
    exact ⟨s1, by show (if stBid = stBid then some s1 else mB.blocks stBid) = _; simp, hme, hby⟩
  · show (if stBid = stBid then some s1 else mB.blocks stBid) = _
    simpa using hs1.symm

theorem dbK2_frame_readField {tags : TypeEnv} {stBid hb pb : BlockId} {mB m : Mem} {s0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (F : dbH2_Frame stBid hb pb mB m) (hs0 : mB.blocks stBid = some s0) {fld : String}
    (hnf : fld ∉ (["ins_h", "strstart", "prev_length"] : List String)) :
    readField? tags m (.ptr stBid 0) "internal_state" fld = readField? tags mB (.ptr stBid 0) "internal_state" fld := by
  obtain ⟨mV, hV, hVb⟩ := dbK2_frame_virt F hs0
  rw [← readField?_congr_block tags hVb, hV.readField?_unchanged hok hcs hs0
    (dbK2_lm_field_untouched hnf (fun i h => h))]

theorem dbK2_exit_mk (rX : RegEnv) (m : Mem) (os : OSState) {L : Nat} (S : Nat) (hl : rX.length = L) :
    SymState.exitBlock (SymState.mk rX [] m os) L S = SymState.mk rX [] m os := by
  subst hl
  simp only [SymState.exitBlock, List.length_nil, Nat.zero_sub, Nat.sub_self, List.drop_zero, List.take_zero,
    List.map_nil, freeStack_nil]

/-! ## The hash state `dbD4_P` along the slow loop -/

/-- `dbD4_P` survives `strstart` / `prev_length` writes. -/
theorem dbK2_P_blkMut {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws : Nat} {hblk0 pblk0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb)
    {m m' : Mem} {c : Nat} {Q : Nat → Prop}
    (hP : dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m c) (hbm : BlkMut m m' stBid Q)
    (hQ : ∀ i, Q i → (172 ≤ i ∧ i < 176) ∨ (184 ≤ i ∧ i < 188)) :
    dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m' c := by
  obtain ⟨r_pv, r_hd, r_hm, r_wm, ⟨s, hs0⟩, ⟨hblk, hhb, hhme⟩, ⟨pblk, hpb, hpme⟩, hnp, hg, ⟨ih, hih, hihlt⟩⟩ := hP
  have hu : ∀ fld, fld ∉ (["ins_h", "strstart", "prev_length"] : List String) →
      readField? tags m' (.ptr stBid 0) "internal_state" fld = readField? tags m (.ptr stBid 0) "internal_state" fld :=
    fun fld hnf => hbm.readField?_unchanged hok hcs hs0 (dbK2_lm_field_untouched hnf (fun i h => by
      unfold dbH2_LoopMod; have := hQ i h; omega))
  have e_h : m'.blocks hb = m.blocks hb := hbm.otherEq _ (Ne.symm hne_sh)
  have e_p : m'.blocks pb = m.blocks pb := hbm.otherEq _ (Ne.symm hne_sp)
  have hih' : readNatField? tags m' (.ptr stBid 0) "internal_state" "ins_h" = some ih := by
    obtain ⟨hih32, hih_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hih
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ hih32
    rw [hbm.readVal_nat_unchanged (off := 128) hs0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; have := hQ _ hP; omega)]
    simpa [Sem.readVal, CTy.unqual] using hih_t
  obtain ⟨s', hs', _, _⟩ := hbm.blkRel s hs0
  exact ⟨(hu "prev" (by decide)).trans r_pv, (hu "head" (by decide)).trans r_hd,
    (hu "hash_mask" (by decide)).trans r_hm, (hu "w_mask" (by decide)).trans r_wm, ⟨s', hs'⟩,
    ⟨hblk, e_h.trans hhb, hhme⟩, ⟨pblk, e_p.trans hpb, hpme⟩, hnp.congr_block e_p, dbD4_HG.congr e_h e_p hg,
    ⟨ih, hih', hihlt⟩⟩

/-- Bound monotonicity of the hash state (the no-insert branch). -/
theorem dbK2_hg_lift {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hs ws b : Nat}
    (hg : dbD4_HG tags m hb pb hs ws b) : dbD4_HG tags m hb pb hs ws (b + 1) := by
  refine ⟨validPrevChain_add 1 hg.1 (fun i hi hv hrd => ?_), fun i hi => ?_⟩
  · obtain ⟨hv', hr', hc, _⟩ := hg.2 i hi
    rw [hr'] at hrd
    have := dbD4_u16_inj hrd
    subst this
    exact hc
  · obtain ⟨hv', hr', hc, hlt⟩ := hg.2 i hi
    exact ⟨hv', hr', by omega, hlt⟩

theorem dbK2_P_lift {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws : Nat} {hblk0 pblk0 : Block} {m : Mem} {c : Nat}
    (hP : dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m c) : dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m (c + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hP
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, dbK2_hg_lift h9, h10⟩

/-- One `INSERT_STRING` at `c + 1` (after `++strstart`) keeps `dbD4_P` (copy of `dbD4_step_P` without
the fast loop's `match_length` decrement). -/
theorem dbK2_ins_P {tags : TypeEnv} {stBid hb pb : BlockId} {hs ws wbits : Nat} {hblk0 pblk0 : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hws : ws = 2 ^ wbits) (hwb : wbits ≤ 15) (hhs1 : 1 ≤ hs) (hhs32 : hs ≤ 2 ^ 16)
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hhrw : hblk0.perm = .rw) (hhev : hblk0.baseAddr.toNat % 2 = 0) (hhsz : 2 * hs ≤ hblk0.size)
    (hprw : pblk0.perm = .rw) (hpev : pblk0.baseAddr.toNat % 2 = 0) (hpsz : 2 * ws ≤ pblk0.size)
    {m m1 m2 m3 : Mem} {c : Nat} {pblk hblk blkP blkH : Block} {W : BitVec 32} {I : Nat} {oldHv : BitVec 16}
    (hp16 : c + 1 < 65536) (hp2w : c + 1 < 2 * ws)
    (hP : dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m c)
    (hpb : m.blocks pb = some pblk) (hhb : m.blocks hb = some hblk)
    (hW : W.toNat ≤ hs - 1) (hbm1 : BlkMut m m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4))
    (hrd1 : Sem.readVal tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W))
    (hold : Sem.readVal tags m hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv))
    (hI : I = (c + 1) &&& (ws - 1)) (hpb2 : m2.blocks pb = some blkP)
    (hbwP : BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv))
    (hmmP : MemMutRange m1 m2 pb (2 * I) (2 * I + 2))
    (hhb3 : m3.blocks hb = some blkH)
    (hbwH : BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 (c + 1))))
    (hmmH : MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2)) :
    dbD4_P tags stBid hb pb hs ws hblk0 pblk0 m3 (c + 1) := by
  obtain ⟨r_pv, r_hd, r_hm, r_wm, ⟨s, hs0⟩, ⟨hblk', hhb', hhme0⟩, ⟨pblk', hpb', hpme0⟩, hnp, hg, _⟩ := hP
  have hpme : BlockMetaEq pblk0 pblk := by
    have e : pblk = pblk' := Option.some.inj (hpb.symm.trans hpb'); rw [e]; exact hpme0
  have hhme : BlockMetaEq hblk0 hblk := by
    have e : hblk = hblk' := Option.some.inj (hhb.symm.trans hhb'); rw [e]; exact hhme0
  have hws_pos : 0 < ws := by rw [hws]; exact Nat.two_pow_pos _
  have hws16 : ws ≤ 2 ^ 15 := by rw [hws]; exact Nat.pow_le_pow_right (by decide) hwb
  have hWlt : W.toNat < hs := by omega
  have hIeq : I = (c + 1) % ws := by
    rw [hI, hws, Nat.and_two_pow_sub_one_eq_mod]
  have e_m1_h : m1.blocks hb = m.blocks hb := hbm1.otherEq _ (Ne.symm hne_sh)
  have e_m1_p : m1.blocks pb = m.blocks pb := hbm1.otherEq _ (Ne.symm hne_sp)
  have e_m2_h : m2.blocks hb = m1.blocks hb := hmmP.2.1 _ (Ne.symm hne_ph)
  have e_m2_s : m2.blocks stBid = m1.blocks stBid := hmmP.2.1 _ hne_sp
  have e_m3_p : m3.blocks pb = m2.blocks pb := hmmH.2.1 _ hne_ph
  have e_m3_s : m3.blocks stBid = m2.blocks stBid := hmmH.2.1 _ hne_sh
  have hhb1 : m1.blocks hb = some hblk := e_m1_h.trans hhb
  have hpb1 : m1.blocks pb = some pblk := e_m1_p.trans hpb
  have hhb2 : m2.blocks hb = some hblk := e_m2_h.trans hhb1
  have hpb3 : m3.blocks pb = some blkP := e_m3_p.trans hpb2
  have hnew : Sem.readVal tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (c + 1))) :=
    dbD4_bwa_read_u16 hhb2 hhb3 (hhme.2.2.1.trans hhrw) (by rw [hhme.2.2.2.2]; exact hhev)
      (by rw [hhme.1]; omega) hbwH
  have hoth : ∀ i < hs, i ≠ W.toNat →
      Sem.readVal tags m3 hb (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) := fun i hi hne => by
    rw [dbD4_mmr_read_u16 hmmH hhb2 hne (by omega), readVal_eq_of_blocks_eq tags (e_m2_h.trans e_m1_h)]
  have hnpv : Sem.readVal tags m3 pb (Int64.ofNat (2 * ((c + 1) % ws))) (.int .u16) = some (.int .u16 oldHv) := by
    rw [readVal_eq_of_blocks_eq tags e_m3_p, ← hIeq]
    exact dbD4_bwa_read_u16 hpb1 hpb2 (hpme.2.2.1.trans hprw) (by rw [hpme.2.2.2.2]; exact hpev)
      (by rw [hpme.1, hIeq]; have := Nat.mod_lt (c + 1) hws_pos; omega) hbwP
  have hopv : ∀ j < ws, j ≠ (c + 1) % ws →
      Sem.readVal tags m3 pb (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m pb (Int64.ofNat (2 * j)) (.int .u16) := fun j hj hne => by
    rw [readVal_eq_of_blocks_eq tags e_m3_p, dbD4_mmr_read_u16 hmmP hpb1 (by rw [hIeq]; exact hne) (by omega),
      readVal_eq_of_blocks_eq tags e_m1_p]
  have hg3 := dbD4_hg_insert hg hWlt hws_pos hp16 hp2w hold hnew hoth hnpv hopv
  obtain ⟨s1', hs1', _, _⟩ := hbm1.blkRel s hs0
  have hs3 : m3.blocks stBid = some s1' := e_m3_s.trans (e_m2_s.trans hs1')
  have hrf : ∀ fld, fld ≠ "ins_h" →
      readField? tags m3 (.ptr stBid 0) "internal_state" fld = readField? tags m (.ptr stBid 0) "internal_state" fld :=
    fun fld hnf => by
      rw [readField?_congr_block tags e_m3_s, readField?_congr_block tags e_m2_s,
        hbm1.readField?_unchanged hok hcs hs0 (insh_field_untouched hnf)]
  have hih' : readNatField? tags m3 (.ptr stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ W.isLt
    rw [readVal_eq_of_blocks_eq tags (e_m3_s.trans e_m2_s), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hrd1
  refine ⟨(hrf "prev" (by decide)).trans r_pv, (hrf "head" (by decide)).trans r_hd,
    (hrf "hash_mask" (by decide)).trans r_hm, (hrf "w_mask" (by decide)).trans r_wm, ⟨s1', hs3⟩,
    ⟨blkH, hhb3, hhme.trans hbwH.1⟩, ⟨blkP, hpb3, hpme.trans hbwP.1⟩, ?_, hg3, ⟨W.toNat, hih', hWlt⟩⟩
  have hnp1 : NonPtrBytes m1 pb (2 * ws) := hnp.congr_block e_m1_p
  have hnp2 := fw_nonPtr_mut (tags := tags) hpb1 (by rw [hpme.1, hIeq]; have := Nat.mod_lt (c + 1) hws_pos; omega)
    hmmP ⟨oldHv, by (try rw [hIeq]); rw [← readVal_eq_of_blocks_eq tags e_m3_p]; exact hnpv⟩ hnp1
  exact hnp2.congr_block e_m3_p

/-! ## Annotation -/

/-- Static facts at the loop-entry memory. -/
def dbK2_Static (tags : TypeEnv) (m : Mem) (stBid hb pb : BlockId) (hs ws : Nat) (hblk0 pblk0 : Block)
    (MI : BitVec 32) : Prop :=
  ∃ (wbits hsh : Nat) (wb : BlockId) (wblk sblk : Block) (B : Nat),
    ws = 2 ^ wbits ∧ wbits ≤ 15 ∧ 1 ≤ hs ∧ hs ≤ 2 ^ 16 ∧
    hblk0.perm = .rw ∧ hblk0.baseAddr.toNat % 2 = 0 ∧ 2 * hs ≤ hblk0.size ∧
    pblk0.perm = .rw ∧ pblk0.baseAddr.toNat % 2 = 0 ∧ 2 * ws ≤ pblk0.size ∧
    readField? tags m (.ptr stBid 0) "internal_state" "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)) ∧
    hsh ≤ 16 ∧
    readField? tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0) ∧
    m.blocks wb = some wblk ∧ B ≤ wblk.size ∧ (∀ j < B, ∃ u : UInt8, wblk.bytes j = .byte u) ∧
    MI.toNat + 3 ≤ B ∧ B ≤ 2 * ws ∧
    m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    stBid ≠ pb ∧ stBid ≠ hb ∧ pb ≠ hb ∧ stBid ≠ wb ∧ pb ≠ wb ∧ hb ≠ wb

theorem dbK2_regEnv_set_self (r : RegEnv) (x : String) (v : Val) (t : CTy)
    (h : r.lookup x = some (v, t)) : r.set x v t = r := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, w, ty⟩
    by_cases hy : (y == x) = true
    · simp only [RegEnv.lookup, hy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [RegEnv.set_cons, hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp only [RegEnv.lookup, hyf, Bool.false_eq_true, ↓reduceIte] at h
      simp [RegEnv.set_cons, hyf, ih h]

theorem dbK2_regEnv_set_set (r : RegEnv) (x : String) (v v' : Val) (t t' : CTy) :
    (r.set x v t).set x v' t' = r.set x v' t' := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, w, ty⟩
    by_cases hy : (y == x) = true
    · simp [RegEnv.set_cons, hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp [RegEnv.set_cons, hyf, ih]

/-- The strengthened loop invariant (`s0` the loop-entry state, `n` the current `prev_length`). -/
def dbK2_insInv (prog : Prog) : SymState → Nat → SymState → Prop := fun s0 n s1 =>
  s1.stack = s0.stack ∧ s1.os = s0.os ∧ s1.regs.length = s0.regs.length ∧
  (∀ x, x ≠ "hash_head" → s1.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s1.regs.lookup "hash_head" = some (v, ipTy)) ∧
  (∃ v, s1.regs = s0.regs.set "hash_head" v ipTy) ∧
  ∃ (stBid hb pb : BlockId) (hs ws c0 j0 c : Nat) (hblk0 pblk0 : Block) (MI : BitVec 32),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "max_insert" = some (.int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) ∧
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strstart" = some c0 ∧
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev_length" = some j0 ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "strstart" = some c ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "prev_length" = some n ∧
    1 ≤ n ∧ c + n = c0 + j0 ∧ c0 + j0 + 3 < 65536 ∧
    dbH2_Frame stBid hb pb s0.mem s1.mem ∧
    dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 s1.mem c ∧
    dbK2_Static prog.tags s0.mem stBid hb pb hs ws hblk0 pblk0 MI ∧
    dbH2_HashPin prog.tags s0.mem stBid hb pb hs ws hblk0 pblk0 ∧
    dbH2_InsPin prog.tags s0.mem stBid c0 j0 MI.toNat ∧ c0 ≤ c ∧
    dbH2_HeadAt prog.tags s0.mem s1.mem stBid hb hs (c + 1) (c0 + j0 + 1)

theorem dbH2_HeadAt.congr {tags : TypeEnv} {m0 m1 m2 : Mem} {stBid hb : BlockId} {hs b H0 : Nat}
    (h : dbH2_HeadAt tags m0 m1 stBid hb hs b H0) (e : m2.blocks hb = m1.blocks hb) {b' : Nat} (hle : b ≤ b') :
    dbH2_HeadAt tags m0 m2 stBid hb hs b' H0 := by
  intro ins la h1 h2 i hi
  obtain ⟨hv, hr, hc⟩ := h ins la h1 h2 i hi
  refine ⟨hv, by rw [readVal_eq_of_blocks_eq tags e]; exact hr, ?_⟩
  omega

/-! ## The loop VC -/

/-- After the body: `--prev_length != 0`, then the back edge (invariant, measure) or the exit. -/
theorem dbK2_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid hb pb : BlockId} {hs ws c0 j0 : Nat} {hblk0 pblk0 : Block}
    {MI : BitVec 32} {rX : RegEnv} {mX : Mem} {c n : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hmi : r.lookup "max_insert" = some (.int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)))
    (hc0 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some c0)
    (hj0 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" = some j0)
    (hstat : dbK2_Static prog.tags m stBid hb pb hs ws hblk0 pblk0 MI)
    (hlen : rX.length = r.length) (hreg : ∀ x, x ≠ "hash_head" → rX.lookup x = r.lookup x)
    (hhh : ∃ v, rX.lookup "hash_head" = some (v, ipTy))
    (hrX : ∃ v, rX = r.set "hash_head" v ipTy)
    (hF : dbH2_Frame stBid hb pb m mX)
    (hss : Sem.readVal prog.tags mX stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c + 1))))
    (hpl : Sem.readVal prog.tags mX stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hn1 : 1 ≤ n) (hsum : c + n = c0 + j0) (hcj : c0 + j0 + 3 < 65536)
    (hP : dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 mX (c + 1))
    (hPin : dbH2_HashPin prog.tags m stBid hb pb hs ws hblk0 pblk0)
    (hIns : dbH2_InsPin prog.tags m stBid c0 j0 MI.toNat) (hcc : c0 ≤ c + 1)
    (hHd : dbH2_HeadAt prog.tags m mX stBid hb hs (c + 2) (c0 + j0 + 1))
    (hexit : ∀ s1, dbH2_LoopExit prog (SymState.mk r [] m os) s1 → k.normal s1) :
    vcExprR prog zlibPointerConfig contracts gEnv (SymState.mk rX [] mX os) [] [] dbH3_cond
      (fun vc _ s3 _ _ => vcBranch vc
        (dbH2_insMeas prog.tags s3 < n ∧ dbK2_insInv prog (SymState.mk r [] m os) (dbH2_insMeas prog.tags s3) s3)
        (k.normal s3)) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hstat' := hstat
  obtain ⟨_wbits, _hsh, _wb, _wblk, sblk, _B, _hws, _hwbits, _hhs1, _hhs32, _hhrw, _hhev, _hhsz, _hprw, _hpev,
    _hpsz, _r_sh, _hsh16, _r_win, _hwbk, _hBsz, _hBinit, _hMIB, _hB2w, hsb, hsrw, hssz, hsba,
    n1, n2, _n3, _n4, _n5, _n6⟩ := hstat'
  obtain ⟨sX, hsX, hmX, _⟩ := hF.2.2 sblk hsb
  have hs_rX : rX.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hreg "s" (by decide)).trans hs_r
  refine dbH3_cond_vc (s := SymState.mk rX [] mX os) hs_rX
    (fl_state_bl h (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl)
    hsX (hmX.2.2.1.trans hsrw) (by rw [hmX.1]; exact hssz) (by rw [hmX.2.2.2.2]; exact hsba) hpl hn1
    (by omega) (fun m' hbm' hrd' t => ?_)
  dsimp only
  have hF' : dbH2_Frame stBid hb pb m m' := dbK2_Frame_trans hF (dbK2_Frame_of_blkMut hbm'
    (fun i hi => Or.inr (Or.inr hi)))
  have hss' : Sem.readVal prog.tags m' stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (c + 1))) := by
    rw [hbm'.readVal_nat_unchanged hsX (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss
  have hssN := readNatField?_of_readVal_u32_bl hok (fld := "strstart")
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss' (by omega)
  have hplN := readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
    (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd' (by omega)
  have hP' : dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 m' (c + 1) :=
    dbK2_P_blkMut hok hcs n1 n2 hP hbm' (fun i hi => Or.inr hi)
  have hHd' : dbH2_HeadAt prog.tags m m' stBid hb hs (c + 2) (c0 + j0 + 1) :=
    hHd.congr (hbm'.otherEq _ (Ne.symm n2)) (Nat.le_refl _)
  have hmeas : dbH2_insMeas prog.tags (SymState.mk rX [] m' os) = n - 1 := by
    unfold dbH2_insMeas
    rw [hs_rX]
    dsimp only
    rw [hplN]
    rfl
  by_cases hz : n - 1 = 0
  · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    have hss0 := hssN
    rw [show c + 1 = c0 + j0 by omega] at hss0
    have hpl0 := hplN
    rw [hz] at hpl0
    have hP0 := hP'
    rw [show c + 1 = c0 + j0 by omega] at hP0
    exact vcBranch_zero_fb (hexit _ ⟨rfl, rfl, hlen, hreg, hrX, stBid, hb, pb, hs, ws, c0, j0, hblk0, pblk0, hs_r, hc0,
      hj0, hss0, hpl0, hF', hP0, hPin, hHd'.congr rfl (by omega)⟩)
  · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
    refine vcBranch_one_fb ⟨by rw [hmeas]; omega, ?_⟩
    rw [hmeas]
    exact ⟨rfl, rfl, hlen, hreg, hhh, hrX, stBid, hb, pb, hs, ws, c0, j0, c + 1, hblk0, pblk0, MI, hs_r, hmi, hc0, hj0,
      hssN, hplN, by omega, by omega, hcj, hF', hP', hstat, hPin, hIns, hcc, hHd'⟩

/-- The slow insert do-while, from the loop-entry state to `dbH2_LoopExit`. -/
theorem dbK2_loop_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {k : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid hb pb : BlockId} {hs ws c0 j0 : Nat} {hblk0 pblk0 : Block}
    {MI : BitVec 32}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hmi : r.lookup "max_insert" = some (.int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)))
    (hhh : ∃ v, r.lookup "hash_head" = some (v, ipTy))
    (hc0 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some c0)
    (hj0 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" = some j0)
    (hj1 : 1 ≤ j0) (hcj : c0 + j0 + 3 < 65536)
    (hP0 : dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 m c0)
    (hstat : dbK2_Static prog.tags m stBid hb pb hs ws hblk0 pblk0 MI)
    (hPin : dbH2_HashPin prog.tags m stBid hb pb hs ws hblk0 pblk0)
    (hIns : dbH2_InsPin prog.tags m stBid c0 j0 MI.toNat)
    (hHd0 : dbH2_HeadAt prog.tags m m stBid hb hs (c0 + 1) (c0 + j0 + 1))
    (hexit : ∀ s1, dbH2_LoopExit prog (SymState.mk r [] m os) s1 → k.normal s1) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy k (SymState.mk r [] m os)
      (.doWhileLoop dbH3_body dbH3_cond (dbK2_insInv prog) (dbH2_insMeas prog.tags)) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  have hmeas0 : dbH2_insMeas prog.tags (SymState.mk r [] m os) = j0 := by
    unfold dbH2_insMeas
    rw [hs_r]
    dsimp only
    rw [hj0]
    rfl
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · rw [hmeas0]
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, hhh,
      hhh.elim (fun v hv => ⟨v, (dbK2_regEnv_set_self _ _ _ _ hv).symm⟩), stBid, hb, pb, hs, ws, c0, j0, c0, hblk0, pblk0, MI, hs_r, hmi,
      hc0, hj0, hc0, hj0, hj1, rfl, hcj, dbK2_Frame_refl _ _ _ _, hP0, hstat, hPin, hIns, Nat.le_refl _, hHd0⟩
  obtain ⟨r1, stk1, mA, os1⟩ := s1
  obtain ⟨hstk1, hos1, hlen1, hreg1, ⟨vh, hvh⟩, ⟨vR, hvR⟩, stB, hb', pb', hs', ws', c0', j0', c, hblk0', pblk0', MI', hsB,
    hmiB, hc0', hj0', hc1, hn1, hn1pos, hsum, hcj', hF1, hP1, hstat1, hPin1, hIns1, hcc1, hHd1⟩ := hinv
  dsimp only at hstk1 hos1 hlen1 hreg1 hvh hvR hsB hmiB hc0' hj0' hc1 hn1 hF1 hP1 hstat1
  subst stk1 os1
  have hstat1' := hstat1
  obtain ⟨wbits, hsh, wb, wblk, sblk, B, hws, hwbits, hhs1, hhs32, hhrw, hhev, hhsz, hprw, hpev, hpsz, r_sh, hsh16,
    r_win, hwbk, hBsz, hBinit, hMIB, hB2w, hsb, hsrw, hssz, hsba, n1, n2, n3, n4, n5, n6⟩ := hstat1'
  have hws_pos : 0 < ws' := by rw [hws]; exact Nat.two_pow_pos _
  have hws16 : ws' ≤ 2 ^ 15 := by rw [hws]; exact Nat.pow_le_pow_right (by decide) hwbits
  obtain ⟨sA, hsA, hmA, _⟩ := hF1.2.2 sblk hsb
  have hrwA : sA.perm = .rw := hmA.2.2.1.trans hsrw
  have hszA : 5968 ≤ sA.size := by rw [hmA.1]; exact hssz
  have hbaA : sA.baseAddr.toNat % 8 = 0 := by rw [hmA.2.2.2.2]; exact hsba
  obtain ⟨hc32, hc1_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hc1
  have hc1_rd : Sem.readVal prog.tags mA stB (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 c)) := by simpa [Sem.readVal, CTy.unqual] using hc1_t
  obtain ⟨hn32, hn1_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hn1
  have hn1_rd : Sem.readVal prog.tags mA stB (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 n)) := by simpa [Sem.readVal, CTy.unqual] using hn1_t
  have hs_r1 : r1.lookup "s" = some (.ptr stB 0, huffSPtrTy) := (hreg1 "s" (by decide)).trans hsB
  have hmi1 : r1.lookup "max_insert" = some (.int .u32 MI', CTy.typedef "uInt" (CTy.int IntKind.u32)) :=
    (hreg1 "max_insert" (by decide)).trans hmiB
  try intro afterBody
  unfold dbH3_body
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  refine dbH3_guard_vc (s := SymState.mk r1 [] mA os) hs_r1
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) hmi1 hsA hrwA hszA hbaA
    hc1_rd (by omega) (fun ma hbma hrda t => ?_)
  dsimp only
  obtain ⟨sB', hsB', hmB', _⟩ := hbma.blkRel sA hsA
  have hF_a : dbH2_Frame stB hb' pb' m ma :=
    dbK2_Frame_trans hF1 (dbK2_Frame_of_blkMut hbma (fun i hi => Or.inr (Or.inl hi)))
  have hPa : dbD4_P prog.tags stB hb' pb' hs' ws' hblk0' pblk0' ma c :=
    dbK2_P_blkMut hok hcs n1 n2 hP1 hbma (fun i hi => Or.inl hi)
  have hpl_a : Sem.readVal prog.tags ma stB (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)) := by
    rw [hbma.readVal_nat_unchanged hsA (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hn1_rd
  by_cases hle : c + 1 ≤ MI'.toNat
  · simp only [hle, ↓reduceIte]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    obtain ⟨r_pv, r_hd, r_hm, r_wm, _, ⟨hblk, hhb, hhme⟩, ⟨pblk, hpb, hpme⟩, _, hg, ⟨ih, hih, _⟩⟩ := hPa
    have hfr : ∀ fld, fld ∉ (["ins_h", "strstart", "prev_length"] : List String) →
        readField? prog.tags ma (.ptr stB 0) "internal_state" fld =
          readField? prog.tags m (.ptr stB 0) "internal_state" fld :=
      fun fld hnf => dbK2_frame_readField hok hcs hF_a hsb hnf
    obtain ⟨_, r_ih⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hih
    have hssN := readNatField?_of_readVal_u32_bl hok (fld := "strstart")
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrda (by omega)
    obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssN
    have hwb_a : ma.blocks wb = some wblk := (hF_a.2.1 wb (Ne.symm n4) (Ne.symm n6) (Ne.symm n5)).trans hwbk
    refine dbP3_insert_expr_vc h hs_r1 hvh r_ih ((hfr "hash_shift" (by decide)).trans r_sh) hsh16
      ((hfr "window" (by decide)).trans r_win) r_ss r_hm (by omega) r_wm r_pv r_hd (by omega) (by omega)
      hwb_a (by omega) (hBinit _ (by omega)) hsB' (hmB'.2.2.1.trans hrwA) (by rw [hmB'.1]; exact hszA)
      (by rw [hmB'.2.2.2.2]; exact hbaA) hpb (hpme.2.2.1.trans hprw) (by rw [hpme.1]; omega)
      (by rw [hpme.2.2.2.2]; exact hpev) hhb (hhme.2.2.1.trans hhrw) (by rw [hhme.1]; omega)
      (by rw [hhme.2.2.2.2]; exact hhev)
      (fun i hi => by obtain ⟨hv, hr, _, _⟩ := hg.2 i (by omega); exact ⟨hv, hr⟩) n1 n2 n3
      (fun W I oldHv m1 m2 m3 blkP blkH hW hbm1 hrd1 hold hI hpb2 hbwP hmmP _ _ hhb3 hbwH hmmH hrdH hothH => ?_)
    have hP3 : dbD4_P prog.tags stB hb' pb' hs' ws' hblk0' pblk0' m3 (c + 1) :=
      dbK2_ins_P hok hcs hws hwbits hhs1 hhs32 n1 n2 n3 hhrw hhev hhsz hprw hpev hpsz (by omega) (by omega)
        (dbK2_P_blkMut hok hcs n1 n2 hP1 hbma (fun i hi => Or.inl hi)) hpb hhb hW hbm1 hrd1 hold hI hpb2 hbwP
        hmmP hhb3 hbwH hmmH
    have hF3 : dbH2_Frame stB hb' pb' m m3 :=
      dbK2_Frame_trans (dbK2_Frame_trans (dbK2_Frame_trans hF_a
        (dbK2_Frame_of_blkMut hbm1 (fun i hi => Or.inl hi)))
        (dbK2_Frame_of_mmr hmmP (Or.inr rfl) (Ne.symm n1)))
        (dbK2_Frame_of_mmr hmmH (Or.inl rfl) (Ne.symm n2))
    have e3 : m3.blocks stB = m1.blocks stB := (hmmH.2.1 _ n2).trans (hmmP.2.1 _ n1)
    have hss3 : Sem.readVal prog.tags m3 stB (Int64.ofNat 172) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 (c + 1))) := by
      rw [readVal_eq_of_blocks_eq prog.tags e3, hbm1.readVal_nat_unchanged hsB' (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact hrda
    have hpl3 : Sem.readVal prog.tags m3 stB (Int64.ofNat 184) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 n)) := by
      rw [readVal_eq_of_blocks_eq prog.tags e3, hbm1.readVal_nat_unchanged hsB' (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact hpl_a
    have hlenX : (RegEnv.set r1 "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).length = r1.length := by
      simp
    dsimp only
    simp only [dbK2_exit_mk _ _ _ _ hlenX]
    have hHd3 : dbH2_HeadAt prog.tags m m3 stB hb' hs' (c + 1 + 1) (c0' + j0' + 1) := by
      intro ins la h1 h2 i hi
      obtain ⟨insv, lav, hins0, hla0, hz, hMI⟩ := hIns1
      have e1 := Option.some.inj (hins0.symm.trans h1); have e2 := Option.some.inj (hla0.symm.trans h2)
      subst e1 e2
      by_cases hiW : i = W.toNat
      · subst hiW
        have hv16 : (BitVec.ofNat 16 (c + 1)).toNat = c + 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨BitVec.ofNat 16 (c + 1), hrdH, Or.inr ?_⟩
        rw [hv16]
        have := hz (by omega)
        omega
      · have e_h2 : m2.blocks hb' = ma.blocks hb' := (hmmP.2.1 _ (Ne.symm n3)).trans (hbm1.otherEq _ (Ne.symm n2))
        have e_ha : ma.blocks hb' = mA.blocks hb' := hbma.otherEq _ (Ne.symm n2)
        obtain ⟨hv, hr, hc⟩ := hHd1 insv lav h1 h2 i hi
        refine ⟨hv, ?_, by omega⟩
        rw [hothH i hiW (by rw [hhme.1]; omega), readVal_eq_of_blocks_eq prog.tags (e_h2.trans e_ha)]
        exact hr
    exact dbK2_after h hsB hmiB hc0' hj0' hstat1 (by rw [hlenX]; exact hlen1)
      (fun x hx => (RegEnv.lookup_set_ne r1 _ _ (fun e => hx e.symm)).trans (hreg1 x hx))
      ⟨_, RegEnv.lookup_set_eq _ hvh⟩ ⟨.int .u32 (BitVec.ofNat 32 oldHv.toNat), by rw [hvR, dbK2_regEnv_set_set]⟩ hF3 hss3 hpl3 hn1pos hsum hcj' hP3
      hPin1 hIns1 (by omega) hHd3 hexit
  · simp only [hle, ↓reduceIte]
    refine vcBranch_zero_fb ?_
    try dsimp only
    simp only [dbK2_exit_mk _ _ _ _ (rfl : r1.length = r1.length)]
    exact dbK2_after h hsB hmiB hc0' hj0' hstat1 hlen1 hreg1 ⟨vh, hvh⟩ ⟨vR, hvR⟩ hF_a hrda hpl_a hn1pos hsum hcj'
      (dbK2_P_lift hPa) hPin1 hIns1 (by omega) (hHd1.congr (hbma.otherEq _ (Ne.symm n2)) (by omega)) hexit

end Zlib.Proof
