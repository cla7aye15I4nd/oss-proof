import Zlib.Proof.Deflate.WinSlide

/-!
# `fill_window` (`Zlib.Proof.DeflateFillWindow`) — framing obligations and arithmetic core

Stage 1 of the `fillWindowSpec` proof (`FillWindowPre'` / `FrozenFillWindowPost'`):

1. Pure arithmetic facts used by the body VC: the window-slide bounds, the `more` /
   `read_buf` size bounds, the "outer `do`-loop runs at most once" argument, and the
   trailing `high_water` zero-initialisation (`fwHighWater`).
2. Witness uniqueness for `DeflateWindowInv'` (`fw_windowInv_unique`).
3. The four `FrozenCallSpec.of_vcFn_local` framing obligations for `FrozenFillWindowPost'`
   (`fillWindow_post_ext`, `fillWindow_pre_mono`, `fillWindow_post_stack`,
   `fillWindow_post_drop`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Arithmetic core -/

/-- Value of `s->high_water` after the trailing zero-initialisation block of `fill_window`
(`WIN_INIT = MAX_MATCH = 258`). -/
def fwHighWater (winSize curr hw : Nat) : Nat :=
  if hw < winSize then
    if hw < curr then curr + min (winSize - curr) 258
    else if hw < curr + 258 then hw + min (curr + 258 - hw) (winSize - hw)
    else hw
  else hw

/-- Zeroed byte range `[lo, lo + len)` written by the trailing `zmemzero` (if any). -/
def fwZeroRange (winSize curr hw : Nat) : Nat × Nat :=
  if hw < winSize then
    if hw < curr then (curr, min (winSize - curr) 258)
    else if hw < curr + 258 then (hw, min (curr + 258 - hw) (winSize - hw))
    else (hw, 0)
  else (hw, 0)

theorem fwHighWater_spec {winSize curr hw : Nat} (hcurr : curr ≤ winSize) (hhw : hw ≤ winSize) :
    min winSize (curr + 258) ≤ fwHighWater winSize curr hw ∧
    fwHighWater winSize curr hw ≤ winSize ∧
    hw ≤ fwHighWater winSize curr hw ∧
    curr ≤ fwHighWater winSize curr hw := by
  unfold fwHighWater
  split
  · split
    · omega
    · split <;> omega
  · omega

/-- Every byte below the new `high_water` is either below the old one or inside the zeroed range. -/
theorem fwZeroRange_cover {winSize curr hw : Nat} (hcurr : curr ≤ winSize) (hhw : hw ≤ winSize) :
    (fwZeroRange winSize curr hw).1 + (fwZeroRange winSize curr hw).2 ≤ winSize ∧
    (∀ j < fwHighWater winSize curr hw,
      j < max hw curr ∨ ((fwZeroRange winSize curr hw).1 ≤ j ∧
        j < (fwZeroRange winSize curr hw).1 + (fwZeroRange winSize curr hw).2)) ∧
    (fwZeroRange winSize curr hw).1 ≤ max hw curr := by
  unfold fwHighWater fwZeroRange
  split
  · split
    · refine ⟨by dsimp only; omega, fun j hj => by dsimp only at hj ⊢; omega, by dsimp only; omega⟩
    · split
      · refine ⟨by dsimp only; omega, fun j hj => by dsimp only at hj ⊢; omega, by dsimp only; omega⟩
      · refine ⟨by dsimp only; omega, fun j hj => by dsimp only at hj ⊢; omega, by dsimp only; omega⟩
  · refine ⟨by dsimp only; omega, fun j hj => by dsimp only at hj ⊢; omega, by dsimp only; omega⟩

/-- Postcondition arithmetic for the `high_water` clause of `FillWindowPost'`. -/
theorem fw_post_hw_arith {winSize str1 look1 hw : Nat}
    (hstr : str1 + 263 ≤ winSize) (hcur : str1 + look1 ≤ winSize) (hhw : hw ≤ winSize) :
    str1 + 263 ≤ winSize ∧
    min winSize (str1 + look1 + 258) ≤ fwHighWater winSize (str1 + look1) hw ∧
    (1 ≤ look1 → str1 + 259 ≤ fwHighWater winSize (str1 + look1) hw) := by
  obtain ⟨h1, _, _, _⟩ := fwHighWater_spec (curr := str1 + look1) hcur hhw
  exact ⟨hstr, h1, fun hl => by omega⟩

/-- Window slide arithmetic (`strstart ≥ wsize + MAX_DIST`, `MAX_DIST = wsize - 262`). -/
theorem fw_slide_arith {wsize strstart look : Nat} (hw : 512 ≤ wsize)
    (hfit : strstart + look ≤ 2 * wsize) (hslide : wsize + (wsize - 262) ≤ strstart) :
    wsize ≤ strstart ∧
    -- `zmemcpy(window, window + wsize, wsize - more)` copies `strstart + look - wsize` bytes
    wsize - (2 * wsize - look - strstart) = strstart + look - wsize ∧
    strstart + look - wsize ≤ wsize ∧
    -- new `strstart` satisfies `str1 + 263 ≤ winSize` and `1 ≤ str1`
    strstart - wsize + 263 ≤ 2 * wsize ∧ 1 ≤ strstart - wsize ∧
    -- `more + wsize` after the slide
    (2 * wsize - look - strstart) + wsize = 2 * wsize - look - (strstart - wsize) := by
  omega

/-- No-slide arithmetic (`strstart < wsize + MAX_DIST`). -/
theorem fw_noslide_arith {wsize strstart : Nat} (hw : 512 ≤ wsize)
    (hnoslide : strstart < wsize + (wsize - 262)) :
    strstart + 263 ≤ 2 * wsize := by
  omega

/-- After `read_buf` returns `n = min availIn more` with `more = winSize - look - strstart`,
the outer `do`-loop condition `lookahead < MIN_LOOKAHEAD && avail_in != 0` is false whenever
`strstart + 263 ≤ winSize`, i.e. the outer loop body runs exactly once. -/
theorem fw_loop_once {winSize strstart look availIn : Nat}
    (hstr : strstart + 263 ≤ winSize) (hfit : strstart + look ≤ winSize) :
    let more := winSize - look - strstart
    let n := min availIn more
    ¬ (look + n < 262 ∧ availIn - n ≠ 0) := by
  intro more n; dsimp only [more, n]; omega

/-- `read_buf` destination fits in the window: `strstart + look + n ≤ winSize`. -/
theorem fw_read_fit {winSize strstart look availIn : Nat} (hfit : strstart + look ≤ winSize) :
    strstart + look + min availIn (winSize - look - strstart) ≤ winSize := by
  omega

/-- Insertion-loop index arithmetic: with `lookahead + insert ≥ MIN_MATCH` and `insert > 0`,
`str = strstart - insert` satisfies `str + 2 < strstart + lookahead`. -/
theorem fw_insert_idx {strstart look ins : Nat} (hins : ins ≤ strstart) (h3 : 3 ≤ look + ins) :
    strstart - ins + 2 < strstart + look ∧ strstart - ins < strstart + look := by
  omega

/-- `match_start -= wsize; strstart -= wsize` preserves the `u32` match distance
`strstart - 1 - match_start` used by `DeflateStateInvCore'`. -/
theorem fw_match_dist_slide (strstart matchStart wsize : Nat) (hw : wsize ≤ strstart)
    (hs : strstart < 2 ^ 32) (hw32 : wsize < 2 ^ 32) :
    (BitVec.ofNat 32 (strstart - wsize) - 1#32 -
        BitVec.ofNat 32 (BitVec.ofNat 32 matchStart - BitVec.ofNat 32 wsize).toNat).toNat =
      (BitVec.ofNat 32 strstart - 1#32 - BitVec.ofNat 32 matchStart).toNat := by
  congr 1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : BitVec.ofNat 32 (strstart - wsize) = BitVec.ofNat 32 strstart - BitVec.ofNat 32 wsize := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : strstart - wsize < 2 ^ 32), Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt hw32]
    omega
  rw [hsub]
  generalize BitVec.ofNat 32 strstart = a
  generalize BitVec.ofNat 32 wsize = b
  generalize BitVec.ofNat 32 matchStart = c
  bv_omega

/-- `str & w_mask = str % w_size` for a power-of-two window. -/
theorem fw_and_mask_mod (str k : Nat) (hk : k ≤ 31) (hstr : str < 2 ^ 32) :
    (BitVec.ofNat 32 str &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat = str % 2 ^ k := by
  have hpk : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have h31 : (2 : Nat) ^ 31 < 2 ^ 32 := by decide
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hstr, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 32)]
  exact Nat.and_two_pow_sub_one_eq_mod str k

/-! ## 1b. Hash-chain state bundle (`INSERT_STRING` / window-slide steps) -/

/-- Hash-chain facts carried by `DeflateStateInvCore'` / `DeflateStrictHeadExtra'`, specialised
to the two level/matches regimes `A := level ≠ 0 ∨ matches = 0` and
`B := level = 0 ∧ matches = 1`. -/
def FwHashState (tags : TypeEnv) (m : Mem) (headBid prevBid : BlockId)
    (hsize wsize strstart ins : Nat) (A B : Prop) : Prop :=
  (A → ValidPrevChain tags m headBid prevBid hsize wsize strstart) ∧
  (B → SlidOnceValid tags m headBid prevBid hsize wsize strstart ins) ∧
  (A → ∀ i < hsize, ∃ hv : BitVec 16,
    Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    (hv.toNat = 0 ∨ hv.toNat + ins < strstart)) ∧
  (∀ i < hsize, ∃ hv : BitVec 16,
    Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    hv.toNat < 2 * wsize)

/-- One `INSERT_STRING` step (`prev[str & w_mask] = head[h]; head[h] = str; str++; insert--`)
preserves `FwHashState` with `insert` decremented. Reusable for `deflate_fast` / `deflate_slow`. -/
theorem fwHashState_insert_step {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart str ins insH : Nat} {oldHv : BitVec 16}
    {A B : Prop}
    (hinsH : insH < hsize) (hwpos : 0 < wsize)
    (hsum : str + ins = strstart) (hins1 : 1 ≤ ins)
    (hstr2w : str < 2 * wsize) (hstr16 : str < 65536)
    (hold_rd : Sem.readVal tags m headBid (Int64.ofNat (2 * insH)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m' headBid (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 str)))
    (hoth_hd : ∀ i < hsize, i ≠ insH →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hnew_pv : Sem.readVal tags m' prevBid (Int64.ofNat (2 * (str % wsize))) (.int .u16) =
      some (.int .u16 oldHv))
    (hoth_pv : ∀ j < wsize, j ≠ str % wsize →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hst : FwHashState tags m headBid prevBid hsize wsize strstart ins A B) :
    FwHashState tags m' headBid prevBid hsize wsize strstart (ins - 1) A B := by
  obtain ⟨hA, hB, hS, h2w⟩ := hst
  have hstr_nat : (BitVec.ofNat 16 str).toNat = str := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstr16]
  refine ⟨fun a => (validPrevChain_insert_step hinsH hwpos hsum hins1 hstr16 hold_rd hnew_hd hoth_hd
      hnew_pv hoth_pv (hA a) (hS a)).1,
    fun b => (slidOnceValid_insert_step hinsH hwpos hsum hins1 hstr2w hstr16 hnew_hd hoth_hd
      hnew_pv hoth_pv (hB b) h2w).1,
    fun a => (validPrevChain_insert_step hinsH hwpos hsum hins1 hstr16 hold_rd hnew_hd hoth_hd
      hnew_pv hoth_pv (hA a) (hS a)).2, fun i hi => ?_⟩
  by_cases heq : i = insH
  · subst heq; exact ⟨BitVec.ofNat 16 str, hnew_hd, by rw [hstr_nat]; exact hstr2w⟩
  · obtain ⟨hv, hrv, hb⟩ := h2w i hi
    exact ⟨hv, (hoth_hd i hi heq).trans hrv, hb⟩

/-- Window slide (`strstart -= wsize`, `insert` clamped, `slide_hash`) transports `FwHashState`. -/
theorem fwHashState_slide {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart0 ins0 ins1 : Nat} {A B : Prop}
    (hwpos : 0 < wsize) (hwle : wsize ≤ strstart0) (hins_le : ins1 ≤ ins0)
    (hhd_slide : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        some (.int .u16 (if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16)))
    (hpv_slide : ∀ j < wsize, ∀ pv : BitVec 16,
      Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 pv) →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        some (.int .u16 (if wsize ≤ pv.toNat then BitVec.ofNat 16 (pv.toNat - wsize) else 0#16)))
    (hst : FwHashState tags m headBid prevBid hsize wsize strstart0 ins0 A B) :
    FwHashState tags m' headBid prevBid hsize wsize (strstart0 - wsize) ins1 A B := by
  obtain ⟨hA, _, hS, h2w⟩ := hst
  have hsl := slidOnceValid_of_slide (prevBid := prevBid) (strstart1 := strstart0 - wsize) (ins1 := ins1)
    hwpos hhd_slide h2w
  exact ⟨fun a => (validPrevChain_of_slide hwpos hwle hins_le hhd_slide hpv_slide (hA a) (hS a)).1,
    fun _ => hsl.1,
    fun a => (validPrevChain_of_slide hwpos hwle hins_le hhd_slide hpv_slide (hA a) (hS a)).2,
    hsl.2⟩

/-- Frame: `FwHashState` only depends on the `head` and `prev` blocks. -/
theorem FwHashState.congr_blocks {tags : TypeEnv} {m1 m2 : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart ins : Nat} {A B : Prop}
    (hhd : m2.blocks headBid = m1.blocks headBid) (hpv : m2.blocks prevBid = m1.blocks prevBid)
    (h : FwHashState tags m1 headBid prevBid hsize wsize strstart ins A B) :
    FwHashState tags m2 headBid prevBid hsize wsize strstart ins A B := by
  obtain ⟨hA, hB, hS, h2w⟩ := h
  refine ⟨fun a => (hA a).congr_blocks hhd hpv, fun b => (hB b).congr_blocks hhd hpv,
    fun a i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨hv, hrv, hb⟩ := hS a i hi
    exact ⟨hv, (readVal_eq_of_blocks_eq tags hhd _ _).trans hrv, hb⟩
  · obtain ⟨hv, hrv, hb⟩ := h2w i hi
    exact ⟨hv, (readVal_eq_of_blocks_eq tags hhd _ _).trans hrv, hb⟩

/-- Weakening `insert` in `FwHashState` (used after `insert = strstart` clamping is not needed:
`insert` only decreases between `INSERT_STRING` steps). -/
theorem FwHashState.mono_ins {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart ins ins' : Nat} {A B : Prop}
    (hle : ins' ≤ ins)
    (hB : B → SlidOnceValid tags m headBid prevBid hsize wsize strstart ins')
    (h : FwHashState tags m headBid prevBid hsize wsize strstart ins A B) :
    FwHashState tags m headBid prevBid hsize wsize strstart ins' A B := by
  obtain ⟨hA, _, hS, h2w⟩ := h
  refine ⟨hA, hB, fun a i hi => ?_, h2w⟩
  obtain ⟨hv, hrv, hb⟩ := hS a i hi
  exact ⟨hv, hrv, by omega⟩

/-- Accumulator transfer across `fill_window`: `StreamAccumulatorsInit` and, separately, the readability of
`total_in` (`read_buf` does `strm->total_in += len`). -/
def FwAcc (tags : TypeEnv) (m m' : Mem) (strmPtr : Val) : Prop :=
  (StreamAccumulatorsInit tags m strmPtr → StreamAccumulatorsInit tags m' strmPtr) ∧
  ((∃ ti, readNatField? tags m strmPtr "z_stream_s" "total_in" = some ti) →
    ∃ ti, readNatField? tags m' strmPtr "z_stream_s" "total_in" = some ti)

theorem FwAcc.congr_right {tags : TypeEnv} {m m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    (h : FwAcc tags m m1 (.ptr sb soff)) (hsb : m2.blocks sb = m1.blocks sb) :
    FwAcc tags m m2 (.ptr sb soff) :=
  ⟨fun ha => (h.1 ha).congr_block hsb,
   fun ht => let ⟨t, e⟩ := h.2 ht; ⟨t, (readNatField?_congr_block tags hsb).trans e⟩⟩

theorem FwAcc.congr_left {tags : TypeEnv} {m m1 m' : Mem} {sb : BlockId} {soff : Int64}
    (hsb : m1.blocks sb = m.blocks sb) (h : FwAcc tags m m' (.ptr sb soff)) :
    FwAcc tags m1 m' (.ptr sb soff) :=
  ⟨fun ha => h.1 (ha.congr_block hsb.symm),
   fun ht => h.2 (let ⟨t, e⟩ := ht; ⟨t, (readNatField?_congr_block tags hsb.symm).trans e⟩)⟩

theorem FwAcc.of_eq {tags : TypeEnv} {m m' : Mem} {sb : BlockId} {soff : Int64}
    (hsb : m'.blocks sb = m.blocks sb) : FwAcc tags m m' (.ptr sb soff) :=
  ⟨fun ha => ha.congr_block hsb,
   fun ht => let ⟨t, e⟩ := ht; ⟨t, (readNatField?_congr_block tags hsb).trans e⟩⟩

theorem FwAcc.trans {tags : TypeEnv} {m m1 m2 : Mem} {p : Val}
    (h1 : FwAcc tags m m1 p) (h2 : FwAcc tags m1 m2 p) : FwAcc tags m m2 p :=
  ⟨fun ha => h2.1 (h1.1 ha), fun ht => h2.2 (h1.2 ht)⟩

/-- Head horizon (M11) for the two regimes, with an explicit bound `T` (`= strstart + lookahead`). -/
def FwHorizon (tags : TypeEnv) (m : Mem) (headBid : BlockId) (hsize wsize T : Nat) (A B : Prop) : Prop :=
  (A → ∀ i < hsize, ∃ hv : BitVec 16,
    Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    (hv.toNat = 0 ∨ hv.toNat + 3 ≤ T)) ∧
  (B → ∀ i < hsize, ∃ hv : BitVec 16,
    Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    (hv.toNat ≤ wsize ∨ hv.toNat - wsize + 3 ≤ T))

theorem FwHorizon.congr_blocks {tags : TypeEnv} {m1 m2 : Mem} {headBid : BlockId} {hsize wsize T : Nat}
    {A B : Prop} (hhd : m2.blocks headBid = m1.blocks headBid)
    (h : FwHorizon tags m1 headBid hsize wsize T A B) : FwHorizon tags m2 headBid hsize wsize T A B := by
  refine ⟨fun a i hi => ?_, fun b i hi => ?_⟩
  · obtain ⟨hv, hrv, hb⟩ := h.1 a i hi
    exact ⟨hv, (readVal_eq_of_blocks_eq tags hhd _ _).trans hrv, hb⟩
  · obtain ⟨hv, hrv, hb⟩ := h.2 b i hi
    exact ⟨hv, (readVal_eq_of_blocks_eq tags hhd _ _).trans hrv, hb⟩

theorem FwHorizon.mono {tags : TypeEnv} {m : Mem} {headBid : BlockId} {hsize wsize T T' : Nat}
    {A B : Prop} (hle : T ≤ T') (h : FwHorizon tags m headBid hsize wsize T A B) :
    FwHorizon tags m headBid hsize wsize T' A B := by
  refine ⟨fun a i hi => ?_, fun b i hi => ?_⟩
  · obtain ⟨hv, hrv, hb⟩ := h.1 a i hi; exact ⟨hv, hrv, by omega⟩
  · obtain ⟨hv, hrv, hb⟩ := h.2 b i hi; exact ⟨hv, hrv, by omega⟩

/-- One `INSERT_STRING` store `head[insH] = str` with `str + MIN_MATCH ≤ T` keeps the horizon. -/
theorem FwHorizon.insert_step {tags : TypeEnv} {m m' : Mem} {headBid : BlockId} {hsize wsize T str insH : Nat}
    {A B : Prop} (hstr16 : str < 65536) (hstrT : str + 3 ≤ T)
    (hnew_hd : Sem.readVal tags m' headBid (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 str)))
    (hoth_hd : ∀ i < hsize, i ≠ insH →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16))
    (h : FwHorizon tags m headBid hsize wsize T A B) : FwHorizon tags m' headBid hsize wsize T A B := by
  have hstr_nat : (BitVec.ofNat 16 str).toNat = str := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstr16]
  refine ⟨fun a i hi => ?_, fun b i hi => ?_⟩
  · by_cases heq : i = insH
    · subst heq; exact ⟨_, hnew_hd, Or.inr (by rw [hstr_nat]; exact hstrT)⟩
    · obtain ⟨hv, hrv, hb⟩ := h.1 a i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, hb⟩
  · by_cases heq : i = insH
    · subst heq; exact ⟨_, hnew_hd, Or.inr (by rw [hstr_nat]; omega)⟩
    · obtain ⟨hv, hrv, hb⟩ := h.2 b i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, hb⟩

/-- `DeflateHeadHorizon` at given field values is `FwHorizon` with `T = strstart + lookahead`. -/
theorem DeflateHeadHorizon.toFw {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    {lv : Int} {mt hsize wsize ss lk : Nat}
    (h : DeflateHeadHorizon tags m dw)
    (f1 : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv)
    (f2 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt)
    (f3 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (f4 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (f5 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (f6 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk) :
    FwHorizon tags m dw.headBid hsize wsize (ss + lk) (lv ≠ 0 ∨ mt = 0) (lv = 0 ∧ mt = 1) :=
  h lv mt hsize wsize ss lk f1 f2 f3 f4 f5 f6

/-! ## 2. Witness uniqueness -/

theorem fw_windowInv_unique {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strm1 strm2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateWindowInv' tags gEnv m strm1 dw1) (h2 : DeflateWindowInv' tags gEnv m strm2 dw2)
    (hst : dw1.stBid = dw2.stBid) : strm1 = strm2 ∧ dw1 = dw2 := by
  rcases h1.1 with ⟨_, _, _, _, _, _, _, r_s1, _, _, _, _, hw1, hp1, _⟩
  rcases h2.1 with ⟨_, _, _, _, _, _, _, r_s2, _, _, _, _, hw2, hp2, _⟩
  rcases hw1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w1, _, r_p1, _, _, _, hh1, _⟩
  rcases hw2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r_w2, _, r_p2, _, _, _, hh2, _⟩
  rcases hh1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h1, _⟩
  rcases hh2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_h2, _⟩
  rcases hp1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b1, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_b2, _⟩
  rw [hst] at r_s1 r_w1 r_p1 r_h1 r_b1
  have es : strm1 = strm2 := Option.some.inj (r_s1.symm.trans r_s2)
  have ew : dw1.winBid = dw2.winBid := (Val.ptr.inj (Option.some.inj (r_w1.symm.trans r_w2))).1
  have ep : dw1.prevBid = dw2.prevBid := (Val.ptr.inj (Option.some.inj (r_p1.symm.trans r_p2))).1
  have eh : dw1.headBid = dw2.headBid := (Val.ptr.inj (Option.some.inj (r_h1.symm.trans r_h2))).1
  have eb : dw1.pbufBid = dw2.pbufBid := (Val.ptr.inj (Option.some.inj (r_b1.symm.trans r_b2))).1
  refine ⟨es, ?_⟩
  cases dw1; cases dw2; dsimp only at hst ew ep eh eb; subst hst ew ep eh eb; rfl

/-! ## 3. Framing obligations for `FrozenCallSpec.of_vcFn_local` -/

theorem fw_touches_single {sb b : BlockId} {lo hi : Nat}
    (h : TouchesBlock [(sb, lo, hi)] b) : b = sb := by
  rcases h with ⟨r, hr, hrb⟩
  simp only [List.mem_singleton] at hr
  subst hr; exact hrb.symm

/-- `StackPostPreserved` for the `fill_window` effect footprint: only the stream block `sb`
(a byte range) and heap blocks are mutated. -/
theorem fw_stackPost_of_localEffect {m m' : Mem} {os os' : OSState} {sb : BlockId} {lo hi : Nat}
    {mb : BlockId → Prop}
    (heff : LocalEffect m m' os os' [(sb, lo, hi)] mb (fun _ => False) (fun _ => False))
    (hmb : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → ¬ mb b) :
    StackPostPreserved m m' (fun b => b = sb) := by
  have h := LocalEffect.to_stackPostPreserved (mutSet := fun b => b = sb ∨ mb b) heff
    (fun b hb => hb.elim (fun ht => Or.inl (fw_touches_single ht)) Or.inr)
  exact ⟨h.1, fun b blk hb hk =>
    ⟨fun hne => (h.2 b blk hb hk).1 (fun hor => hor.elim hne (hmb b blk hb hk)), (h.2 b blk hb hk).2⟩⟩

theorem fillWindow_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenFillWindowPost' prog gEnv m0 os0 m os args rv m1 os') :
    FrozenFillWindowPost' prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, sPtr, strmPtr, sb, soff, dw, nextIn, nextIn', availIn, availIn',
      look, look', hargs, hsp_eq, hstrm_eq, hwin, hwin', hsi, hacc, r_ni, r_ai, r_ni', r_ai', r_lk, r_lk',
      hai_le, hai_sum, hni_eq, hni_lt, hunch_s, hunch_d, hbks, hhw, hpres, hfp, hspp, hnhl, hti⟩,
      dw2, sb2, soff2, hargs2, r_strm2, hwin2, heff⟩
  subst hsp_eq hstrm_eq
  have hsb := hblks sb
  have hst := hblks dw.stBid
  have hstrm5 :
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "state" = readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "state" ∧
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "zalloc" = readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "zalloc" ∧
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "zfree" = readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "zfree" ∧
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "opaque" = readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "opaque" ∧
      readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "adler" = readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" :=
    ⟨readField?_congr_block prog.tags hsb, readField?_congr_block prog.tags hsb,
     readField?_congr_block prog.tags hsb, readField?_congr_block prog.tags hsb,
     readNatField?_congr_block prog.tags hsb⟩
  refine ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw,
    nextIn, nextIn', availIn, availIn', look, look', hargs, rfl, rfl, hwin,
    hwin'.congr_blocks hsb (fun b _ => hblks b),
    fun lvl hl hne hc => DeflateStateInv'.congr_blocks (fun b _ => hblks b) hstrm5 (hsi lvl hl hne hc),
    fun ha => (hacc ha).congr_block hsb,
    r_ni, r_ai,
    (readField?_congr_block prog.tags hsb).trans r_ni',
    (readNatField?_congr_block prog.tags hsb).trans r_ai',
    r_lk, (readNatField?_congr_block prog.tags hst).trans r_lk',
    hai_le, hai_sum, hni_eq,
    fun hlt => by
      obtain ⟨ib, ioff, e1, e2, hrd⟩ := hni_lt hlt
      refine ⟨ib, ioff, e1, e2, hrd.imp id ?_⟩
      rintro ⟨b', o', blk', hp', hb', hin', hby'⟩
      exact ⟨b', o', blk', hp', (hblks b').trans hb', hin', hby'⟩,
    fun fld hm => (readField?_congr_block prog.tags hsb).trans (hunch_s fld hm),
    fun fld hm => (readField?_congr_block prog.tags hst).trans (hunch_d fld hm),
    fun s0 b0 h1 h2 => by
      obtain ⟨s1, b1, e1, e2, e3⟩ := hbks s0 b0 h1 h2
      exact ⟨s1, b1, (readNatField?_congr_block prog.tags hst).trans e1,
        (readIntField?_congr_block prog.tags hst).trans e2, e3⟩,
    by
      obtain ⟨s1, hw1, ws, e1, e2, e3, a1, a2, a3⟩ := hhw
      exact ⟨s1, hw1, ws, (readNatField?_congr_block prog.tags hst).trans e1,
        (readNatField?_congr_block prog.tags hst).trans e2,
        (readNatField?_congr_block prog.tags hst).trans e3, a1, a2, a3⟩,
    PreservesOutsideRange.congr_blocks_right hblks hpres,
    FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hspp,
    NoHeapLeak.congr_blocks_right hblks hnhl,
    fun ht => let ⟨t, e⟩ := hti ht; ⟨t, (readNatField?_congr_block prog.tags hsb).trans e⟩⟩,
    dw2, sb2, soff2, hargs2, r_strm2, hwin2, heff.post_ext hle hblks⟩

theorem fillWindow_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args) :
    FillWindowPre' prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, strmPtr, sb, soff, dw, nextIn, availIn, look,
    rfl, rfl, rfl, htc, hwin, ⟨ti, r_ti⟩, hsb_not, r_lk, hlk, r_ni, r_ai, hin_or⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb_some : (m_clean.blocks sb).isSome = true := by simp [hsblk]
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hown_eq : ∀ b ∈ dw.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hwin.1.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hbm)
  obtain ⟨stblk, hstb, _⟩ := hwin.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  have hst_some : (m_clean.blocks dw.stBid).isSome = true := by simp [hstb]
  exact ⟨hslot.libGlobalsOk hlib, _, _, sb, soff, dw, nextIn, availIn, look,
    rfl, rfl, rfl, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    hwin.congr_blocks hsb_eq hown_eq,
    ⟨ti, hslot.readNatField?_of_some hsb_some r_ti⟩, hsb_not,
    hslot.readNatField?_of_some hst_some r_lk, hlk,
    hslot.readField?_of_some hsb_some r_ni,
    hslot.readNatField?_of_some hsb_some r_ai,
    hin_or.imp id (fun ⟨hr, hd⟩ => ⟨hslot.readable hr, hd⟩)⟩

theorem fw_args_stBid {a b : BlockId} (h : [Val.ptr a 0] = [Val.ptr b 0]) : a = b := by
  injection h with e; injection e with e1

theorem fw_strm5 {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    (hsb : m2.blocks sb = m1.blocks sb) :
    readField? tags m2 (.ptr sb soff) "z_stream_s" "state" = readField? tags m1 (.ptr sb soff) "z_stream_s" "state" ∧
    readField? tags m2 (.ptr sb soff) "z_stream_s" "zalloc" = readField? tags m1 (.ptr sb soff) "z_stream_s" "zalloc" ∧
    readField? tags m2 (.ptr sb soff) "z_stream_s" "zfree" = readField? tags m1 (.ptr sb soff) "z_stream_s" "zfree" ∧
    readField? tags m2 (.ptr sb soff) "z_stream_s" "opaque" = readField? tags m1 (.ptr sb soff) "z_stream_s" "opaque" ∧
    readNatField? tags m2 (.ptr sb soff) "z_stream_s" "adler" = readNatField? tags m1 (.ptr sb soff) "z_stream_s" "adler" :=
  ⟨readField?_congr_block tags hsb, readField?_congr_block tags hsb,
   readField?_congr_block tags hsb, readField?_congr_block tags hsb,
   readNatField?_congr_block tags hsb⟩

/-- Common facts relating a `FillWindowPre'` state at `m_clean` to a `FrozenFillWindowPost'`
from the extended memory `m`. -/
theorem fillWindow_pre_post_link {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenFillWindowPost' prog gEnv m0 os0 m os args rv m' os') :
    ∃ sb soff dw, args = [.ptr dw.stBid 0] ∧
      DeflateWindowInv' prog.tags gEnv m_clean (.ptr sb soff) dw ∧
      DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw ∧
      (∃ sblk, m_clean.blocks sb = some sblk) ∧
      m.blocks sb = m_clean.blocks sb ∧
      (∀ b ∈ dw.ownedList, m.blocks b = m_clean.blocks b) ∧
      (∀ b ∈ dw.ownedList, ∃ blk, m_clean.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw) ∧
      FillWindowPost' prog gEnv m0 os0 m os args rv m' os' ∧
      LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
        (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
        (fun _ => False) (fun _ => False) := by
  rcases hp with ⟨_, sPtr, strmPtr, sb, soff, dw, nextIn, availIn, look,
    rfl, rfl, rfl, htc, hwin_c, _, _, _, _, _, _, _⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hown_eq : ∀ b ∈ dw.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hwin_c.1.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hbm)
  have hwin_m := hwin_c.congr_blocks hsb_eq hown_eq
  rcases hpo with ⟨hpost, dw2, sb2, soff2, hargs2, _, hwin2, heff⟩
  obtain ⟨es2, ed2⟩ := fw_windowInv_unique hwin_m hwin2 (fw_args_stBid hargs2)
  injection es2 with esb2 esoff2
  subst esb2 esoff2 ed2
  exact ⟨sb, soff, dw, rfl, hwin_c, hwin_m, ⟨sblk, hsblk⟩, hsb_eq, hown_eq,
    hwin_c.1.owned_heap, hpost, heff⟩

theorem fillWindow_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenFillWindowPost' prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨sb, soff, dw, hargs, _, hwin_m, ⟨sblk, hsblk⟩, _, _, _, hpost, _⟩ :=
    fillWindow_pre_post_link hslot hp hpo
  rcases hpost with ⟨_, _, _, sPtr1, strm1, sb1, soff1, dw1, _, _, _, _, _, _, hargs1, hsp1, hstrm1,
    hwin1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp, _⟩
  subst hsp1 hstrm1
  obtain ⟨es, _⟩ := fw_windowInv_unique hwin_m hwin1 (fw_args_stBid (hargs.symm.trans hargs1))
  injection es with esb _
  subst esb
  refine ⟨hsp.1, fun b hb blk hbm hk => (hsp.2 b blk hbm hk).1 ?_,
    fun b blk hbm hk => (hsp.2 b blk hbm hk).2⟩
  rintro rfl
  exact hslot.not_mem_of_some hsblk hb

theorem fillWindow_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenFillWindowPost' prog gEnv m0 os0 m os args rv m_after os') :
    FrozenFillWindowPost' prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (fillWindow_post_stack hslot hp hpo).2.1
  obtain ⟨sb, soff, dw, hargs, hwin_c, hwin_m, ⟨sblk, hsblk⟩, hsb_eq, hown_eq, hown_heap, hpost, heff⟩ :=
    fillWindow_pre_post_link hslot hp hpo
  rcases hp with ⟨hlib_c, _, _, sb0, soff0, dw0, nextIn0, ai0, look0, hargs0, rfl, rfl, _, hwin_c0,
    _, _, _, _, r_ni0, r_ai0, hin_or0⟩
  obtain ⟨es0, ed0⟩ := fw_windowInv_unique hwin_c0 hwin_c (fw_args_stBid (hargs0.symm.trans hargs))
  injection es0 with esb0 esoff0
  subst esb0 esoff0 ed0
  rcases hpost with ⟨hrv, hos, hlib_a, sPtr1, strm1, sb1, soff1, dw1, nextIn, nextIn', availIn, availIn',
    look, look', hargs1, hsp1, hstrm1, hwin1, hwin1', hsi, hacc, r_ni, r_ai, r_ni', r_ai', r_lk, r_lk',
    hai_le, hai_sum, hni_eq, hni_lt, hunch_s, hunch_d, hbks, hhw, hpres, _, _, _, hti⟩
  subst hsp1 hstrm1
  obtain ⟨es1, ed1⟩ := fw_windowInv_unique hwin_m hwin1 (fw_args_stBid (hargs.symm.trans hargs1))
  injection es1 with esb1 esoff1
  subst esb1 esoff1 ed1
  have hsb_not_bs : sb0 ∉ bs := hslot.not_mem_of_some hsblk
  have hsb_drop : (dropBlks m_after bs).blocks sb0 = m_after.blocks sb0 :=
    dropBlks_blocks_not_mem m_after bs hsb_not_bs
  have hown_drop : ∀ b ∈ dw0.ownedList, (dropBlks m_after bs).blocks b = m_after.blocks b := fun b hb => by
    obtain ⟨blk', hb', hk', _⟩ := hwin1'.1.owned_heap b hb
    exact dropBlks_blocks_not_mem m_after bs (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1
  have hst_mem : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hst_eq_mc := hown_eq dw0.stBid hst_mem
  have hst_drop := hown_drop dw0.stBid hst_mem
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  have r_strm_c : readField? prog.tags m_clean (.ptr dw0.stBid 0) "internal_state" "strm" =
      some (.ptr sb0 soff0) := by
    rcases hwin_c.1 with ⟨_, _, _, _, _, _, _, r_s, _⟩; exact r_s
  have hai_eq : ai0 = availIn :=
    Option.some.inj (r_ai0.symm.trans ((readNatField?_congr_block prog.tags hsb_eq).symm.trans r_ai))
  have hni_eq0 : nextIn0 = nextIn :=
    Option.some.inj (r_ni0.symm.trans ((readField?_congr_block prog.tags hsb_eq).symm.trans r_ni))
  subst hai_eq hni_eq0
  refine ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr dw0.stBid 0, .ptr sb0 soff0, sb0, soff0, dw0,
    nextIn0, nextIn', ai0, availIn', look, look', hargs1, rfl, rfl, hwin_c,
    hwin1'.congr_blocks hsb_drop hown_drop,
    fun lvl hl hne hc => DeflateStateInv'.congr_blocks hown_drop (fw_strm5 hsb_drop)
      (hsi lvl ((readIntField?_congr_block prog.tags hst_eq_mc).trans hl) hne
      (hc.imp (fun ⟨lf, h1, h2⟩ => ⟨lf, (readIntField?_congr_block prog.tags hst_eq_mc).trans h1, h2⟩)
        (fun ⟨h0, hs⟩ => ⟨h0, DeflateStateInv'.congr_blocks hown_eq (fw_strm5 hsb_eq) hs⟩))),
    fun ha => (hacc (ha.congr_block hsb_eq)).congr_block hsb_drop,
    r_ni0, r_ai0,
    (readField?_congr_block prog.tags hsb_drop).trans r_ni',
    (readNatField?_congr_block prog.tags hsb_drop).trans r_ai',
    (readNatField?_congr_block prog.tags hst_eq_mc).symm.trans r_lk,
    (readNatField?_congr_block prog.tags hst_drop).trans r_lk',
    hai_le, hai_sum, hni_eq,
    fun hlt => by
      obtain ⟨ib, ioff, e1, e2, hrd⟩ := hni_lt hlt
      rcases hin_or0 with hz | ⟨⟨b', o', iblk, hpi, hib_c, _⟩, _⟩
      · omega
      rw [e1] at hpi; injection hpi with eb eo; subst eb eo
      have hib_not_bs := hslot.not_mem_of_some hib_c
      refine ⟨ib, ioff, e1, e2, hrd.imp id ?_⟩
      rintro ⟨b'', o'', blk'', hp'', hb'', hin'', hby''⟩
      rw [e2] at hp''; injection hp'' with eb' eo'; subst eb' eo'
      exact ⟨ib, _, blk'', e2, (dropBlks_blocks_not_mem m_after bs hib_not_bs).trans hb'',
        hin'', hby''⟩,
    fun fld hm => by
      rw [readField?_congr_block prog.tags hsb_drop, hunch_s fld hm, readField?_congr_block prog.tags hsb_eq],
    fun fld hm => by
      rw [readField?_congr_block prog.tags hst_drop, hunch_d fld hm, readField?_congr_block prog.tags hst_eq_mc],
    fun s0 b0 h1 h2 => by
      obtain ⟨s1, b1, e1, e2, e3⟩ := hbks s0 b0 ((readNatField?_congr_block prog.tags hst_eq_mc).trans h1)
        ((readIntField?_congr_block prog.tags hst_eq_mc).trans h2)
      exact ⟨s1, b1, (readNatField?_congr_block prog.tags hst_drop).trans e1,
        (readIntField?_congr_block prog.tags hst_drop).trans e2, e3⟩,
    by
      obtain ⟨s1, hw1, ws, e1, e2, e3, a1, a2, a3⟩ := hhw
      exact ⟨s1, hw1, ws, (readNatField?_congr_block prog.tags hst_drop).trans e1,
        (readNatField?_congr_block prog.tags hst_drop).trans e2,
        (readNatField?_congr_block prog.tags hst_drop).trans e3, a1, a2, a3⟩,
    hslot.drop_preservesOutsideRange hsb_not_bs hpres,
    LocalEffect.to_framePreserved heff_d
      (fun b _ hna => ⟨fun ht => hna (Or.inl (fw_touches_single ht)), fun hm => hna (Or.inr hm), id⟩)
      (fun _ _ _ => id),
    fw_stackPost_of_localEffect heff_d (fun b blk hb hk hmb => by
      have hmem : b ∈ dw0.ownedList := by
        rcases hmb with rfl | rfl | rfl | rfl <;> simp [DeflateWitness.ownedList]
      obtain ⟨blk', hb', hk', _⟩ := hown_heap b hmem
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'),
    LocalEffect.to_noHeapLeak heff_d (fun _ hf => False.elim hf),
    fun ht => let ⟨t, e⟩ := hti (let ⟨t0, e0⟩ := ht; ⟨t0, (readNatField?_congr_block prog.tags hsb_eq).trans e0⟩);
      ⟨t, (readNatField?_congr_block prog.tags hsb_drop).trans e⟩⟩,
    dw0, sb0, soff0, hargs1, r_strm_c, hwin_c, heff_d⟩

/-! ## Strengthened postcondition for the callers (`deflate_huff` / `deflate_rle`) -/

/-- The strong `fill_window` postcondition is now the frozen `FrozenFillWindowPost`. -/
abbrev FillWindowPostStrong := @FrozenFillWindowPost

theorem fillWindowStrong_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FillWindowPostStrong prog gEnv m0 os0 m os args rv m1 os') :
    FillWindowPostStrong prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hf, stBid, sb, soff, look', ai', e1, e2, e3, e4, e5, e6⟩ := hpo
  exact ⟨fillWindow_post_ext hle hblks hf, stBid, sb, soff, look', ai', e1, e2,
    (readNatField?_congr_block _ (hblks _)).trans e3, (readNatField?_congr_block _ (hblks _)).trans e4, e5,
    fun fld hf => (readField?_congr_block _ (hblks _)).trans (e6 fld hf)⟩

theorem fillWindowStrong_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FillWindowPostStrong prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) :=
  fillWindow_post_stack hslot hp hpo.1

theorem fillWindowStrong_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : FillWindowPre' prog gEnv m0 os0 m_clean os args)
    (hpo : FillWindowPostStrong prog gEnv m0 os0 m os args rv m_after os') :
    FillWindowPostStrong prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨fillWindow_post_drop hslot hp hpo.1, ?_⟩
  obtain ⟨sb, soff, dw, hargs, _, hwin_m, ⟨sblk, hsblk⟩, _, hown_eq, hown_heap, _, _⟩ :=
    fillWindow_pre_post_link hslot hp hpo.1
  obtain ⟨stBid, sb2, soff2, look', ai', e1, e2, e3, e4, e5, e6⟩ := hpo.2
  have hst : dw.stBid = stBid := by
    rw [hargs] at e1; injection e1 with h1; injection h1 with h2
  subst hst
  have hst_mem : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hown_eq _ hst_mem
  obtain ⟨stb, hstb, _⟩ := hown_heap _ hst_mem
  have hst_drop : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs (hslot.not_mem_of_some hstb)
  have r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwin_m.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  rw [r_strm] at e2
  injection e2 with e7; injection e7 with esb esoff
  subst esb esoff
  have hsb_drop : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs (hslot.not_mem_of_some hsblk)
  exact ⟨dw.stBid, sb, soff, look', ai', e1, (readField?_congr_block _ hst_c).symm.trans r_strm,
    (readNatField?_congr_block _ hst_drop).trans e3, (readNatField?_congr_block _ hsb_drop).trans e4, e5,
    fun fld hf => (readField?_congr_block _ hst_drop).trans ((e6 fld hf).trans (readField?_congr_block _ hst_c))⟩

/-- Weakening the postcondition of a `FrozenCallSpec` (local copy of the generic construction). -/
noncomputable def fwFrozenWeakenPost {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {Post1 Post2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn Pre Post1)
    (himp : ∀ m os args rv m' os', Pre m os args → Post1 m os args rv m' os' → Post2 m os args rv m' os')
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) → (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) → (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      Pre m_clean os args → Post2 m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧ (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock → (∀ b ∈ bs, m_clean.blocks b = none) → (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) → (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      Pre m_clean os args → Post2 m os args rv m_after os' → Post2 m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSpec prog cfg ext fn Pre Post2 :=
  { spec := {
      sym := f.spec.sym, paramTys := f.spec.paramTys, retTy := f.spec.retTy, variadic := f.spec.variadic, pre := Pre, post := Post2,
      pre_mono := fun bs h1 h2 h3 h4 h5 hpre => by rw [← f.pre_eq]; exact f.spec.pre_mono bs h1 h2 h3 h4 h5 (by rw [f.pre_eq]; exact hpre),
      post_stack := hpost_stack, post_drop := hpost_drop,
      sound := fun hd hs hp hco hpre hcont => f.spec.sound hd hs hp hco (by rw [f.pre_eq]; exact hpre)
        fun rv m' os' hpo => hcont rv m' os' (himp _ _ _ _ _ _ hpre (by rw [← f.post_eq]; exact hpo)),
      sound_safe := fun hd hs hp hco hpre hcont => f.spec.sound_safe hd hs hp hco (by rw [f.pre_eq]; exact hpre)
        fun rv m' os' hpo => hcont rv m' os' (himp _ _ _ _ _ _ hpre (by rw [← f.post_eq]; exact hpo)) },
    sym_eq := f.sym_eq, paramTys_eq := f.paramTys_eq, retTy_eq := f.retTy_eq, variadic_eq := f.variadic_eq, pre_eq := rfl, post_eq := rfl }

/-- The frozen-typed spec from the strong one. -/
noncomputable def fwSpecOfStrong {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (f : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0)) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window (FillWindowPre prog gEnv m0 os0) (FrozenFillWindowPost prog gEnv m0 os0) :=
  f

end Zlib.Proof
