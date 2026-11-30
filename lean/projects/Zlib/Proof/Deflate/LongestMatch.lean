import Zlib.Proof.Deflate.WinSlide

/-!
# `FrozenCallSpec` for `longest_match` (`Zlib.Proof.DeflateLongestMatch`)

Target: `longestMatchSpec : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
deflateTU_fn_longest_match (LongestMatchPre ..) (FrozenLongestMatchPost ..)`.

## Safety argument (paper proof, checked clause by clause against `LongestMatchPre`)

* `scan` reads `window[strstart - 1 .. strstart + 258]`: `strstart ≥ 2` (from
  `0 < cur_match < strstart`), `strstart + 259 ≤ high_water ≤ window_size` and every byte
  `< high_water` is initialized (`DeflateStateInvCore`).
* `match` reads `window[cur_match - 1 .. cur_match + 258]` with `1 ≤ cur_match < strstart`.
* `prev[cur_match & wmask]`: `wmask = 2^w_bits - 1`, so the index is `cur_match % w_size`
  (`lm_and_wmask`); initialized with `pv < cur_match` by `ValidPrevChain` (`level ≠ 0`).
* Loop-carried chain fact: the next `cur_match = pv` only re-enters the body if `pv > limit`,
  which re-establishes `PrevReachable`, `0 < pv < strstart` and `strstart - pv ≤ MAX_DIST`
  (`lm_chain_step`).
* Termination: `cur_match` strictly decreases along the chain (independent of the
  `unsigned` wrap of `--chain_length` when `max_chain_length >> 2 = 0`).
* Post: only `match_start` is written; `match_available = 1 → match_length < 3` keeps the
  `DeflateStateInvCore` distance clause; `r = min(best_len, lookahead) ≤ 258`.

No clause of `LongestMatchPre` / `FrozenLongestMatchPost` was found unprovable.

## Status

Proved here (no `sorry`):
* framing obligations of `FrozenCallSpec.of_vcFn_local` (`longestMatch_post_ext`,
  `longestMatch_pre_mono`, `longestMatch_post_stack`, `longestMatch_post_drop`);
* pure chain/bounds lemmas (`lm_chain_step`, `lm_and_wmask`, `PrevReachable.le_bound`);
* byte-window pointer arithmetic / read lemmas (`lm_evalPtrAdd_u8`, `lm_readVal_u8`,
  `lm_vc_preInc_deref`, `lm_vc_deref_var`, `lm_vc_index_u8`, `lm_vcBinary_ptrCmp`, ...);
* segment VCs: the whole inner unrolled loop with its invariant `lmInnerInv` / measure
  `lmInnerMeas` (`lm_inner_doWhile`), the early-`continue` test (`lm_cont_test`) and the outer
  loop condition incl. the `prev[cur_match & wmask]` read (`lm_outer_cond`);
* shape checks of these segments against `deflateTU_fn_longest_match` (`*_eq` by `rfl`).

Remaining: outer-loop invariant + body assembly (statements `match = s->window + cur_match`,
`scan += 2, match++`, `len = ...`, `scan = strend - MAX_MATCH`, the `match_start` update with
`break`), the declaration prologue, the return epilogue, `vcFn` and `longestMatchSpec`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Pure chain / bounds lemmas -/

theorem lm_and_wmask (p wb : Nat) (hp : p < 2 ^ 32) (hwb : wb ≤ 16) :
    (BitVec.ofNat 32 p &&& BitVec.ofNat 32 (2 ^ wb - 1)).toNat = p % 2 ^ wb := by
  have h2 : 2 ^ wb ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hwb
  have h3 : 2 ^ wb - 1 < 2 ^ 32 := by
    have : (2 : Nat) ^ 16 < 2 ^ 32 := by decide
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt h3, Nat.and_two_pow_sub_one_eq_mod]

theorem PrevReachable.le_bound {tags : TypeEnv} {m : Mem} {headBid prevBid : BlockId}
    {hsize wsize bound p : Nat}
    (h : PrevReachable tags m headBid prevBid hsize wsize bound p) :
    0 < p ∧ p ≤ bound ∧ bound < p + wsize := by
  cases h with
  | head _ h0 h1 h2 _ => exact ⟨h0, h1, h2⟩
  | step _ h0 h1 h2 _ => exact ⟨h0, h1, h2⟩

/-- `limit = strstart > MAX_DIST ? strstart - MAX_DIST : NIL` as a natural number. -/
def lmLimit (strstart wsize : Nat) : Nat :=
  if wsize - 262 < strstart then strstart - (wsize - 262) else 0

/-- One step along the hash chain under the loop guard `pv > limit`. -/
theorem lm_chain_step {tags : TypeEnv} {m : Mem} {headBid prevBid : BlockId}
    {hsize wsize strstart p : Nat} {pv : BitVec 16}
    (hreach : PrevReachable tags m headBid prevBid hsize wsize strstart p)
    (hrv : Sem.readVal tags m prevBid (Int64.ofNat (2 * (p % wsize))) (.int .u16) =
      some (.int .u16 pv))
    (hlt : pv.toNat < p) (hw : 262 ≤ wsize)
    (hguard : lmLimit strstart wsize < pv.toNat) :
    PrevReachable tags m headBid prevBid hsize wsize strstart pv.toNat ∧
      0 < pv.toNat ∧ pv.toNat < strstart ∧ strstart - pv.toNat ≤ wsize - 262 := by
  obtain ⟨_, hp1, _⟩ := hreach.le_bound
  unfold lmLimit at hguard
  have hbounds : 0 < pv.toNat ∧ pv.toNat < strstart ∧ strstart - pv.toNat ≤ wsize - 262 := by
    split at hguard <;> omega
  refine ⟨.step hreach hbounds.1 (by omega) (by split at hguard <;> omega) hrv, hbounds⟩

/-- Distance bound recorded for `match_start` in the post-condition. -/
theorem lm_match_start_bound {strstart wsize c : Nat}
    (_h0 : 0 < c) (h1 : c < strstart) (h2 : strstart - c ≤ wsize - 262) :
    1 ≤ strstart - c ∧ strstart - c ≤ wsize - 262 := ⟨by omega, h2⟩

/-! ## 2. Framing obligations for `FrozenCallSpec.of_vcFn_local` -/

private theorem lm_strm5_congr {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    (heq : m2.blocks sb = m1.blocks sb) :
    readField? tags m2 (.ptr sb soff) "z_stream_s" "state" = readField? tags m1 (.ptr sb soff) "z_stream_s" "state" ∧
    readField? tags m2 (.ptr sb soff) "z_stream_s" "zalloc" = readField? tags m1 (.ptr sb soff) "z_stream_s" "zalloc" ∧
    readField? tags m2 (.ptr sb soff) "z_stream_s" "zfree" = readField? tags m1 (.ptr sb soff) "z_stream_s" "zfree" ∧
    readField? tags m2 (.ptr sb soff) "z_stream_s" "opaque" = readField? tags m1 (.ptr sb soff) "z_stream_s" "opaque" ∧
    readNatField? tags m2 (.ptr sb soff) "z_stream_s" "adler" = readNatField? tags m1 (.ptr sb soff) "z_stream_s" "adler" :=
  ⟨readField?_congr_block tags heq, readField?_congr_block tags heq,
   readField?_congr_block tags heq, readField?_congr_block tags heq,
   readNatField?_congr_block tags heq⟩

private theorem lm_not_mem_of_heap {bs : List BlockId} {m_clean m : Mem}
    (hslot : StackSlotExt bs m_clean m) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .heap) : b ∉ bs := by
  intro hm
  obtain ⟨blk', hb', hk'⟩ := hslot.is_stack b hm
  rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'

theorem longestMatch_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenLongestMatchPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenLongestMatchPost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hos, hlib, sPtr, curMatch, strmPtr, dw, wsize, strstart, lookahead, prevLen,
      ms', r, hargs, hsptr, hret, hinv, hinv', himpl, r_ws, r_ss, r_la, r_pl, r_ms', hr1, hr2,
      hdist, hunch, hfp, hsp, hnhl⟩, dw2, hargs2, hrange, heff⟩
  subst hsptr
  obtain ⟨sb, soff, rfl⟩ := strmPtr_ptr_of_state_field hinv'.1.2.2.1
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, _, curMatch, _, dw, wsize, strstart,
    lookahead, prevLen, ms', r, hargs, rfl, hret, hinv,
    DeflateMatchInv.congr_blocks (fun b _ => hblks b) (lm_strm5_congr (hblks sb)) hinv',
    fun hs => DeflateStateInv'.congr_blocks (fun b _ => hblks b) (lm_strm5_congr (hblks sb)) (himpl hs),
    r_ws, r_ss, r_la, r_pl,
    by rw [readNatField?_congr_block prog.tags (hblks dw.stBid)]; exact r_ms',
    hr1, hr2, hdist,
    fun fld hne => by rw [readField?_congr_block prog.tags (hblks dw.stBid)]; exact hunch fld hne,
    FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hsp,
    NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    dw2, hargs2, hrange.post_ext hle hblks, heff.post_ext hle hblks⟩

theorem longestMatch_pre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : LongestMatchPre prog gEnv m0 os0 m_clean os args) :
    LongestMatchPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, curMatch, strmPtr, dw, lvl, wsize, hsize, strstart, lookahead,
    prevLen, highWater, hargs, hsptr, hinv, r_lv, hlv0, r_ws, r_hs, r_ss, r_la, r_pl, r_hw,
    hreach, hma, hrest⟩
  subst hsptr
  have hown : ∀ b ∈ dw.ownedList, m.blocks b = m_clean.blocks b := fun b hb => by
    obtain ⟨blk, hbm, _⟩ := hinv.1.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hbm)
  have hst := hown dw.stBid (by simp [DeflateWitness.ownedList])
  have hhd := hown dw.headBid (by simp [DeflateWitness.ownedList])
  have hpv := hown dw.prevBid (by simp [DeflateWitness.ownedList])
  refine ⟨hslot.libGlobalsOk hlib, _, curMatch, strmPtr, dw, lvl, wsize, hsize, strstart,
    lookahead, prevLen, highWater, hargs, rfl,
    DeflateMatchInv.congr_blocks hown (stackSlotExt_strm_eq h hslot hinv.1.2.2.1) hinv,
    by rw [readIntField?_congr_block prog.tags hst]; exact r_lv, hlv0,
    by rw [readNatField?_congr_block prog.tags hst]; exact r_ws,
    by rw [readNatField?_congr_block prog.tags hst]; exact r_hs,
    by rw [readNatField?_congr_block prog.tags hst]; exact r_ss,
    by rw [readNatField?_congr_block prog.tags hst]; exact r_la,
    by rw [readNatField?_congr_block prog.tags hst]; exact r_pl,
    by rw [readNatField?_congr_block prog.tags hst]; exact r_hw,
    hreach.congr_blocks hhd hpv,
    fun ma ml h1 h2 => hma ma ml
      (by rw [readIntField?_congr_block prog.tags hst] at h1; exact h1)
      (by rw [readNatField?_congr_block prog.tags hst] at h2; exact h2),
    hrest⟩

theorem longestMatch_post_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m)
    (_hp : LongestMatchPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenLongestMatchPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpo with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hsp, _⟩, _⟩
  exact ⟨hsp.1, fun b _ blk hb hk => (hsp.2 b blk hb hk).1 id,
    fun b blk hb hk => (hsp.2 b blk hb hk).2⟩

theorem longestMatch_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : LongestMatchPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenLongestMatchPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenLongestMatchPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (longestMatch_post_stack hslot hp hpo).2.1
  rcases hp with ⟨hlib_c, _, cm0, strm0, dw0, _, _, _, _, _, _, _, hargs0, hsptr0, hinv_c, _⟩
  rcases hpo with ⟨⟨hos, hlib_a, sPtr, curMatch, strmPtr, dw, wsize, strstart, lookahead, prevLen,
      ms', r, hargs, hsptr, hret, hinv_m, hinv_a, himpl, r_ws, r_ss, r_la, r_pl, r_ms', hr1, hr2,
      hdist, hunch, _, _, _⟩, dw2, hargs2, hrange, heff⟩
  subst hsptr hsptr0
  have hst01 : dw0.stBid = dw.stBid := by
    have e := hargs0.symm.trans hargs
    simp only [List.cons.injEq, Val.ptr.injEq] at e; exact e.1.1
  have hst02 : dw2.stBid = dw.stBid := by
    have e := hargs2; rw [hargs] at e
    simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at e; exact e.symm
  have hst_not : dw.stBid ∉ bs := by
    obtain ⟨blk, hbm, hk, _⟩ := hinv_m.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
    exact lm_not_mem_of_heap hslot hbm hk
  have hst_mc : m_clean.blocks dw.stBid = m.blocks dw.stBid := (hslot.agree _ hst_not).symm
  -- the stream pointer of the post is the one of the pre
  have hstrm_eq : strmPtr = strm0 := by
    have e1 := hinv_m.1.2.2.2.2.2.2.2.1
    have e2 := hinv_c.1.2.2.2.2.2.2.2.1
    rw [hst01] at e2
    exact Option.some.inj (e1.symm.trans ((readField?_congr_block prog.tags hst_mc).symm.trans e2))
  subst hstrm_eq
  obtain ⟨sb, soff, rfl⟩ := strmPtr_ptr_of_state_field hinv_c.1.2.2.1
  obtain ⟨sblk, hsblk⟩ := strm_blk_some_of_state_field h hinv_c.1.2.2.1
  have hsb_not := hslot.not_mem_of_some hsblk
  have hsb_mc : m_clean.blocks sb = m.blocks sb := (hslot.agree sb hsb_not).symm
  have hsb_drop : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs hsb_not
  have hown_mc : ∀ b ∈ dw.ownedList, m_clean.blocks b = m.blocks b := fun b hb => by
    obtain ⟨blk, hbm, hk, _⟩ := hinv_m.1.owned_heap b hb
    exact (hslot.agree b (lm_not_mem_of_heap hslot hbm hk)).symm
  have hown_drop : ∀ b ∈ dw.ownedList, (dropBlks m_after bs).blocks b = m_after.blocks b :=
    fun b hb => by
      obtain ⟨blk', hb', hk', _⟩ := hinv_a.1.owned_heap b hb
      exact dropBlks_blocks_not_mem m_after bs
        (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1
  have hst_drop := hown_drop dw.stBid (by simp [DeflateWitness.ownedList])
  have heff_d := LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)
  rw [hst02] at heff_d hrange
  obtain ⟨stateBlock, hstate, _⟩ := hinv_c.1.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList])
  rw [hst01] at hstate
  have hrange_d := MemMutRange.post_drop hslot.next_le hstate hslot.abs_clean hslot.agree hrange
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, _, curMatch, _, dw, wsize, strstart,
    lookahead, prevLen, ms', r, hargs, rfl, hret,
    DeflateMatchInv.congr_blocks hown_mc (lm_strm5_congr hsb_mc) hinv_m,
    DeflateMatchInv.congr_blocks hown_drop (lm_strm5_congr hsb_drop) hinv_a,
    fun hs => DeflateStateInv'.congr_blocks hown_drop (lm_strm5_congr hsb_drop)
      (himpl (DeflateStateInv'.congr_blocks (fun b hb => (hown_mc b hb).symm)
        (lm_strm5_congr hsb_mc.symm) hs)),
    by rw [readNatField?_congr_block prog.tags hst_mc]; exact r_ws,
    by rw [readNatField?_congr_block prog.tags hst_mc]; exact r_ss,
    by rw [readNatField?_congr_block prog.tags hst_mc]; exact r_la,
    by rw [readNatField?_congr_block prog.tags hst_mc]; exact r_pl,
    by rw [readNatField?_congr_block prog.tags hst_drop]; exact r_ms',
    hr1, hr2, hdist,
    fun fld hne => by
      rw [readField?_congr_block prog.tags hst_drop, hunch fld hne,
        readField?_congr_block prog.tags hst_mc],
    LocalEffect.to_framePreserved heff_d (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩)
      (fun _ _ _ => id),
    ⟨heff_d.1, fun b blk hb hk => by
      have hnm : ¬ b = dw.stBid := by
        rintro rfl
        rw [hst_mc] at hb
        obtain ⟨blk0, hb0, hk0, _⟩ := hinv_m.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
        rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
      have heq := heff_d.2.2.1 b (by simp [hb]) (touchesBlock_nil b) hnm id
      exact ⟨fun _ => heq.trans hb, ⟨blk, heq.trans hb, hk⟩⟩⟩,
    LocalEffect.to_noHeapLeak heff_d (fun _ hf => False.elim hf)⟩,
    dw, by rw [hargs]; rfl, hrange_d, heff_d⟩

/-! ## 3. Byte-window pointer arithmetic and reads -/

def byteCTy : CTy := .typedef "Byte" (.int .u8)
def bytefCTy : CTy := .typedef "Bytef" byteCTy
def iposCTy : CTy := .typedef "IPos" (.int .u32)

theorem lm_int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 n).symm

theorem lm_evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {blk : Block} {el : CTy} {o : Nat} {d : Int}
    (hb : m.blocks b = some blk) (hel : el.unqual = .int .u8) (ho : o ≤ blk.size)
    (h0 : 0 ≤ (o : Int) + d) (h1 : (o : Int) + d ≤ (blk.size : Int)) :
    Sem.evalPtrAdd cfg tags m (.ptr b (Int64.ofNat o)) el d =
      some (.ptr b (Int64.ofNat ((o : Int) + d).toNat)) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  have hoff := int64_ofNat_toInt_dw (n := o) (by omega)
  unfold Sem.evalPtrAdd
  by_cases hz : (d == 0 && cfg.allowAddZeroAny) = true
  · have hd : d = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hz; exact hz.1
    subst hd
    simp only [hz, ↓reduceIte, Int.add_zero, Int.toNat_natCast]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [hmax, hoff]
    have h2 : (0 ≤ (o : Int) + d * 1 && (o : Int) + d * 1 ≤ (blk.size : Int)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hb, h2, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
    rw [lm_int64_ofNat_eq_ofInt, Int.toNat_of_nonneg h0, Int.mul_one]

theorem lm_readVal_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {k : Nat}
    {u : UInt8} {ty : CTy} (hty : ty.unqual = .int .u8)
    (hb : m.blocks b = some blk) (hk : k < blk.size) (hu : blk.bytes k = .byte u) :
    ∃ v : BitVec 8, Sem.readVal tags m b (Int64.ofNat k) ty = some (.int .u8 v) := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hoff := int64_ofNat_toInt_dw (n := k) (by omega)
  have hnat : (Int64.ofNat k).toInt.toNat = k := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds blk (Int64.ofNat k) 1 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes b (Int64.ofNat k) 1 = some [blk.bytes (k + 0)] at hrb
  rw [Nat.add_zero, hu] at hrb
  have hal : Mem.isAligned blk (Int64.ofNat k) 1 = true := by
    simp [Mem.isAligned, hoff, Nat.mod_one]
  unfold Sem.readVal
  simp only [hty, CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb]
  have halu : Mem.isAligned blk (Int64.ofNat k) IntKind.u8.align = true := hal
  simp only [halu, guard_true]
  have hb1 : IntKind.u8.bytes = 1 := rfl
  rw [hb1, hrb]
  exact ⟨_, rfl⟩

theorem lm_vcBinary_ptrAdd {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o o' : Nat}
    {k : IntKind} {bv : BitVec k.bits} {t2 : CTy} {d : Int} {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (ho : o ≤ blk.size)
    (hd : (if k.signed then bv.toInt else (bv.toNat : Int)) = d)
    (h0 : 0 ≤ (o : Int) + d) (h1 : (o : Int) + d ≤ (blk.size : Int))
    (ho' : ((o : Int) + d).toNat = o')
    (hk : K (.ptr b (Int64.ofNat o')) (.ptr bytefCTy)) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat o)) (.ptr bytefCTy) (.int k bv) t2 K := by
  change match Option.map (·, CTy.ptr bytefCTy) (Sem.evalPtrAdd zlibPointerConfig tags m
      (.ptr b (Int64.ofNat o)) bytefCTy (if k.signed then bv.toInt else (bv.toNat : Int))) with
    | some (rv, rt) => K rv rt | none => False
  rw [hd, lm_evalPtrAdd_u8 hb rfl ho h0 h1, ho']
  exact hk

theorem lm_vcBinary_ptrSub {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {o o' : Nat}
    {k : IntKind} {bv : BitVec k.bits} {t2 : CTy} {d : Int} {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (ho : o ≤ blk.size) (ht2 : t2.isPtr = false)
    (hd : (if k.signed then bv.toInt else (bv.toNat : Int)) = d)
    (h0 : 0 ≤ (o : Int) + -d) (h1 : (o : Int) + -d ≤ (blk.size : Int))
    (ho' : ((o : Int) + -d).toNat = o')
    (hk : K (.ptr b (Int64.ofNat o')) (.ptr bytefCTy)) :
    vcBinary zlibPointerConfig tags m .sub (.ptr b (Int64.ofNat o)) (.ptr bytefCTy) (.int k bv) t2 K := by
  change match (if (true && t2.isPtr) = true then (match (CTy.ptr bytefCTy) with
      | .ptr el => (Sem.evalPtrDiff zlibPointerConfig tags m (.ptr b (Int64.ofNat o)) (.int k bv) el).map (·, CTy.int .i64)
      | _ => none)
    else Option.map (·, CTy.ptr bytefCTy) (Sem.evalPtrAdd zlibPointerConfig tags m
      (.ptr b (Int64.ofNat o)) bytefCTy (-(if k.signed then bv.toInt else (bv.toNat : Int))))) with
    | some (rv, rt) => K rv rt | none => False
  rw [ht2]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hd, lm_evalPtrAdd_u8 hb rfl ho h0 h1, ho']
  exact hk

/-- `*++x` for a `Bytef *` register `x` pointing into an initialized byte block. -/
theorem lm_vc_preInc_deref {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {x : String} {wb : BlockId} {wblk : Block} {o : Nat} {u : UInt8}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : r.lookup x = some (.ptr wb (Int64.ofNat o), .ptr bytefCTy))
    (hx : x ∉ mv)
    (hb : m.blocks wb = some wblk) (ho : o + 1 < wblk.size) (hu : wblk.bytes (o + 1) = .byte u)
    (hK : ∀ v : BitVec 8, K (.int .u8 v) (.int .u8)
      { regs := r.set x (.ptr wb (Int64.ofNat (o + 1))) (.ptr bytefCTy), stack := stk, mem := m, os := os }
      (x :: mv) []) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.deref (.incDec .preInc (.var x))) K := by
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk, hl, vcIncDecVarCont_some]
  refine ⟨hx, Val.noConfusion, rfl, ?_⟩
  refine lm_vcBinary_ptrAdd (d := 1) (o' := o + 1) hb (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  refine vcCast_of_pure (rv := .ptr wb (Int64.ofNat (o + 1))) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  dsimp only
  obtain ⟨v, hrv⟩ := lm_readVal_u8 (tags := prog.tags) (ty := bytefCTy) rfl hb ho hu
  unfold vcReadDerefPlace
  dsimp only [bytefCTy, byteCTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hb⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p hp; exact absurd hp (List.not_mem_nil)
  dsimp only [bytefCTy, byteCTy] at hrv
  rw [hrv]
  exact hK v

theorem lm_vcBinary_int_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {k1 k2 : IntKind} {v1 : BitVec k1.bits} {v2 : BitVec k2.bits} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some k1) (ht2 : t2.intKind? = some k2)
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {K : Val → CTy → Prop} (hK : ∀ bv : BitVec 32, K (.int .i32 bv) (.int .i32)) :
    vcBinary cfg tags m op (.int k1 v1) t1 (.int k2 v2) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨trivial, hK _⟩

/-! ## 4. Inner comparison chain `*++scan == *++match && ...` -/

def lmCmpE : CExpr :=
  .binary .eq (.deref (.incDec .preInc (.var "scan"))) (.deref (.incDec .preInc (.var "match")))

def lmChainE : Nat → CExpr
  | 0 => lmCmpE
  | n + 1 => .logAnd (lmChainE n) lmCmpE

/-- Register file with `scan`/`match` overwritten by window pointers. -/
def lmSetSM (r0 : RegEnv) (wb : BlockId) (a c : Nat) : RegEnv :=
  (r0.set "scan" (.ptr wb (Int64.ofNat a)) (.ptr bytefCTy)).set "match"
    (.ptr wb (Int64.ofNat c)) (.ptr bytefCTy)

theorem lm_regEnv_set_set (r : RegEnv) (x : String) (v v' : Val) (t t' : CTy) :
    (r.set x v t).set x v' t' = r.set x v' t' := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, w, ty⟩
    by_cases hy : (y == x) = true
    · simp [RegEnv.set_cons, hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp [RegEnv.set_cons, hyf, ih]

theorem lm_regEnv_set_comm (r : RegEnv) {x y : String} (hxy : x ≠ y) (v w : Val) (t s : CTy) :
    (r.set x v t).set y w s = (r.set y w s).set x v t := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨z, u, ty⟩
    by_cases hzx : z = x
    · subst hzx
      have hzy : (z == y) = false := by simp [hxy]
      simp [RegEnv.set_cons, hzy]
    · by_cases hzy : z = y
      · subst hzy
        have hzx' : (z == x) = false := by simp [hzx]
        simp [RegEnv.set_cons, hzx']
      · have h1 : (z == x) = false := by simp [hzx]
        have h2 : (z == y) = false := by simp [hzy]
        simp [RegEnv.set_cons, h1, h2, ih]

theorem lm_setSM_step (r0 : RegEnv) (wb : BlockId) (a c a' c' : Nat) :
    ((lmSetSM r0 wb a c).set "scan" (.ptr wb (Int64.ofNat a')) (.ptr bytefCTy)).set "match"
      (.ptr wb (Int64.ofNat c')) (.ptr bytefCTy) = lmSetSM r0 wb a' c' := by
  unfold lmSetSM
  rw [lm_regEnv_set_comm _ (by decide : "match" ≠ "scan"), lm_regEnv_set_set,
    lm_regEnv_set_set]

theorem lm_setSM_lookup_scan {r0 : RegEnv} {wb : BlockId} {a c : Nat} {v : Val} {t : CTy}
    (h : r0.lookup "scan" = some (v, t)) :
    (lmSetSM r0 wb a c).lookup "scan" = some (.ptr wb (Int64.ofNat a), .ptr bytefCTy) := by
  unfold lmSetSM
  rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_eq _ h]

theorem lm_setSM_lookup_match {r0 : RegEnv} {wb : BlockId} {a c : Nat} {v : Val} {t : CTy}
    (h : r0.lookup "match" = some (v, t)) :
    (lmSetSM r0 wb a c).lookup "match" = some (.ptr wb (Int64.ofNat c), .ptr bytefCTy) := by
  unfold lmSetSM
  have h' : (r0.set "scan" (.ptr wb (Int64.ofNat a)) (.ptr bytefCTy)).lookup "match" = some (v, t) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact h
  rw [RegEnv.lookup_set_eq _ h']

theorem lm_vc_cmp_step {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r0 : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {wb : BlockId} {wblk : Block} {a c lim : Nat} {vs vm : Val} {ts tm : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hls : r0.lookup "scan" = some (vs, ts)) (hlm : r0.lookup "match" = some (vm, tm))
    (hmv : "scan" ∉ mv ∧ "match" ∉ mv)
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u)
    (ha : a + 1 < lim) (hc : c + 1 < lim)
    (hK : ∀ bv : BitVec 32, K (.int .i32 bv) (.int .i32)
      { regs := lmSetSM r0 wb (a + 1) (c + 1), stack := stk, mem := m, os := os }
      ("match" :: "scan" :: mv) []) :
    vcExprR prog zlibPointerConfig contracts baseEnv
      { regs := lmSetSM r0 wb a c, stack := stk, mem := m, os := os } mv [] lmCmpE K := by
  obtain ⟨ua, hua⟩ := hinit (a + 1) ha
  obtain ⟨uc, huc⟩ := hinit (c + 1) hc
  unfold lmCmpE
  rw [vcExprR_binary_mk]
  refine lm_vc_preInc_deref (lm_setSM_lookup_scan hls) hmv.1 hb (by omega) hua (fun v1 => ?_)
  have hlm' : ((lmSetSM r0 wb a c).set "scan" (.ptr wb (Int64.ofNat (a + 1))) (.ptr bytefCTy)).lookup
      "match" = some (.ptr wb (Int64.ofNat c), .ptr bytefCTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact lm_setSM_lookup_match hlm
  have hmv2 : "match" ∉ "scan" :: mv := by
    simp only [List.mem_cons, not_or]; exact ⟨by decide, hmv.2⟩
  refine lm_vc_preInc_deref hlm' hmv2 hb (by omega) huc (fun v2 => ?_)
  rw [lm_setSM_step]
  exact lm_vcBinary_int_cmp rfl rfl (Or.inl rfl) (fun bv => hK bv)

/-- The `vcBranch` continuation shape used by loop conditions. -/
def lmKB (P Q : SymState → Prop) : Val → CTy → SymState → List String →
    List (BlockId × Int64 × Nat) → Prop :=
  fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)

theorem lm_vcBranch_both {v : Val} {k : IntKind} {bv : BitVec k.bits} {P Q : Prop}
    (hv : v = .int k bv) (hp : P) (hq : Q) : vcBranch v P Q := by
  subst hv; rw [vcBranch_int]; exact ⟨fun _ => hp, fun _ => hq⟩

theorem lm_chain {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r0 : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {lim : Nat} {vs vm : Val} {ts tm : CTy}
    (hls : r0.lookup "scan" = some (vs, ts)) (hlm : r0.lookup "match" = some (vm, tm))
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u) :
    ∀ (n a c : Nat) (P Q : SymState → Prop),
      a + n + 1 < lim → c + n + 1 < lim →
      (∀ i, 1 ≤ i → i ≤ n + 1 →
        Q { regs := lmSetSM r0 wb (a + i) (c + i), stack := stk, mem := m, os := os }) →
      P { regs := lmSetSM r0 wb (a + n + 1) (c + n + 1), stack := stk, mem := m, os := os } →
      vcExprR prog zlibPointerConfig contracts baseEnv
        { regs := lmSetSM r0 wb a c, stack := stk, mem := m, os := os } [] [] (lmChainE n) (lmKB P Q)
  | 0, a, c, P, Q, ha, hc, hQ, hP => by
    refine lm_vc_cmp_step hls hlm ⟨by simp, by simp⟩ hb hlim hinit (by omega) (by omega)
      (fun bv => ?_)
    exact lm_vcBranch_both rfl hP (hQ 1 (Nat.le_refl _) (Nat.le_refl _))
  | n + 1, a, c, P, Q, ha, hc, hQ, hP => by
    show vcExprR prog zlibPointerConfig contracts baseEnv
      { regs := lmSetSM r0 wb a c, stack := stk, mem := m, os := os } [] []
      (.logAnd (lmChainE n) lmCmpE) (lmKB P Q)
    rw [vcExprR_logAnd_mk]
    refine lm_chain hls hlm hb hlim hinit n a c
      (fun s1 => vcExprR prog zlibPointerConfig contracts baseEnv s1 [] [] lmCmpE
        (fun v2 _ s2 mv2 mh2 => vcBranch v2 (lmKB P Q (.int .i32 1) (.int .i32) s2 mv2 mh2)
          (lmKB P Q (.int .i32 0) (.int .i32) s2 mv2 mh2)))
      (fun s1 => lmKB P Q (.int .i32 0) (.int .i32) s1 [] []) (by omega) (by omega) ?_ ?_
    · intro i hi1 hi2
      exact vcBranch_int_eq_zero rfl (hQ i hi1 (by omega))
    · refine lm_vc_cmp_step hls hlm ⟨by simp, by simp⟩ hb hlim hinit (by omega) (by omega)
        (fun bv => ?_)
      have e1 : a + n + 1 + 1 = a + (n + 1) + 1 := by omega
      have e2 : c + n + 1 + 1 = c + (n + 1) + 1 := by omega
      rw [e1, e2]
      have hq := hQ (n + 1 + 1) (by omega) (Nat.le_refl _)
      rw [show a + (n + 1 + 1) = a + (n + 1) + 1 by omega,
        show c + (n + 1 + 1) = c + (n + 1) + 1 by omega] at hq
      exact lm_vcBranch_both rfl (lm_vcBranch_both rfl hP hq) (lm_vcBranch_both rfl hP hq)

/-! ## 5. Inner `do {} while (... && scan < strend)` loop -/

theorem lm_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = (n : Int) :=
  int64_ofNat_toInt_dw h

theorem lm_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have := congrArg Int64.toInt h
  rw [lm_ofNat_toInt ha, lm_ofNat_toInt hb] at this
  omega

theorem lm_vcBinary_ptrCmp {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {x y : Nat}
    {op : BinOp} (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {K : Val → CTy → Prop}
    (hb : m.blocks b = some blk) (hx : x ≤ blk.size) (hy : y ≤ blk.size)
    (hk : K (.int .i32 (if Sem.cmpOrd op (x : Int) (y : Int) then 1 else 0)) (.int .i32)) :
    vcBinary zlibPointerConfig tags m op (.ptr b (Int64.ofNat x)) (.ptr bytefCTy)
      (.ptr b (Int64.ofNat y)) (.ptr bytefCTy) K := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hxi := lm_ofNat_toInt (n := x) (by omega)
  have hyi := lm_ofNat_toInt (n := y) (by omega)
  rcases hop with rfl | rfl | rfl | rfl <;>
  · change match Option.map (·, CTy.int .i32) (Sem.evalPtrCmp m _ (.ptr b (Int64.ofNat x))
        (.ptr b (Int64.ofNat y))) with
      | some (rv, rt) => K rv rt | none => False
    unfold Sem.evalPtrCmp
    simp only [beq_self_eq_true, guard_true, hb, bind, Option.bind, pure, Pure.pure,
      Option.map, hxi, hyi]
    have hg2 : (decide (0 ≤ (x : Int)) && decide ((x : Int) ≤ (blk.size : Int)) &&
        decide (0 ≤ (y : Int)) && decide ((y : Int) ≤ (blk.size : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hg2, guard, ↓reduceIte]
    exact hk

def lmInnerCondE : CExpr :=
  .logAnd (lmChainE 7) (.binary .lt (.var "scan") (.var "strend"))

def lmInnerMeas (s : SymState) : Nat :=
  match s.regs.lookup "strend", s.regs.lookup "scan" with
  | some (.ptr _ o1, _), some (.ptr _ o2, _) => (o1.toInt - o2.toInt).toNat
  | _, _ => 0

def lmInnerInv (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ (wb : BlockId) (a c j : Nat),
    s0.regs.lookup "scan" = some (.ptr wb (Int64.ofNat a), .ptr bytefCTy) ∧
    s0.regs.lookup "match" = some (.ptr wb (Int64.ofNat c), .ptr bytefCTy) ∧
    s1.regs = lmSetSM s0.regs wb (a + 8 * j) (c + 8 * j) ∧
    s1.stack = s0.stack ∧ s1.mem = s0.mem ∧ s1.os = s0.os ∧ j < 32 ∧ n = 256 - 8 * j ∧
    a + 256 < 2 ^ 63 ∧ c + 256 < 2 ^ 63

theorem lm_regEnv_set_of_lookup {r : RegEnv} {x : String} {v : Val} {t : CTy}
    (h : r.lookup x = some (v, t)) : r.set x v t = r := by
  induction r with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨y, w, ty⟩
    by_cases hy : (y == x) = true
    · simp only [RegEnv.lookup_cons, hy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hyx : y = x := by simpa using hy
      subst hyx
      simp [RegEnv.set_cons]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp only [RegEnv.lookup_cons, hyf, Bool.false_eq_true, ↓reduceIte] at h
      simp [RegEnv.set_cons, hyf, ih h]

theorem lm_setSM_self {r : RegEnv} {wb : BlockId} {a c : Nat}
    (hs : r.lookup "scan" = some (.ptr wb (Int64.ofNat a), .ptr bytefCTy))
    (hm : r.lookup "match" = some (.ptr wb (Int64.ofNat c), .ptr bytefCTy)) :
    lmSetSM r wb a c = r := by
  unfold lmSetSM
  rw [lm_regEnv_set_of_lookup hs, lm_regEnv_set_of_lookup hm]

theorem lm_setSM_lookup_strend {r : RegEnv} {wb : BlockId} {a c : Nat} :
    (lmSetSM r wb a c).lookup "strend" = r.lookup "strend" := by
  unfold lmSetSM
  rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]

theorem lm_setSM_setSM (r : RegEnv) (wb : BlockId) (a c a' c' : Nat) :
    lmSetSM (lmSetSM r wb a c) wb a' c' = lmSetSM r wb a' c' := lm_setSM_step r wb a c a' c'

theorem lm_innerMeas_eq {r : RegEnv} {wb : BlockId} {a c x : Nat} {stk : Env} {m : Mem} {os : OSState}
    {sv : CTy} (hstr : r.lookup "strend" = some (.ptr wb (Int64.ofNat (a + 256)), sv))
    (hls : ∃ vt, r.lookup "scan" = some vt) (hx : x ≤ a + 256) (ha : a + 256 < 2 ^ 63) :
    lmInnerMeas { regs := lmSetSM r wb x c, stack := stk, mem := m, os := os } = a + 256 - x := by
  obtain ⟨⟨vs, ts⟩, hls⟩ := hls
  unfold lmInnerMeas
  rw [lm_setSM_lookup_strend, hstr, lm_setSM_lookup_scan hls]
  dsimp only
  rw [lm_ofNat_toInt ha, lm_ofNat_toInt (by omega)]
  omega

/-- The inner unrolled comparison loop: reads `window[scan+1 .. strend]`, `window[match+1 ..]`. -/
theorem lm_inner_doWhile {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {a c lim : Nat}
    (hls : r.lookup "scan" = some (.ptr wb (Int64.ofNat a), .ptr bytefCTy))
    (hlm : r.lookup "match" = some (.ptr wb (Int64.ofNat c), .ptr bytefCTy))
    (hstr : r.lookup "strend" = some (.ptr wb (Int64.ofNat (a + 256)), .ptr bytefCTy))
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u)
    (ha : a + 256 < lim) (hca : c ≤ a)
    (hpost : ∀ i, 1 ≤ i → i ≤ 256 →
      k.normal { regs := lmSetSM r wb (a + i) (c + i), stack := stk, mem := m, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os }
      (.doWhileLoop (.block []) lmInnerCondE lmInnerInv lmInnerMeas) := by
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  rw [vcStmtGen_doWhileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨⟨wb, a, c, 0, hls, hlm, by rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, lm_setSM_self hls hlm],
    rfl, rfl, rfl, by omega, ?_, by omega, by omega⟩, fun n s1 hinv => ?_⟩
  · have := lm_innerMeas_eq (stk := stk) (m := m) (os := os) (c := c) hstr ⟨_, hls⟩
      (Nat.le_add_right a 256) (by omega)
    rw [lm_setSM_self hls hlm] at this
    omega
  rcases hinv with ⟨wb', a', c', j, hls', hlm', hr1, hs1, hm1, ho1, hj, hn, ha63, hc63⟩
  rw [hls] at hls'
  rw [hlm] at hlm'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq] at hls' hlm'
  obtain ⟨⟨rfl, hae⟩, -⟩ := hls'
  obtain ⟨⟨-, hce⟩, -⟩ := hlm'
  have hae' := lm_ofNat_inj (by omega) (by omega) hae
  have hce' := lm_ofNat_inj (by omega) (by omega) hce
  subst hae' hce'
  obtain ⟨regs1, stk1, mem1, os1⟩ := s1
  simp only at hr1 hs1 hm1 ho1
  subst regs1 stk1 mem1 os1
  rw [vcStmtGen_block_nil_mk, contPost_normal_mk]
  try dsimp only
  unfold lmInnerCondE
  rw [vcExprR_logAnd_mk]
  refine lm_chain (P := fun s1 => vcExprR prog zlibPointerConfig contracts baseEnv s1 [] []
        (.binary .lt (.var "scan") (.var "strend"))
        (fun v2 _ s2 mv2 mh2 => vcBranch v2
          (lmKB (fun s3 => lmInnerMeas s3 < n ∧ lmInnerInv { regs := r, stack := stk, mem := m, os := os } (lmInnerMeas s3) s3) k.normal (.int .i32 1) (.int .i32) s2 mv2 mh2)
          (lmKB (fun s3 => lmInnerMeas s3 < n ∧ lmInnerInv { regs := r, stack := stk, mem := m, os := os } (lmInnerMeas s3) s3) k.normal (.int .i32 0) (.int .i32) s2 mv2 mh2)))
      (Q := fun s1 => lmKB (fun s3 => lmInnerMeas s3 < n ∧ lmInnerInv { regs := r, stack := stk, mem := m, os := os } (lmInnerMeas s3) s3) k.normal (.int .i32 0) (.int .i32) s1 [] [])
      hls hlm hb hlim hinit 7 (a + 8 * j) (c + 8 * j) (by omega) (by omega) ?_ ?_
  · intro i hi1 hi2
    refine vcBranch_int_eq_zero rfl ?_
    have := hpost (8 * j + i) (by omega) (by omega)
    rw [show a + (8 * j + i) = a + 8 * j + i by omega, show c + (8 * j + i) = c + 8 * j + i by omega] at this
    exact this
  · -- `scan < strend`
    rw [vcExprR_binary_mk, vcExprR_var_mk, lm_setSM_lookup_scan hls]
    refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
    dsimp only
    rw [vcExprR_var_mk, lm_setSM_lookup_strend, hstr]
    refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
    dsimp only [bytefCTy, byteCTy, CTy.decay]
    refine lm_vcBinary_ptrCmp (Or.inl rfl) hb (by omega) (by omega) ?_
    by_cases hlt : a + 8 * j + 7 + 1 < a + 256
    · have hc : Sem.cmpOrd .lt ((a + 8 * j + 7 + 1 : Nat) : Int) ((a + 256 : Nat) : Int) = true := by
        unfold Sem.cmpOrd; exact decide_eq_true (by omega)
      rw [hc]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ⟨?_, ?_⟩)
      · rw [lm_innerMeas_eq hstr ⟨_, hls⟩ (by omega) (by omega)]; omega
      · refine ⟨wb, a, c, j + 1, hls, hlm, ?_, rfl, rfl, rfl, by omega, ?_, by omega, by omega⟩
        · rw [show a + 8 * (j + 1) = a + 8 * j + 7 + 1 by omega,
            show c + 8 * (j + 1) = c + 8 * j + 7 + 1 by omega]
        · rw [lm_innerMeas_eq hstr ⟨_, hls⟩ (by omega) (by omega)]; omega
    · have hc : Sem.cmpOrd .lt ((a + 8 * j + 7 + 1 : Nat) : Int) ((a + 256 : Nat) : Int) = false := by
        unfold Sem.cmpOrd; exact decide_eq_false (by omega)
      rw [hc]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      have := hpost (8 * j + 8) (by omega) (by omega)
      rw [show a + (8 * j + 8) = a + 8 * j + 7 + 1 by omega,
        show c + (8 * j + 8) = c + 8 * j + 7 + 1 by omega] at this
      exact this

/-! ## 6. Outer loop condition: `(cur_match = prev[cur_match & wmask]) > limit` -/

theorem lm_bv32_ofInt_valIntNum (x : BitVec 32) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 x) = x := by
  show BitVec.ofInt 32 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lm_vcBinary_u32_and {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32)
    {K : Val → CTy → Prop} (hK : K (.int .u32 (x &&& y)) (.int .u32)) :
    vcBinary cfg tags m .bitAnd (.int .u32 x) t1 (.int .u32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  refine ⟨trivial, ?_⟩
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl, lm_bv32_ofInt_valIntNum,
    lm_bv32_ofInt_valIntNum]
  exact hK

theorem lm_vc_prev_read {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {prevBid : BlockId} {pblk : Block} {cm wb : Nat} {pv : BitVec 16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hpv : r.lookup "prev" = some (.ptr prevBid 0, .ptr posfCTy))
    (hcm : r.lookup "cur_match" = some (.int .u32 (BitVec.ofNat 32 cm), iposCTy))
    (hwm : r.lookup "wmask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wb - 1)), uIntCTy))
    (hwb : wb ≤ 16) (hcm32 : cm < 2 ^ 32)
    (hpb : m.blocks prevBid = some pblk) (hpsz : 2 * 2 ^ wb ≤ pblk.size)
    (hrd : Sem.readVal prog.tags m prevBid (Int64.ofNat (2 * (cm % 2 ^ wb))) (.int .u16) =
      some (.int .u16 pv))
    (hK : K (.int .u16 pv) (.int .u16) { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.index (.var "prev") (.binary .bitAnd (.var "cur_match") (.var "wmask"))) K := by
  rw [vcExprR_index_mk, vcExprR_var_mk, hpv]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  dsimp only
  rw [vcExprR_binary_mk, vcExprR_var_mk, hcm]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  dsimp only
  rw [vcExprR_var_mk, hwm]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  dsimp only
  refine lm_vcBinary_u32_and rfl rfl ?_
  have hand := lm_and_wmask cm wb hcm32 hwb
  have hmod : cm % 2 ^ wb < 2 ^ wb := Nat.mod_lt _ (Nat.two_pow_pos wb)
  have hand' : ((BitVec.ofNat IntKind.u32.bits cm &&& BitVec.ofNat IntKind.u32.bits (2 ^ wb - 1) :
      BitVec IntKind.u32.bits)).toNat = cm % 2 ^ wb := hand
  simp only [posfCTy, posCTy, CTy.decay, CTy.unqual, Sem.valAsInt?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte]
  first | rw [hand'] | erw [hand] | simp only [hand, hand']
  rw [evalPtrAdd_u16_even (el := .typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16))))
    hpb (by omega) rfl]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, ⟨pblk, hpb⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p hp; exact absurd hp (List.not_mem_nil)
  have hrv_eq : Sem.readVal prog.tags m prevBid (Int64.ofNat (2 * (cm % 2 ^ wb)))
      (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))) =
      Sem.readVal prog.tags m prevBid (Int64.ofNat (2 * (cm % 2 ^ wb))) (.int .u16) := by
    simp [Sem.readVal, CTy.unqual]
  rw [hrv_eq, hrd]
  exact hK

theorem lm_vcBinary_u32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32)
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    {K : Val → CTy → Prop}
    (hK : K (.int .i32 (if Sem.cmpOrd op (x.toNat : Int) (y.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int .u32 x) t1 (.int .u32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only
    rw [show IntKind.u32.usualArith .u32 = .u32 from rfl, lm_bv32_ofInt_valIntNum,
      lm_bv32_ofInt_valIntNum]
    exact ⟨trivial, hK⟩

theorem lm_vcBinary_u32_add_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x : BitVec 32} {y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .i32)
    {K : Val → CTy → Prop} (hK : ∀ z : BitVec 32, K (.int .u32 z) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 x) t1 (.int .i32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  exact ⟨fun h => absurd h (by decide), hK _⟩

theorem lm_vcBinary_u32_i32_cmp_any {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    {x : BitVec 32} {y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .i32)
    (hop : op = .ne)
    {K : Val → CTy → Prop} (hK : ∀ bv : BitVec 32, K (.int .i32 bv) (.int .i32)) :
    vcBinary cfg tags m op (.int .u32 x) t1 (.int .i32 y) t2 K := by
  subst hop
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  exact ⟨trivial, hK _⟩

def lmOuterCondE (z : CExpr) : CExpr :=
  .logAnd
    (.binary .gt (.paren (.assign .eq (.var "cur_match")
      (.index (.var "prev") (.binary .bitAnd (.var "cur_match") (.var "wmask"))))) (.var "limit"))
    (.binary .ne (.incDec .preDec (.var "chain_length")) z)

/-- Outer loop condition. `P` (continue) and `Q` (exit) are both required after a chain step
past `limit`, so the value of the decremented `chain_length` is irrelevant. -/
theorem lm_outer_cond {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {prevBid : BlockId} {pblk : Block} {cm wb lim : Nat} {pv : BitVec 16} {ch : BitVec 32}
    {P Q : SymState → Prop}
    (hpv : r.lookup "prev" = some (.ptr prevBid 0, .ptr posfCTy))
    (hcm : r.lookup "cur_match" = some (.int .u32 (BitVec.ofNat 32 cm), iposCTy))
    (hwm : r.lookup "wmask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wb - 1)), uIntCTy))
    (hlm : r.lookup "limit" = some (.int .u32 (BitVec.ofNat 32 lim), iposCTy))
    (hch : r.lookup "chain_length" = some (.int .u32 ch, .int .u32))
    (hwb : wb ≤ 16) (hcm32 : cm < 2 ^ 32) (hlim32 : lim < 2 ^ 32)
    (hpb : m.blocks prevBid = some pblk) (hpsz : 2 * 2 ^ wb ≤ pblk.size)
    (hrd : Sem.readVal prog.tags m prevBid (Int64.ofNat (2 * (cm % 2 ^ wb))) (.int .u16) =
      some (.int .u16 pv))
    (hA : pv.toNat ≤ lim →
      Q { regs := r.set "cur_match" (.int .u32 (BitVec.ofNat 32 pv.toNat)) iposCTy,
          stack := stk, mem := m, os := os })
    (hB : lim < pv.toNat → ∀ ch' : BitVec 32,
      P { regs := (r.set "cur_match" (.int .u32 (BitVec.ofNat 32 pv.toNat)) iposCTy).set
            "chain_length" (.int .u32 ch') (.int .u32), stack := stk, mem := m, os := os } ∧
      Q { regs := (r.set "cur_match" (.int .u32 (BitVec.ofNat 32 pv.toNat)) iposCTy).set
            "chain_length" (.int .u32 ch') (.int .u32), stack := stk, mem := m, os := os }) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      [] [] (lmOuterCondE (.lit 0)) (lmKB P Q) := by
  have hpv32 : pv.toNat < 2 ^ 32 := Nat.lt_trans pv.isLt (by decide)
  unfold lmOuterCondE
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_assign_var_mk, hcm,
    vcAssignVarCont_some]
  refine lm_vc_prev_read hpv hcm hwm hwb hcm32 hpb hpsz hrd ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hcm, vcAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat 32 pv.toNat)) (by
    simp [vcPureCast?, iposCTy, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
      IntKind.bits, valIntNum, BitVec.ofInt_natCast]) ?_
  refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
  subst hbv'
  try dsimp only
  rw [vcExprR_var_mk, RegEnv.lookup_set_ne _ _ _ (by decide), hlm]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  dsimp only
  refine lm_vcBinary_u32_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_
  have hpvn : (BitVec.ofNat 32 pv.toNat).toNat = pv.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hpv32
  have hlimn : (BitVec.ofNat 32 lim).toNat = lim := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlim32
  rw [hpvn, hlimn]
  by_cases hgt : lim < pv.toNat
  · have hc : Sem.cmpOrd .gt (pv.toNat : Int) (lim : Int) = true := by
      unfold Sem.cmpOrd; exact decide_eq_true (by omega)
    rw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_binary_mk, vcExprR_incDec_var_mk, RegEnv.lookup_set_ne _ _ _ (by decide), hch,
      vcIncDecVarCont_some]
    refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
    dsimp only
    refine lm_vcBinary_u32_add_i32 rfl rfl (fun z => ?_)
    refine vcCast_of_pure (rv := .int .u32 z) (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
        IntKind.bits, valIntNum, BitVec.ofInt_natCast]) ?_
    refine ⟨⟨_, rfl⟩, fun z' hz' => ?_⟩
    subst hz'
    try dsimp only
    rw [vcExprR_lit_mk]
    refine lm_vcBinary_u32_i32_cmp_any rfl rfl rfl (fun bv => ?_)
    obtain ⟨hP, hQ⟩ := hB hgt z'
    exact lm_vcBranch_both rfl (lm_vcBranch_both rfl hP hQ) (lm_vcBranch_both rfl hP hQ)
  · have hc : Sem.cmpOrd .gt (pv.toNat : Int) (lim : Int) = false := by
      unfold Sem.cmpOrd; exact decide_eq_false (by omega)
    rw [hc]
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (hA (by omega)))

/-! ## 7. Shape of the translated body (checked against `deflateTU_fn_longest_match`) -/

def lmOuterLoopStmt : CStmt :=
  match deflateTU_fn_longest_match.body with
  | .block (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: l :: _) => l
  | _ => .nop

def lmOuterBody : CStmt :=
  match lmOuterLoopStmt with
  | .doWhileStmt b _ => b
  | _ => .nop

def lmOuterCond : CExpr :=
  match lmOuterLoopStmt with
  | .doWhileStmt _ c => c
  | _ => .lit 0

def lmInnerLoopStmt : CStmt :=
  match lmOuterBody with
  | .block (_ :: _ :: _ :: l :: _) => l
  | _ => .nop

theorem lmOuterCond_eq : lmOuterCond = lmOuterCondE (.lit 0) := rfl

theorem lmInnerLoopStmt_eq : lmInnerLoopStmt = .doWhileStmt (.block []) lmInnerCondE := rfl

/-! ## 8. Indexed window reads `p[idx]` -/

abbrev LmK := Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop

/-- `x[idx]` for a `Bytef *` register `x`, where `idx` evaluates (purely) to an `int`. -/
theorem lm_vc_index_u8 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {x : String} {idx : CExpr} {wb : BlockId} {wblk : Block} {o : Nat} {d : Int} {dv : BitVec 32}
    {u : UInt8} {K : LmK}
    (hl : r.lookup x = some (.ptr wb (Int64.ofNat o), .ptr bytefCTy)) (hx : x ∉ mv)
    (hidx : ∀ K' : LmK, K' (.int .i32 dv) (.int .i32) { regs := r, stack := stk, mem := m, os := os } mv [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv [] idx K')
    (hd : dv.toInt = d)
    (hb : m.blocks wb = some wblk) (ho : o ≤ wblk.size) (h0 : 0 ≤ (o : Int) + d)
    (hlt : (o : Int) + d < (wblk.size : Int)) (hu : wblk.bytes ((o : Int) + d).toNat = .byte u)
    (hK : ∀ v : BitVec 8, K (.int .u8 v) (.int .u8) { regs := r, stack := stk, mem := m, os := os } mv []) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.index (.var x) idx) K := by
  rw [vcExprR_index_mk, vcExprR_var_mk, hl]
  refine ⟨rfl, hx, Val.noConfusion, ?_⟩
  dsimp only
  refine hidx _ ?_
  simp only [CTy.decay, CTy.unqual, Sem.valAsInt?, IntKind.signed, ↓reduceIte]
  first | rw [hd] | erw [hd] | simp only [hd]
  rw [lm_evalPtrAdd_u8 hb rfl ho h0 (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [bytefCTy, byteCTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hb⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p hp; exact absurd hp (List.not_mem_nil)
  obtain ⟨v, hrv⟩ := lm_readVal_u8 (tags := prog.tags) (ty := bytefCTy) rfl hb (by omega) hu
  dsimp only [bytefCTy, byteCTy] at hrv
  rw [hrv]
  exact hK v

theorem lm_idx_var_i32 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String} {y : String} {dv : BitVec 32}
    (hl : r.lookup y = some (.int .i32 dv, .int .i32)) (hy : y ∉ mv) :
    ∀ K' : LmK, K' (.int .i32 dv) (.int .i32) { regs := r, stack := stk, mem := m, os := os } mv [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
        (.var y) K' := by
  intro K' hK'
  rw [vcExprR_var_mk, hl]
  exact ⟨rfl, hy, Val.noConfusion, hK'⟩

theorem lm_idx_lit {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String} {n : Int} :
    ∀ K' : LmK, K' (.int .i32 (BitVec.ofInt 32 n)) (.int .i32) { regs := r, stack := stk, mem := m, os := os } mv [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
        (.lit n) K' := by
  intro K' hK'
  rw [vcExprR_lit_mk]
  exact hK'

theorem lm_vcBinary_i32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {x y : BitVec 32} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .i32) (ht2 : t2.intKind? = some .i32)
    (hrng : -2147483648 ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt ≤ 2147483647)
    {K : Val → CTy → Prop} (hK : K (.int .i32 (x - y)) (.int .i32)) :
    vcBinary cfg tags m .sub (.int .i32 x) t1 (.int .i32 y) t2 K := by
  unfold vcBinary
  rw [ht1, ht2]
  dsimp only
  unfold vcIntBinOp
  dsimp only
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  have hid : ∀ z : BitVec 32, BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 z) = z := fun z => by
    show BitVec.ofInt 32 z.toInt = z
    exact BitVec.ofInt_toInt
  rw [hid, hid]
  refine ⟨fun _ => ?_, hK⟩
  show IntKind.i32.inRange (x.toInt - y.toInt) = true
  unfold IntKind.inRange
  rw [show IntKind.i32.minVal = -2147483648 from rfl, show IntKind.i32.maxVal = 2147483647 from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem lm_idx_sub_one {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {y : String} {bl : Nat}
    (hl : r.lookup y = some (.int .i32 (BitVec.ofNat 32 bl), .int .i32)) (hbl : bl ≤ 258) :
    ∀ K' : LmK, K' (.int .i32 (BitVec.ofNat 32 bl - BitVec.ofInt 32 1)) (.int .i32)
        { regs := r, stack := stk, mem := m, os := os } [] [] →
      vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
        (.binary .sub (.var y) (.lit 1)) K' := by
  intro K' hK'
  rw [vcExprR_binary_mk, vcExprR_var_mk, hl]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  exact lm_vcBinary_i32_sub rfl rfl (by
    have hbl' : (BitVec.ofNat 32 bl).toInt = (bl : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := rfl
    rw [hbl']
    first | (erw [h1]; omega) | (simp only [h1]; omega) | (constructor <;> (simp; omega))) hK'

theorem lm_toInt_ofNat_small {bl : Nat} (h : bl ≤ 258) : (BitVec.ofNat 32 bl).toInt = (bl : Int) := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem lm_toInt_sub_one {bl : Nat} (h : bl ≤ 258) :
    (BitVec.ofNat 32 bl - BitVec.ofInt 32 1).toInt = (bl : Int) - 1 := by
  rw [BitVec.toInt_sub, lm_toInt_ofNat_small h, show (BitVec.ofInt 32 1).toInt = 1 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `*x` for a `Bytef *` register `x`. -/
theorem lm_vc_deref_var {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String}
    {x : String} {wb : BlockId} {wblk : Block} {o : Nat} {u : UInt8} {K : LmK}
    (hl : r.lookup x = some (.ptr wb (Int64.ofNat o), .ptr bytefCTy)) (hx : x ∉ mv)
    (hb : m.blocks wb = some wblk) (ho : o < wblk.size) (hu : wblk.bytes o = .byte u)
    (hK : ∀ v : BitVec 8, K (.int .u8 v) (.int .u8) { regs := r, stack := stk, mem := m, os := os } mv []) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.deref (.var x)) K := by
  rw [vcExprR_deref_mk, vcExprR_var_mk, hl]
  refine ⟨rfl, hx, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  obtain ⟨v, hrv⟩ := lm_readVal_u8 (tags := prog.tags) (ty := bytefCTy) rfl hb ho hu
  unfold vcReadDerefPlace
  dsimp only [bytefCTy, byteCTy, CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hb⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p hp; exact absurd hp (List.not_mem_nil)
  dsimp only [bytefCTy, byteCTy] at hrv
  rw [hrv]
  exact hK v

theorem lm_var_u8 {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String} {y : String}
    {e : BitVec 8} {K : LmK}
    (hl : r.lookup y = some (.int .u8 e, byteCTy)) (hy : y ∉ mv)
    (hK : K (.int .u8 e) (.int .u8) { regs := r, stack := stk, mem := m, os := os } mv []) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.var y) K := by
  rw [vcExprR_var_mk, hl]
  exact ⟨rfl, hy, Val.noConfusion, hK⟩

def lmContTestE : CExpr :=
  .logOr (.logOr (.logOr
    (.binary .ne (.index (.var "match") (.var "best_len")) (.var "scan_end"))
    (.binary .ne (.index (.var "match") (.binary .sub (.var "best_len") (.lit 1))) (.var "scan_end1")))
    (.binary .ne (.deref (.var "match")) (.deref (.var "scan"))))
    (.binary .ne (.deref (.incDec .preInc (.var "match"))) (.index (.var "scan") (.lit 1)))

theorem lm_vcBranch_one {P Q : Prop} (hp : P) : vcBranch (.int .i32 1) P Q :=
  vcBranch_int_ne_zero (by decide) hp

theorem lm_vcBranch_zero {P Q : Prop} (hq : Q) : vcBranch (.int .i32 0) P Q :=
  vcBranch_int_eq_zero rfl hq

def lmStM (r : RegEnv) (wb : BlockId) (c : Nat) (stk : Env) (m : Mem) (os : OSState) : SymState :=
  { regs := r.set "match" (.ptr wb (Int64.ofNat c)) (.ptr bytefCTy), stack := stk, mem := m, os := os }

/-- The early-`continue` test of the outer loop body. -/
theorem lm_cont_test {prog : Prog} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {wb : BlockId} {wblk : Block} {ss cm bl lim : Nat} {se se1 : BitVec 8}
    {P Q : SymState → Prop}
    (hlmt : r.lookup "match" = some (.ptr wb (Int64.ofNat cm), .ptr bytefCTy))
    (hlsc : r.lookup "scan" = some (.ptr wb (Int64.ofNat ss), .ptr bytefCTy))
    (hlbl : r.lookup "best_len" = some (.int .i32 (BitVec.ofNat 32 bl), .int .i32))
    (hlse : r.lookup "scan_end" = some (.int .u8 se, byteCTy))
    (hlse1 : r.lookup "scan_end1" = some (.int .u8 se1, byteCTy))
    (hb : m.blocks wb = some wblk) (hlim : lim ≤ wblk.size)
    (hinit : ∀ j < lim, ∃ u : UInt8, wblk.bytes j = .byte u)
    (hcm0 : 1 ≤ cm) (hcm : cm < ss) (hbl : bl ≤ 258) (hss : ss + 259 ≤ lim)
    (hP0 : P { regs := r, stack := stk, mem := m, os := os })
    (hP1 : P (lmStM r wb (cm + 1) stk m os))
    (hQ1 : Q (lmStM r wb (cm + 1) stk m os)) :
    vcExprR prog zlibPointerConfig contracts baseEnv { regs := r, stack := stk, mem := m, os := os }
      [] [] lmContTestE (lmKB P Q) := by
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  unfold lmContTestE
  rw [vcExprR_logOr_mk, vcExprR_logOr_mk, vcExprR_logOr_mk]
  -- (1) match[best_len] != scan_end
  rw [vcExprR_binary_mk]
  obtain ⟨u1, hu1⟩ := hinit (cm + bl) (by omega)
  refine lm_vc_index_u8 hlmt (by simp) (lm_idx_var_i32 hlbl (by simp)) (lm_toInt_ofNat_small hbl)
    hb (by omega) (by omega) (by omega) (by rw [show ((cm : Int) + (bl : Int)).toNat = cm + bl by omega]; exact hu1)
    (fun v1 => ?_)
  refine lm_var_u8 hlse (by simp) ?_
  refine lm_vcBinary_int_cmp rfl rfl (Or.inr (Or.inl rfl)) (fun bv1 => ?_)
  refine lm_vcBranch_both rfl (lm_vcBranch_one (lm_vcBranch_one (lm_vcBranch_one hP0))) ?_
  -- (2) match[best_len - 1] != scan_end1
  rw [vcExprR_binary_mk]
  obtain ⟨u2, hu2⟩ := hinit (cm + bl - 1) (by omega)
  refine lm_vc_index_u8 hlmt (by simp) (lm_idx_sub_one hlbl hbl) (lm_toInt_sub_one hbl)
    hb (by omega) (by omega) (by omega)
    (by rw [show ((cm : Int) + ((bl : Int) - 1)).toNat = cm + bl - 1 by omega]; exact hu2)
    (fun v2 => ?_)
  refine lm_var_u8 hlse1 (by simp) ?_
  refine lm_vcBinary_int_cmp rfl rfl (Or.inr (Or.inl rfl)) (fun bv2 => ?_)
  refine lm_vcBranch_both rfl (lm_vcBranch_one (lm_vcBranch_one (lm_vcBranch_one hP0)))
    (lm_vcBranch_zero ?_)
  -- (3) *match != *scan
  rw [vcExprR_binary_mk]
  obtain ⟨u3, hu3⟩ := hinit cm (by omega)
  obtain ⟨u4, hu4⟩ := hinit ss (by omega)
  refine lm_vc_deref_var hlmt List.not_mem_nil hb (by omega) hu3 (fun v3 => ?_)
  refine lm_vc_deref_var hlsc List.not_mem_nil hb (by omega) hu4 (fun v4 => ?_)
  refine lm_vcBinary_int_cmp rfl rfl (Or.inr (Or.inl rfl)) (fun bv3 => ?_)
  refine lm_vcBranch_both rfl (lm_vcBranch_one (lm_vcBranch_one hP0)) (lm_vcBranch_zero ?_)
  -- (4) *++match != scan[1]
  rw [vcExprR_binary_mk]
  obtain ⟨u5, hu5⟩ := hinit (cm + 1) (by omega)
  obtain ⟨u6, hu6⟩ := hinit (ss + 1) (by omega)
  refine lm_vc_preInc_deref hlmt List.not_mem_nil hb (by omega) hu5 (fun v5 => ?_)
  have hlsc' : (r.set "match" (.ptr wb (Int64.ofNat (cm + 1))) (.ptr bytefCTy)).lookup "scan" =
      some (.ptr wb (Int64.ofNat ss), .ptr bytefCTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlsc
  refine lm_vc_index_u8 hlsc' (by simp) lm_idx_lit (show (BitVec.ofInt 32 1).toInt = 1 from rfl)
    hb (by omega) (by omega) (by omega)
    (by rw [show ((ss : Int) + 1).toNat = ss + 1 by omega]; exact hu6) (fun v6 => ?_)
  refine lm_vcBinary_int_cmp rfl rfl (Or.inr (Or.inl rfl)) (fun bv4 => ?_)
  exact lm_vcBranch_both rfl (lm_vcBranch_one hP1) (lm_vcBranch_zero hQ1)

def lmContTestStmt : CStmt :=
  match lmOuterBody with
  | .block (_ :: t :: _) => t
  | _ => .nop

theorem lmContTestStmt_eq : lmContTestStmt = .ifStmt lmContTestE .continueStmt none := rfl

end Zlib.Proof
