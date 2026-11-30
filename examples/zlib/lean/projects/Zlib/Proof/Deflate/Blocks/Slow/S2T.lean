import Zlib.Proof.Deflate.Blocks.Slow.S2S
import Zlib.Proof.Deflate.Blocks.Slow.S2Fin

/-!
# `deflate_slow` lazy-literal arm: the state after the relaxed flush callees (`Zlib.Proof.DeflateBlocksSlowS2T`)

`dbS2_maFlushRest_holds : dbS2_MaFlushRestObl` (B(ii)): after `_tr_flush_block` (relaxed post),
`block_start = strstart`, `flush_pending` (relaxed post) and `strstart++; lookahead--`, the full invariant is
back (`dbS2_incEmit`), the arm is a `DeflateBlockStep` from the loop head (`dbS2_stepComp`), the loop re-entry
satisfies `DeflateSlowPre2` (`dbS2_slowPre_of`), and the `need_more` return the block post.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem dbS2_inc_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["strstart", "lookahead"] : List String)) ||
      decide (f.off + f.sz ≤ 172) || (decide (176 ≤ f.off) && decide (f.off + f.sz ≤ 180)) ||
      decide (184 ≤ f.off)) = true := by
  decide

theorem dbS2_inc_untouched {fld : String} (hnf : fld ∉ (["strstart", "lookahead"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((172 ≤ fd.off + j ∧ fd.off + j < 176) ∨ (180 ≤ fd.off + j ∧ fd.off + j < 184)) := by
  intro fd hmem hname j hj hp
  subst hname
  have := List.all_eq_true.mp dbS2_inc_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with ((h | h) | ⟨h1, h2⟩) | h
  · exact hnf h
  all_goals omega

theorem dbS2_maFlushRest_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DeflateBlocks.dbS2_MaFlushRestObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dwF sn se ss6 look6
    hstF hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby _hfull
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨dw, sb, soff, hstE, ⟨sb', soff', nO4, aO4, lvl4, hinv4, hlib4, _, hsb, _, hlvl4, hlvl40, _, _, _, _,
    _, _, _, hlf4⟩, hX, hss6e, hlk6e⟩ := dbS2_at4 h K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6
      hctx hpost hnp hma hLD dwF sn se ss6 look6 hstF hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby
  subst ss6 look6
  obtain ⟨hFPL, hinvM, heff4, hsb4, hF4, hss4, hlk4, hlk1, hlk32, hss32, hml4, hpl4, hma4, ⟨ms', hms4, hdist⟩,
    hvpc4, hml6look, hmlt, hM22_4, hlfR4, hErr, hdisjM, hlkM, hmaM, ⟨lvlM, hlvlM, hlvlM0⟩, hsn4', hstrm4⟩ := hX
  have es := hinv4.1.2.2.2.2.2.2.2.1.symm.trans hstrm4
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨es1, es2⟩ := es
  subst sb' soff'
  rw [hstF] at hstE
  subst hstE
  rw [hstF]
  -- the plumbing facts of the arms context
  obtain ⟨hl1, hl2, hr0, hs0, _, hmid, hlk, _, _, _, _, _, hhh, hr', _, _, _, _, hKN, _, _, hKR⟩ := hctx
  obtain ⟨hos, _, hregs, ⟨vb0, hbfr⟩, stB, flB, hl1', hl2', hpreM, hcomp, _, hmeas, _, _, _⟩ := hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpreM hcomp hmeas
  subst hos
  have hnd := hinv4.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  obtain ⟨lf4, hlf4a, hlf4ne⟩ := hlf4
  obtain ⟨lf4', hlf4a', hlf4b, hlf4c⟩ := hlfR4
  have elf : lf4' = lf4 := Option.some.inj (hlf4a'.symm.trans hlf4a)
  subst lf4'
  -- part A: the facts at `m4`
  rcases hinv4.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  have essS : ssS = ss := Option.some.inj (q5.symm.trans hss4)
  have elkS : lkS = look := Option.some.inj (q7.symm.trans hlk4)
  subst essS elkS
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wb] at hwb'; cases hwb'
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
  refine ⟨dw.winBid, bsS, ssS, q1, by omega, by omega, w10, q5, ⟨wblk, wb, fun _ => by omega⟩,
    fun bufPtr sl hbuf hsl m1 os1 hp => ?_⟩
  -- part B: after `_tr_flush_block`
  have hp' := hp
  rcases hp' with ⟨⟨⟨_, hos1, hlib1, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _⟩, _⟩
  subst os1 hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  obtain ⟨hdw1, hsp⟩ := DeflateStateInvCoreLazy.witness_eq' hinv4.1 hinv1a.1 ed1
  subst hdw1
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  obtain ⟨sblk1, hsb1, hk1, hrw1, hsz1, hal1⟩ := hinv1b.1.2.1
  have hba1 : sblk1.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb1 (DeflateStateInvCoreLazy.to_structAt_empty h hinv1b.1).toTypedCell
  have hss1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hint1 "strstart" (by decide)]; exact q5
  refine ⟨sblk1, sb, soff, hsb1, hrw1, hsz1, hba1, hss1, fun m2 hbm hrd => ?_⟩
  -- after `block_start = strstart`
  have hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm.readField?_unchanged hok hcs hsb1 (blockStart_field_untouched hf)
  have hbs2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) :=
    readIntField?_of_readVal_i64_fb (fd := ⟨"block_start", 152, .int .i64, 8, 8⟩) hok rfl rfl hrd
      (by omega) (by omega)
  have hrv2 : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off h1 h2 ty => hbm.readVal_nat_unchanged hsb1 (by omega) (fun j _ hP => by omega)
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbm.blkRel sblk1 hsb1
  have hst2 : HeapRwBlock m2 dw.stBid 5968 8 :=
    ⟨s2, hs2, hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.1.trans hrw1, by rw [hmeta2.1]; exact hsz1,
      by rw [hmeta2.2.1]; exact hal1⟩
  have hI1i : ∀ fld, fld ∈ (["level", "last_flush"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    unfold readIntField?
    rcases hm with rfl | rfl <;> rw [hint1 _ (by decide)]
  have hinv2 : DeflateStateInvLazy prog.tags gEnv m2 (.ptr sb soff) dw :=
    dbS2_setBlockStartL hinv1b (hbm.otherEq sb hsb'.1) (hbm.otherEq _ (fun e => hnd.1.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.1 e.symm)) (hbm.otherEq _ (fun e => hnd.1.2.2.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf2 hrv2 hss1 hbs2
      ((hI1i _ (by simp)).trans hlvl4) hlvl40 ⟨lf4, (hI1i _ (by simp)).trans hlf4a, hlf4ne⟩
  refine ⟨hinv2.1.2.2.2.2.2.2.2.1, fun rv m8 os3 hfp => ?_⟩
  -- after `flush_pending`
  have hfp' := hfp
  rcases hfp' with ⟨⟨⟨hrv0, hos3, hlib3, strmP3, sb3, soff3, dw3, nO2, nO3, aO2, aO3, pd2, pd3, bv2, bv3, hargs3,
    hstrm3, hinv3a, hinv3b, hacc3, hzs3, hint3, r_no2, r_ao2, r_no3, r_ao3, r_pd2, r_pd3, r_bv2, r_bv3, hbvf, _,
    hrest⟩, _⟩, _⟩
  subst hrv0 os3
  have e3 : strmP3 = .ptr sb soff := (List.cons.inj hargs3).1.symm
  subst e3
  simp only [Val.ptr.injEq] at hstrm3
  obtain ⟨e31, e32⟩ := hstrm3
  subst sb3 soff3
  have ed3 : dw.stBid = dw3.stBid := by
    have h1 := hinv2.1.2.2.1; have h2 := hinv3a.1.2.2.1
    rw [h1] at h2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at h2; exact h2
  obtain ⟨hdw3, _⟩ := DeflateStateInvCoreLazy.witness_eq' hinv2.1 hinv3a.1 ed3
  subst hdw3
  dsimp only at hrest
  obtain ⟨_, _, _, hlen0, hlenpos, _, hfp3, _, _⟩ := hrest
  have h84 : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method", "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart", "block_start", "lookahead", "match_available", "match_length", "prev_length", "match_start", "prev_match", "insert", "slid", "high_water", "pending_out", "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end", "strm", "head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"] : List String) → fld ≠ "block_start" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => (hint3 fld h3).trans ((hrf2 fld h2).trans (hint1 fld h1))
  have h84n : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method", "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart", "block_start", "lookahead", "match_available", "match_length", "prev_length", "match_start", "prev_match", "insert", "slid", "high_water", "pending_out", "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end", "strm", "head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"] : List String) → fld ≠ "block_start" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => by unfold readNatField?; rw [h84 fld h1 h2 h3]
  have h84i : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method", "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart", "block_start", "lookahead", "match_available", "match_length", "prev_length", "match_start", "prev_match", "insert", "slid", "high_water", "pending_out", "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end", "strm", "head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"] : List String) → fld ≠ "block_start" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => by unfold readIntField?; rw [h84 fld h1 h2 h3]
  have hss8 : readNatField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS :=
    (h84n "strstart" (by decide) (by decide) (by decide)).trans hss4
  have hlk8 : readNatField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lkS :=
    (h84n "lookahead" (by decide) (by decide) (by decide)).trans hlk4
  obtain ⟨sblk8, hsb8, hk8, hrw8, hsz8, hal8⟩ := hinv3b.1.2.1
  have hba8 : sblk8.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb8 (DeflateStateInvCoreLazy.to_structAt_empty h hinv3b.1).toTypedCell
  refine ⟨⟨sblk8, hsb8, hrw8, hsz8, hba8⟩, (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hss8).2,
    (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hlk8).2, hlk1, hlk32, fun m7 hbm7 hrd172 hrd180 => ?_⟩
  -- after `strstart++; lookahead--`
  have hrf7 : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm7.readField?_unchanged hok hcs hsb8 (dbS2_inc_untouched hf)
  have hn7 : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf7 fld hf]
  have hi7 : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf7 fld hf]
  have hws16 : wsize ≤ 32768 := by omega
  have hss7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 1) :=
    dbS2h_u32 hok (by deflate_schema_field_tac) hrd172 (by omega)
  have hlk7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (lkS - 1) :=
    dbS2h_u32 hok (by deflate_schema_field_tac) hrd180 (by omega)
  obtain ⟨s7, hs7, hm7, _⟩ := hbm7.blkRel sblk8 hsb8
  have hst7 : HeapRwBlock m7 dw.stBid 5968 8 :=
    ⟨s7, hs7, hm7.2.2.2.1.trans hk8, hm7.2.2.1.trans hrw8, by rw [hm7.1]; exact hsz8,
      by rw [hm7.2.1]; exact hal8⟩
  have hrv7 : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m8 dw.stBid (Int64.ofNat off) ty :=
    fun off h1 h2 ty => hbm7.readVal_nat_unchanged hsb8 (by omega) (fun j _ hP => by omega)
  have hma8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 :=
    (h84i "match_available" (by decide) (by decide) (by decide)).trans hma4
  have hml8 : readNatField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml6 :=
    (h84n "match_length" (by decide) (by decide) (by decide)).trans hml4
  have hlvl8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "level" = some lvl4 :=
    (h84i "level" (by decide) (by decide) (by decide)).trans hlvl4
  have hlf8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf4 :=
    (h84i "last_flush" (by decide) (by decide) (by decide)).trans hlf4a
  have hbs8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) := by
    unfold readIntField? at hbs2 ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2
  have hsn8 : readNatField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    unfold readNatField? at hsn1 ⊢
    rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
  -- the stream's output pointer at `m2` is the loop head's
  have hsb21 : m2.blocks sb = m1.blocks sb := hbm.otherEq sb hsb'.1
  have r_noM : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO2 := by
    rw [← readField?_congr_block _ hsb4, ← hzs1 "next_out" (by simp), ← readField?_congr_block _ hsb21]; exact r_no2
  have r_aoM : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO2 := by
    unfold readNatField? at r_ao2 ⊢
    rw [← readField?_congr_block _ hsb4, ← hzs1 "avail_out" (by simp), ← readField?_congr_block _ hsb21]; exact r_ao2
  -- the head and prev blocks are untouched by the flush
  have hHP : ∀ b, (b = dw.headBid ∨ b = dw.prevBid) → m8.blocks b = m4.blocks b := by
    intro b hb
    have hmem : b ∈ dw.ownedList := by rcases hb with rfl | rfl <;> simp [DeflateWitness.ownedList]
    obtain ⟨blk, hblk, _, _⟩ := hinv4.1.owned_heap b hmem
    have hne_sb : b ≠ sb := fun e => hsb (e ▸ hmem)
    have hne_st : b ≠ dw.stBid := by
      rcases hb with rfl | rfl
      · exact fun e => hnd.1.2.2.1 e.symm
      · exact fun e => hnd.1.2.1 e.symm
    have hne_pb : b ≠ dw.pbufBid := by
      rcases hb with rfl | rfl
      · exact hnd.2.2.2.1
      · exact hnd.2.2.1.2
    have e1 : m1.blocks b = m4.blocks b := hfp1.1 b (by rw [hblk]; rfl) (by
      rintro (h' | h' | h')
      · exact hne_sb h'
      · exact hne_st h'
      · exact hne_pb h')
    have e2 : m2.blocks b = m1.blocks b := hbm.otherEq b hne_st
    have e3 : m8.blocks b = m2.blocks b := hfp3.1 b (by rw [e2, e1, hblk]; rfl) (by
      rintro (h' | h' | ⟨_, h'⟩ | ⟨hl, h'⟩)
      · exact hne_sb h'
      · exact hne_st h'
      · exact hne_pb h'
      · rcases hdisjM _ _ r_noM r_aoM with h0 | ⟨_, hd⟩
        · omega
        · exact hd b h' (Or.inl hmem))
    exact e3.trans (e2.trans e1)
  -- the full invariant at `m7`
  have hinv7 : DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw :=
    dbS2_incEmit hinv3b (hbm7.otherEq sb hsb'.1) (hbm7.otherEq _ (fun e => hnd.1.1 e.symm))
      (hbm7.otherEq _ (fun e => hnd.1.2.1 e.symm)) (hbm7.otherEq _ (fun e => hnd.1.2.2.1 e.symm))
      (hbm7.otherEq _ (fun e => hnd.1.2.2.2 e.symm)) hst7 hrf7 hrv7 hss8 hss7 hlk8 hlk7 hlk1
      (fun bks hb => by
        rw [hbs8] at hb; cases (Option.some.inj hb); push_cast; omega)
      (fun ma ml' ms'' ws hma' hml' hms'' hws' hc => by
        have e1 := Option.some.inj (hml8.symm.trans hml')
        have e2 := Option.some.inj (((h84n "match_start" (by decide) (by decide) (by decide)).trans hms4).symm.trans hms'')
        subst e1 e2
        exact hdist ws ((h84n "w_size" (by decide) (by decide) (by decide)).symm.trans hws') hc.2)
      (fun hs ws hhs hws => (hvpc4 hs ws ((h84n "hash_size" (by decide) (by decide) (by decide)).symm.trans hhs)
        ((h84n "w_size" (by decide) (by decide) (by decide)).symm.trans hws)).congr_blocks
          (hHP _ (Or.inl rfl)) (hHP _ (Or.inr rfl)))
      (fun ml' h1 h3 => by have e := Option.some.inj (hml8.symm.trans h1); subst e; exact hml6look h3)
      hma8 hlvl8 hlvl40 ⟨lf4, hlf8, hlf4ne⟩
  -- the step from the loop head
  have heff12 := hbm.to_localEffect (os := s0.os) hsb1
  have hinv2' : ∀ dw' : DeflateWitness, dw'.stBid = dw.stBid →
      DeflateStateInvLazy prog.tags gEnv m1 (.ptr sb soff) dw' → DeflateStateInvLazy prog.tags gEnv m2 (.ptr sb soff) dw' :=
    fun dw' he h' => by
      obtain ⟨e, _⟩ := DeflateStateInvCoreLazy.witness_eq' hinv1b.1 h'.1 he.symm
      subst e; exact hinv2
  have hsl := dbS2_flushStepL hFPL hstrm4 hsn4' (by omega) hp heff12 hrf2 hinv2' hfp
  have hma7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 :=
    (hi7 "match_available" (by decide)).trans hma8
  have hlvl7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "level" = some lvl4 :=
    (hi7 "level" (by decide)).trans hlvl8
  have hmaN7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 :=
    readNatField?_of_readIntField?_nonneg hma7 (by decide)
  have hlz4 : (lvl4 == 0) = false := beq_false_of_ne (by omega)
  have hlzM : (lvlM == 0) = false := beq_false_of_ne (by omega)
  have hstep : DeflateBlockStep prog gEnv m0 os0 m s0.os [.ptr dw.stBid 0, .int .i32 flush] m7 :=
    dbS2_stepComp hinvM hinv4 hinv7 hsb hsb4 heff4
      (fun fld hm => hF4 fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hsl
      (fun fld hm => (hzs3 fld (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h' | h' <;> simp [h'])).trans
        ((readField?_congr_block _ hsb21).trans (hzs1 fld (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h' | h' <;> simp [h']))))
      hbm7 (fun fld hm => hrf7 fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hdisjM hErr
      (fun aI => by
        unfold deflateEmitTuple
        simp only [hlk7, hmaN7, hlvl7, hlkM, hmaM, hlvlM, Option.getD_some, hlz4, hlzM, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        omega)
  -- the loop extra and M22 at `m7`
  have hsn7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 :=
    (hn7 "sym_next" (by decide)).trans hsn8
  have hbs7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) :=
    (hi7 "block_start" (by decide)).trans hbs8
  have hlf7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf4 :=
    (hi7 "last_flush" (by decide)).trans hlf8
  have hpl7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "prev_length" = some ml :=
    (hn7 "prev_length" (by decide)).trans ((h84n "prev_length" (by decide) (by decide) (by decide)).trans hpl4)
  have hml7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml6 :=
    (hn7 "match_length" (by decide)).trans hml8
  have hbv7 : ∀ bvx, readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bvx → bvx < 8 := by
    intro bvx hbx
    rw [hi7 "bi_valid" (by decide)] at hbx
    rcases hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvB, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, rB13, _, _, _, _, _, _, _, kB7, kB8, _⟩
    rcases hinv3a.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvA, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, rA13, _, _, _, _, _, _, _, kA7, kA8, _⟩
    have e1 : bvx = bvB := Option.some.inj (hbx.symm.trans rB13)
    have hn3 := readNatField?_of_readIntField?_nonneg rB13 kB7
    have hn2 := readNatField?_of_readIntField?_nonneg rA13 kA7
    have e3 : bv3 = bvB.toNat := Option.some.inj (r_bv3.symm.trans hn3)
    have e2 : bv2 = bvA.toNat := Option.some.inj (r_bv2.symm.trans hn2)
    subst e1
    have hb3 : bv3 < 8 := by
      rw [hbvf]; split
      · omega
      · split <;> omega
    omega
  have hx7 : DeflateBlockLoopExtra prog.tags m7 dw.stBid := by
    rcases hinv7.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, _, _, _, _, se7, _, _, _, _, _, _, _,
      r1, _, _, _, _, _, _, r8, _, _, _, _, _, _, k1, k2, _, k4, _⟩
    refine ⟨⟨lf4, hlf7, hlf4ne⟩, fun sn' se' h1 h2 => ?_, fun ss' bs' sn' se' h1 h2 h3 h4 => ?_, hbv7, ?_⟩
    · rw [hsn7] at h1; rw [r8] at h2
      have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
      subst e1 e2; omega
    · rw [hss7] at h1; rw [hbs7] at h2; rw [hsn7] at h3; rw [r8] at h4
      have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
      have e3 := Option.some.inj h3; have e4 := Option.some.inj h4
      subst e1 e2 e3 e4
      refine ⟨1, hma7, by decide, by decide, ?_⟩
      push_cast
      omega
    · intro sn' ss' bs' ma' pl' st' lf' h1 h2 h3 h4 h5 h6 h7
      rw [hsn7] at h1; rw [hss7] at h2; rw [hbs7] at h3; rw [hma7] at h4; rw [hpl7] at h5; rw [hlf7] at h7
      have e1 := Option.some.inj h1; have e2 := Option.some.inj h2; have e3 := Option.some.inj h3
      have e4 := Option.some.inj h4; have e5 := Option.some.inj h5; have e7 := Option.some.inj h7
      subst e1 e2 e3 e4 e5 e7
      refine ⟨Or.inr rfl, by push_cast; omega, fun h' => absurd rfl h', fun _ => by push_cast; omega,
        fun _ => rfl, fun h' => absurd h' (by decide), fun _ h3' ml' hml' => ?_, ⟨hlf4b, hlf4c⟩⟩
      have e := Option.some.inj (hml7.symm.trans hml')
      subst e
      exact hmlt h3'
  have hM22_7 : dbTF_M22 prog.tags m7 dw.stBid :=
    dbTF_M22.of_fields ((hi7 "level" (by decide)).trans (h84i "level" (by decide) (by decide) (by decide)))
      ((hi7 "strategy" (by decide)).trans (h84i "strategy" (by decide) (by decide) (by decide))) hM22_4
  -- the exit
  have hstrm7 : readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    hinv7.1.2.2.2.2.2.2.2.1
  have hao7 : readNatField? prog.tags m7 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 := by
    unfold readNatField? at r_ao3 ⊢; rw [readField?_congr_block _ (hbm7.otherEq sb hsb'.1)]; exact r_ao3
  have hslk : ∀ dw' : DeflateWitness, dw'.stBid = dw.stBid → dbN1_RestSlackO prog.tags m7 dw' :=
    fun dw' he => dbD1_slack_of_extra hx7 he hlvl7 hlvl40
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  have hXs : (r'.set "bflush" (.int .i32 1) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hs_r'
  obtain ⟨vb, hbf_r'⟩ : ∃ vb, r'.lookup "bflush" = some (vb, .int .i32) :=
    ⟨vb0, (hr' _ (by decide)).trans hbfr⟩
  have hXbf : (r'.set "bflush" (.int .i32 1) (.int .i32)).lookup "bflush" = some (.int .i32 1, .int .i32) :=
    RegEnv.lookup_set_eq _ hbf_r'
  refine ⟨sb, soff, aO3, hstrm7, hao7, fun hpos => ?_, fun hz => ?_⟩
  · have hpre7 := dbS2_slowPre_of (dbS2_pre2L hFPL hstrm4 hsn4' hp heff12 hrf2 hinv2' hfp r_ao3 hpos).1 hinv3b
      hinv7 hbm7 hrf7 hx7 hM22_7
    refine hKN _ ?_ ⟨rfl, hs0.symm, fun x hx => ?_, ⟨_, hXbf⟩, dw.stBid, flush, hl1, hl2, hpre7,
      slowBlockPostComposes_step hcomp hpreM hstep, rfl, ?_, ?_⟩
    · rw [← hmeas]; exact dbS2_meas_lt hs_r hXs hstep hlk hlk7 (by omega)
    · have h2 : x ≠ "bflush" := fun e => hx (by rw [e]; decide)
      have h1 : x ≠ "hash_head" := fun e => hx (by rw [e]; decide)
      rw [RegEnv.lookup_set_ne _ _ _ (Ne.symm h2), hr' x h1, hregs x hx]
    · intro x hx
      simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, _, .undef, hXbf, by rw [hr0]; rfl⟩
      · exact ⟨_, _, .undef, (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hhh, by rw [hr0]; rfl⟩
    · intro sb' soff' dw2 hst2' hinv2''
      obtain ⟨⟨_, sP, fl, lv, ha, hlv, hlv0⟩, _⟩ := hpre7
      obtain ⟨rfl, -⟩ := List.cons.inj ha
      rw [← hst2'] at hlv
      exact ⟨slowLazyExtra_of_inv hinv2'', dbA2_fhb_of_inv hinv2'' hlv (by omega)⟩
  · rw [hz] at hao7
    exact hKR _ _ _ (slowBlockPostComposes_step hcomp hpreM hstep _ _ _
      (dbS2_blockPost_refl0 hstep ⟨sb, soff, hstrm7, hao7⟩ hslk))

/-- `deflate_slow` meets its frozen contract (no remaining hypothesis). -/
noncomputable def dbS2_deflateSlowSpecClosed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  DeflateBlocks.dbS2_deflateSlowSpec2 h userExt (dbS2_c9_holds h) (dbS2_maFlushRest_holds h)

end Zlib.Proof
