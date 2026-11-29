import Zlib.Proof.DeflateBlocksFlushGlue
import Zlib.Proof.DeflateBlocksHuffTailVC

/-!
# `deflate_huff` tail glue (`Zlib.Proof.DeflateBlocksHuffTailGlue`)

`s->insert = 0` is a `DeflateBlockStep` keeping `DeflateFastPre2`; the `sym_next` site of the tail and the
`block_done` return are discharged; the `flush == Z_FINISH` site stays the narrowed `HuffFinishObl`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem insert_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "insert") || decide (f.off + f.sz ≤ 5932) || decide (5936 ≤ f.off)) = true := by
  decide

theorem insert_field_untouched {fld : String} (hnf : fld ≠ "insert") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (5932 ≤ fd.off + j ∧ fd.off + j < 5932 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp insert_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

/-- `s->insert = 0` from a loop-head state. -/
theorem insert0_step_and_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hbm : BlkMut m1 m2 stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4))
    (hrd : Sem.readVal prog.tags m2 stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 0)) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    DeflateFastPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] ∧
    (∀ fld, fld ≠ "insert" → readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld) ∧
    (∀ b, b ≠ stBid → m2.blocks b = m1.blocks b) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrm
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨s0, hs0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hrf : ∀ fld, fld ≠ "insert" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm.readField?_unchanged hok hcs hs0 (insert_field_untouched hf)
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5900 → ∀ (ty : CTy), sizeofTy prog.tags ty ≤ 8 →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off h1 h2 ty hsz => hbm.readVal_nat_unchanged hs0 (by omega) (fun j hj hP => by omega)
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbm.blkRel s0 hs0
  have hst2 : HeapRwBlock m2 dw.stBid 5968 8 :=
    ⟨s2, hs2, hmeta2.2.2.2.1.trans hk0, hmeta2.2.2.1.trans hrw0, by rw [hmeta2.1]; exact hsz0,
      by rw [hmeta2.2.1]; exact hal0⟩
  have hins2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some 0 :=
    readNatField?_of_readVal_u32_bl (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) hok rfl rfl hrd
      (by decide)
  have hunch : ∀ b, b ≠ dw.stBid → m2.blocks b = m1.blocks b := fun b hb => hbm.otherEq b hb
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb hsb'.1
  have hinvM2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw :=
    deflateStateInv_setInsert0 hinv hsb2 (hunch _ (fun e => hnd.1.1 e.symm)) (hunch _ (fun e => hnd.1.2.1 e.symm))
      (hunch _ (fun e => hnd.1.2.2.1 e.symm)) (hunch _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf hrv hins2 hlvl hlvl0
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := hbm.libGlobalsOk hs0 hk0 hlib
  have heff' : LocalEffect m1 m2 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
    hbm.to_localEffect hs0
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ≠ "insert" →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "insert" →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hS : ∀ b, b = dw.stBid → (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b h; subst h; simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff' (allowed := fun b => b = dw.stBid)
    (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id)
  have hfpS' : FramePreserved m1 m2 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfpS.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfpS.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  refine ⟨⟨hlib2, flush, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO, rfl, hinv, hinvM2,
    fun h => h.congr_block hsb2, hzs "msg", r_ni, r_ai, r_no, r_ao,
    (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no, (hzsN _).trans r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), Or.inr ⟨?_, rfl⟩, fun fld hm => hrf fld ?_,
    PreservesOutsideRange.of_blocks_eq hsb2, ?_, localEffect_tighten_gen heff' hfpS'⟩, ?_, hrf, hunch⟩
  · unfold deflateEmitTuple
    simp only [hn "lookahead" (by decide), hn "match_available" (by decide), hi "level" (by decide),
      hn "strstart" (by decide), hi "block_start" (by decide), hn "sym_next" (by decide),
      hi "status" (by decide), hi "wrap" (by decide), hn "pending" (by decide), hi "last_flush" (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨heff'.1, fun b blk hb hk => ?_⟩
    have hnst : b ≠ dw.stBid := by
      rintro rfl; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have := hunch b hnst
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  -- `DeflateFastPre2` at `m2`
  obtain ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩ := hwr
  subst hnOeq
  have hob_n := hdisj ob rfl
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
  have hob2 : m2.blocks ob = m1.blocks ob := hunch ob hob_n.1.1
  have hFP : dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, .ptr ob ooff, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0,
      (hi "match_available" (by decide)).trans hma⟩
    · obtain ⟨st, h1, h2⟩ := hstatus
      exact ⟨st, (hi "status" (by decide)).trans h1, h2⟩
    · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hzsN _).trans ht⟩
    · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hzsN _).trans ht⟩
    · rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
      · exact Or.inl ⟨l, (hi "level" (by decide)).trans hl, hl0⟩
      · exact Or.inr ⟨dt, (hzsI _).trans hdt⟩
    · rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩, hdI, hne⟩
      · exact Or.inl h0
      · subst hpi
        have hib_n := hdI ib rfl
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib hib_n.1.1
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  refine ⟨hFP, dw.stBid, flush, rfl, ?_⟩
  obtain ⟨⟨lf, hlf, hlf2⟩, hx2, hx3, hx4, hx5⟩ := hx
  refine ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
    fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv (by rw [hi "bi_valid" (by decide)] at hb; exact hb),
    dbA2_LoopX.of_fields (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hx5⟩
  · rw [hn "sym_next" (by decide)] at h1; rw [hn "sym_end" (by decide)] at h2
    exact hx2 sn' se' h1 h2
  · rw [hn "strstart" (by decide)] at h1; rw [hi "block_start" (by decide)] at h2
    rw [hn "sym_next" (by decide)] at h3; rw [hn "sym_end" (by decide)] at h4
    obtain ⟨ma, hm, hm0, hm1, hI⟩ := hx3 ss' bs sn' se' h1 h2 h3 h4
    exact ⟨ma, (hi "match_available" (by decide)).trans hm, hm0, hm1, hI⟩

/-- `return block_done` from a loop-head-like state with nothing buffered. -/
theorem blockPost_done_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hsn : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0)
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some 0)
    (hai : ∀ sb soff, readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0)
    (hfl : flush.toInt ≠ 0)
    (hslkX : ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m dw)
    (hf4 : flush.toInt ≠ 4) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] (.int .u32 1) m os := by
  refine ⟨?_, fun _ sp fl ha => ⟨fun _ => by
    have e := eq_of_heq (Val.int.inj (List.cons.inj (List.cons.inj ha).2).1).2
    rw [← e]; exact hf4, fun hne => absurd rfl hne⟩⟩
  rcases hp with ⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      _, hinv, _, _, _, _, hpo, hpend, _, _, _, _, r_ni, r_ai, r_no, r_ao, _⟩, sP2, fl2, lvl, hargs2, hlvl,
      hlvl0, hma⟩
  subst hsp hstrm
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have ea : aI = 0 := Option.some.inj (r_ai.symm.trans (hai sb soff hinv.1.2.2.2.2.2.2.2.1))
  subst ea
  have hmav : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 :=
    readNatField?_of_readIntField?_nonneg hma (by omega)
  exact deflateBlockPost_refl hlib hinv r_ni r_ai r_no r_ao hlk hmav hpend (by decide) (hslk := hslkX dw rfl)
    (fun _ => ⟨rfl, hpo, hsn, fun hl => absurd (Option.some.inj (hlvl.symm.trans hl)) (by omega), rfl, rfl, rfl⟩)
    (fun _ => hfl) (fun h => absurd h (by decide)) (fun h => by rcases h with h | h <;> exact absurd h (by decide))
    (fun h => absurd h (by decide))

theorem step_availIn_zero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hstep : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hai : ∀ sb soff, readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0) :
    ∀ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 := by
  rcases hstep with ⟨_, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, s_ai, _, _, _, s_ai1, _, _, haI, -⟩
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e1; exact e1.symm
  subst e
  intro sb' soff' h'
  have es := hinv1.1.2.2.2.2.2.2.2.1.symm.trans h'
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have e0 : aI = 0 := Option.some.inj (s_ai.symm.trans (hai _ _ hinv0.1.2.2.2.2.2.2.2.1))
  have e1 : aI' = 0 := by omega
  rw [s_ai1, e1]

/-- Narrowed obligation for the `flush == Z_FINISH` tail site (`FLUSH_BLOCK(s, 1)`; `sym_next` may be 0
here, so the flush is not a `DeflateBlockStep`). -/
def HuffFinishObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    (∀ x, x ≠ "bflush" → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem huffTailGlue_of_finish {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hF : HuffFinishObl prog gEnv m0 os0) :
    HuffTailGlue prog gEnv m0 os0 := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  intro s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  obtain ⟨hos, _, hregs, stBid', flush', sb, soff, hl1', hl2', hpre2, hcomp, hlk0, hstrm0, hai0, hfl0⟩ := hbrk
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpre2 hcomp hlk0 hstrm0 hai0
  subst hos
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _, _, _, _, _, _,
    hsbq, _⟩, _⟩, _⟩ := hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have es0 := hstrm0.symm.trans hinvq.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es0
  obtain ⟨rfl, rfl⟩ := es0
  have hsbne : sb ≠ dwq.stBid := by
    intro e; subst e; exact hsbq (by simp [DeflateWitness.ownedList])
  obtain ⟨sblk, hsb, hk0, hrw, hsz, _⟩ := hinvq.1.2.1
  have hba : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb (DeflateStateInvCore.to_structAt_empty h hinvq.1).toTypedCell
  refine ⟨sblk, hsb, hrw, hsz, hba, fun m' hbm hrd => ?_⟩
  obtain ⟨hstep1, hpre2', hrf', hun'⟩ := insert0_step_and_pre2 h hpre2 hbm hrd
  have hcomp' := blockPostComposes_step hcomp hpre2 hstep1
  have hlk' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
    unfold readNatField? at hlk0 ⊢; rw [hrf' _ (by decide)]; exact hlk0
  have hai' : ∀ sb' soff', readField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags m' (.ptr sb' soff') "z_stream_s" "avail_in" = some 0 := by
    intro sb' soff' h'
    have e := ((hrf' "strm" (by decide)).symm.trans h').symm.trans hstrm0
    simp only [Option.some.injEq, Val.ptr.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [readNatField?_congr_block _ (hun' sb' hsbne)]; exact hai0
  have hfl0' : flush.toInt ≠ 0 := hfl0
  refine ⟨fun hf4 K' hKn hKr => hF s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2' hcomp' hlk' hai' hf4 K'
    hKn hKr, fun hf4 => ?_⟩
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsn' : readNatField? prog.tags m' (.ptr dwq.stBid 0) "internal_state" "sym_next" = some snS := by
    unfold readNatField? at rsn ⊢; rw [hrf' _ (by decide)]; exact rsn
  refine ⟨snS, hsn', fun hsn0 K' hKn hKr => ?_, fun hz => ?_⟩
  · have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
    have hpre2'' := hpre2'
    obtain ⟨_, stB, fl, hargsX, hx⟩ := hpre2''
    have eB : stB = dwq.stBid := by
      have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
    subst eB
    refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
      (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hpre2'.1 hsn' (by omega) ⟨hx.1, hx.2.2.2.2⟩
      (fun m3 hstep hpre3 hlk hsn3 => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
      (fun _ _ _ hl => absurd hl (by decide))
    · exact hKn m3 s0.os (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre3) hpre3.1 hsn3 (hlk.trans hlk') (step_availIn_zero hstep hai') hfl0' hf4)))
    · exact hKr _ _ _ (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))))
  · subst hz
    exact hcomp' _ _ _ (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre2') hpre2'.1 hsn' hlk' hai' hfl0' hf4)

/-- `return finish_done` after a step that emptied `pending` and `sym_next` (and kept `lookahead = 0`,
`avail_in = 0`). -/
theorem blockPost_finish_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hstep : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hpd : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some 0)
    (hpo : readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_out" =
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_buf")
    (hsn : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0)
    (hlk : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" = some 0)
    (hmav : readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : ∃ l, readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "level" = some l ∧ 0 < l)
    (hai : ∀ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0)
    (hbs : readIntField? prog.tags m3 (.ptr stBid 0) "internal_state" "block_start" =
      (readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "strstart").map Nat.cast)
    (hf4 : flush.toInt = 4)
    (hslkX : ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] (.int .u32 3) m3 os := by
  refine ⟨?_, dbN2_X_of_fin (by decide) (fun _ => ⟨readNatField?_of_readIntField?_nonneg hmav (by omega),
    hsn, hbs⟩)⟩
  rcases hstep with ⟨hlib3, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, _, _, _, s_ni1, s_ai1, s_no1, s_ao1, -⟩
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  have ea : aI' = 0 := Option.some.inj (s_ai1.symm.trans (hai sb soff hinv1.1.2.2.2.2.2.2.2.1))
  subst ea
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb, _⟩ := hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmavN : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 :=
    readNatField?_of_readIntField?_nonneg hmav (by omega)
  obtain ⟨l, hl, hl0⟩ := hlvl
  exact deflateBlockPost_refl hlib3 hinv1 s_ni1 s_ai1 s_no1 s_ao1 hlk hmavN hpd (by decide) (hslk := hslkX dw rfl)
    (fun _ => ⟨rfl, hpo.trans rpb, hsn, fun hl' => absurd (Option.some.inj (hl.symm.trans hl')) (by omega),
      rfl, rfl, rfl⟩)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => hf4)
    (fun h => absurd h (by decide))

/-- Remaining narrowed obligation: the `flush == Z_FINISH` site when nothing is buffered
(`sym_next = 0`), where `FLUSH_BLOCK(s, 1)` is not a `DeflateBlockStep`. -/
def HuffFinishEmptyObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    (∀ x, x ≠ "bflush" → r.lookup x = s0.regs.lookup x) →
    DeflateFastPre2 prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] m' →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some 0 →
    (∀ sb soff, readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
    valIntNum .i32 flush = 4 → ∀ K' : ContPost,
      (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
      (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
        rv m3 os3 → K'.onReturn rv m3 os3) →
      FlushBlockObl prog gEnv m0 os0 K' r m' s0.os stBid 1

theorem huffFinishObl_of_empty {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hE : HuffFinishEmptyObl prog gEnv m0 os0) :
    HuffFinishObl prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hf4 K' hKn hKr
  have hpre2c := hpre2
  obtain ⟨⟨⟨_, _, _, _, sbq, soffq, dwq, _, _, _, _, hargsq, hspq, hstrmq, _, _, _, hinvq, _⟩, _⟩, stB, fl, hargsX, hx⟩ :=
    hpre2c
  subst hspq hstrmq
  have edw : stBid = dwq.stBid := by
    have := (List.cons.inj hargsq).1; injection this
  subst edw
  have eB : stB = dwq.stBid := by
    have := (List.cons.inj hargsX).1; injection this with e; exact e.symm
  subst eB
  obtain ⟨_, _, _, _, snS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsn, _⟩ := hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hz : snS = 0
  · subst hz
    exact hE s0 r m' dwq.stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai rsn hf4 K' hKn hKr
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine dbN2_flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn (by omega) ⟨hx.1, hx.2.2.2.2⟩
    (fun m3 hstep hpre3 hlk3 hsn3 hfin3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hsl hfinR => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl hfin3 => ?_)
  · have hsl := dbD1_slack_of_pre2 hpre3
    obtain ⟨⟨⟨_, _, _, _, _, _, dw3, _, _, _, _, hargs3, hsp3, _, _, _, _, hinv3, _, _, _, _, hpo3, hpd3, _⟩, _,
      _, lv3, hargs3', hlv3, hlv30, hma3⟩, _⟩ := hpre3
    subst hsp3
    have e3 : dwq.stBid = dw3.stBid := by
      have := (List.cons.inj hargs3).1; injection this
    have ep3 : (Val.ptr dwq.stBid 0) = _ := (List.cons.inj hargs3').1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← e3] at hpo3 hpd3 rpb3
    rw [← ep3] at hlv3 hma3
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zero hstep hai) hfin3.2.2 hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hfinR))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zero hstep hai) hfin3.2.2 hf4')))

/-- `deflate_huff` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs and the single
narrowed `HuffFinishEmptyObl` (the `Z_FINISH` tail flush with an empty symbol buffer). -/
noncomputable def deflateHuffSpec_closed4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (hE : HuffFinishEmptyObl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateHuffSpec_closed3 h userExt ffw ftfb (huffFlushGlue_holds h)
    (huffTailGlue_of_finish h (huffFinishObl_of_empty h hE))

end Zlib.Proof
