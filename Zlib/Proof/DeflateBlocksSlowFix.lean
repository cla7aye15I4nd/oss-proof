import Zlib.Proof.DeflateBlocksSlowPending
import Zlib.Proof.DeflateBlocksSlowS1

/-!
# `deflate_slow`: the full-buffer pending literal (M16) (`Zlib.Proof.DeflateBlocksSlowFix`)

M16: when the pending tail literal fills `sym_buf` exactly (`sym_next + 3 = sym_end`), the post-literal
state violates `DeflateBlockLoopExtra`'s room clause. The tail adds no further symbol before its
`FLUSH_BLOCK`, so the tail glue only needs `dbA1_FastPreO` plus the `last_flush ≠ -2` clause
(`dbP5_PreW`). The fast tail glue is re-proved over that weaker precondition (`dbP5_*W` copies) and
`SlowPendingFullVCS` follows, modulo `SlowBreakBflush` (M15).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dbK3_m11_of_fhb' {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw) (hf : FastHeadBound tags m dw) :
    dbK3_M11At tags m dw.stBid := by
  obtain ⟨sblk, hsb, hk, _⟩ := hinv.1.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhash, _⟩
  obtain ⟨_, _, _, _, _, hblk, _, _, _, _, _, _, _, _, _, _, _, _, f6, hmb, k1, _⟩ := hhash
  exact ⟨dw.headBid, sblk, hblk, f6, hsb, hk, hmb, k1, hf⟩


/-- The tail precondition without the symbol-room / block-size clauses. -/
def dbP5_PreW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbA1_FastPreO prog gEnv m0 os0 m os args ∧
  ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧
    dbA2_LF prog.tags m stBid ∧
    (∀ dw : DeflateWitness, dw.stBid = stBid →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0 → dbN1_RestSlackO prog.tags m dw)

theorem dbD1_slackW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : dbP5_PreW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hs0 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0) :
    ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m dw := by
  intro dw he
  obtain ⟨_, stB, fl, hargs, _, hcl⟩ := hp
  have e := (List.cons.inj hargs).1
  injection e with e1 _
  subst e1
  exact hcl dw he hs0

def dbP5_HuffBreakW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ fastScratch → s2.regs.lookup x = s0.regs.lookup x) ∧
  ∃ stBid flush sb soff,
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    dbP5_PreW prog gEnv m0 os0 s2.mem s2.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s2.mem ∧
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "lookahead" = some 0 ∧
    readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
    flush.toInt ≠ 0

theorem dbP5_bpc_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mE m m1 : Mem} {osE : OSState} {args : List Val}
    (hc : BlockPostComposes prog gEnv m0 os0 mE osE args m)
    (hp : dbP5_PreW prog gEnv m0 os0 m osE args)
    (hst : DeflateBlockStep prog gEnv m0 os0 m osE args m1) :
    BlockPostComposes prog gEnv m0 os0 mE osE args m1 :=
  fun _ _ _ h => hc _ _ _ (deflateBlockPost_of_step hp.1 hst h)

theorem dbP5_insertMinW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {ss : Nat}
    (hp : dbP5_PreW prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hlk0 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some 0)
    (hM11 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      M11HeadClause prog.tags m1 dw)
    (hbm : BlkMut m1 m2 stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4))
    (hrd : Sem.readVal prog.tags m2 stBid (Int64.ofNat 5932) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (min ss 2)))) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    dbP5_PreW prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] ∧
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
  have hins2 : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some (min ss 2) :=
    readNatField?_of_readVal_u32_bl (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) hok rfl rfl hrd
      (by omega)
  have hM := hM11 sb soff dw rfl hinv
  have hunch : ∀ b, b ≠ dw.stBid → m2.blocks b = m1.blocks b := fun b hb => hbm.otherEq b hb
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb hsb'.1
  have hinvM2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw :=
    deflateStateInv_setInsertMin hinv hsb2 (hunch _ (fun e => hnd.1.1 e.symm)) (hunch _ (fun e => hnd.1.2.1 e.symm))
      (hunch _ (fun e => hnd.1.2.2.1 e.symm)) (hunch _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf hrv hss1 hins2
      (by omega) (fun lk hlk h3 => by rw [hlk0] at hlk; cases hlk; omega)
      (fun hs hhs i hi => by
        obtain ⟨hv, hr, hc⟩ := hM ss 0 hs hss1 hlk0 hhs i hi
        exact ⟨hv, hr, by omega⟩) hlvl hlvl0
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
  -- `dbP5_PreW` at `m2`
  have hwr2 : aO = 0 ∨ Writable m2 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob hob_n.1.1
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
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
  obtain ⟨⟨⟨lf, hlf, hlf2⟩, hlx⟩, hcl⟩ := hx
  refine ⟨hFP, dw.stBid, flush, rfl, ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩,
    dbA2_LoopX.of_fields (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hlx⟩, fun dw' he hs0 => ?_⟩
  have hsl1 := hcl dw' he (by unfold readNatField? at hs0 ⊢; rw [← hrf "sym_next" (by decide)]; exact hs0)
  have hrf' : ∀ fld, fld ∈ restSlackFields →
      readField? prog.tags m2 (.ptr dw'.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw'.stBid 0) "internal_state" fld := by
    intro fld hm
    rw [he]; apply hrf
    intro e; subst e; simp [restSlackFields] at hm
  exact dbN1_RestSlackO.of_fields hrf' hsl1


def dbP5_FastFinishOblW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    (∀ x, x ∉ fastScratch → r.lookup x = s0.regs.lookup x) →
    dbP5_PreW prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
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


def dbP5_FastFinishEmptyOblW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m' : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    (∀ x, x ∉ fastScratch → r.lookup x = s0.regs.lookup x) →
    dbP5_PreW prog gEnv m0 os0 m' s0.os [.ptr stBid 0, .int .i32 flush] →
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

theorem dbP5_fastFinishObl_of_emptyW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hE : dbP5_FastFinishEmptyOblW prog gEnv m0 os0) :
    dbP5_FastFinishOblW prog gEnv m0 os0 := by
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
  refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn (by omega) hx.1
    (fun m3 hstep hpre3 hlk3 hsn3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hlkE hsl => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl => ?_)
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
        (step_availIn_zero hstep hai) hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hlkE.trans hlk))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_step hpre2.1 hstep
      (blockPost_finish_of_step (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zero hstep hai) hf4')))


theorem dbP5_fastFinishEmptyObl_holdsW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    dbP5_FastFinishEmptyOblW prog gEnv m0 os0 := by
  intro s0 r m' stBid flush hl1 hl2 hr0 hs0 hregs hpre2 hcomp hlk hai hsn0 hf4 K' hKn hKr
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
  have hf4' : flush.toInt = 4 := hf4
  have hs_r : r.lookup "s" = some (.ptr dwq.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  obtain ⟨_, sP, fP, lvP, hargsP, hlvP, hlvP0, hmaP⟩ := hpre2.1
  have eP : sP = .ptr dwq.stBid 0 := (List.cons.inj hargsP).1.symm
  subst eP
  refine flushBlockObl_of_fastPreW h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inr rfl) hpre2.1 rsn hx.1
    (fun m3 hstep hpre3 hlk3 hsn3 => ?_) (fun _ _ _ hl => absurd hl (by decide)) (fun m3 hstep hao _ hlkE hsl => ?_)
    (fun m3 hstep hao _ hpd hpo hsn3 hflds hsl => ?_)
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
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd3 (hpo3.trans rpb3.symm) hsn3 (hlk3.trans hlk) hma3 ⟨lv3, hlv3, hlv30⟩
        (step_availIn_zeroW hstep hai) hf4')))
  · exact hKr _ _ _ (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inl rfl)
      (blockPost_refl_of_stepW (hslkX := hsl) hstep hao (Or.inr (by decide)) (fun _ => hf4') (fun _ => hlkE.trans hlk))))
  · have hmav3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "match_available" = some 0 := by
      unfold readIntField? at hmaP ⊢; rw [hflds _ (by simp)]; exact hmaP
    have hlv3 : readIntField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "level" = some lvP := by
      unfold readIntField? at hlvP ⊢; rw [hflds _ (by simp)]; exact hlvP
    have hlk3 : readNatField? prog.tags m3 (.ptr dwq.stBid 0) "internal_state" "lookahead" = some 0 := by
      unfold readNatField? at hlk ⊢; rw [hflds _ (by simp)]; exact hlk
    exact hKn m3 s0.os (hcomp _ _ _ (deflateBlockPost_of_stepW hpre2.1 hstep (Or.inr rfl)
      (blockPost_finish_of_stepW (hslkX := hsl) hstep hpd hpo hsn3 hlk3 hmav3 ⟨lvP, hlv3, hlvP0⟩
        (step_availIn_zeroW hstep hai) hf4')))





def dbP5_FastTailGlueW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = fastRegs0S stBid flush → s0.stack = [] →
    dbP5_HuffBreakW prog gEnv m0 os0 s0 { regs := r, stack := [], mem := m, os := os } →
    (∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      M11HeadClause prog.tags m dw) →
    ∃ sblk ss, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧ ss < 2 ^ 32 ∧
    ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (min ss 2))) →
      (valIntNum .i32 flush = 4 → ∀ K' : ContPost,
        (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
        (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          rv m3 os3 → K'.onReturn rv m3 os3) →
        FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 1) ∧
      (valIntNum .i32 flush ≠ 4 → ∃ sn, readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧
        (sn ≠ 0 → ∀ K' : ContPost,
          (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            (.int .u32 1) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
          (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            rv m3 os3 → K'.onReturn rv m3 os3) →
          FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 0) ∧
        (sn = 0 → dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 1) m' os))

theorem dbP5_fastTailGlue_of_finishW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hF : dbP5_FastFinishOblW prog gEnv m0 os0) :
    dbP5_FastTailGlueW prog gEnv m0 os0 := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  intro s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk hM'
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
  rcases hinvq.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q5, _⟩
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema (internalStateLayoutOK_of_init h) rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  refine ⟨sblk, ssS, hsb, hrw, hsz, hba, q5, hss32, fun m' hbm hrd => ?_⟩
  obtain ⟨hstep1, hpre2', hrf', hun'⟩ := dbP5_insertMinW h hpre2 q5 hlk0 hM' hbm hrd
  have hcomp' := dbP5_bpc_step hcomp hpre2 hstep1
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
      (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hpre2'.1 hsn' (by omega) hx.1
      (fun m3 hstep hpre3 hlk hsn3 => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
      (fun _ _ _ hl => absurd hl (by decide))
    · exact hKn m3 s0.os (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_done_refl (hslkX := dbD1_slack_of_pre2 hpre3) hpre3.1 hsn3.1 (hlk.trans hlk') (step_availIn_zero hstep hai') hfl0' hf4)))
    · exact hKr _ _ _ (hcomp' _ _ _ (deflateBlockPost_of_step hpre2'.1 hstep
        (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)))))
  · subst hz
    exact hcomp' _ _ _ (blockPost_done_refl (hslkX := dbD1_slackW hpre2' hsn') hpre2'.1 hsn' hlk' hai' hfl0' hf4)


theorem dbP5_fastTailVCW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hG : dbP5_FastTailGlueW prog gEnv m0 os0)
    (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hl2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
    (hr0 : s0.regs = fastRegs0S stBid flush) (hs0 : s0.stack = [])
    (hbrk : dbP5_HuffBreakW prog gEnv m0 os0 s0 s2)
    (hM11 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv s2.mem (.ptr sb soff) dw →
      M11HeadClause prog.tags s2.mem dw)
    (hR : ∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (fastTailS prog gEnv m0 os0 insInv insMeas) := by
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, ssq, hsb, hrw, hsz, hal, hssq, hss32, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk hM11
  have hok0 := internalStateLayoutOK_of_init h
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok0 rfl (by deflate_schema_field_tac) rfl hssq
  rw [show fastTailS prog gEnv m0 os0 insInv insMeas =
      fastTail0S prog gEnv m0 os0 insInv insMeas :: huffTailRest prog gEnv m0 os0 from rfl,
    huffTailRest_shapeF, vcStmtListGen_cons_mk, fastTail0_shape, vcStmtGen_expr_mk]
  refine vc_insertMin h hs_r r_ss hss32 hsb hrw hsz hal (fun m' hbm hrd => ?_)
  obtain ⟨hfin, hnfin⟩ := hk m' hbm hrd
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [i32_rt_bl]
  by_cases hf4 : valIntNum .i32 flush = 4
  · rw [cmpOrd_eq_true (by rw [hf4]; decide)]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine flushBlock_vc h (hfin hf4 _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hn_fd rfl (by decide)
      enumConst_finish_done ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact hR _ _ _ hp
  · rw [cmpOrd_eq_false (by rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4) = 4 from by decide]; exact hf4)]
    refine vcBranch_zero_fb ?_
    obtain ⟨sn, hsn, hsn1, hsn0⟩ := hnfin hf4
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hsn
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hsn_rf ?_
    by_cases hz : sn = 0
    · subst hz
      unfold vcBranch vcTruthy
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hn_bd rfl (by decide)
        enumConst_block_done ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact hR _ _ _ (hsn0 rfl)
    · unfold vcBranch vcTruthy
      refine ⟨fun _ => ?_, fun hc => False.elim (hc ?_)⟩
      · refine flushBlock_vc h (hsn1 hz _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
        try dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hn_bd rfl (by decide)
          enumConst_block_done ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR _ _ _ hp
      · intro hc0
        apply hz
        have := congrArg BitVec.toNat hc0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn32] at this
        omega



theorem dbP5_slowPendingFull_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    : SlowPendingFullVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush snF hl1 hl2 hr0 hs0 hbrk hma1 hsnF hseF hR
  have hA2pl := hA2 s0 s2 hbrk stBid hl1 hma1
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨vbf, hbf⟩ := hB s0 s2 hbrk
  obtain ⟨r, stk, m, os⟩ := s2
  have hbrk' := hbrk
  obtain ⟨hos, hstk, hregs, stBid', flush', sbS, soffS, hl1', hl2', hpre, hcomp, hlk0, hstrm0, hai0, hfl0, hext, _⟩ :=
    hbrk'
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hstk hregs hpre hcomp hlk0 hstrm0 hai0 hext hbf hma1 hsnF hseF
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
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
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, c8, _⟩
  have e7 : lkS = 0 := Option.some.inj (q7.symm.trans hlk0)
  subst e7
  have ema : maS = 1 := Option.some.inj (q4.symm.trans hma1)
  have hss1 : 1 ≤ ssS := c8 ema
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hfullE : seS = snS + 3 := by
    have e1 := Option.some.inj (r7.symm.trans hsnF); have e2 := Option.some.inj (r8.symm.trans hseF); omega
  -- `match_length ≤ 2` (`3 ≤ ml → ml ≤ lookahead + 1 = 1`)
  have hml2 : mlS ≤ 2 := by
    rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, insS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q13, _⟩
    have hm3 := (hmatch mlS maS 0 level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
    rcases Nat.lt_or_ge 2 mlS with hc | hc
    · have := (hm3 (by omega)).2
      omega
    · exact hc
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hma_rf := st_rf_i32_of_rif (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) hok rfl
    (by deflate_schema_field_tac) rfl hma1
  -- `if (s->match_available)`: true
  rw [show slowTailS prog gEnv m0 os0 insInv insMeas =
      slowTail0S prog gEnv m0 os0 insInv insMeas :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
        fastTailRestS prog gEnv m0 os0 insInv insMeas from rfl,
    vcStmtListGen_cons_mk, slowTail0_shape, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hma_rf ?_
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  rw [slowTail0T_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine slow_tally_vc h hs_r hinv r7 r8 hroom q5 q7 hss1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    htbm.readField?1_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  first | rw [hex] | (dsimp only; rw [hex])
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- `s->match_available = 0`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sblk0 hsb0
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_ma0 hs_rB (fl_state_bl h (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) rfl)
    hs4 (hm4.2.2.1.trans hrw0) (by rw [hm4.1]; exact hsz0) (by rw [hm4.2.2.2.2]; exact hba0)
    (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  -- leave both blocks
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy K
    (SymState.exitBlock { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os }
      r.length 0) (fastTail0S prog gEnv m0 os0 insInv insMeas :: fastTailRestS prog gEnv m0 os0 insInv insMeas)
  rw [SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  -- frames `m → m4 → m5`
  have Tt := htbm.trans (TwoBlkMut.of_blkMut1 hne hbm5)
  have hpb0m : m.blocks dw.pbufBid = some pblk0 := hpb0
  have hlb_m := hlb
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => htbm.readField?1_unchanged hok hcs hsb0
      (fun fd hmem hname j hj hP => huffEmit_field_untouched hcc573 hnf fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hml4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_length" = some mlS := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 160) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (0 - 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 180) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hss4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 172) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => htbm.readVal1_nat_unchanged hsb0 hlt (fun j hj hP => hd j hj (by
      unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨p4, hp4, hmp4, hbp4⟩ := htbm.blk2Rel pblk0 hpb0m
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p4 hp4
  have hfreq4' : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m4 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn4n ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp4
      (fun j hj => hbp4 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq4', bv16_ofNat_succ]
  have hst4 : HeapRwBlock m4 dw.stBid 5968 8 :=
    ⟨s4, hs4, hm4.2.2.2.1.trans hk0, hm4.2.2.1.trans hrw0, by rw [hm4.1]; exact hsz0, by rw [hm4.2.1]; exact hal0⟩
  have hsb4 : m4.blocks sb = m.blocks sb := htbm.otherEq sb hsb'.1 hsb'.2.2.2.2
  have hcore : DeflateStateInvCore prog.tags gEnv m4 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitK (k := 0) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb4
      (htbm.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2) (htbm.otherEq _ (Ne.symm hnd.1.2.1) hnd.2.2.1.2)
      (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) hst4 hrfE q2 hml4 hml2 q7 hlk4 q5 hss4 r7 hsn4n r8 hroom
      (Nat.zero_le _)
      (fun bks hb => by obtain ⟨_, _, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc256
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      ⟨_, hfreq4'⟩ hsym2
    rw [hpb0m, Option.some.injEq] at hp; subst hp
    refine ⟨p4, hp4, hmp4.2.2.2.1, hmp4.2.2.1, hmp4.1, hmp4.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp4 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ⟨hcore, deflateStateRestExtra_tally0 hinv.2 hrfE (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
      q2 hml4 q7 (by simpa using hlk4) q5 (by simpa using hss4) hlvl hlvl0 hx.1⟩
  -- `match_available = 0`
  have hrf45 : ∀ fld, fld ≠ "match_available" →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm5.readField?_unchanged hok hcs hs4 (ma_field_untouched hf)
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hma5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    have hf : internalStateSchema.field? "match_available" = some ⟨"match_available", 168, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
    rw [(StructSchema.field?_mem hf).2] at hfl
    unfold readIntField? readField?
    rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
    simp only [bind, Option.bind, i64_ofInt_zero_add_bl]
    rw [hrd5]; rfl
  have hinv5 : DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw :=
    deflateStateInv_setMa0 hinv4 (hbm5.otherEq _ hsb'.1) (hbm5.otherEq _ (Ne.symm hnd.1.1))
      (hbm5.otherEq _ (Ne.symm hnd.1.2.1)) (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)) (hbm5.otherEq _ (Ne.symm hne))
      ⟨s5, hs5, hm5.2.2.2.1.trans (hm4.2.2.2.1.trans hk0), hm5.2.2.1.trans (hm4.2.2.1.trans hrw0),
        by rw [hm5.1, hm4.1]; exact hsz0, by rw [hm5.2.1, hm4.2.1]; exact hal0⟩ hrf45
      (fun off h1 _ ty => hbm5.readVal_nat_unchanged hs4 (by omega) (fun j _ hP => by omega))
      hma5 (fun ml hml => by rw [hml4, Option.some.injEq] at hml; omega)
  -- the step `m → m5` and the fast precondition at `m5`
  have hrfE5 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hrf45 fld (fun e => hf (by rw [e]; decide))).trans (hrfE fld (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h | h <;> simp [h])))
  have hnE5 : ∀ fld, fld ≠ "match_available" →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf45 fld hf]
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5 os := Tt.libGlobalsOk hsb0 hk0 hpb0m hpk0 hlibm
  obtain ⟨hstep, hFP5, _⟩ := emit_step_and_pre2MA (k := 0) hpre hlib5
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact Tt.to_localEffect hsb0 hpb0m)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv5)
    hrfE5 q7 ((hnE5 _ (by decide)).trans hlk4) q5 ((hnE5 _ (by decide)).trans hss4) r7
    ((hnE5 _ (by decide)).trans hsn4n) r8 (Nat.le_refl _) (by decide) hma1 hma5 hA2pl
  have hFP2 : dbP5_PreW prog gEnv m0 os0 m5 os [.ptr dw.stBid 0, .int .i32 flush] := by
    obtain ⟨lf, hlf, hlf2⟩ := hx.1
    refine ⟨hFP5, dw.stBid, flush, rfl, ⟨⟨lf, ?_, hlf2⟩,
      dbA2_loopX_emitMA (k := 0) hx.2.2.2.2 (fun fld hm => hrfE5 fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide)) r7 ((hnE5 _ (by decide)).trans hsn4n) q5
        ((hnE5 _ (by decide)).trans hss4) hma1 hma5 hA2pl hstatusA2⟩, fun dw' _ hs0 => ?_⟩
    · unfold readIntField? at hlf ⊢; rw [hrfE5 _ (by decide)]; exact hlf
    · have := Option.some.inj (hs0.symm.trans ((hnE5 _ (by decide)).trans hsn4n))
      omega
  have hsb5 : m5.blocks sb = m.blocks sb := (hbm5.otherEq _ hsb'.1).trans hsb4
  have hlk5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 :=
    (hnE5 _ (by decide)).trans hlk4
  -- M11 at `m5`: head, `strstart`, `lookahead`, `hash_size` unchanged
  have hM11 : ∀ sb' soff' dw', dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m5 (.ptr sb' soff') dw' →
      M11HeadClause prog.tags m5 dw' := by
    intro sb' soff' dw' hst' hinv'
    have := deflateWitness_eq_of_inv hinv5 hinv' hst'.symm; subst this
    have hhd5 : m5.blocks dw.headBid = m.blocks dw.headBid :=
      (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)).trans (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
    have hFB := (hext sb soff dw rfl hinv).2
    intro ss' look' hs' h1 h2 h3 i hi
    have hss5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS :=
      (hnE5 _ (by decide)).trans (by simpa using hss4)
    have e1 : ss' = ssS := Option.some.inj (h1.symm.trans hss5)
    have e2 : look' = 0 := Option.some.inj (h2.symm.trans hlk5)
    subst ss' look'
    rw [(hnE5 _ (by decide)).trans (hnE _ (by decide))] at h3
    obtain ⟨hv, hrv, hc⟩ := hFB ssS 0 hs' q5 q7 h3 i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhd5]; exact hrv, hc⟩
  have esb := Option.some.inj (hstrm0.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, _⟩ := esb
  have hai5 : readNatField? prog.tags m5 (.ptr sbS soffS) "z_stream_s" "avail_in" = some 0 := by
    rw [readNatField?_congr_block _ (show m5.blocks sbS = m.blocks sbS by rw [e1]; exact hsb5)]; exact hai0
  exact dbP5_fastTailVCW h userExt ffw ftfb ffp flm
    (dbP5_fastTailGlue_of_finishW h (dbP5_fastFinishObl_of_emptyW h (dbP5_fastFinishEmptyObl_holdsW h)))
    K s0 _ dw.stBid flush hl1 hl2 (hr0.trans rfl) hs0
    ⟨hos, hs0.symm, fun x hx' => (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans
      (hregs x hx'), dw.stBid, flush, sbS, soffS, hl1, hl2, hFP2,
      slowBlockPostComposes_step hcomp (hos ▸ hpre) (hos ▸ hstep), hlk5,
      (hrfE5 _ (by decide)).trans hstrm0, hai5, hfl0⟩
    hM11 hR

/-- `deflate_slow` with the full-buffer pending literal (M16) discharged; remaining `SlowBreakBflush` (M15). -/
noncomputable def dbP5_deflateSlowSpec_closedS8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hA : SlowArmsVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS7 h userExt insInv insMeas hH hfw hA hB
    (dbP5_slowPendingFull_of h userExt _ _ _ _ hB hA2) hA2


/-! ## M15: break states carrying the `bflush` register type -/

def dbP5_SlowBreakT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s2 : SymState) : Prop :=
  SlowBreakStateS prog gEnv m0 os0 s0 s2 ∧ ∃ v, s2.regs.lookup "bflush" = some (v, .int .i32)


def dbP5_SlowS1VCST (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    slowLoopInvS prog gEnv m0 os0 s0 n s1 →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      SlowMidS prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, s2.regs.length = s1.regs.length → s2.stack.length = s1.stack.length →
      dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (slowBodyAt 0 prog gEnv m0 os0 insInv insMeas)

def dbP5_SlowArmsVCST (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] → r.length = L →
    SlowMidS prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "match_length" = some ml →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "match_start" = some ms →
    SlowInsRel prog m stBid look ss hv m3 →
    r'.length = L → r'.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 hv), ipTy) →
    (∀ x, x ≠ "hash_head" → r'.lookup x = r.lookup x) →
    BlkMut m3 m5 stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      { normal := fun s' => K.normal (s'.exitBlock L 0),
        onBreak := fun s' => K.onBreak (s'.exitBlock L 0),
        onContinue := fun s' => K.onContinue (s'.exitBlock L 0), onReturn := K.onReturn,
        onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock L 0) }
      (SymState.mk r' [] m5 os)
      [slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas]

def dbP5_SlowBodyVCST (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    slowLoopInvS prog gEnv m0 os0 s0 n s1 →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) →
    (∀ s2, dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s1 (slowForBodyS prog gEnv m0 os0 insInv insMeas)

def dbP5_SlowTailVCST (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (slowTailS prog gEnv m0 os0 insInv insMeas)

def dbP5_SlowPendingLitVCST (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 →
    readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "match_available" = some 1 →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (slowTailS prog gEnv m0 os0 insInv insMeas)

def dbP5_SlowPendingFullVCST (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (sn : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = slowRegs0S stBid flush → s0.stack = [] →
    dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 →
    readIntField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "match_available" = some 1 →
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "sym_next" = some sn →
    readNatField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "sym_end" = some (sn + 3) →
    (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      K s2 (slowTailS prog gEnv m0 os0 insInv insMeas)

theorem dbP5_slowS1VC_ofT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hfw : FillWindowM11 prog gEnv m0 os0) :
    dbP5_SlowS1VCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hB hR
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hos, hstk, hregs, hbfx, stBid', flush', hl1', hl2', hpre, hcomp, hk, hty, hext⟩ := id hinv
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  have hs_r : s1.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : s1.regs.lookup "flush" = some (.int .i32 flush, .int .i32) :=
    (hregs "flush" (by decide)).trans hl2
  -- the lookahead at the loop head
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinvS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨look, hlk⟩ : ∃ look, readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    rcases hinvS.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    exact ⟨lkS, q7⟩
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl hlk
  obtain ⟨r, stk, m, os⟩ := s1
  rw [slowS1_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  refine vcExprR_minLookahead_flS ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32, u32_262_flS]
  by_cases hz : look < 262
  · rw [cmpOrd_lt_true (by omega)]
    refine vcBranch_one_fb ?_
    have hthen : slowS1ThenS prog gEnv m0 os0 insInv insMeas =
        .block [.expr ((CExpr.var "fill_window").call [CExpr.var "s"]),
          .ifStmt (.logAnd (.binary .lt ((CExpr.var "s").arrow "lookahead") (.paren (.binary .add (.binary .add (.lit 258) (.lit 3)) (.lit 1))))
              (.binary .eq (CExpr.var "flush") (.lit 0)))
            (.block [.returnStmt (some (CExpr.var "need_more"))]) none,
          .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := rfl
    have hsym_fw : ffw.spec.sym = "fill_window" := ffw.sym_eq
    have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "fill_window" =
        some ffw.spec.toCallContract := by
      dsimp only [deflateBlocksSpecEnv]
      rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide), ← hsym_fw,
        Zlib.Proof.SpecEnv.insert_self]; rfl
    have hreg_fw : r.lookup "fill_window" = none := by
      have := hregs "fill_window" (by decide); simp only at this; rw [this, hr0]; rfl
    have hstk_fw : stk.lookup "fill_window" = none := by
      have : stk = s0.stack := hstk; rw [this, hs0]; rfl
    rw [hthen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk,
      vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base hreg_fw hstk_fw (by decide) (by decide) h.prog_fnProtos_fill_window ?_
    dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
    refine ⟨hsym_fw, ffw.retTy_eq.symm, by rw [ffw.paramTys_eq], ffw.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m ffw.spec.paramTys ffw.spec.variadic
        [(.ptr dw.stBid 0, huffSPtrTy.decay)] = some [.ptr dw.stBid 0] := by
      rw [ffw.paramTys_eq, ffw.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
    rw [hco]; dsimp only; rw [ffw.pre_eq]
    refine ⟨slow_fillWindowPre_of_pre2 hpre hlk (by omega), ?_⟩
    intro rv m1 os1 hpo
    rw [ffw.post_eq] at hpo
    have hrv : rv = .void := hpo.1.1.1
    have hos1 : os1 = os := hpo.1.1.2.1
    subst hrv; subst os1
    obtain ⟨hstep, hpre1⟩ := slow_fill_step_and_pre2 hpre hpo
    have hext1 : ∀ sb' soff' dw', dw'.stBid = dw.stBid →
        DeflateStateInv prog.tags gEnv m1 (.ptr sb' soff') dw' →
        SlowLazyExtra prog.tags m1 dw' ∧ FastHeadBound prog.tags m1 dw' := fun sb' soff' dw' hst' hinv' =>
      ⟨slowLazyExtra_of_inv hinv', hfw m os dw.stBid m1 os hpo
        (fun sb2 soff2 dw2 hst2 hinv2 => (hext sb2 soff2 dw2 hst2 hinv2).2)
        (fun lv hl => by
          obtain ⟨⟨_, sPL, flL, lvL, hargsL, hlvL, hlvL0⟩, _⟩ := hpre1
          have eL := (List.cons.inj hargsL).1
          subst eL
          have := Option.some.inj (hlvL.symm.trans hl); omega) sb' soff' dw' hst' hinv'⟩
    have hos0 : os = s0.os := hos
    have hcomp1 := slowBlockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep)
    have hpo' := hpo
    rcases hpo' with ⟨⟨⟨_, _, _, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, hwin', _, _, _, r_aif, _, r_aif', r_lkf, r_lkf', _, haI_sum, _, _, _, _, _, _, _, _,
      _, _⟩, _⟩, stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
    subst hspf hstrmf
    have ef : dw.stBid = dwf.stBid := by
      have := (List.cons.inj hargsf).1; injection this
    have hstrm_m := hwin.1.2.2.2.2.2.2.2.1
    have hstrm_m1 := hwin'.1.2.2.2.2.2.2.2.1
    rw [← ef] at hstrm_m hstrm_m1 r_lkf r_lkf'
    have e5 : dw.stBid = stB5 := by
      have := (List.cons.inj hargs5).1; injection this
    subst stB5
    have es5 := hstrm5.symm.trans hstrm_m
    simp only [Option.some.injEq, Val.ptr.injEq] at es5
    obtain ⟨es51, es52⟩ := es5
    subst sb5 soff5
    have el5 : look5 = lkf' := Option.some.inj (hlk5.symm.trans r_lkf')
    have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
    have elk : lkf = look := Option.some.inj (r_lkf.symm.trans hlk)
    subst el5 ea5 elk
    have hmeas0 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os } = lkf + aIf :=
      blockLoopMeas_eq hs_r hlk hstrm_m r_aif
    have hmeas1 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m1, os := os } = n := by
      rw [blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m1, os := os }) hs_r r_lkf' hstrm_m1 r_aif', hk, hmeas0]; omega
    obtain ⟨hlk1_32, hlk1_rf⟩ :=
      readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl r_lkf'
    have hstk0 : stk = [] := hstk.trans hs0
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
    refine vcExprR_minLookahead_flS ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl _ hlk1_32, u32_262_flS]
    -- the `need_more` return
    have hret : flush.toInt = 0 → look5 < 262 → ∀ K' : ContPost, K'.onReturn = K.onReturn →
        vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          K' { regs := r, stack := stk, mem := m1, os := os } (.block [.returnStmt (some (CExpr.var "need_more"))]) := by
      intro hf0 hle K' hK'
      have hreg_nm : r.lookup "need_more" = none := by
        have := hregs "need_more" (by decide); simp only at this; rw [this, hr0]; rfl
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hreg_nm (by rw [hstk0]; rfl) (by decide) enumConst_need_more ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
      · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      simp only [hstk0, SymState.exitFn_of_stack_nil]
      rw [hos0, hK']
      exact hR _ _ _ (hcomp _ _ _ (hos0 ▸ slow_block_fill_needMore_post hpre hpo hpre1 r_lkf' (by omega) hf0))
    -- the rest: `if (s->lookahead == 0) break;` and the fall-through
    have hrest : ¬ (flush.toInt = 0 ∧ look5 < 262) →
        vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          { normal := fun s' => K.normal (s'.exitBlock r.length stk.length),
            onBreak := fun s' => K.onBreak (s'.exitBlock r.length stk.length),
            onContinue := fun s' => K.onContinue (s'.exitBlock r.length stk.length), onReturn := K.onReturn,
            onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length stk.length) }
          { regs := r, stack := stk, mem := m1, os := os }
          [.ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := by
      intro hnot
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [u32_rt_bl _ hlk1_32, u32_zero_bl]
      by_cases hz1 : look5 = 0
      · rw [cmpOrd_eq_true (by omega)]
        refine vcBranch_one_fb ?_
        rw [vcStmtGen_breakStmt_mk]
        show K.onBreak (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        have hf0 : flush.toInt ≠ 0 := fun hf => hnot ⟨hf, by omega⟩
        exact hB _ rfl rfl ⟨⟨hos, hstk, hregs, dw.stBid, flush, sbf, sofff, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          by rw [r_lkf', hz1], hstrm_m1, by rw [r_aif', hprog.resolve_left (by omega)], hf0, hext1, hbfx⟩, hbfx⟩
      · rw [cmpOrd_eq_false (by omega)]
        refine vcBranch_zero_fb ?_
        show K.normal (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          ⟨look5, r_lkf', by omega, dbN3_hor_of_extra (hwOkExtra_of_fill hpo)⟩, hmeas1, hwOk_of_fill hpo r_lkf' (by omega), hty, hext1⟩
    by_cases hle5 : look5 < 262
    · rw [cmpOrd_lt_true (by omega)]
      refine vcBranch_one_fb ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [i32_rt_bl, i32_zero_bl]
      by_cases hf0 : valIntNum .i32 flush = 0
      · rw [cmpOrd_eq_true hf0]
        exact vcBranch_one_fb (vcBranch_one_fb (hret hf0 hle5 _ rfl))
      · rw [cmpOrd_eq_false hf0]
        exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hf0 hc.1)))
    · rw [cmpOrd_lt_false (by omega)]
      exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hle5 hc.2)))
  · rw [cmpOrd_lt_false (by omega)]
    refine vcBranch_zero_fb ?_
    exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hpre, hcomp, ⟨look, hlk, by omega, dbN3_hor_of_pre2 hpre hlk (by omega)⟩, hk.symm, slow_hwOk_of_pre hpre hlk (by omega), hty, hext⟩

theorem dbP5_slow_after_nilT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hA : dbP5_SlowArmsVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    {K : ContPost} {L : Nat} {s0 : SymState} {r rN : RegEnv} {m : Mem} {os : OSState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hl2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32))
    (hr0 : s0.regs = slowRegs0S stBid flush) (hs0 : s0.stack = []) (hlen : r.length = L)
    (hmid : SlowMidS prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os })
    (hlenN : rN.length = L) (hhN : rN.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 0), ipTy))
    (hothN : ∀ x, x ≠ "hash_head" → rN.lookup x = r.lookup x)
    (hN : ∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2)
    (hC : ∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2)
    (hB : ∀ s2, dbP5_SlowBreakT prog gEnv m0 os0 s0 s2 → K.onBreak s2)
    (hR : ∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      { normal := fun s' => K.normal (s'.exitBlock L 0),
        onBreak := fun s' => K.onBreak (s'.exitBlock L 0),
        onContinue := fun s' => K.onContinue (s'.exitBlock L 0), onReturn := K.onReturn,
        onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock L 0) }
      (SymState.mk rN [] m os)
      [.ifStmt (.binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3)) (.block [.expr fastInsExpr]) none,
        .expr ((CExpr.assign .eq ((CExpr.var "s").arrow "prev_length") ((CExpr.var "s").arrow "match_length")).comma
          (CExpr.assign .eq ((CExpr.var "s").arrow "prev_match") ((CExpr.var "s").arrow "match_start"))),
        .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 3) (.lit 1))),
        slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas] := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨_, _, hregs, _, stBid', flush', hl1', _, hpre, _, ⟨look, hlk, _⟩, _, hhw, _, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hregs hpre hhw hlk
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hsN : rN.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hothN "s" (by decide)).trans hs_r
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, r1, r2, r3, r4, b1, b2, b3, b4, b5,
    r5, hwh, r6, hpbR, hpba, _, hhash, _, mlS, _, _, ssS, msS, lkS, _, _, _, _, _, _, _, hwS, wblk,
    _, q2, _, _, q5, q6, q7, _, _, _, _, _, _, _, q15, _, c2, c3, c4, _, _, _, _, _, _, _, _, hwb, hwbytes⟩
  obtain ⟨ih, hbits, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6, hmb, k1, k2, k3, k4, k5,
    hrd⟩ := hhash
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e7
  obtain ⟨hwv, hhwv, hhs1, hhs2, hhwle⟩ := hhw
  have e1 : hwv = ssS := Option.some.inj (hhs1.symm.trans q5)
  have e2 : hhwv = hwS := Option.some.inj (hhs2.symm.trans q15)
  subst hwv hhwv
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwh
  rw [hwb, Option.some.injEq] at hwb'; subst hwb'
  obtain ⟨pblk, hpb, _, hpp, hpsz, _⟩ := hpbR
  have hpev := hpba pblk hpb
  obtain ⟨sblk0, hsb0, _, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) b2
  have hpw2 : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) g2
  have hpos1 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpos2 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  subst b3 b4 b5 g3 g4
  obtain ⟨_, r_ih⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f1
  obtain ⟨_, r_sh⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f5
  obtain ⟨_, r_ss⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q5
  obtain ⟨_, r_hm⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f4
  obtain ⟨_, r_wm⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl r3
  obtain ⟨_, r_ml⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q2
  obtain ⟨_, r_ms⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q6
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hlk
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsN (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl lkS hlk32]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ lkS := by unfold Sem.cmpOrd at hc; simp at hc; omega
    refine fast_insert_stmt_vc (insInv := insInv) (insMeas := insMeas) h hsN hhN r_ih r_sh (by omega) r5 r_ss r_hm
      (by omega) r_wm r6 f6
      (by omega) (by omega) hwb (by omega) (hwbytes _ (by omega)) hsb0 hrw0 hsz0 hba0 hpb hpp (by omega) hpev
      hmb k2 (by omega) k5 (fun i hi => ⟨_, (hrd i (by omega)).choose_spec.1⟩)
      hnd.1.2.1 hnd.1.2.2.1 hnd.2.2.1.1
      (fun W I oldHv m1 m2 m3 blkP blkH hW hbm hrd1 hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH => ?_)
    try dsimp only
    obtain ⟨s1b, hs1b, hm1b, _⟩ := hbm.blkRel sblk0 hsb0
    have hsb3 : m3.blocks dw.stBid = some s1b :=
      (hmmH.2.1 _ hnd.1.2.2.1).trans ((hmmP.2.1 _ hnd.1.2.1).trans hs1b)
    have hfr : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
      (readField?_congr_block _ (hmmH.2.1 _ hnd.1.2.2.1)).trans ((readField?_congr_block _ (hmmP.2.1 _ hnd.1.2.1)).trans
        (hbm.readField?_unchanged hok hcs hsb0 (insh_field_untouched hf)))
    have hsN' : (rN.set "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
        some (.ptr dw.stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hsN
    refine slow_save_vc h hsN' hsb3 (hm1b.2.2.1.trans hrw0) (by rw [hm1b.1]; exact hsz0)
      (by rw [hm1b.2.2.2.2]; exact hba0) ((hfr _ (by decide)).trans r_ml) ((hfr _ (by decide)).trans r_ms)
      (fun m5 hbm5 hr1 hr2 hr3 => ?_)
    exact hA K L s0 r _ m m3 m5 os n dw.stBid flush lkS ssS mlS msS oldHv.toNat hl1 hl2 hr0 hs0 hlen hmid hlk q5 q2 q6
      (Or.inr ⟨h3, oldHv, rfl, _, _, _, _, pblk, hblk, W, I, m1, m2, blkP, blkH, r3, f4, r6, f6, hpb, hmb, hW, hbm,
        hrd1, hold, hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩)
      (by simp [hlenN]) (RegEnv.lookup_set_eq _ hhN)
      (fun x hx => (RegEnv.lookup_set_ne _ _ _ (Ne.symm hx)).trans (hothN x hx))
      hbm5 hr1 hr2 hr3 hN hC hB hR
  · have h3 : lkS < 3 := by unfold Sem.cmpOrd at hc; simp at hc; omega
    try dsimp only
    refine slow_save_vc h hsN hsb0 hrw0 hsz0 hba0 r_ml r_ms (fun m5 hbm5 hr1 hr2 hr3 => ?_)
    exact hA K L s0 r rN m m m5 os n dw.stBid flush lkS ssS mlS msS 0 hl1 hl2 hr0 hs0 hlen hmid hlk q5 q2 q6
      (Or.inl ⟨h3, rfl, rfl⟩) hlenN hhN hothN hbm5 hr1 hr2 hr3 hN hC hB hR

theorem dbP5_slowBodyVC_ofT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hS1 : dbP5_SlowS1VCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hA : dbP5_SlowArmsVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbP5_SlowBodyVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hC hB hR
  obtain ⟨r1, stk1, m1, os1⟩ := s1
  have hstk1 : stk1 = [] := by have := hinv.2.1; dsimp only at this; rw [this, hs0]
  subst hstk1
  rw [slowForBody_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine hS1 _ s0 _ n stBid flush hl1 hl2 hr0 hs0 hinv (fun s2 h1 h2 hmid => ?_) (fun s2 h1 h2 hb => ?_)
    (fun rv m' os' hp => hR rv m' os' hp)
  · obtain ⟨r, stk, m, os⟩ := s2
    obtain ⟨_, hstkE, _, _, _, _, _, _, _, _, _, _, _, hty, _⟩ := id hmid
    dsimp only at hstkE hty h1
    rw [hs0] at hstkE
    subst hstkE
    obtain ⟨v, t, v0, hlr, hl0⟩ := hty "hash_head" (by decide)
    rw [hr0] at hl0
    simp only [slowRegs0S, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl0
    obtain ⟨_, rfl⟩ := hl0
    dsimp only at hlr
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlr,
      vcDiscardAssignVarCont_some, vcExprR_lit_mk]
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    first | rw [hlr, vcDiscardAssignStepCont_some] | (dsimp only; rw [hlr, vcDiscardAssignStepCont_some])
    refine ⟨rfl, ?_⟩
    dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
    refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
    subst hnv
    try dsimp only
    exact dbP5_slow_after_nilT h userExt ffw ftfb ffp flm hA hl1 hl2 hr0 hs0 h1 hmid (by simp [h1])
      (by rw [RegEnv.lookup_set_eq _ hlr]; rfl) (fun x hx => RegEnv.lookup_set_ne _ _ _ (Ne.symm hx)) hN hC hB hR
  · try dsimp only
    rw [SymState.exitBlock_self_bl s2 h1 h2]
    exact hB s2 hb

theorem dbP5_deflateSlowVC_ofST {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hentry : SlowEntryObl prog gEnv m0 os0)
    (hbody : dbP5_SlowBodyVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : dbP5_SlowTailVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    DeflateSlowVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  unfold DeflateSlowVCS
  rw [vcFn_nonVoid rfl rfl rfl, deflateSlowAnn_shapeS]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_slow, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp, blockPostComposes_refl, rfl,
      (fun x hx => by simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨_, _, _, rfl, rfl⟩),
      fun sb soff dw hst hinv => hentry _ _ stBid flush hp sb soff dw hst hinv⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (fun rv m' os' h => h)) (fun rv m' os' h => h)

theorem dbP5_slowTailVC_ofT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hP : dbP5_SlowPendingLitVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbP5_SlowTailVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrkT hR
  have hbrk := hbrkT.1
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨r, stk, m, os⟩ := s2
  have hbrk' := hbrk
  obtain ⟨hos, hstk, hregs, stBid', flush', sb, soff, hl1', hl2', hpre, hcomp, hlk0, hstrm0, hai0, hfl0, hext, _⟩ :=
    hbrk'
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hstk hregs hpre hcomp hlk0 hstrm0 hai0 hext
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sbq, soffq, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, q4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c7, _⟩
  by_cases hm1 : maS = 1
  · exact hP K s0 _ dw.stBid flush hl1 hl2 hr0 hs0 hbrkT (hm1 ▸ q4) hR
  have hm0 : maS = 0 := by omega
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hq0 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := hm0 ▸ q4
  have hfp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .i32 flush] := by
    obtain ⟨⟨hbp, sPx, flx, lvx, hax, hlx, hl0x⟩, hx2⟩ := hpre
    have esp : Val.ptr dw.stBid 0 = sPx := (List.cons.inj hax).1
    subst esp
    obtain ⟨stX, flX, haX, hxX, -⟩ := hx2
    exact ⟨⟨hbp, _, flx, lvx, hax, hlx, hl0x, hq0⟩, stX, flX, haX, hxX⟩
  have hma_rf := st_rf_i32_of_rif (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) hok rfl
    (by deflate_schema_field_tac) rfl hq0
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  rw [show slowTailS prog gEnv m0 os0 insInv insMeas =
      slowTail0S prog gEnv m0 os0 insInv insMeas :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
        fastTailRestS prog gEnv m0 os0 insInv insMeas from rfl,
    vcStmtListGen_cons_mk, slowTail0_shape, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hma_rf ?_
  unfold vcBranch vcTruthy
  refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
  try dsimp only
  exact fastTailVCM h userExt ffw ftfb ffp flm
    (fastTailGlue_of_finishM h (fastFinishObl_of_emptyS h (fastFinishEmptyObl_holdsS h)))
    K s0 _ dw.stBid flush hl1 hl2 (hr0.trans rfl) hs0
    ⟨hos, hstk, hregs, dw.stBid, flush, sb, soff, hl1, hl2, hfp, hcomp, hlk0, hstrm0, hai0, hfl0,
      fun _ _ _ => dbK3_m11_of_fhb' hinv (hext _ _ dw rfl hinv).2⟩
    (fun sb' soff' dw' hst' hinv' => (hext sb' soff' dw' hst' hinv').2) hR

theorem dbP5_slowPendingLit_ofT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hFull : dbP5_SlowPendingFullVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0) :
    dbP5_SlowPendingLitVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrkT hma1 hR
  have hbrk := hbrkT.1
  have hA2pl := hA2 s0 s2 hbrk stBid hl1 hma1
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨vbf, hbf⟩ := hbrkT.2
  obtain ⟨r, stk, m, os⟩ := s2
  have hbrk' := hbrk
  obtain ⟨hos, hstk, hregs, stBid', flush', sbS, soffS, hl1', hl2', hpre, hcomp, hlk0, hstrm0, hai0, hfl0, hext, _⟩ :=
    hbrk'
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hstk hregs hpre hcomp hlk0 hstrm0 hai0 hext hbf hma1
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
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
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, c8, _⟩
  have e7 : lkS = 0 := Option.some.inj (q7.symm.trans hlk0)
  subst e7
  have ema : maS = 1 := Option.some.inj (q4.symm.trans hma1)
  have hss1 : 1 ≤ ssS := c8 ema
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  by_cases hfull : seS = snS + 3
  · subst hfull
    exact hFull K s0 _ dw.stBid flush snS hl1 hl2 hr0 hs0 hbrkT hma1 r7 r8 hR
  have hroom6 : snS + 6 ≤ seS := by
    have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [DeflateSymTreeInv] at hsym_inv
    rcases hsym_inv with ⟨lb_s, sn_s, _, _, _, hlb_s, hsn_s, _, _, _, _, _, hsn_mod, _⟩
    rw [rlb, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
    omega
  -- `match_length ≤ 2` (`3 ≤ ml → ml ≤ lookahead + 1 = 1`)
  have hml2 : mlS ≤ 2 := by
    rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, insS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q13, _⟩
    have hm3 := (hmatch mlS maS 0 level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
    rcases Nat.lt_or_ge 2 mlS with hc | hc
    · have := (hm3 (by omega)).2
      omega
    · exact hc
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hma_rf := st_rf_i32_of_rif (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) hok rfl
    (by deflate_schema_field_tac) rfl hma1
  -- `if (s->match_available)`: true
  rw [show slowTailS prog gEnv m0 os0 insInv insMeas =
      slowTail0S prog gEnv m0 os0 insInv insMeas :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
        fastTailRestS prog gEnv m0 os0 insInv insMeas from rfl,
    vcStmtListGen_cons_mk, slowTail0_shape, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hma_rf ?_
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  rw [slowTail0T_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine slow_tally_vc h hs_r hinv r7 r8 hroom q5 q7 hss1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    htbm.readField?1_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  first | rw [hex] | (dsimp only; rw [hex])
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- `s->match_available = 0`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sblk0 hsb0
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_ma0 hs_rB (fl_state_bl h (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) rfl)
    hs4 (hm4.2.2.1.trans hrw0) (by rw [hm4.1]; exact hsz0) (by rw [hm4.2.2.2.2]; exact hba0)
    (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  -- leave both blocks
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy K
    (SymState.exitBlock { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os }
      r.length 0) (fastTail0S prog gEnv m0 os0 insInv insMeas :: fastTailRestS prog gEnv m0 os0 insInv insMeas)
  rw [SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  -- frames `m → m4 → m5`
  have Tt := htbm.trans (TwoBlkMut.of_blkMut1 hne hbm5)
  have hpb0m : m.blocks dw.pbufBid = some pblk0 := hpb0
  have hlb_m := hlb
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => htbm.readField?1_unchanged hok hcs hsb0
      (fun fd hmem hname j hj hP => huffEmit_field_untouched hcc573 hnf fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hml4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_length" = some mlS := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 160) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (0 - 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 180) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hss4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 172) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => htbm.readVal1_nat_unchanged hsb0 hlt (fun j hj hP => hd j hj (by
      unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨p4, hp4, hmp4, hbp4⟩ := htbm.blk2Rel pblk0 hpb0m
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p4 hp4
  have hfreq4' : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m4 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn4n ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp4
      (fun j hj => hbp4 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq4', bv16_ofNat_succ]
  have hst4 : HeapRwBlock m4 dw.stBid 5968 8 :=
    ⟨s4, hs4, hm4.2.2.2.1.trans hk0, hm4.2.2.1.trans hrw0, by rw [hm4.1]; exact hsz0, by rw [hm4.2.1]; exact hal0⟩
  have hsb4 : m4.blocks sb = m.blocks sb := htbm.otherEq sb hsb'.1 hsb'.2.2.2.2
  have hcore : DeflateStateInvCore prog.tags gEnv m4 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitK (k := 0) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb4
      (htbm.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2) (htbm.otherEq _ (Ne.symm hnd.1.2.1) hnd.2.2.1.2)
      (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) hst4 hrfE q2 hml4 hml2 q7 hlk4 q5 hss4 r7 hsn4n r8 hroom
      (Nat.zero_le _)
      (fun bks hb => by obtain ⟨_, _, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc256
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      ⟨_, hfreq4'⟩ hsym2
    rw [hpb0m, Option.some.injEq] at hp; subst hp
    refine ⟨p4, hp4, hmp4.2.2.2.1, hmp4.2.2.1, hmp4.1, hmp4.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp4 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ⟨hcore, deflateStateRestExtra_tally0 hinv.2 hrfE (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
      q2 hml4 q7 (by simpa using hlk4) q5 (by simpa using hss4) hlvl hlvl0 hx.1⟩
  -- `match_available = 0`
  have hrf45 : ∀ fld, fld ≠ "match_available" →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm5.readField?_unchanged hok hcs hs4 (ma_field_untouched hf)
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hma5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    have hf : internalStateSchema.field? "match_available" = some ⟨"match_available", 168, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
    rw [(StructSchema.field?_mem hf).2] at hfl
    unfold readIntField? readField?
    rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
    simp only [bind, Option.bind, i64_ofInt_zero_add_bl]
    rw [hrd5]; rfl
  have hinv5 : DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw :=
    deflateStateInv_setMa0 hinv4 (hbm5.otherEq _ hsb'.1) (hbm5.otherEq _ (Ne.symm hnd.1.1))
      (hbm5.otherEq _ (Ne.symm hnd.1.2.1)) (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)) (hbm5.otherEq _ (Ne.symm hne))
      ⟨s5, hs5, hm5.2.2.2.1.trans (hm4.2.2.2.1.trans hk0), hm5.2.2.1.trans (hm4.2.2.1.trans hrw0),
        by rw [hm5.1, hm4.1]; exact hsz0, by rw [hm5.2.1, hm4.2.1]; exact hal0⟩ hrf45
      (fun off h1 _ ty => hbm5.readVal_nat_unchanged hs4 (by omega) (fun j _ hP => by omega))
      hma5 (fun ml hml => by rw [hml4, Option.some.injEq] at hml; omega)
  -- the step `m → m5` and the fast precondition at `m5`
  have hrfE5 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hrf45 fld (fun e => hf (by rw [e]; decide))).trans (hrfE fld (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h | h <;> simp [h])))
  have hnE5 : ∀ fld, fld ≠ "match_available" →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf45 fld hf]
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5 os := Tt.libGlobalsOk hsb0 hk0 hpb0m hpk0 hlibm
  obtain ⟨hstep, _, hP2⟩ := emit_step_and_pre2MA (k := 0) hpre hlib5
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact Tt.to_localEffect hsb0 hpb0m)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv5)
    hrfE5 q7 ((hnE5 _ (by decide)).trans hlk4) q5 ((hnE5 _ (by decide)).trans hss4) r7
    ((hnE5 _ (by decide)).trans hsn4n) r8 (Nat.le_refl _) (by decide) hma1 hma5 hA2pl
  have hFP2 := hP2 hroom6
  have hsb5 : m5.blocks sb = m.blocks sb := (hbm5.otherEq _ hsb'.1).trans hsb4
  have hlk5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 :=
    (hnE5 _ (by decide)).trans hlk4
  -- M11 at `m5`: head, `strstart`, `lookahead`, `hash_size` unchanged
  have hM11 : ∀ sb' soff' dw', dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m5 (.ptr sb' soff') dw' →
      M11HeadClause prog.tags m5 dw' := by
    intro sb' soff' dw' hst' hinv'
    have := deflateWitness_eq_of_inv hinv5 hinv' hst'.symm; subst this
    have hhd5 : m5.blocks dw.headBid = m.blocks dw.headBid :=
      (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)).trans (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
    have hFB := (hext sb soff dw rfl hinv).2
    intro ss' look' hs' h1 h2 h3 i hi
    have hss5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS :=
      (hnE5 _ (by decide)).trans (by simpa using hss4)
    have e1 : ss' = ssS := Option.some.inj (h1.symm.trans hss5)
    have e2 : look' = 0 := Option.some.inj (h2.symm.trans hlk5)
    subst ss' look'
    rw [(hnE5 _ (by decide)).trans (hnE _ (by decide))] at h3
    obtain ⟨hv, hrv, hc⟩ := hFB ssS 0 hs' q5 q7 h3 i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhd5]; exact hrv, hc⟩
  have esb := Option.some.inj (hstrm0.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, _⟩ := esb
  have hai5 : readNatField? prog.tags m5 (.ptr sbS soffS) "z_stream_s" "avail_in" = some 0 := by
    rw [readNatField?_congr_block _ (show m5.blocks sbS = m.blocks sbS by rw [e1]; exact hsb5)]; exact hai0
  exact fastTailVCM h userExt ffw ftfb ffp flm
    (fastTailGlue_of_finishM h (fastFinishObl_of_emptyS h (fastFinishEmptyObl_holdsS h)))
    K s0 _ dw.stBid flush hl1 hl2 (hr0.trans rfl) hs0
    ⟨hos, hs0.symm, fun x hx' => (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans
      (hregs x hx'), dw.stBid, flush, sbS, soffS, hl1, hl2, hFP2,
      slowBlockPostComposes_step hcomp (hos ▸ hpre) (hos ▸ hstep), hlk5,
      (hrfE5 _ (by decide)).trans hstrm0, hai5, hfl0, fun _ _ _ => by
        obtain ⟨sblkK, hsbK, hkK, _⟩ := hinv5.1.2.1
        rcases hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hhashK, _⟩
        obtain ⟨_, _, _, _, _, hblkK, _, _, _, _, _, _, _, _, _, _, _, _, f6K, hmbK, k1K, _⟩ := hhashK
        exact ⟨dw.headBid, sblkK, hblkK, f6K, hsbK, hkK, hmbK, k1K, hM11 sb soff dw rfl hinv5⟩⟩
    hM11 hR

theorem dbP5_slowPendingFull_ofT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    : dbP5_SlowPendingFullVCST prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 s2 stBid flush snF hl1 hl2 hr0 hs0 hbrkT hma1 hsnF hseF hR
  have hbrk := hbrkT.1
  have hA2pl := hA2 s0 s2 hbrk stBid hl1 hma1
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨vbf, hbf⟩ := hbrkT.2
  obtain ⟨r, stk, m, os⟩ := s2
  have hbrk' := hbrk
  obtain ⟨hos, hstk, hregs, stBid', flush', sbS, soffS, hl1', hl2', hpre, hcomp, hlk0, hstrm0, hai0, hfl0, hext, _⟩ :=
    hbrk'
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hstk hregs hpre hcomp hlk0 hstrm0 hai0 hext hbf hma1 hsnF hseF
  have hstk0 : stk = [] := hstk.trans hs0
  subst hstk0
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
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
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, c8, _⟩
  have e7 : lkS = 0 := Option.some.inj (q7.symm.trans hlk0)
  subst e7
  have ema : maS = 1 := Option.some.inj (q4.symm.trans hma1)
  have hss1 : 1 ≤ ssS := c8 ema
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hfullE : seS = snS + 3 := by
    have e1 := Option.some.inj (r7.symm.trans hsnF); have e2 := Option.some.inj (r8.symm.trans hseF); omega
  -- `match_length ≤ 2` (`3 ≤ ml → ml ≤ lookahead + 1 = 1`)
  have hml2 : mlS ≤ 2 := by
    rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, insS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q13, _⟩
    have hm3 := (hmatch mlS maS 0 level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
    rcases Nat.lt_or_ge 2 mlS with hc | hc
    · have := (hm3 (by omega)).2
      omega
    · exact hc
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hma_rf := st_rf_i32_of_rif (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) hok rfl
    (by deflate_schema_field_tac) rfl hma1
  -- `if (s->match_available)`: true
  rw [show slowTailS prog gEnv m0 os0 insInv insMeas =
      slowTail0S prog gEnv m0 os0 insInv insMeas :: fastTail0S prog gEnv m0 os0 insInv insMeas ::
        fastTailRestS prog gEnv m0 os0 insInv insMeas from rfl,
    vcStmtListGen_cons_mk, slowTail0_shape, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hma_rf ?_
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  rw [slowTail0T_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine slow_tally_vc h hs_r hinv r7 r8 hroom q5 q7 hss1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    htbm.readField?1_unchanged hok hcs hsb0 (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: r) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  first | rw [hex] | (dsimp only; rw [hex])
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- `s->match_available = 0`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sblk0 hsb0
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_ma0 hs_rB (fl_state_bl h (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) rfl)
    hs4 (hm4.2.2.1.trans hrw0) (by rw [hm4.1]; exact hsz0) (by rw [hm4.2.2.2.2]; exact hba0)
    (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  -- leave both blocks
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy K
    (SymState.exitBlock { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os }
      r.length 0) (fastTail0S prog gEnv m0 os0 insInv insMeas :: fastTailRestS prog gEnv m0 os0 insInv insMeas)
  rw [SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  -- frames `m → m4 → m5`
  have Tt := htbm.trans (TwoBlkMut.of_blkMut1 hne hbm5)
  have hpb0m : m.blocks dw.pbufBid = some pblk0 := hpb0
  have hlb_m := hlb
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => htbm.readField?1_unchanged hok hcs hsb0
      (fun fd hmem hname j hj hP => huffEmit_field_untouched hcc573 hnf fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hml4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_length" = some mlS := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q2
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 160) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (0 - 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 180) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hss4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 0) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged (off := 172) hsb0 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    simpa [Sem.readVal, CTy.unqual] using h1
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => htbm.readVal1_nat_unchanged hsb0 hlt (fun j hj hP => hd j hj (by
      unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))
  obtain ⟨p4, hp4, hmp4, hbp4⟩ := htbm.blk2Rel pblk0 hpb0m
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p4 hp4
  have hfreq4' : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m4 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn4n ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp4
      (fun j hj => hbp4 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq4', bv16_ofNat_succ]
  have hst4 : HeapRwBlock m4 dw.stBid 5968 8 :=
    ⟨s4, hs4, hm4.2.2.2.1.trans hk0, hm4.2.2.1.trans hrw0, by rw [hm4.1]; exact hsz0, by rw [hm4.2.1]; exact hal0⟩
  have hsb4 : m4.blocks sb = m.blocks sb := htbm.otherEq sb hsb'.1 hsb'.2.2.2.2
  have hcore : DeflateStateInvCore prog.tags gEnv m4 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitK (k := 0) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb4
      (htbm.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2) (htbm.otherEq _ (Ne.symm hnd.1.2.1) hnd.2.2.1.2)
      (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) hst4 hrfE q2 hml4 hml2 q7 hlk4 q5 hss4 r7 hsn4n r8 hroom
      (Nat.zero_le _)
      (fun bks hb => by obtain ⟨_, _, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc256
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega))
      ⟨_, hfreq4'⟩ hsym2
    rw [hpb0m, Option.some.injEq] at hp; subst hp
    refine ⟨p4, hp4, hmp4.2.2.2.1, hmp4.2.2.1, hmp4.1, hmp4.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp4 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv4 : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw :=
    ⟨hcore, deflateStateRestExtra_tally0 hinv.2 hrfE (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
      q2 hml4 q7 (by simpa using hlk4) q5 (by simpa using hss4) hlvl hlvl0 hx.1⟩
  -- `match_available = 0`
  have hrf45 : ∀ fld, fld ≠ "match_available" →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm5.readField?_unchanged hok hcs hs4 (ma_field_untouched hf)
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hma5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    have hf : internalStateSchema.field? "match_available" = some ⟨"match_available", 168, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
    rw [(StructSchema.field?_mem hf).2] at hfl
    unfold readIntField? readField?
    rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
    simp only [bind, Option.bind, i64_ofInt_zero_add_bl]
    rw [hrd5]; rfl
  have hinv5 : DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw :=
    deflateStateInv_setMa0 hinv4 (hbm5.otherEq _ hsb'.1) (hbm5.otherEq _ (Ne.symm hnd.1.1))
      (hbm5.otherEq _ (Ne.symm hnd.1.2.1)) (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)) (hbm5.otherEq _ (Ne.symm hne))
      ⟨s5, hs5, hm5.2.2.2.1.trans (hm4.2.2.2.1.trans hk0), hm5.2.2.1.trans (hm4.2.2.1.trans hrw0),
        by rw [hm5.1, hm4.1]; exact hsz0, by rw [hm5.2.1, hm4.2.1]; exact hal0⟩ hrf45
      (fun off h1 _ ty => hbm5.readVal_nat_unchanged hs4 (by omega) (fun j _ hP => by omega))
      hma5 (fun ml hml => by rw [hml4, Option.some.injEq] at hml; omega)
  -- the step `m → m5` and the fast precondition at `m5`
  have hrfE5 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "match_available"] : List String) →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hrf45 fld (fun e => hf (by rw [e]; decide))).trans (hrfE fld (fun hm => hf (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with h | h | h | h | h <;> simp [h])))
  have hnE5 : ∀ fld, fld ≠ "match_available" →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf45 fld hf]
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  have hlib5 : LibGlobalsOk prog gEnv m0 os0 m5 os := Tt.libGlobalsOk hsb0 hk0 hpb0m hpk0 hlibm
  obtain ⟨hstep, hFP5, _⟩ := emit_step_and_pre2MA (k := 0) hpre hlib5
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact Tt.to_localEffect hsb0 hpb0m)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv5)
    hrfE5 q7 ((hnE5 _ (by decide)).trans hlk4) q5 ((hnE5 _ (by decide)).trans hss4) r7
    ((hnE5 _ (by decide)).trans hsn4n) r8 (Nat.le_refl _) (by decide) hma1 hma5 hA2pl
  have hFP2 : dbP5_PreW prog gEnv m0 os0 m5 os [.ptr dw.stBid 0, .int .i32 flush] := by
    obtain ⟨lf, hlf, hlf2⟩ := hx.1
    refine ⟨hFP5, dw.stBid, flush, rfl, ⟨⟨lf, ?_, hlf2⟩,
      dbA2_loopX_emitMA (k := 0) hx.2.2.2.2 (fun fld hm => hrfE5 fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide)) r7 ((hnE5 _ (by decide)).trans hsn4n) q5
        ((hnE5 _ (by decide)).trans hss4) hma1 hma5 hA2pl hstatusA2⟩, fun dw' _ hs0 => ?_⟩
    · unfold readIntField? at hlf ⊢; rw [hrfE5 _ (by decide)]; exact hlf
    · have := Option.some.inj (hs0.symm.trans ((hnE5 _ (by decide)).trans hsn4n))
      omega
  have hsb5 : m5.blocks sb = m.blocks sb := (hbm5.otherEq _ hsb'.1).trans hsb4
  have hlk5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 :=
    (hnE5 _ (by decide)).trans hlk4
  -- M11 at `m5`: head, `strstart`, `lookahead`, `hash_size` unchanged
  have hM11 : ∀ sb' soff' dw', dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m5 (.ptr sb' soff') dw' →
      M11HeadClause prog.tags m5 dw' := by
    intro sb' soff' dw' hst' hinv'
    have := deflateWitness_eq_of_inv hinv5 hinv' hst'.symm; subst this
    have hhd5 : m5.blocks dw.headBid = m.blocks dw.headBid :=
      (hbm5.otherEq _ (Ne.symm hnd.1.2.2.1)).trans (htbm.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
    have hFB := (hext sb soff dw rfl hinv).2
    intro ss' look' hs' h1 h2 h3 i hi
    have hss5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS :=
      (hnE5 _ (by decide)).trans (by simpa using hss4)
    have e1 : ss' = ssS := Option.some.inj (h1.symm.trans hss5)
    have e2 : look' = 0 := Option.some.inj (h2.symm.trans hlk5)
    subst ss' look'
    rw [(hnE5 _ (by decide)).trans (hnE _ (by decide))] at h3
    obtain ⟨hv, hrv, hc⟩ := hFB ssS 0 hs' q5 q7 h3 i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags hhd5]; exact hrv, hc⟩
  have esb := Option.some.inj (hstrm0.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, _⟩ := esb
  have hai5 : readNatField? prog.tags m5 (.ptr sbS soffS) "z_stream_s" "avail_in" = some 0 := by
    rw [readNatField?_congr_block _ (show m5.blocks sbS = m.blocks sbS by rw [e1]; exact hsb5)]; exact hai0
  exact dbP5_fastTailVCW h userExt ffw ftfb ffp flm
    (dbP5_fastTailGlue_of_finishW h (dbP5_fastFinishObl_of_emptyW h (dbP5_fastFinishEmptyObl_holdsW h)))
    K s0 _ dw.stBid flush hl1 hl2 (hr0.trans rfl) hs0
    ⟨hos, hs0.symm, fun x hx' => (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans
      (hregs x hx'), dw.stBid, flush, sbS, soffS, hl1, hl2, hFP2,
      slowBlockPostComposes_step hcomp (hos ▸ hpre) (hos ▸ hstep), hlk5,
      (hrfE5 _ (by decide)).trans hstrm0, hai5, hfl0⟩
    hM11 hR


/-- `deflate_slow` with M15 and M16 discharged (break states carry `bflush`, full-buffer pending
literal handled). Remaining: M11 at entry (`SlowEntryHeadObl`), M11 through `fill_window`
(`FillWindowM11`), and the `longest_match` block + three arms (`dbP5_SlowArmsVCST`, which is
`SlowArmsVCS` with break states carrying the `bflush` type; the arms contain no `break`). -/
noncomputable def dbP5_deflateSlowSpec_closedT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hA : dbP5_SlowArmsVCST prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpecS h userExt _ _ _ _ insInv insMeas
    (dbP5_deflateSlowVC_ofST h userExt _ _ _ _ insInv insMeas (slowEntryObl_of_head hH)
      (dbP5_slowBodyVC_ofT h userExt _ _ _ _ (dbP5_slowS1VC_ofT h userExt _ _ _ _ insInv insMeas hfw) hA)
      (dbP5_slowTailVC_ofT h userExt _ _ _ _
        (dbP5_slowPendingLit_ofT h userExt _ _ _ _ (dbP5_slowPendingFull_ofT h userExt _ _ _ _ hA2) hA2)))

end Zlib.Proof
