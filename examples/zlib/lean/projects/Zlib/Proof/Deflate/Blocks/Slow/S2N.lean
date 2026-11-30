import Zlib.Proof.Deflate.Blocks.Slow.S2M
import Zlib.Proof.Deflate.Blocks.Slow.R1
import Zlib.Proof.Deflate.Blocks.FlushGlue

/-!
# `deflate_slow` lazy-literal arm: the C9 callee preconditions (`Zlib.Proof.DeflateBlocksSlowS2N`)

`dbR1_C9CalleeObl` holds: at the arm's `FLUSH_BLOCK_ONLY(s, 0)` the relaxed `_tr_flush_block` precondition
holds (`dbS2_at4`, `dbS2_trFlushBlockPreL`), and after its relaxed post and `block_start = strstart` the relaxed
`flush_pending` precondition holds (`dbS2_setBlockStartL`, `dbS2_flushPendingPreL`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem dbS2_c9_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbR1_C9CalleeObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dwF sn se ss6 look6
    hstF hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby _hfull winBid bs ssB bufPtr storedLen hbs hwin hssB hbuf hsl
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨dw, _, _, hstE, ⟨sb, soff, nO, aO, lvl, hinv, hlib, htc, hsb, hstatus, hlvl, hlvl0, hdt, hpo, hpend, hacc,
    r_no, r_ao, hout, hlf⟩, _, _, _⟩ := dbS2_at4 h K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost
      hnp hma hLD dwF sn se ss6 look6 hstF hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby
  rw [← hstE] at hbs hwin hssB ⊢
  -- the window block is `dw.winBid`
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rwin, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ewin : winBid = dw.winBid := by
    have := Option.some.inj (hwin.symm.trans rwin); injection this
  subst ewin
  have hss32 : ssB < 2 ^ 32 := (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hssB).1
  refine ⟨dbS2_trFlushBlockPreL hlib hinv htc hsb hstatus hlvl hlvl0 hdt hpo hpend hssB hbs hsl hbuf
    (Or.inl (by decide)), fun m1 os1 hp m2 sb2 soff2 hbm hrd hstrm2 => ?_⟩
  have hp' := hp
  rcases hp' with ⟨⟨⟨_, hos1, hlib1, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _⟩, _⟩
  subst os1 hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  obtain ⟨hdw1, hsp⟩ := DeflateStateInvCoreLazy.witness_eq' hinv.1 hinv1a.1 ed1
  subst hdw1
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  obtain ⟨sblk1, hsb1, hk1, hrw1, hsz1, hal1⟩ := hinv1b.1.2.1
  have hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm.readField?_unchanged hok hcs hsb1 (blockStart_field_untouched hf)
  have hI1 : ∀ fld, fld ∈ (["level", "last_flush", "strstart"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact hint1 _ (by decide)
  have hI1i : ∀ fld, fld ∈ (["level", "last_flush", "strstart"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hI1 fld hm]
  have hss1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssB := by
    unfold readNatField? at hssB ⊢; rw [hI1 _ (by simp)]; exact hssB
  have hbs2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssB : Int) :=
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
  have hinv2 : DeflateStateInvLazy prog.tags gEnv m2 (.ptr sb soff) dw :=
    dbS2_setBlockStartL hinv1b (hbm.otherEq sb hsb'.1) (hbm.otherEq _ (fun e => hnd.1.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.1 e.symm)) (hbm.otherEq _ (fun e => hnd.1.2.2.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf2 hrv2 hss1 hbs2
      ((hI1i _ (by simp)).trans hlvl) hlvl0
      (by obtain ⟨lf, hlf1, hlf2⟩ := hlf; exact ⟨lf, (hI1i _ (by simp)).trans hlf1, hlf2⟩)
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := hbm.libGlobalsOk hsb1 hk1 hlib1
  have hstrm2' : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    hinv2.1.2.2.2.2.2.2.2.1
  rw [hstrm2'] at hstrm2
  simp only [Option.some.injEq, Val.ptr.injEq] at hstrm2
  obtain ⟨rfl, rfl⟩ := hstrm2
  exact dbS2_flushPendingPreL hinv htc hsb hacc r_no r_ao hout hp hlib2 hinv2 (fun b hb => hbm.otherEq b hb) hrf2

end Zlib.Proof
