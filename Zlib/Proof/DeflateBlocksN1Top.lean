import Zlib.Proof.DeflateBlocksSlowTopM

/-! # Block functions against the Phase-2 frozen pre (`Zlib.Proof.DeflateBlocksN1Top`)

The chain proves the pre-Phase-2 texts (`dbN1_BlockPreOld`, `dbN1_BlockPostOld`, rest predicate
`dbN1_RestSlackO` without I11). This file restates the top specs over the Phase-2 frozen
`DeflateBlockPre` (C6: `avail_out = 0` allowed; S3: `StreamAccumulatorsInit`; I11 in the rest predicate)
narrowed by `dbN1_EntryOk` (`status ≠ FINISH_STATE`, `avail_out > 0` at entry), with the post
`dbN1_BlockPostN` = the chain post plus the Phase-2 rest predicate (with I11) at exit.

`dbN1_EntryOk` is sound for the dispatch in `deflate()`: `status == FINISH_STATE && avail_in != 0` returns
`Z_BUF_ERROR`, and the dispatch condition `avail_in != 0 || lookahead != 0 || (flush != Z_NO_FLUSH &&
status != FINISH_STATE)` is false in FINISH_STATE (lookahead = 0 at every `finish_*` exit); `avail_out == 0`
returns before the dispatch (`flush_pending` / `avail_out == 0` checks).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Narrowed entry facts: not in `FINISH_STATE`, output space available. -/
def dbN1_EntryOk (prog : Prog) (m : Mem) (args : List Val) : Prop :=
  ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits), args = [.ptr stBid 0, .int .i32 fl] →
    (∀ st, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "status" = some st → st ≠ 666) ∧
    (∀ sb soff aO, readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO → 0 < aO)

/-- The stream accumulators at entry (S3), as a separate predicate for transport. -/
def dbN1_AccOk (prog : Prog) (m : Mem) (args : List Val) : Prop :=
  ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits) sb soff, args = [.ptr stBid 0, .int .i32 fl] →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    StreamAccumulatorsInit prog.tags m (.ptr sb soff)

/-- The Phase-2 rest predicate (with I11) at exit. -/
def dbN1_SlackOut (prog : Prog) (m' : Mem) (args : List Val) : Prop :=
  ∀ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) → DeflateRestSlack prog.tags m' dw

/-- Chain post (with the `block_done` clause) plus the Phase-2 rest predicate at exit. -/
def dbN1_BlockPostN (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbM3_BlockPost prog gEnv m0 os0 m os args ret m' os' ∧ dbN1_SlackOut prog m' args

theorem dbN1_slackO_of_new {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : DeflateRestSlack tags m dw) : dbN1_RestSlackO tags m dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, _⟩ := h a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩

theorem dbN1_slack_of_old {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : dbN1_RestSlackO tags m dw)
    (hst : ∀ st, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some st →
      st ≠ 42 ∧ st ≠ 666) :
    DeflateRestSlack tags m dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := h a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hs := hst n h10
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, fun hc => absurd hc (by omega)⟩

theorem dbN1_blockPreOld_of_new {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateBlockPre prog gEnv m0 os0 m os args) (he : dbN1_EntryOk prog m args) :
    dbN1_BlockPreOld prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, hc6, hin, hslk, hlf, _hacc⟩
  subst hsp hstrm
  have haO : 0 < aO := (he dw.stBid flush hargs).2 sb soff aO hinv.1.2.2.2.2.2.2.2.1 r_ao
  rcases hc6 with h0 | ⟨hwr, hdisj⟩
  · omega
  exact ⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, hargs, rfl, rfl, hf0, hf5, htc, hinv, hstatus, hti,
    hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr, r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj,
    hin.imp id (fun ⟨a, b, c⟩ => ⟨a, b, c.resolve_left (by omega)⟩), dbN1_slackO_of_new hslk, hlf⟩

theorem dbN1_blockPre_of_old {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : dbN1_BlockPreOld prog gEnv m0 os0 m os args) (he : dbN1_EntryOk prog m args)
    (hacc : dbN1_AccOk prog m args) :
    DeflateBlockPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, h113⟩, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, _haO, hwr, hdisj, hin, hslk, hlf⟩
  subst hsp hstrm
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  refine ⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, hargs, rfl, rfl, hf0, hf5, htc, hinv, ⟨st, hst, h113⟩,
    hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr, r_ni, r_ai, r_no, r_ao, Or.inr ⟨hwr, hdisj⟩,
    hin.imp id (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩),
    dbN1_slack_of_old hslk (fun st' h' => ?_), hlf, hacc _ _ _ _ hargs hstrm⟩
  obtain rfl := Option.some.inj (h'.symm.trans hst)
  exact ⟨by omega, (he _ _ hargs).1 _ hst⟩

theorem dbN1_acc_of_new {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateBlockPre prog gEnv m0 os0 m os args) : dbN1_AccOk prog m args := by
  rcases hp with ⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, hc6, hin, hslk, hlf, hacc⟩
  subst hsp hstrm
  intro stBid fl sb' soff' ha hs
  have e := (List.cons.inj (ha.symm.trans hargs)).1
  injection e with e1 _
  subst e1
  have g := hs.symm.trans hinv.1.2.2.2.2.2.2.2.1
  injection g with g; injection g with g1 g2
  subst g1 g2
  exact hacc

/-- Transport of the narrowing and of S3 along a stack-slot extension. -/
theorem dbN1_entry_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : DeflateBlockPre prog gEnv m0 os0 m_clean os args) :
    (dbN1_EntryOk prog m_clean args → dbN1_EntryOk prog m args) ∧
    (dbN1_AccOk prog m_clean args → dbN1_AccOk prog m args) := by
  rcases hp with ⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, -⟩
  subst hsp hstrm hargs
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, _, _, _⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hs0)
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  have hb : ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits),
      [Val.ptr dw.stBid 0, .int .i32 flush] = [.ptr stBid 0, .int .i32 fl] → stBid = dw.stBid := by
    intro stBid fl ha
    have e := (List.cons.inj ha).1
    injection e with e1 _
    exact e1.symm
  have hsbq : ∀ sb' soff', readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      sb' = sb ∧ soff' = soff := by
    intro sb' soff' hs
    have g := ((readField?_congr_block _ hst_eq).symm.trans hs).symm.trans hstrm
    injection g with g; injection g with g1 g2
    exact ⟨g1, g2⟩
  constructor
  · intro he stBid fl ha
    obtain ⟨h1, h2⟩ := he stBid fl ha
    obtain rfl := hb stBid fl ha
    refine ⟨fun st hs => h1 st ((readIntField?_congr_block _ hst_eq).symm.trans hs), fun sb' soff' aO' hs ha' => ?_⟩
    obtain ⟨rfl, rfl⟩ := hsbq sb' soff' hs
    exact h2 sb' soff' aO' hstrm ((readNatField?_congr_block _ hsb_eq).symm.trans ha')
  · intro hacc stBid fl sb' soff' ha hs
    obtain rfl := hb stBid fl ha
    obtain ⟨rfl, rfl⟩ := hsbq sb' soff' hs
    exact (hacc _ _ _ _ ha hstrm).congr_block hsb_eq

theorem dbN1_slackOut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : DeflateBlockPre prog gEnv m0 os0 m os args) (he : dbN1_EntryOk prog m args)
    (hpo : dbN1_BlockPostOld prog gEnv m0 os0 m os args rv m' os') : dbN1_SlackOut prog m' args := by
  intro dw' hd
  rcases hp with ⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, h113⟩, -⟩
  subst hsp hstrm
  rcases hpo with ⟨hos, hlib', sPtr2, flush2, strmPtr2, sb2, soff2, dw2, nI2, nI2', nO2, nO2', aI2, aI2', aO2, aO2',
      look', mav', pend', r, hargs2, hsp2, hstrm2, hret, hr, hinv2, hinv2', hacc2, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩
  subst hsp2 hstrm2
  have e2 : dw2.stBid = dw.stBid := by
    exact (Val.ptr.inj (List.cons.inj (hargs2.symm.trans hargs)).1).1
  rw [hargs2] at hd
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hd
  have hO : dbN1_RestSlackO prog.tags m' dw' := dbA1_slack_stBid hd hslk
  refine dbN1_slack_of_old hO (fun st' hs' => ?_)
  rw [← hd] at hs'
  have hsm : readIntField? prog.tags m (.ptr dw2.stBid 0) "internal_state" "status" = some st' := by
    unfold readIntField? at hs' ⊢; rw [← hflds "status" (by simp)]; exact hs'
  rw [e2] at hsm
  obtain rfl := Option.some.inj (hsm.symm.trans hst)
  exact ⟨by omega, (he _ _ hargs).1 _ hst⟩

/-- Retarget a chain spec (pre `dbN1_BlockPreOld ∧ W`) to the Phase-2 frozen block pre `DeflateBlockPre ∧ W`
narrowed by `dbN1_EntryOk`, with the post `dbN1_BlockPostN`. -/
noncomputable def dbN1_conv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} (W : Mem → OSState → List Val → Prop)
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (fun m os args => dbN1_BlockPreOld prog gEnv m0 os0 m os args ∧ W m os args)
      (dbM3_BlockPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (fun m os args => (DeflateBlockPre prog gEnv m0 os0 m os args ∧ W m os args) ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => ⟨dbN1_blockPreOld_of_new hp.1.1 hp.2, hp.1.2⟩)
    (fun _ _ _ _ _ _ hp hpo => ⟨hpo, dbN1_slackOut hp.1.1 hp.2 hpo.1.1⟩)
    (fun {mc m os args bs} hs hp => by
      have hm := f.spec.pre_mono (m_clean := mc) (m := m) (os := os) (args := args) bs hs.next_le hs.abs_clean
        hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq] at hm
      have q := hm ⟨dbN1_blockPreOld_of_new hp.1.1 hp.2, hp.1.2⟩
      have t := dbN1_entry_mono hs hp.1.1
      have he := t.1 hp.2
      exact ⟨⟨dbN1_blockPre_of_old q.1 he (t.2 (dbN1_acc_of_new hp.1.1)), q.2⟩, he⟩)
    (fun {mc m m' os os' args rv bs} hs hp hpo => by
      have hm := f.spec.post_stack (m_clean := mc) (m := m) (m' := m') (os := os) (os' := os') (args := args)
        (rv := rv) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq, f.post_eq] at hm
      exact hm ⟨dbN1_blockPreOld_of_new hp.1.1 hp.2, hp.1.2⟩ hpo.1)
    (fun {mc m ma os os' args rv bs} hs hp hpo => by
      have hm := f.spec.post_drop (m_clean := mc) (m := m) (m_after := ma) (os := os) (os' := os') (args := args)
        (rv := rv) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq, f.post_eq] at hm
      have q := hm ⟨dbN1_blockPreOld_of_new hp.1.1 hp.2, hp.1.2⟩ hpo.1
      exact ⟨q, dbN1_slackOut hp.1.1 hp.2 q.1.1⟩)

/-- The `DeflateFastPre` wrapper (`level > 0 ∧ match_available = 0`). -/
abbrev dbN1_WFast (prog : Prog) : Mem → OSState → List Val → Prop := fun m _ args =>
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl ∧
    readIntField? prog.tags m sPtr "internal_state" "match_available" = some 0

/-- The `DeflateLevelPosPre` wrapper (`level > 0`). -/
abbrev dbN1_WLvl (prog : Prog) : Mem → OSState → List Val → Prop := fun m _ args =>
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl

/-- The slow wrapper: `level > 0` plus M22 (`dbTF_SlowPreOld`'s `W`). -/
abbrev dbTF_WSlow (prog : Prog) : Mem → OSState → List Val → Prop := fun m _ args =>
  (∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl) ∧
  ∀ stBid flush, args = [.ptr stBid 0, .int .i32 flush] → dbTF_M22 prog.tags m stBid

theorem dbTF_m22_of_slowPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} (hp : DeflateSlowPre prog gEnv m0 os0 m os args) :
    ∀ stBid flush, args = [.ptr stBid 0, .int .i32 flush] → dbTF_M22 prog.tags m stBid := by
  intro stBid flush ha
  obtain ⟨sPtr, fl, lvl, stg, ha', hl, hl4, hs1, hs2, hs3⟩ := hp.2
  have e := (List.cons.inj (ha'.symm.trans ha)).1
  subst e
  exact ⟨lvl, stg, hl, hl4, hs1, hs2, hs3⟩

/-- `deflate_huff`: Phase-2 frozen `DeflateFastPre` (narrowed by `dbN1_EntryOk`). -/
noncomputable def dbN1_deflateHuffSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (fun m os args => DeflateFastPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbN1_conv (dbN1_WFast prog) (dbM3_deflateHuffSpec h userExt)

/-- `deflate_rle`: Phase-2 frozen `DeflateFastPre` (narrowed by `dbN1_EntryOk`). -/
noncomputable def dbN1_deflateRleSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (fun m os args => DeflateFastPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbN1_conv (dbN1_WFast prog) (dbM3_deflateRleSpec h userExt)

/-- `deflate_fast`: Phase-2 frozen `DeflateFastPre` (narrowed by `dbN1_EntryOk`; open `hLmEff`, `hM11`). -/
noncomputable def dbN1_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (fun m os args => DeflateFastPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbN1_conv (dbN1_WFast prog) (dbM3_deflateFastSpec h userExt hLmEff hM11)

/-- `deflate_slow`: Phase-2 frozen `DeflateLevelPosPre` (weaker than `DeflateSlowPre`), narrowed by
`dbN1_EntryOk`; open as in `dbFin_deflateSlowSpecM`. -/
noncomputable def dbN1_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hHor : dbM2_SlowHorizon prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (fun m os args => (DeflateBlockPre prog gEnv m0 os0 m os args ∧ dbTF_WSlow prog m os args) ∧
        dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) :=
  dbN1_conv (dbTF_WSlow prog) (dbFin_deflateSlowSpecM h userExt hLmEff hHor hFl hMa hLv)

/-- Strengthen the precondition of a frozen call spec. -/
noncomputable def dbN1_strengthenPre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {P Q : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn P Post)
    (hQP : ∀ m os args, Q m os args → P m os args)
    (hmono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Q m_clean os args → Q m os args) :
    FrozenCallSpec prog cfg ext fn Q Post :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => hQP _ _ _ hp) (fun _ _ _ _ _ _ _ hpo => hpo) hmono
    (fun {mc m m' os os' args rv bs} hs hp hpo => by
      have hm := f.spec.post_stack (m_clean := mc) (m := m) (m' := m') (os := os) (os' := os') (args := args)
        (rv := rv) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq, f.post_eq] at hm
      exact hm (hQP _ _ _ hp) hpo)
    (fun {mc m ma os os' args rv bs} hs hp hpo => by
      have hm := f.spec.post_drop (m_clean := mc) (m := m) (m_after := ma) (os := os) (os' := os') (args := args)
        (rv := rv) bs hs.next_le hs.abs_clean hs.agree hs.lt_next hs.is_stack
      rw [f.pre_eq, f.post_eq] at hm
      exact hm (hQP _ _ _ hp) hpo)

/-- The state block is unchanged by a stack-slot extension. -/
theorem dbN1_stAgree {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : DeflateBlockPre prog gEnv m0 os0 m_clean os args) :
    ∃ (stBid : BlockId) (fl : BitVec IntKind.i32.bits), args = [.ptr stBid 0, .int .i32 fl] ∧
      m.blocks stBid = m_clean.blocks stBid := by
  rcases hp with ⟨_, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, -, -, -, hinv, -⟩
  subst hsp
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  exact ⟨dw.stBid, flush, hargs, hslot.agree dw.stBid (hslot.not_mem_of_some hs0)⟩

/-- `deflate_slow` over the Phase-2 frozen `DeflateSlowPre` (M22), narrowed by `dbN1_EntryOk`
(`hLv` is still threaded: the chain does not yet read M22 from the pre). -/
noncomputable def dbN1_deflateSlowSpecS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hHor : dbM2_SlowHorizon prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (fun m os args => DeflateSlowPre prog gEnv m0 os0 m os args ∧ dbN1_EntryOk prog m args)
      (dbN1_BlockPostN prog gEnv m0 os0) := by
  let f := dbN1_deflateSlowSpec h userExt hLmEff hHor hFl hMa hLv
  refine dbN1_strengthenPre f (fun _ _ _ hp => ⟨⟨hp.1.1.1, hp.1.1.2, dbTF_m22_of_slowPre hp.1⟩, hp.2⟩) ?_
  intro mc m os args bs hs hp
  have hm := f.spec.pre_mono (m_clean := mc) (m := m) (os := os) (args := args) bs hs.next_le hs.abs_clean
    hs.agree hs.lt_next hs.is_stack
  rw [f.pre_eq] at hm
  have q := hm ⟨⟨hp.1.1.1, hp.1.1.2, dbTF_m22_of_slowPre hp.1⟩, hp.2⟩
  obtain ⟨stBid, fl, hargs, heq⟩ := dbN1_stAgree hs hp.1.1.1
  obtain ⟨sPtr, flush, lvl, stg, ha, hl, hl4, hs1, hs2, hs3⟩ := hp.1.2
  have e := (List.cons.inj (ha.symm.trans hargs)).1
  subst e
  exact ⟨⟨⟨q.1.1, q.1.2.1⟩, _, flush, lvl, stg, ha, (readIntField?_congr_block _ heq).trans hl, hl4,
    (readIntField?_congr_block _ heq).trans hs1, hs2, hs3⟩, q.2⟩

/-- The Phase-2 block-post clauses the chain does not prove yet: the finish clause (`r ∈ {2,3}` →
`match_available = 0 ∧ sym_next = 0 ∧ block_start = strstart`), clause 21 (`need_more` with output space →
nothing pending), clause 23 (strict emit-tuple decrease whenever output was produced and `r ∈ {0,1}`), and
the M6-pinned footprint witness. -/
def dbN1_PostOpen (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (args : List Val) (ret : Val)
    (m' : Mem) (os' : OSState) : Prop :=
  ∀ (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (r : BitVec IntKind.u32.bits) sb soff,
    args = [.ptr stBid 0, .int .i32 flush] → ret = .int .u32 r →
    readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    (r.toInt = 2 ∨ r.toInt = 3 →
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "match_available" = some 0 ∧
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some 0 ∧
      readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "block_start" =
        (readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "strstart").map Nat.cast) ∧
    (r.toInt = 0 → ∀ aO' p', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "pending" = some p' → aO' ≠ 0 → p' = 0) ∧
    (∀ (dw : DeflateWitness) aI aI' aO aO', dw.stBid = stBid → 0 ≤ flush.toInt → flush.toInt ≤ 5 →
      (r.toInt = 0 ∨ r.toInt = 1) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' < aO →
      Tuple5Lt (deflateEmitTuple prog.tags m' dw aI' flush.toInt) (deflateEmitTuple prog.tags m dw aI flush.toInt)) ∧
    (∃ dw : DeflateWitness, ∃ nextOut availOut availOut' mr mb, dw.stBid = stBid ∧
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' ∧
      LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)))

/-- The proved post plus exactly `dbN1_PostOpen` is the Phase-2 frozen block post (clause 20 from `dbM3_X`,
clause 22 vacuous under `dbN1_EntryOk`, I11 from `dbN1_SlackOut`). -/
theorem dbN1_frozenPost_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (he : dbN1_EntryOk prog m args)
    (hpo : dbN1_BlockPostN prog gEnv m0 os0 m os args rv m' os')
    (ho : dbN1_PostOpen prog gEnv m os args rv m' os') :
    FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m' os' := by
  have hsl := hpo.2
  obtain ⟨⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, _hslk⟩, _fz⟩, hx⟩ := hpo.1
  subst hsp hstrm
  have hstrmR := hinv.1.2.2.2.2.2.2.2.1
  obtain ⟨of1, of21, of23, dw2, nO2, aO2, aO2', mr, mb, e2, hinv2, f3, f4, f5, heff, htouch⟩ :=
    ho dw.stBid flush r sb soff hargs hret hstrmR
  have hslN : DeflateRestSlack prog.tags m' dw := hsl dw (by rw [hargs]; rfl)
  refine ⟨⟨hos, hlib, _, flush, _, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', look', mav', pend', r,
    hargs, rfl, rfl, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao, r_ni', r_ai', r_no', r_ao',
    r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt, hr13,
    fun h => ⟨Option.some.inj (r_mav'.symm.trans (of1 h).1), (of1 h).2.1, (of1 h).2.2⟩,
    fun h1 => ⟨hr1 h1, ?_⟩,
    fun h0 hne => of21 h0 aO' pend' r_ao' r_pd' hne,
    fun _ _ _ h6 => absurd rfl ((he _ _ hargs).1 666 h6),
    fun h0 h5 hr01 hlt => of23 dw aI aI' aO aO' rfl h0 h5 hr01 r_ai r_ai' r_ao r_ao' hlt,
    hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslN⟩,
    dw2, sb, soff, nO2, aO2, aO2', mr, mb, by rw [hargs, e2]; rfl, by rw [e2]; exact hstrmR,
    hinv2, f3, f4, f5, heff, htouch⟩
  have hr1v : r = 1 := BitVec.eq_of_toInt_eq (by rw [h1]; decide)
  exact (hx.1 _ flush hargs (by rw [hret, hr1v])).2

end Zlib.Proof
