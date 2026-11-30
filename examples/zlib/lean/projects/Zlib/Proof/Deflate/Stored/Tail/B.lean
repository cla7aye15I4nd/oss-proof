import Zlib.Proof.Deflate.Stored.Tail.W
import Zlib.Proof.Deflate.Stored.Tail.Inv
import Zlib.Proof.Core.ProgLookupAll

/-!
# `deflate_stored` tail segment B: `if (last) { s->bi_used = 8; return finish_done; }`
(`Zlib.Proof.DeflateStoredTailB`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Obligation: the `flush` early return (`dsT4`) from a `DsTailB` state with `last = 0`. -/
def DsTailT4VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailB prog gEnv m0 os0 s0 stBid flush s →
    s.regs.lookup "last" = some (.int .i32 0, .int .i32) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailC prog gEnv m0 os0 s0 stBid flush } s dsT4

/-- `s->bi_used = 8; return finish_done;` reduced to the block post at the written memory. -/
theorem ds_t3_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy))
    (hfd : r.lookup "finish_done" = none)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) (hsbo : sb ∉ dw.ownedList)
    (hk : ∀ m', SymHeap2 prog.tags m os m' os sb soff zStreamSchema FieldVals.empty []
        dw.stBid 0 internalStateSchema (FieldVals.empty.set "bi_used" (.int .i32 8)) ["bi_used"] →
      MemMutRange m m' dw.stBid 5944 5948 → Kc.onReturn (.int .u32 3) m' os) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os)
      [.expr (.assign .eq ((CExpr.var "s").arrow "bi_used") (.lit 8)),
       .returnStmt (some (.var "finish_done"))] := by
  have hokz := zStreamLayoutOK_of_init h
  have zs := TypedCell.to_structAt_empty hokz htc
  have ss := TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl ss
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fld := "bi_used") ss (by deflate_schema_field_tac) rfl (by decide)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut => ?_⟩
  have sh1 := sh0.step_writeField2 (fld := "bi_used") (by deflate_schema_field_tac) hs' hmut
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  refine vcExprR_var_enum h.base hfd rfl (by decide) enumConst_finish_done ?_
  simp only [show dsRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
  simp only [SymState.exitFn_of_stack_nil]
  exact hk m' sh1 hmut

/-- The `finish_done` return: block post after `s->bi_used = 8`. -/
theorem ds_post_finish_done {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mE m m' : Mem} {os : OSState}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hT : DsTailSt prog gEnv m0 os0 mE m os dw.stBid flush)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hstrm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hpd : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hsym : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hpb : ∃ pb, readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr pb 0) ∧
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr pb 0))
    (hlast : StoredLastFacts prog.tags m dw.stBid flush)
    (sh1 : SymHeap2 prog.tags m os m' os sb soff zStreamSchema FieldVals.empty []
      dw.stBid 0 internalStateSchema (FieldVals.empty.set "bi_used" (.int .i32 8)) ["bi_used"])
    (hmut : MemMutRange m m' dw.stBid 5944 5948)
    (hbv : ∃ bv, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8) :
    FrozenDeflateBlockPost prog gEnv m0 os0 mE os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 3) m' os := by
  have hcs := internalStateSchemaComplete_of_init h
  have hrf' : ∀ fld, fld ≠ "bi_used" → readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    sh1.readField?_unchanged2 hcs rfl (by simp [hf])
  have hN' : ∀ fld, fld ≠ "bi_used" → readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hrf' fld hf]
  have hI' : ∀ fld, fld ≠ "bi_used" → readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hrf' fld hf]
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have heq : ∀ x, x ≠ dw.stBid → m'.blocks x = m.blocks x := hmut.2.1
  have hsbE := heq sb hsb'.1
  obtain ⟨sblk, hsblk, hsk, hsp, hssz, hsal⟩ := hinv.1.2.1
  obtain ⟨sblk', hsblk', hmeta, _⟩ := hmut.2.2 sblk hsblk
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy prog.tags ty ≤ 5944 →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off h1 h2 ty hsz
    have hto := int64_ofNat_toInt_dw (n := off) (by omega)
    exact ds_readVal_memMut hmut hsblk (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; omega)
      (Or.inr (by rw [hto, Int.toNat_natCast]; omega))
  have hbu2 : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_used" = some 8 := by
    have hrf := sh1.s2.readField?_eq (fld := "bi_used") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readIntField?; rw [hrf]; rfl
  have hinv' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw :=
    ds_inv_setBiUsed hinv (fun fld _ => readField?_congr_block _ hsbE)
      (heq _ (fun e => hnd.1.1 e.symm)) (heq _ (fun e => hnd.1.2.1 e.symm))
      (heq _ (fun e => hnd.1.2.2.1 e.symm)) (heq _ (fun e => hnd.1.2.2.2 e.symm))
      ⟨sblk', hsblk', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hsp, by rw [hmeta.1]; exact hssz,
        by rw [hmeta.2.1]; exact hsal⟩
      hrf' hrv hbu2
  have hT' := ds_tailSt_stwrite hT hmut (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv.1 e.symm
      subst ed
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hinv.1.2.2.2.2.2.2.2.1)
      simp only [Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv')
    (fun fld hf => hrf' fld (fun e => by subst e; exact absurd hf (by decide)))
  -- facts at `m`
  have hT2 := hT
  obtain ⟨_, dwT, sbT, soffT, _, _, _, _, _, _, _, _, hstdT, hpreET, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfzT, _⟩ := hT2
  have hlvl0 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    obtain ⟨sP, fl, hargs, hlv⟩ := hpreET.1.2
    have e := (List.cons.inj hargs).1
    rw [← e, ← hstdT] at hlv
    unfold readIntField? at hlv ⊢
    rw [hstdT, hfzT "level" (by decide), ← hstdT]; exact hlv
  obtain ⟨hfl4, sbL, soffL, hstrmL, haiL, hbsL⟩ := hlast
  have esL := Option.some.inj (hstrmL.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esL
  obtain ⟨rfl, rfl⟩ := esL
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf, _, sg, _, _, _, hlf, _, _, _, hsg, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _, _,
    _, _, _, _, _, _, c7, _⟩
  have ebs := hbsL bsS ssS q1 q5
  have hidle := ((hinv.2.2.2 lkS 0 lf bsS ssS q7 hlvl0 hlf q1 q5).1 rfl).1
  subst hidle
  have hma0 : maS = 0 := by
    rcases c7 with h0 | h1
    · exact h0
    · exact absurd ((hinv.2.1.2.2 mlS maS 0 0 sg lf bsS ssS insS q2 q4 q7 hlvl0 hsg hlf q1 q5 q13).2.1 h1).1
        (by decide)
  subst hma0
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r3, _⟩
  obtain ⟨pb, hpb1, hpb2⟩ := hpb
  have epb := Option.some.inj (hpb1.symm.trans r3)
  simp only [Val.ptr.injEq, and_true] at epb
  subst epb
  have hslk' : DeflateRestSlack prog.tags m' dw := by
    obtain ⟨bv, hbv1, hbv2⟩ := hbv
    refine ds_restSlack_idle hinv' ((hN' "sym_next" (by decide)).trans hsym) (fun bks ss h1 h2 => ?_)
      ⟨bv, (hI' "bi_valid" (by decide)).trans hbv1, hbv2⟩ (ds_restX_of_tailSt hT')
    exact hbsL bks ss ((hI' "block_start" (by decide)).symm.trans h1) ((hN' "strstart" (by decide)).symm.trans h2)
  refine ds_blockPost_of_tail hT' (fun dw0 e0 => ds_restSlack_stBid e0 hslk') (by decide) (fun dw'' sb'' soff'' aInE aIn aOE aOut look mav e hinv'' _ _ _ hai
    _ hlk hmv => ?_)
  have ed := ds_dw_unique hinv''.1 hinv'.1 e.symm
  subst ed
  have es := Option.some.inj (hinv''.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1)
  simp only [Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have hai0 : aIn = 0 := Option.some.inj (hai.symm.trans (by
    unfold readNatField? at haiL ⊢; rw [readField?_congr_block _ hsbE]; exact haiL))
  subst hai0
  have hlk0 : look = 0 := Option.some.inj (hlk.symm.trans ((hN' "lookahead" (by decide)).trans q7))
  subst hlk0
  have hmv0 : mav = 0 := Option.some.inj (hmv.symm.trans ((hN' "match_available" (by decide)).trans
    (readNatField?_of_readIntField?_nonneg q4 (by decide))))
  subst hmv0
  have hss' := (hN' "strstart" (by decide)).trans q5
  have hbs' := (hI' "block_start" (by decide)).trans q1
  have hlv' := (hI' "level" (by decide)).trans hlvl0
  have hsym' := (hN' "sym_next" (by decide)).trans hsym
  have ht1 : (deflateEmitTuple prog.tags m' dw'' 0 flush.toInt).1 = 0 := by
    simp only [deflateEmitTuple]
    rw [(hN' "lookahead" (by decide)).trans q7, (hN' "match_available" (by decide)).trans
      (readNatField?_of_readIntField?_nonneg q4 (by decide)), hlv', hss', hbs', ebs]
    simp
  have ht2 : (deflateEmitTuple prog.tags m' dw'' 0 flush.toInt).2.1 = 0 := by
    simp only [deflateEmitTuple]; rw [hsym']; rfl
  refine ⟨0, (hN' "pending" (by decide)).trans hpd, fun _ => ⟨rfl, (hrf' "pending_out" (by decide)).trans hpb2,
    hsym', fun _ => by rw [hbs', hss', ebs]; rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, hsym', by rw [hbs', hss', ebs]; rfl⟩, fun h1 => absurd h1 (by decide),
    fun h1 => absurd h1 (by decide), fun _ _ h1 => absurd h1 (by decide), fun _ _ h1 => absurd h1 (by decide),
    fun h1 => absurd h1 (by decide), fun _ => hfl4, fun h1 => absurd h1 (by decide), fun _ _ => ?_⟩
  refine ⟨?_, fun h1 => absurd h1 (by decide), fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos (deflateEmitTuple prog.tags mE dw'' aInE flush.toInt).1 with h0 | h0
  · exact Or.inr ⟨ht1.trans h0.symm, Nat.le_trans (Nat.le_of_eq ht2) (Nat.zero_le _)⟩
  · exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ht1) h0)

theorem dsTailBVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hT4 : DsTailT4VC h userExt) : DsTailBVC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hB hR
  have hB' := hB
  obtain ⟨hstk, hos, hsr, _, hfd, _, ⟨l, hl, hl01, hlast⟩, hT, hpd, hsym, hpb, _, hbv, _⟩ := hB'
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hstk hos hsr hfd hl hlast hT hpd hsym hpb
  subst hstk
  rw [vcStmtListGen_cons_mk]
  unfold dsT3
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_var_mk (prog := prog) (cfg := zlibPointerConfig) (contracts := (dsSpecs h userExt).toContracts)
      (baseEnv := gEnv) (stk := []) (m := m) (os := os) hl rfl Val.noConfusion)
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · have hl1 : l = 1 := hl01.resolve_left hnz
    have hT2 := hT
    obtain ⟨_, dw, sb, soff, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, htc, hinv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT2
    subst hstd
    rw [vcStmtGen_block_cons_mk]
    exact ds_t3_body h userExt hsr hfd hinv htc hsbo (fun m' sh1 hmut => hR _ _ _ (by
      rw [← hos]
      exact ds_post_finish_done h hT hinv hsbo hinv.1.2.2.2.2.2.2.2.1 hpd hsym hpb (hlast hl1) sh1 hmut hbv))
  · have hz' : l = 0 := Classical.byContradiction hz
    subst hz'
    dsimp only
    rw [vcStmtListGen_singleton_mk]
    exact hT4 K s0 _ stBid flush mb used hr0 hs0 hent hB hl hR

end Zlib.Proof
