import Zlib.Proof.DeflateApiParams22

/-!
# `deflateParams` segment 4b–4d (`Zlib.Proof.DeflateApiParams23`): the S7a then-block

`{ if (s->matches == 1) slide_hash(s); else CLEAR_HASH(s); s->matches = 0; }` for old level 0, `matches ≠ 0`.
`DapR6`: the state after the inner `if` (chains valid for any level, strict head bound).  `dap_matches0`: the store
`s->matches = 0` turns `DapR6` into `DapR7`.  `dapInnerHyp_of`: `DapInnerHyp` from the two branch segments
`DapSlideHyp` / `DapClearHyp`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateApi
  Zlib.Proof.GzlibCore

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

structure DapR6 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m1 m2 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) : Prop where
  pre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st]
  post1 : ∃ r0 : BitVec 32,
    FrozenDeflateParamsPost prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r0) m1 os
  inv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw
  slk1 : DeflateRestSlack prog.tags m1 dw
  lib2 : LibGlobalsOk prog gEnv m0 os0 m2 os
  eff2 : LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid ∨ b = dw.prevBid)
    (fun _ => False) (fun _ => False)
  rf2 : ∀ fld, fld ∉ dapW → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
    readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld
  mid2 : MidBytesEq m1 m2 dw.stBid
  sa2 : StructAt prog.tags m2 dw.stBid 0 internalStateSchema true FieldVals.empty
  range : 0 ≤ lv'.toInt ∧ lv'.toInt ≤ 9 ∧ 0 ≤ st.toInt ∧ st.toInt ≤ 4
  lvne : lv'.toInt ≠ 0
  sl2 : ∃ sl, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "slid" = some sl ∧ (sl = 0 ∨ sl = 1)
  prv2 : ∀ wsize, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    HeapRwBlock m2 dw.prevBid (2 * wsize) 2 ∧
    (∀ pblk, m2.blocks dw.prevBid = some pblk → pblk.baseAddr.toNat % 2 = 0) ∧
    NonPtrBytes m2 dw.prevBid (2 * wsize)
  hd2 : ∀ wsize hsize, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    ∃ hblk, m2.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
      2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧ hblk.baseAddr.toNat % 2 = 0 ∧
      (∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        hv.toNat < 2 * wsize)
  vpc : ∀ wsize hsize strstart insert,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
    ValidPrevChain prog.tags m2 dw.headBid dw.prevBid hsize wsize strstart ∧
    (∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + insert < strstart))
  hz2 : ∀ hsize strstart lookahead,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 3 ≤ strstart + lookahead)
  match2 : ∀ matchLen matchAvail lookahead lastFlush blockStart strstart insert,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some matchLen →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some matchAvail →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lastFlush →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some blockStart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
    (3 ≤ matchLen → matchAvail = 1 ∧ matchLen ≤ lookahead + 1) ∧
    (matchAvail = 1 →
      4 ≤ lv'.toInt ∧ st.toInt ≠ 2 ∧ st.toInt ≠ 3 ∧ lastFlush ≠ -2 ∧ blockStart ≤ (strstart : Int)) ∧
    (3 ≤ lookahead → insert = 0)
  idle2 : ∀ lookahead lastFlush blockStart strstart,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lastFlush →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some blockStart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    (lastFlush = -2 → lookahead = 0 ∧ blockStart = (strstart : Int))

theorem dap_bytes_mid_m {tags : TypeEnv} {m2 m3 : Mem} {b : BlockId}
    (hok : StructLayoutOK tags internalStateSchema)
    (hout : StBytesOutside m2 m3 b 0 internalStateSchema ["matches"])
    (hsome : ∀ blk, m2.blocks b = some blk → ∃ blk', m3.blocks b = some blk') :
    MidBytesEq m2 m3 b := by
  intro blk hblk
  obtain ⟨blk', hblk'⟩ := hsome blk hblk
  obtain ⟨hmeta, hbytes⟩ := hout blk blk' hblk hblk'
  refine ⟨blk', hblk', hmeta, fun i _ h2 => hbytes i fun f hf hmem => ?_⟩
  have hfeq := hok.field?_of_mem hf
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  rw [h0, Nat.zero_add]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rw [hmem] at hfeq
  have hfd : internalStateSchema.field? "matches" = some ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega

set_option hygiene false in
local macro "shb_eq_step' " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
  focus (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

/-- `s->matches = 0;` -/
theorem dap_matches0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) {K : ContPost}
    {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {fnm : String}
    (R : DapR6 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw)
    (hK : ∀ m3, DapR7 prog gEnv m0 os0 m m1 m3 os sb soff lv st lv' dw →
      K.normal ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m3, os⟩) :
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32) K
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m2, os⟩
      [.expr (.assign .eq ((CExpr.var "s").arrow "matches") (.lit 0))] := by
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have shb0 : SymHeap1B prog.tags m2 os m2 os dw.stBid 0 internalStateSchema FieldVals.empty [] :=
    SymHeap1B.init R.sa2
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  rw [vcExprR_lit_mk]
  shb_eq_step' shb0 , "matches"
  apply hK
  have hF : ∀ fld, fld ≠ "matches" → readField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    shb0.sh.readField?_unchanged hcomp rfl (by simpa using hf)
  have hFN : ∀ fld, fld ≠ "matches" → readNatField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readNatField?; rw [hF f hf]
  have hFI : ∀ fld, fld ≠ "matches" → readIntField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readIntField?; rw [hF f hf]
  have hM : readNatField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" "matches" = some 0 :=
    shb0.sh.sAt.readNatField?_u32 (fld := "matches") (hf := by deflate_schema_field_tac) (hn := by decide)
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := R.inv1.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, _, _, _, _⟩ := hnd
  obtain ⟨hbk, hhb, _⟩ := DeflateStateInv.owned_heap R.inv1 dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pvk, hpv, _⟩ := DeflateStateInv.owned_heap R.inv1 dw.prevBid (by simp [DeflateWitness.ownedList])
  obtain ⟨hbk2, hhb2, _⟩ := R.eff2.2.2.2.1 dw.headBid hbk hhb (Or.inr (Or.inr (Or.inl rfl))) id
  obtain ⟨pvk2, hpv2, _⟩ := R.eff2.2.2.2.1 dw.prevBid pvk hpv (Or.inr (Or.inr (Or.inr rfl))) id
  have hdh : m_cur.blocks dw.headBid = m2.blocks dw.headBid :=
    shb0.sh.eff_block.2.2.1 _ (by simp [hhb2]) (touchesBlock_nil _) (Ne.symm n3) id
  have hdp : m_cur.blocks dw.prevBid = m2.blocks dw.prevBid :=
    shb0.sh.eff_block.2.2.1 _ (by simp [hpv2]) (touchesBlock_nil _) (Ne.symm n2) id
  refine ⟨R.pre, R.post1, R.inv1, R.slk1, shb0.sh.libGlobalsOk R.lib2,
    LocalEffect.trans_blocks_noAlloc R.eff2 shb0.sh.eff_block (fun _ h => h) (fun _ h => Or.inl h),
    fun fld hf => (hF fld (fun he => hf (he ▸ by simp [dapW]))).trans (R.rf2 fld hf),
    R.mid2.trans (dap_bytes_mid_m hok_d shb0.bytesOut (fun _ _ => shb0.sh.sAt.blk_some)),
    ⟨shb0.sh.sAt.layoutOK, shb0.sh.sAt.cell, fun _ _ _ hv => by simp [FieldVals.empty] at hv⟩,
    R.range, (let ⟨x, h1, h2⟩ := R.sl2; ⟨x, (hFI _ (by decide)).trans h1, h2⟩), ⟨0, hM⟩,
    fun ws hws => ?_, fun ws hs hws hhs => ?_, ?_, ?_, ?_, ?_, ?_, fun h0 => absurd h0 R.lvne⟩
  · obtain ⟨⟨pb, hpb2, k1, k2, k3, k4⟩, hal, hnp⟩ := R.prv2 ws hws
    exact ⟨⟨pb, hdp.trans hpb2, k1, k2, k3, k4⟩, fun pblk hp => hal pblk (hdp ▸ hp), hnp.congr_block hdp⟩
  · obtain ⟨hb, hb2, k1, k2, k3, k4, k5, hrd⟩ := R.hd2 ws hs hws hhs
    exact ⟨hb, hdh.trans hb2, k1, k2, k3, k4, k5, fun i hi =>
      let ⟨hv, a, b⟩ := hrd i hi; ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact a, b⟩⟩
  · intro mt ws hs ss ins _ f3 f4 f5 f6
    rw [hFN _ (by decide)] at f3 f4 f5 f6
    obtain ⟨c1, _⟩ := R.vpc ws hs ss ins f3 f4 f5 f6
    exact ⟨fun _ => c1.congr_blocks hdh hdp, fun ha => absurd ha.1 R.lvne⟩
  · intro ml ma lk lf bs ss ins f1 f2 f3 f5 f6 f7 f8
    rw [hFN _ (by decide)] at f1 f3 f7 f8; rw [hFI _ (by decide)] at f2 f5 f6
    exact R.match2 ml ma lk lf bs ss ins f1 f2 f3 f5 f6 f7 f8
  · intro mt hs ws ss ins _ f3 f4 f5 f6
    rw [hFN _ (by decide)] at f3 f4 f5 f6
    obtain ⟨_, c2⟩ := R.vpc ws hs ss ins f4 f3 f5 f6
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 R.lvne⟩
    obtain ⟨hv, hrv, hlt2⟩ := c2 i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact hrv, hlt2⟩
  · intro mt hs ws ss lk _ f3 _ f5 f6
    rw [hFN _ (by decide)] at f3 f5 f6
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 R.lvne⟩
    obtain ⟨hv, hrv, hlt2⟩ := R.hz2 hs ss lk f3 f5 f6 i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact hrv, hlt2⟩
  · intro lk lf bs ss f1 f2 f3 f4
    rw [hFN _ (by decide)] at f1 f4; rw [hFI _ (by decide)] at f2 f3
    exact ⟨fun h0 => absurd h0 R.lvne, R.idle2 lk lf bs ss f1 f2 f3 f4⟩

end Zlib.Proof.DeflateApiParams
