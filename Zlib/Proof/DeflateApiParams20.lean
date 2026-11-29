import Zlib.Proof.DeflateApiParams19

/-!
# `deflateParams` segment 4e (`Zlib.Proof.DeflateApiParams20`): `s->level = level;` and the four
`configuration_table[level]` parameter stores

`DapR7`: the state after S7a (memory `m2'`): as `DapR8` but before the stores, with the level-indexed clauses
already in the form of the new level `lv'`.  `dap_tail5` runs the five stores and yields `DapR8`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateApi

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

structure DapR7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m1 m2 : Mem) (os : OSState)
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
  sl2 : ∃ sl, readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "slid" = some sl ∧ (sl = 0 ∨ sl = 1)
  mt2 : ∃ x, readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some x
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
  chain2 : ∀ matches_ wsize hsize strstart insert,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
    ((lv'.toInt ≠ 0 ∨ matches_ = 0) → ValidPrevChain prog.tags m2 dw.headBid dw.prevBid hsize wsize strstart) ∧
    (lv'.toInt = 0 ∧ matches_ = 1 → SlidOnceValid prog.tags m2 dw.headBid dw.prevBid hsize wsize strstart insert)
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
  strict2 : ∀ matches_ hsize wsize strstart insert,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
    ((lv'.toInt ≠ 0 ∨ matches_ = 0) →
      ∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + insert < strstart)) ∧
    (lv'.toInt = 0 ∧ matches_ = 1 → SlidOnceValid prog.tags m2 dw.headBid dw.prevBid hsize wsize strstart insert)
  hz2 : ∀ matches_ hsize wsize strstart lookahead,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
    ((lv'.toInt ≠ 0 ∨ matches_ = 0) →
      ∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + 3 ≤ strstart + lookahead)) ∧
    (lv'.toInt = 0 ∧ matches_ = 1 →
      ∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat ≤ wsize ∨ hv.toNat - wsize + 3 ≤ strstart + lookahead))
  idle2 : ∀ lookahead lastFlush blockStart strstart,
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lastFlush →
    readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some blockStart →
    readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
    (lv'.toInt = 0 → lookahead = 0 ∧ 0 ≤ blockStart) ∧
    (lastFlush = -2 → lookahead = 0 ∧ blockStart = (strstart : Int))
  i3 : lv'.toInt = 0 → ∀ sn, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
    sn = 0

/-- The five stores of S7b–S7c (the then-block after the inner `if`). -/
def dapTail5 : List AnnStmt :=
  match dapLevelThen with
  | .block (_ :: l) => l
  | _ => []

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

def dapW5 : List String := ["max_chain_length", "nice_match", "good_match", "max_lazy_match", "level"]

theorem dap_bytes_mid5 {tags : TypeEnv} {m2 m3 : Mem} {b : BlockId}
    (hok : StructLayoutOK tags internalStateSchema)
    (hout : StBytesOutside m2 m3 b 0 internalStateSchema dapW5)
    (hsome : ∀ blk, m2.blocks b = some blk → ∃ blk', m3.blocks b = some blk') :
    MidBytesEq m2 m3 b := by
  intro blk hblk
  obtain ⟨blk', hblk'⟩ := hsome blk hblk
  obtain ⟨hmeta, hbytes⟩ := hout blk blk' hblk hblk'
  refine ⟨blk', hblk', hmeta, fun i h1 _ => hbytes i fun f hf hmem => ?_⟩
  have hfeq := hok.field?_of_mem hf
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  rw [h0, Nat.zero_add]
  simp only [dapW5, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hn | hn | hn | hn | hn <;> rw [hn] at hfeq
  · have hfd : internalStateSchema.field? "max_chain_length" = some ⟨"max_chain_length", 188, .typedef "uInt" (.int .u32), 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "nice_match" = some ⟨"nice_match", 208, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "good_match" = some ⟨"good_match", 204, .typedef "uInt" (.int .u32), 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "max_lazy_match" = some ⟨"max_lazy_match", 192, .typedef "uInt" (.int .u32), 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "level" = some ⟨"level", 196, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega

theorem dap_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) {K : ContPost}
    {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st lv' : BitVec IntKind.i32.bits}
    {dw : DeflateWitness} {fnm : String}
    (R : DapR7 prog gEnv m0 os0 m m1 m2 os sb soff lv st lv' dw)
    (hK : ∀ m3, DapR8 prog gEnv m0 os0 m m1 m3 os sb soff lv st lv' dw →
      K.normal ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m3, os⟩) :
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32) K
      ⟨dapRegs3 sb soff lv' st dw.stBid fnm, [], m2, os⟩ dapTail5 := by
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  have shb0 : SymHeap1B prog.tags m2 os m2 os dw.stBid 0 internalStateSchema FieldVals.empty [] :=
    SymHeap1B.init R.sa2
  obtain ⟨b_ct, blk_ct, hlu_ct, hm0_ct, hro_ct, _, hsz_ct, _, hct_rows⟩ := h.configuration_table_prop
  obtain ⟨a1, a2, a3, a4⟩ := R.range
  dsimp only [dapTail5, dapLevelThen, dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [List.drop]
  -- `s->level = level;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  rw [vcExprR_var_mk]
  dapi_steps
  first
    | refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    | refine ⟨List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only
  shb_eq_step' shb0 , "level"
  -- `s->max_lazy_match = configuration_table[level].max_lazy;`
  have hush : ∀ (mm : Mem) (off : Int64), Sem.readVal prog.tags mm b_ct off (.typedef "ush" (.int .u16)) =
      Sem.readVal prog.tags mm b_ct off (.int .u16) := fun mm off => by
    unfold Sem.readVal; simp only [CTy.unqual]
  obtain ⟨gl, ml, nl, mcv, _, hgl, hml, hnl, hmcv, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hct_rows lv'.toInt.toNat (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  have hm_ct : m_cur.blocks b_ct = some blk_ct :=
    libGlobals_ro_block_eq_dw h (shb0.sh.libGlobalsOk R.lib2) hm0_ct hro_ct
  refine dap_cfg_var (lvl := lv'.toInt) (fd := ⟨"max_lazy", 2, .typedef "ush" (.int .u16), 2, 2⟩) (rv := .int .u16 ml)
    h hlu_ct hm_ct hsz_ct (by simp [dapRegs3]) (by simp [dapRegs3, BitVec.ofInt_toInt]) (by simp) a1 a2 rfl (Or.inr rfl)
    (by rw [hush, readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; exact hml) ?_
  shb_eq_step' shb0 , "max_lazy_match"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  have hm_ct : m_cur.blocks b_ct = some blk_ct :=
    libGlobals_ro_block_eq_dw h (shb0.sh.libGlobalsOk R.lib2) hm0_ct hro_ct
  refine dap_cfg_var (lvl := lv'.toInt) (fd := ⟨"good_length", 0, .typedef "ush" (.int .u16), 2, 2⟩) (rv := .int .u16 gl)
    h hlu_ct hm_ct hsz_ct (by simp [dapRegs3]) (by simp [dapRegs3, BitVec.ofInt_toInt]) (by simp) a1 a2 rfl (Or.inr rfl)
    (by rw [hush, readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; simpa using hgl) ?_
  shb_eq_step' shb0 , "good_match"
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  have hm_ct : m_cur.blocks b_ct = some blk_ct :=
    libGlobals_ro_block_eq_dw h (shb0.sh.libGlobalsOk R.lib2) hm0_ct hro_ct
  refine dap_cfg_var (lvl := lv'.toInt) (fd := ⟨"nice_length", 4, .typedef "ush" (.int .u16), 2, 2⟩) (rv := .int .u16 nl)
    h hlu_ct hm_ct hsz_ct (by simp [dapRegs3]) (by simp [dapRegs3, BitVec.ofInt_toInt]) (by simp) a1 a2 rfl (Or.inr rfl)
    (by rw [hush, readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; exact hnl) ?_
  shb_eq_step' shb0 , "nice_match"
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb0
  have hm_ct : m_cur.blocks b_ct = some blk_ct :=
    libGlobals_ro_block_eq_dw h (shb0.sh.libGlobalsOk R.lib2) hm0_ct hro_ct
  refine dap_cfg_var (lvl := lv'.toInt) (fd := ⟨"max_chain", 6, .typedef "ush" (.int .u16), 2, 2⟩) (rv := .int .u16 mcv)
    h hlu_ct hm_ct hsz_ct (by simp [dapRegs3]) (by simp [dapRegs3, BitVec.ofInt_toInt]) (by simp) a1 a2 rfl (Or.inr rfl)
    (by rw [hush, readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; exact hmcv) ?_
  shb_eq_step' shb0 , "max_chain_length"
  apply hK
  have hF : ∀ fld, fld ∉ dapW5 → readField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    shb0.sh.readField?_unchanged hcomp rfl (by simpa [dapW5] using hf)
  have hFN : ∀ fld, fld ∉ dapW5 → readNatField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readNatField?; rw [hF f hf]
  have hFI : ∀ fld, fld ∉ dapW5 → readIntField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun f hf => by
    unfold readIntField?; rw [hF f hf]
  have hlvI : (BitVec.ofInt 32 lv'.toInt).toInt = lv'.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := lv'))
  have hL : readIntField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" "level" = some lv'.toInt :=
    shb0.sh.sAt.readIntField?_i32 (fld := "level") (hf := by deflate_schema_field_tac) (hz := hlvI)
  have hW5 : ∀ f, f ∈ dapW5 → f ∈ dapW := by
    intro f hf
    simp only [dapW5, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [dapW]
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
    fun fld hf => (hF fld (fun hm => hf (hW5 fld hm))).trans (R.rf2 fld hf),
    R.mid2.trans (dap_bytes_mid5 hok_d shb0.bytesOut (fun _ _ => shb0.sh.sAt.blk_some)),
    ⟨shb0.sh.sAt.layoutOK, shb0.sh.sAt.cell, fun _ _ _ hv => by simp [FieldVals.empty] at hv⟩,
    hL, ⟨a1, a2, a3, a4⟩,
    ⟨_, shb0.sh.sAt.readNatField?_u32 (fld := "max_chain_length") (hf := by deflate_schema_field_tac) (hn := rfl)⟩,
    ⟨_, shb0.sh.sAt.readNatField?_u32 (fld := "max_lazy_match") (hf := by deflate_schema_field_tac) (hn := rfl)⟩,
    ⟨_, shb0.sh.sAt.readNatField?_u32 (fld := "good_match") (hf := by deflate_schema_field_tac) (hn := rfl)⟩,
    ⟨_, shb0.sh.sAt.readIntField?_i32 (fld := "nice_match") (hf := by deflate_schema_field_tac) (hz := rfl)⟩,
    (let ⟨x, h1, h2⟩ := R.sl2; ⟨x, (hFI _ (by decide)).trans h1, h2⟩),
    (let ⟨x, h1⟩ := R.mt2; ⟨x, (hFN _ (by decide)).trans h1⟩),
    fun ws hws => ?_, fun ws hs hws hhs => ?_, ?_, ?_, ?_, ?_, R.i3⟩
  · obtain ⟨⟨pb, hpb2, k1, k2, k3, k4⟩, hal, hnp⟩ := R.prv2 ws hws
    exact ⟨⟨pb, hdp.trans hpb2, k1, k2, k3, k4⟩, fun pblk hp => hal pblk (hdp ▸ hp), hnp.congr_block hdp⟩
  · obtain ⟨hb, hb2, k1, k2, k3, k4, k5, hrd⟩ := R.hd2 ws hs hws hhs
    exact ⟨hb, hdh.trans hb2, k1, k2, k3, k4, k5, fun i hi =>
      let ⟨hv, a, b⟩ := hrd i hi; ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact a, b⟩⟩
  · intro lvl mt ws hs ss ins f1 f2 f3 f4 f5 f6
    rw [hL] at f1; injection f1 with e; subst e
    rw [hFN _ (by decide)] at f2 f3 f4 f5 f6
    obtain ⟨c1, c2⟩ := R.chain2 mt ws hs ss ins f2 f3 f4 f5 f6
    exact ⟨fun ho => (c1 ho).congr_blocks hdh hdp, fun ha => (c2 ha).congr_blocks hdh hdp⟩
  · intro ml ma lk lvl lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8
    rw [hL] at f4; injection f4 with e; subst e
    rw [hFN _ (by decide)] at f1 f3 f7 f8; rw [hFI _ (by decide)] at f2 f5 f6
    exact R.match2 ml ma lk lf bs ss ins f1 f2 f3 f5 f6 f7 f8
  · refine ⟨?_, ?_⟩
    · intro lvl mt hs ws ss ins f1 f2 f3 f4 f5 f6
      rw [hL] at f1; injection f1 with e; subst e
      rw [hFN _ (by decide)] at f2 f3 f4 f5 f6
      obtain ⟨hh1, hh2⟩ := R.strict2 mt hs ws ss ins f2 f3 f4 f5 f6
      refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hdh hdp⟩
      obtain ⟨hv, hrv, hlt2⟩ := hh1 ho i hi'
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact hrv, hlt2⟩
    · intro lvl mt hs ws ss lk f1 f2 f3 f4 f5 f6
      rw [hL] at f1; injection f1 with e; subst e
      rw [hFN _ (by decide)] at f2 f3 f4 f5 f6
      obtain ⟨hh1, hh2⟩ := R.hz2 mt hs ws ss lk f2 f3 f4 f5 f6
      refine ⟨fun ho i hi' => ?_, fun ha i hi' => ?_⟩
      · obtain ⟨hv, hrv, hlt2⟩ := hh1 ho i hi'
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact hrv, hlt2⟩
      · obtain ⟨hv, hrv, hlt2⟩ := hh2 ha i hi'
        exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hdh]; exact hrv, hlt2⟩
  · intro lk lvl lf bs ss f1 f2 f3 f4 f5
    rw [hL] at f2; injection f2 with e; subst e
    rw [hFN _ (by decide)] at f1 f5; rw [hFI _ (by decide)] at f3 f4
    exact R.idle2 lk lf bs ss f1 f3 f4 f5
  done

end Zlib.Proof.DeflateApiParams
