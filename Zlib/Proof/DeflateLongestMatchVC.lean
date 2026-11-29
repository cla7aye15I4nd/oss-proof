import Zlib.Proof.DeflateLongestMatchSpec

/-!
# `longest_match`: annotation, whole-function VC and `FrozenCallSpec`
(`Zlib.Proof.DeflateLongestMatchVC`)

`longestMatchSpec2` is the verified `FrozenCallSpec` for `longest_match` with post-condition
`FrozenLongestMatchPost`, under `LongestMatchPre2` = `LongestMatchPre` plus the clause that the
`z_stream` block reached through `s->strm` is not the state block itself. `LongestMatchPre` alone
does not state this; it is needed to show that the `s->match_start = cur_match` write leaves
`strm->state/zalloc/zfree/opaque/adler` unchanged (the `DeflateStateInvCore` part of
`DeflateMatchInv` after the call). The smallest correction to the frozen precondition is to add
`strmPtr = .ptr sb soff ∧ sb ∉ dw.ownedList` (as `LmInitPre` / `FillWindowPre` already do).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "lm_reg_tac" : tactic => `(tactic|
  (simp only [lmCRegs, lmRegs, lmSetSM, RegEnv.lookup_cons, RegEnv.set_cons, RegEnv.lookup_nil,
     string_beq_eq_decide, String.reduceEq, decide_true, decide_false, beq_self_eq_true,
     Bool.false_eq_true, ↓reduceIte]; try rfl))

/-! ## 1. Annotation -/

def lmAnnCfg (prog : Prog) : AnnConfig where
  loops := fun
    | 0 => some { inv := lmOuterInv prog, meas := lmOuterMeas }
    | 1 => some { inv := lmInnerInv, meas := lmInnerMeas }
    | _ => none

def lmAnn (prog : Prog) : AnnStmt :=
  annotateCStmt (lmAnnCfg prog) deflateTU_fn_longest_match.body

theorem lmAnn_erase (prog : Prog) : (lmAnn prog).erase = deflateTU_fn_longest_match.body :=
  erase_annotateCStmt (lmAnnCfg prog) deflateTU_fn_longest_match.body

def lmIf1 : AnnStmt :=
  .ifStmt (.binary .ge (.arrow (.var "s") "prev_length") (.arrow (.var "s") "good_match"))
    (.block [.expr (.assign .shrEq (.var "chain_length") (.lit 2))]) none

def lmIf2 : AnnStmt :=
  .ifStmt (.binary .gt (.cast uIntCTy (.var "nice_match")) (.arrow (.var "s") "lookahead"))
    (.expr (.assign .eq (.var "nice_match") (.cast (.int .i32) (.arrow (.var "s") "lookahead")))) none

def lmLoopAnn (prog : Prog) : AnnStmt :=
  .doWhileLoop lmBodyAnn (lmOuterCondE (.lit 0)) (lmOuterInv prog) lmOuterMeas

def lmDeclAnns : List AnnStmt :=
  [.decl { name := "chain_length", ty := .int .u32, init? := some (.expr (.arrow (.var "s") "max_chain_length")) },
   .decl { name := "scan", ty := .ptr bytefCTy, init? := some (.expr (.binary .add (.arrow (.var "s") "window") (.arrow (.var "s") "strstart"))) },
   .decl { name := "match", ty := .ptr bytefCTy, init? := none },
   .decl { name := "len", ty := .int .i32, init? := none },
   .decl { name := "best_len", ty := .int .i32, init? := some (.expr (.cast (.int .i32) (.arrow (.var "s") "prev_length"))) },
   .decl { name := "nice_match", ty := .int .i32, init? := some (.expr (.arrow (.var "s") "nice_match")) },
   .decl { name := "limit", ty := iposCTy, init? := some (.expr lmLimitE) },
   .decl { name := "prev", ty := .ptr posfCTy, init? := some (.expr (.arrow (.var "s") "prev")) },
   .decl { name := "wmask", ty := uIntCTy, init? := some (.expr (.arrow (.var "s") "w_mask")) },
   .decl { name := "strend", ty := .ptr bytefCTy, init? := some (.expr (.binary .add (.binary .add (.arrow (.var "s") "window") (.arrow (.var "s") "strstart")) (.lit 258))) },
   .decl { name := "scan_end1", ty := byteCTy, init? := some (.expr (.index (.var "scan") (.binary .sub (.var "best_len") (.lit 1)))) },
   .decl { name := "scan_end", ty := byteCTy, init? := some (.expr (.index (.var "scan") (.var "best_len"))) }]

theorem lmAnn_eq (prog : Prog) :
    lmAnn prog = .block (lmDeclAnns ++ [lmIf1, lmIf2, lmLoopAnn prog] ++ lmEpiAnn) := rfl

/-! ## 2. Loop + epilogue, then the two `if`s before the loop -/

def lmCtxNv (c : LmCtx) (nv : BitVec 32) : LmCtx := { c with nv := nv }

def lmLookI32 (c : LmCtx) : BitVec 32 :=
  BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 c.look))

theorem lm_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {args : List Val}
    (hpre2 : LongestMatchPre2 prog gEnv m0 os0 m os args)
    {contracts : ContractEnv} {baseEnv : Env} {K : ContPost}
    (hKret : ∀ rv m' os', FrozenLongestMatchPost prog gEnv m0 os0 m os args rv m' os' → K.onReturn rv m' os')
    {c : LmCtx} (hc : LmCtxOk prog c) (hm0 : c.m0 = m) (hos0 : c.os0 = os)
    (hst : args.head? = some (.ptr c.stBid 0)) {cm : Nat} (hch : LmChain prog c cm) (hcm32 : cm < 2 ^ 32)
    (se se1 : BitVec 8) (ch : BitVec 32) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv uIntCTy K
      { regs := lmCRegs c se se1 c.prevLen .undef .undef ch cm, stack := [], mem := m, os := os }
      (lmLoopAnn prog :: lmEpiAnn) := by
  have hok := internalStateLayoutOK_of_init h
  subst hm0 hos0
  unfold lmEpiAnn
  rw [vcStmtListGen_cons_mk]
  unfold lmLoopAnn
  refine lm_outer_doWhile ?_ ?_
  · rw [lm_outerMeas_eq hcm32]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpl258, _, hs0, _, _, _, _, _, _, ⟨ms0, hms0⟩⟩ := id hc
    exact ⟨c, hc, rfl, rfl, by lm_reg_tac, hch, c.prevLen, se, se1, .undef, .undef, ch, c.fv0, [], rfl, rfl,
      rfl, SymHeap1B.init hs0, fun _ _ => rfl, Nat.le_refl _, hpl258,
      fun hlt => absurd hlt (Nat.lt_irrefl _), ⟨ms0, hms0⟩, fun w hw => absurd hw List.not_mem_nil⟩
  · intro s hdone
    obtain ⟨c', hc', hm', hos', hsr', bl, cm', hit⟩ := hdone
    obtain ⟨regs2, stk2, mem2, os2⟩ := s
    have hstk2 : stk2 = [] := by obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hit; exact h
    have hos2 : os2 = c'.os0 := by obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hit; exact h
    subst hstk2 hos2
    dsimp only
    have hsl : (lmCRegs c se se1 c.prevLen .undef .undef ch cm).lookup "s" =
        some (.ptr c.stBid 0, .ptr defStateCTy) := by lm_reg_tac
    have hsid : c'.stBid = c.stBid := by
      have e := hsr'.symm.trans hsl
      simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at e
      exact e
    have hlook32 : c'.look < 2 ^ 32 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_la', _, _⟩ := id hc'
      exact (readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl r_la').1
    refine lm_epilogue hc' hit hlook32 (fun v hv => ?_)
    have hos'' : c'.os0 = c.os0 := hos'
    rw [hos'']
    exact hKret _ _ _ (lm_post h hpre2 hc' hm' hos' (by rw [hsid]; exact hst) hit hv)

theorem lm_ifs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {args : List Val}
    (hpre2 : LongestMatchPre2 prog gEnv m0 os0 m os args)
    {contracts : ContractEnv} {baseEnv : Env} {K : ContPost}
    (hKret : ∀ rv m' os', FrozenLongestMatchPost prog gEnv m0 os0 m os args rv m' os' → K.onReturn rv m' os')
    {c : LmCtx} (hc : LmCtxOk prog c) (hm0 : c.m0 = m) (hos0 : c.os0 = os)
    (hst : args.head? = some (.ptr c.stBid 0)) {cm : Nat} (hch : LmChain prog c cm) (hcm32 : cm < 2 ^ 32)
    {pl gm : BitVec 32}
    (hfpl : c.fv0 "prev_length" = some (.int .u32 pl)) (hfgm : c.fv0 "good_match" = some (.int .u32 gm))
    (se se1 : BitVec 8) (ch : BitVec 32) {R : RegEnv}
    (hR : R = lmCRegs c se se1 c.prevLen .undef .undef ch cm) :
    vcStmtListGen true prog zlibPointerConfig contracts baseEnv uIntCTy K
      { regs := R, stack := [], mem := m, os := os }
      (lmIf1 :: lmIf2 :: lmLoopAnn prog :: lmEpiAnn) := by
  subst hR
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hs0, _, _, _, _, _, hflk, _⟩ := id hc
  rw [hm0] at hs0
  -- the second `if` followed by the loop, for any `chain_length`
  have hI2 : ∀ ch' : BitVec 32, vcStmtListGen true prog zlibPointerConfig contracts baseEnv uIntCTy K
      { regs := lmCRegs c se se1 c.prevLen .undef .undef ch' cm, stack := [], mem := m, os := os }
      (lmIf2 :: lmLoopAnn prog :: lmEpiAnn) := by
    intro ch'
    rw [vcStmtListGen_cons_mk, lmIf2, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk]
    refine lm_pure_var (by lm_reg_tac) rfl List.not_mem_nil Val.noConfusion _ ?_
    refine vcCast_of_pure (lm_pureCast_int rfl) ?_
    refine lm_pure_arrow hs0 (by lm_reg_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl hflk _ ?_
    refine lm_vcBinary_u32_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ?_
    refine lm_vcBranch_both rfl ?_ ?_
    · rw [vcStmtGen_expr_mk]
      refine lm_assign_pure (oldV := .int .i32 c.nv) (lty := .int .i32) (rty := .int .i32)
        (rv := .int .i32 (lmLookI32 c)) (by lm_reg_tac) rfl List.not_mem_nil ?_ (lm_pureCast_int rfl) ⟨_, rfl⟩ ?_
      · intro K' hK'
        rw [vcExprR_cast_mk]
        refine lm_pure_arrow hs0 (by lm_reg_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl hflk _ ?_
        exact vcCast_of_pure (lm_pureCast_int rfl) hK'
      · dsimp only
        rw [lm_i32_id]
        have hreg : (lmCRegs c se se1 c.prevLen .undef .undef ch' cm).set "nice_match" (.int .i32 (lmLookI32 c)) (.int .i32) = lmCRegs (lmCtxNv c (lmLookI32 c)) se se1 c.prevLen .undef .undef ch' cm := by
          unfold lmCtxNv; lm_reg_tac
        rw [hreg]
        exact lm_tail (c := lmCtxNv c (lmLookI32 c)) h hpre2 hKret hc hm0 hos0 hst hch hcm32 se se1 ch'
    · exact lm_tail h hpre2 hKret hc hm0 hos0 hst hch hcm32 se se1 ch'
  rw [vcStmtListGen_cons_mk, lmIf1, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine lm_pure_arrow hs0 (by lm_reg_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl hfpl _ ?_
  refine lm_pure_arrow hs0 (by lm_reg_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl hfgm _ ?_
  refine lm_vcBinary_int_cmp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (fun bv => ?_)
  refine lm_vcBranch_both rfl ?_ (hI2 ch)
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
    vcExprDiscard_assign_var_mk]
  have hl : (lmCRegs c se se1 c.prevLen .undef .undef ch cm).lookup "chain_length" =
      some (.int .u32 ch, .int .u32) := by lm_reg_tac
  rw [hl]
  try dsimp only [vcDiscardAssignVarCont]
  rw [vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hl, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, lm_vcBinary_u32_shr_i32 rfl rfl (fun z => ?_)⟩
  refine vcCast_of_pure (lm_pureCast_int rfl) ⟨⟨_, rfl⟩, lm_vcBindVal_intro ?_⟩
  try dsimp only
  rw [lm_exitBlock_same _ (by simp [lmCRegs, lmRegs]) rfl]
  have hreg : (lmCRegs c se se1 c.prevLen .undef .undef ch cm).set "chain_length"
      (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 z))) (.int .u32) =
      lmCRegs c se se1 c.prevLen .undef .undef (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 z)) cm := by
    lm_reg_tac
  rw [hreg]
  exact hI2 _

/-! ## 3. Whole-function VC -/

theorem lm_hd_u32 {n : Nat} (h : n < 2 ^ 32) :
    (if IntKind.u32.signed then (BitVec.ofNat 32 n).toInt else ((BitVec.ofNat 32 n).toNat : Int)) = n := by
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem lm_i32_of_u32 (n : Nat) :
    BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 n)) = BitVec.ofNat 32 n := by
  show BitVec.ofInt 32 ((BitVec.ofNat 32 n).toNat : Int) = BitVec.ofNat 32 n
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lm_cast_i32_self (x : BitVec 32) :
    vcPureCast? (CTy.int .i32).stripConst (.int .i32 x) = some (.int .i32 x) :=
  (lm_pureCast_int (k := .i32) (k1 := .i32) (bv := x) rfl).trans
    (congrArg some (congrArg (Val.int .i32) (lm_i32_id x)))

theorem lm_cast_u32_self {ty : CTy} (hty : ty.stripConst.unqual = .int .u32) (x : BitVec 32) :
    vcPureCast? ty.stripConst (.int .u32 x) = some (.int .u32 x) :=
  (lm_pureCast_int (k := .u32) (k1 := .u32) (bv := x) hty).trans
    (congrArg some (congrArg (Val.int .u32) (lm_bv32_ofInt_valIntNum x)))

theorem lm_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      deflateTU_fn_longest_match (lmAnn prog)
      (LongestMatchPre2 prog gEnv m0 os0) (FrozenLongestMatchPost prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := uIntCTy) rfl rfl rfl]
  intro m os args _ _ hpre
  have hpre2 := hpre
  obtain ⟨⟨hlib, sPtr, curMatch, strmPtr, dw, lvl, wsize, hsize, strstart, lookahead, prevLen,
    highWater, hargs, hsptr, hinv, r_lv, hlv0, r_ws, r_hs, r_ss, r_la, r_pl, r_hw, hreach, hma,
    hcm0, hcmss, hcmd, hla3, hpl, hshw⟩, _⟩ := hpre
  subst hsptr hargs
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hnd, _, _, _, _, _, _, _, _, _, _, _, hw, hpbuf, _, _, _, _, _, _, _, hchain, _⟩ := hinv.1
  obtain ⟨wbits, ws', wm, wins, _, hw2, hw3, _, hwb1, hwb2, hws, hwm, hwins, hwinp, hwinH, hprevp,
    hprevH, _, _, _, hmatch⟩ := hw
  obtain ⟨_, _, _, _, ss', ms, la', pl', mc, _, gm, nm, ins, _, hw', wblk, _, _, _, _, f5, f6, f7, f8,
    f9, _, f11, f12, f13, _, f15, _, _, c3, _, _, _, _, _, _, _, _, _, hwb_eq, hwcon⟩ := hmatch
  obtain ⟨_, _, _, _, _, _, _, _, matches_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p11, _⟩ := hpbuf
  obtain rfl : wsize = ws' := Option.some.inj (r_ws.symm.trans hw2)
  obtain rfl : strstart = ss' := Option.some.inj (r_ss.symm.trans f5)
  obtain rfl : prevLen = pl' := Option.some.inj (r_pl.symm.trans f8)
  obtain rfl : lookahead = la' := Option.some.inj (r_la.symm.trans f7)
  obtain rfl : highWater = hw' := Option.some.inj (r_hw.symm.trans f15)
  subst hws hwm hwins
  have hvalid := ((hchain lvl matches_ (2 ^ wbits) hsize strstart ins r_lv p11 r_ws r_hs r_ss f13).1
    (Or.inl hlv0)).2
  obtain ⟨wblk', hwbk, _, _, hwsz, _⟩ := hwinH
  obtain rfl := Option.some.inj (hwb_eq.symm.trans hwbk)
  obtain ⟨pblk, hpb, _, _, hpsz, _⟩ := hprevH
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  have hpw := lm_pow_wb_facts hwb1 hwb2
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  obtain ⟨hmc32, rv_mc⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl f9
  obtain ⟨hss32, rv_ss⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl r_ss
  obtain ⟨hpl32, rv_pl⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl r_pl
  obtain ⟨hws32, rv_ws⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl r_ws
  obtain ⟨hwm32, rv_wm⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl hw3
  obtain ⟨hgm32, rv_gm⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl f11
  obtain ⟨hla32, rv_la⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl r_la
  obtain ⟨hms32, rv_ms⟩ := readVal_u32_of_readNatField?_schema hok rfl (by deflate_schema_field_tac) rfl f6
  obtain ⟨_, _, rv_nm⟩ := readVal_i32_of_readIntField?_schema hok rfl (by deflate_schema_field_tac) rfl f12
  have rv_win := readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hwinp
  have rv_prev := readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hprevp
  have hs0 := ((((((((((((DeflateStateInvCore.to_structAt_empty h hinv.1).withField
      (fld := "max_chain_length") (by deflate_schema_field_tac) rv_mc).withField
      (fld := "window") (by deflate_schema_field_tac) rv_win).withField
      (fld := "strstart") (by deflate_schema_field_tac) rv_ss).withField
      (fld := "prev_length") (by deflate_schema_field_tac) rv_pl).withField
      (fld := "nice_match") (by deflate_schema_field_tac) rv_nm).withField
      (fld := "w_size") (by deflate_schema_field_tac) rv_ws).withField
      (fld := "prev") (by deflate_schema_field_tac) rv_prev).withField
      (fld := "w_mask") (by deflate_schema_field_tac) rv_wm).withField
      (fld := "good_match") (by deflate_schema_field_tac) rv_gm).withField
      (fld := "lookahead") (by deflate_schema_field_tac) rv_la).withField
      (fld := "match_start") (by deflate_schema_field_tac) rv_ms)
  rw [vcStmt_eq_vcStmtGen, lmAnn_eq]
  simp only [lmDeclAnns, List.cons_append, List.nil_append]
  dsimp only [deflateTU_fn_longest_match, List.zip, List.zipWith, List.take, List.reverse,
    List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  -- chain_length
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .int .u32 (BitVec.ofNat 32 mc)) (cv := .int .u32 (BitVec.ofNat 32 mc))
    (lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac))
    (lm_cast_u32_self rfl _) (lm_sz_int rfl) (lm_al_int rfl) rfl ⟨_, rfl⟩ ?_
  dsimp only
  -- scan
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .ptr dw.winBid (Int64.ofNat strstart)) (rty := .ptr bytefCTy)
    (cv := .ptr dw.winBid (Int64.ofNat strstart)) (fun K' hk => ?_)
    (lm_pureCast_ptr rfl) (lm_sz_ptr rfl) (lm_al_ptr rfl) rfl (Or.inr ⟨_, _, rfl⟩) ?_
  · rw [vcExprR_binary_mk]
    refine lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac) _ ?_
    refine lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac) _ ?_
    exact lm_vcBinary_ptrAdd (o := 0) (d := strstart) (o' := strstart) hwb_eq (Nat.zero_le _)
      (lm_hd_u32 hss32) (by omega) (by omega) (by omega) hk
  dsimp only
  -- match, len
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_none (lm_sz_ptr rfl) (lm_al_ptr rfl) rfl ?_
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_none (lm_sz_int rfl) (lm_al_int rfl) rfl ?_
  dsimp only
  -- best_len
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .int .i32 (BitVec.ofNat 32 prevLen)) (rty := .int .i32)
    (cv := .int .i32 (BitVec.ofNat 32 prevLen)) (fun K' hk => ?_)
    (lm_cast_i32_self _) (lm_sz_int rfl) (lm_al_int rfl) rfl ⟨_, rfl⟩ ?_
  · rw [vcExprR_cast_mk]
    refine lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac) _ ?_
    refine vcCast_of_pure (lm_pureCast_int rfl) ?_
    rw [show BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits prevLen)) =
      BitVec.ofNat 32 prevLen from lm_i32_of_u32 prevLen]; exact hk
  dsimp only
  -- nice_match
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .int .i32 (BitVec.ofInt IntKind.i32.bits nm))
    (cv := .int .i32 (BitVec.ofInt IntKind.i32.bits nm))
    (lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac))
    (lm_cast_i32_self _) (lm_sz_int rfl) (lm_al_int rfl) rfl ⟨_, rfl⟩ ?_
  dsimp only
  -- limit
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_limit (ws := 2 ^ wbits) (ss := strstart) hs0 (by reg_lookup_tac) (by fv_tac) (by omega)
    (by omega) (by fv_tac) hss32 ?_
  dsimp only
  -- prev
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .ptr dw.prevBid 0) (cv := .ptr dw.prevBid 0)
    (lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac))
    (lm_pureCast_ptr rfl) (lm_sz_ptr rfl) (lm_al_ptr rfl) rfl (Or.inr ⟨_, _, rfl⟩) ?_
  dsimp only
  -- wmask
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .int .u32 (BitVec.ofNat 32 (2 ^ wbits - 1)))
    (cv := .int .u32 (BitVec.ofNat 32 (2 ^ wbits - 1)))
    (lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac))
    (lm_cast_u32_self rfl _) (lm_sz_int rfl) (lm_al_int rfl) rfl ⟨_, rfl⟩ ?_
  dsimp only
  -- strend
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_expr (rv := .ptr dw.winBid (Int64.ofNat (strstart + 258))) (rty := .ptr bytefCTy)
    (cv := .ptr dw.winBid (Int64.ofNat (strstart + 258))) (fun K' hk => ?_)
    (lm_pureCast_ptr rfl) (lm_sz_ptr rfl) (lm_al_ptr rfl) rfl (Or.inr ⟨_, _, rfl⟩) ?_
  · rw [vcExprR_binary_mk, vcExprR_binary_mk]
    refine lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac) _ ?_
    refine lm_pure_arrow hs0 (by reg_lookup_tac) List.not_mem_nil (by deflate_schema_field_tac) rfl (by fv_tac) _ ?_
    refine lm_vcBinary_ptrAdd (o := 0) (d := strstart) (o' := strstart) hwb_eq (Nat.zero_le _)
      (lm_hd_u32 hss32) (by omega) (by omega) (by omega) ?_
    rw [vcExprR_lit_mk]
    exact lm_vcBinary_ptrAdd (d := 258) (o' := strstart + 258) hwb_eq (by omega) (by decide)
      (by omega) (by omega) (by omega) hk
  dsimp only
  -- scan_end1, scan_end
  obtain ⟨u1, hu1⟩ := hwcon (strstart + prevLen - 1) (by omega)
  obtain ⟨u2, hu2⟩ := hwcon (strstart + prevLen) (by omega)
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_u8 (fun K' hK' => lm_vc_index_u8 (by reg_lookup_tac) List.not_mem_nil
    (lm_idx_sub_one (by reg_lookup_tac) hpl) (lm_toInt_sub_one hpl) hwb_eq (by omega) (by omega) (by omega)
    (by rw [show ((strstart : Int) + ((prevLen : Int) - 1)).toNat = strstart + prevLen - 1 by omega]; exact hu1)
    hK') rfl (fun a => ?_)
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine lm_decl_u8 (fun K' hK' => lm_vc_index_u8 (by reg_lookup_tac) List.not_mem_nil
    (lm_idx_var_i32 (by reg_lookup_tac) List.not_mem_nil) (lm_toInt_ofNat_small hpl) hwb_eq (by omega)
    (by omega) (by omega)
    (by rw [show ((strstart : Int) + (prevLen : Int)).toNat = strstart + prevLen by omega]; exact hu2)
    hK') rfl (fun b => ?_)
  dsimp only
  -- the rest
  refine lm_ifs (c := ⟨dw.stBid, dw.winBid, dw.prevBid, dw.headBid, wblk, pblk, strstart, wbits,
      highWater, hsize, prevLen, lookahead, BitVec.ofInt IntKind.i32.bits nm, m, os, _⟩)
    h hpre2 (fun _ _ _ hp => hp)
    ⟨hwb_eq, (by dsimp only; omega), hwcon, hshw, hpb, hpsz, hwb1, hwb2, Ne.symm hnd'.1.1, Ne.symm hnd'.1.2.1,
      (by dsimp only; omega), hpl, hvalid, hs0, by fv_tac, r_ss, r_pl, r_ws, r_la, by fv_tac, ⟨ms, by fv_tac⟩⟩
    rfl rfl rfl ⟨hreach, hcm0, hcmss, hcmd⟩ curMatch.isLt (by fv_tac) (by fv_tac) b a
    (BitVec.ofNat 32 mc) ?_
  have hcw : BitVec.ofNat 32 curMatch.toNat = curMatch := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt curMatch.isLt
  simp only [lmCRegs, lmRegs, hcw]
  try rfl

/-! ## 4. Framing for `LongestMatchPre2` and the `FrozenCallSpec` -/

theorem longestMatch_pre2_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : LongestMatchPre2 prog gEnv m0 os0 m_clean os args) :
    LongestMatchPre2 prog gEnv m0 os0 m os args := by
  refine ⟨longestMatch_pre_mono h hslot hp.1, fun stBid sb soff hst hrf => ?_⟩
  obtain ⟨_, _, _, _, dw, _, _, _, _, _, _, _, hargs, hsptr, hinv, _⟩ := hp.1
  subst hsptr
  have hst' : stBid = dw.stBid := by
    rw [hargs] at hst; simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hst
    exact hst.symm
  subst hst'
  obtain ⟨blk, hbm, _⟩ := hinv.1.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  have heq := hslot.agree dw.stBid (hslot.not_mem_of_some hbm)
  rw [readField?_congr_block prog.tags heq] at hrf
  exact hp.2 dw.stBid sb soff hst hrf

/-- Verified `FrozenCallSpec` for `longest_match` under `LongestMatchPre2`
(`LongestMatchPre` plus the `s->strm` non-aliasing clause, see `Zlib.Proof.DeflateLongestMatchFn`). -/
noncomputable def longestMatchSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_longest_match
      (LongestMatchPre2 prog gEnv m0 os0) (FrozenLongestMatchPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    deflateTU_fn_longest_match (lmAnn prog)
    (LongestMatchPre2 prog gEnv m0 os0) (FrozenLongestMatchPost prog gEnv m0 os0)
    h.prog_fns_longest_match (lmAnn_erase prog)
    (fun p hp => by
      simp only [deflateTU_fn_longest_match, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl)
    longestMatch_post_ext
    (fun hs hp => longestMatch_pre2_mono h hs hp)
    (fun hs hp hpo => longestMatch_post_stack hs hp.1 hpo)
    (fun hs hp hpo => longestMatch_post_drop h hs hp.1 hpo)
    (lm_vcFn h userExt)

end Zlib.Proof
