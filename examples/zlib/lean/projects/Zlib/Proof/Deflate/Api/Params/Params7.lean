import Zlib.Proof.Deflate.Api.Params.Params6

/-!
# `deflateParams` segment 3b (`Zlib.Proof.DeflateApiParams7`): the flush condition (S6)

`(strategy != s->strategy || func != configuration_table[level].func) && s->last_flush != -2`.
The then-block (`deflate(strm, Z_BLOCK)` and its two error returns) is the named segment `DapFlushBlock`;
the code after S6 is `DapTail4`, entered either without flush (memory unchanged, and the condition false)
or after a successful flush (`DapAfterFlush`).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The then-block of S6. -/
def dapFlushThen : AnnStmt :=
  match dapStmts.drop 7 with
  | .ifStmt _ t _ :: _ => t
  | _ => .block []

/-- Facts after a flush that did not return early: `deflate`'s post, `avail_in = 0`, and the S6c test 0. -/
def DapAfterFlush (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mc m1 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  ∃ r : BitVec IntKind.i32.bits, r.toInt ≠ -2 ∧ (ErrnoReadable mc os → ErrnoReadable m1 os) ∧
    DeflatePostW prog gEnv m0 os0 mc os [.ptr sb soff, .int .i32 5] (.int .i32 r) m1 os ∧
    readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
    ∃ (ss look : Nat) (bs : Int),
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
      (ss : Int) - bs + look = 0

/-- Facts when S6's condition is false (no flush). -/
def DapNoFlush (prog : Prog) (m : Mem) (dw : DeflateWitness) (st : BitVec IntKind.i32.bits) (k : Nat)
    (lv' : BitVec IntKind.i32.bits) : Prop :=
  readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-2) ∨
  (readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strategy" = some st.toInt ∧
    (configurationTableVals[k]!).2.2.2.2 = (configurationTableVals[lv'.toInt.toNat]!).2.2.2.2)

/-- The state predicate after S6. -/
def DapMid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (st lv' : BitVec IntKind.i32.bits) (dw : DeflateWitness) (k : Nat)
    (s' : SymState) : Prop :=
  ∃ m1, s' = ⟨dapRegs3 sb soff lv' st dw.stBid (configurationTableVals[k]!).2.2.2.2, [], m1, os⟩ ∧
    ((m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw)

/-- Named hypothesis (segment 3c): the then-block of S6 (`deflate(strm, Z_BLOCK)`, S6b, S6c). -/
def DapFlushBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (k : Nat),
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int) → k ≤ 9 →
    ¬ DapNoFlush prog m dw st k lv' →
    vcStmtGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      { dapKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] with
        normal := DapMid prog gEnv m0 os0 m mc os sb soff st lv' dw k }
      ⟨dapRegs3 sb soff lv' st dw.stBid (configurationTableVals[k]!).2.2.2.2, [], mc, os⟩ dapFlushThen

/-- Named hypothesis (segments 4–5): the body after S6. -/
def DapTail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (lv st lv' : BitVec IntKind.i32.bits)
    (dw : DeflateWitness) (k : Nat) (s' : SymState),
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    0 ≤ lv'.toInt → lv'.toInt ≤ 9 → 0 ≤ st.toInt → st.toInt ≤ 4 →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int) → k ≤ 9 →
    DapMid prog gEnv m0 os0 m mc os sb soff st lv' dw k s' →
    vcStmtListGen true prog zlibPointerConfig (dapSpecs h userExt fd).toContracts gEnv (.int .i32)
      (dapKB prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st]) s' (dapStmts.drop 8)

set_option hygiene false in
local macro "lf_part " hnf:term : tactic => `(tactic| (
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "last_flush")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rLF
  rw [vcExprR_unary_mk, vcExprR_lit_mk]
  dsimp only [vcUnary]
  refine ⟨fun _ => by decide, ?_⟩
  refine dm_nei ?_
  rw [hlfI]
  by_cases hL : lf = -2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hL]; decide))]
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', dm_one', false_implies, true_and, not_false_eq_true,
      true_implies, not_true_eq_false, and_true]
    exact ⟨mc, rfl, Or.inl ⟨rfl, Or.inl (hL ▸ hlfm)⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hq => hL (hq.trans (by decide))))]
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', dm_one', false_implies, true_and, not_false_eq_true,
      true_implies, not_true_eq_false, and_true]
    exact hthen $hnf))

theorem dapTail3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (hfl : DapFlushBlock h userExt fd) (ht : DapTail4 h userExt fd) : DapTail3 h userExt fd := by
  intro m mc os sb soff lv st lv' dw k hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9
  have hok_d := internalStateLayoutOK_of_init h
  have hinvc : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw := DeflateApi.DeflateStateInv.congr_all hmu.2 hinv
  have hsplit : dapStmts.drop 7 = (dapStmts.drop 7).take 1 ++ dapStmts.drop 8 := by
    have e8 : dapStmts.drop 8 = (dapStmts.drop 7).drop 1 := by rw [List.drop_drop]
    rw [e8]; exact (List.take_append_drop 1 _).symm
  rw [hsplit]
  refine vcStmtListGen_append (J := DapMid prog gEnv m0 os0 m mc os sb soff st lv' dw k)
    (fun _ => rfl) (fun _ => rfl) ?_
    (fun s' hs' => ht m mc os sb soff lv st lv' dw k s' hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hs')
  have hthen := hfl m mc os sb soff lv st lv' dw k hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9
  dsimp only [dapFlushThen] at hthen
  dsimp only [dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    at hthen ⊢
  simp only [List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hthen ⊢
  obtain ⟨_, _, lf, lvl, sg, _, _, _, hlf, hlvc, _, _, hsg, hs0, hs4⟩ := hinvc.1.2.2.2.2.2.2.2.2.2.2.2.1
  have rSG := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsg
  have rLF := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlf
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_steps
  simp only [dapRegs3]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strategy")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rSG
  refine dm_nei ?_
  obtain ⟨j, rfl⟩ : ∃ j : Nat, sg = j := ⟨sg.toNat, by omega⟩
  rw [dm_toInt_small j (by omega)]
  obtain ⟨lfl, lfh, _⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hlf
  have hlfm : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf :=
    (readIntField?_congr_block _ (hmu.2 _)).symm.trans hlf
  have hsgm : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strategy" = some (j : Int) :=
    (readIntField?_congr_block _ (hmu.2 _)).symm.trans hsg
  have hlfI : (BitVec.ofInt IntKind.i32.bits lf).toInt = lf := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  by_cases hS : st.toInt = (j : Int)
  · simp only [hS, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    vc_steps
    refine ⟨rfl, ?_⟩
    obtain ⟨b_ct, blk_ct, hlu_ct, hm0_ct, hro_ct, _, hsz_ct, _, hct_rows⟩ := h.configuration_table_prop
    have hm_ct : mc.blocks b_ct = some blk_ct := libGlobals_ro_block_eq_dw h hlibc hm0_ct hro_ct
    obtain ⟨_, _, _, _, fnN, _, _, _, _, hrvN, _, _, _, _, hfnN, _, _, _, _, _⟩ :=
      hct_rows lv'.toInt.toNat (by omega)
    have hrvN' : Sem.readVal prog.tags mc b_ct (Int64.ofNat (16 * lv'.toInt.toNat + 8)) configFuncFieldTy =
        some (.fnPtr fnN) := by rw [readVal_eq_of_blocks_eq _ (hm_ct.trans hm0_ct.symm)]; exact hrvN
    refine dap_cfg_var (lvl := lv'.toInt) (fd := ⟨"func", 8, configFuncFieldTy, 8, 8⟩) (rv := .fnPtr fnN)
      h hlu_ct hm_ct hsz_ct (by simp) (by simp [BitVec.ofInt_toInt]) (by simp) a1 a2 rfl (Or.inl rfl) hrvN' ?_
    simp only [vcBinary, vcPtrEqBool?, dapFuncTy, configFuncFieldTy, CTy.decay, CTy.isPtr, isFnCTy, CTy.unqual,
      CTy.intKind?, Bool.or_true, Bool.true_or, beq_self_eq_true, Bool.or_false, Bool.true_and, ↓reduceIte,
      reduceCtorEq]
    have hne : (BinOp.ne == BinOp.eq) = false := rfl
    by_cases hF : (configurationTableVals[k]!).2.2.2.2 = fnN
    · simp only [hne, hF, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, vcBranch, vcTruthy,
        dm_zero', dm_one', ne_eq, not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies,
        and_true]
      exact ⟨mc, by rw [hF]; rfl, Or.inl ⟨rfl, Or.inr ⟨by rw [hS]; exact hsgm, hF.trans hfnN⟩⟩⟩
    · have hF' : ((configurationTableVals[k]!).2.2.2.2 == fnN) = false := by simpa using hF
      simp only [hne, hF', Bool.not_false, ↓reduceIte, vcBranch, vcTruthy,
        dm_zero', dm_one', ne_eq, not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies,
        and_true, Bool.false_eq_true]
      vc_steps
      lf_part (by
        rintro (h1 | ⟨_, h2⟩)
        · rw [hlfm] at h1; exact hL (Option.some.inj h1)
        · exact hF (h2.trans hfnN.symm))
  · simp only [hS, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    vc_steps
    lf_part (by
      rintro (h1 | ⟨h1, _⟩)
      · rw [hlfm] at h1; exact hL (Option.some.inj h1)
      · rw [hsgm] at h1; exact hS (Option.some.inj h1).symm)

end Zlib.Proof.DeflateApiParams
