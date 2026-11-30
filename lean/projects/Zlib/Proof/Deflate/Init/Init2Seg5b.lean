import Zlib.Proof.Deflate.Init.Init2Seg5
import Zlib.Proof.Deflate.Init.Init2Seg5a
import Zlib.Proof.Inffast.Ctx

/-!
# `deflateInit2_` segment 5 (`Zlib.Proof.DeflateInit2Seg5b`): the allocation-failure block
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem d5b_one : ((1 : BitVec 32) ≠ 0) = True := by decide
theorem d5b_zero : ((0 : BitVec 32) ≠ 0) = False := by decide
theorem d5b_one' : ((1 : BitVec IntKind.i32.bits) ≠ 0) = True := by decide
theorem d5b_zero' : ((0 : BitVec IntKind.i32.bits) ≠ 0) = False := by decide

local macro "d5_step" : tactic => `(tactic| (
  vc_steps
  try simp only [ne_eq, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true,
    imp_false, reduceCtorEq, Classical.not_not, d5b_one, d5b_zero, d5b_one', d5b_zero', not_true, not_false_iff]))

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "cast_r" : tactic => `(tactic|
  first
  | rfl
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum,
      dend_ofInt_bmod]))

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "wr_arrow " hs:term : tactic => `(tactic| (
  apply sh1_vcExprDiscard_assign_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide))

local macro "cast_tac" : tactic => `(tactic|
  first
  | rfl
  | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]))

local macro "typed_tac" : tactic => `(tactic|
  (simp only [ValScalarTyped, CTy.unqual]
   first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq2 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))

local macro "eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply d3_eq1 $sh (fld := $fld)
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (intro _ hp; cases hp)
  focus cast_tac
  focus typed_tac))




theorem d5_idx : (BitVec.ofInt IntKind.i32.bits 2 -
    BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 4).toInt)).toInt = 6 := by decide

theorem d5_padd {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hsz : blk.size = 80) :
    evalPtrAdd zlibPointerConfig tags m (.ptr b 0) (CTy.int IntKind.i8).const_.ptr.const_ 6 =
      some (.ptr b (Int64.ofInt 48)) := by
  unfold evalPtrAdd
  have h8 : sizeofTy tags (CTy.int IntKind.i8).const_.ptr.const_ = 8 := by simp [sizeofTy]
  have hg : ((0 : Int) ≤ 6 * max 1 8 ∧ (6 : Int) * max 1 8 ≤ 80) := by decide
  have h48 : (6 : Int64) * Int64.ofInt (max 1 8) = 48 := by decide
  simp [hb, hsz, h8, hg, h48]

theorem d5_rv {tags : TypeEnv} {m m0 : Mem} {b sb : BlockId}
    (hm : m.blocks b = m0.blocks b)
    (hrv : Sem.readVal tags m0 b (Int64.ofNat (8 * 6)) (.ptr (.const_ (.int .i8))) = some (.ptr sb 0)) :
    readVal tags m b (Int64.ofInt 48) (CTy.int IntKind.i8).const_.ptr.const_ = some (.ptr sb 0) := by
  rw [readVal_eq_of_blocks_eq tags hm]
  have h48 : (Int64.ofInt 48) = Int64.ofNat (8 * 6) := by decide
  rw [h48]
  unfold Sem.readVal at hrv ⊢
  simpa [CTy.unqual] using hrv

theorem d5_tc {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {vals : FieldVals}
    (hs : StructAt tags m b off zStreamSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "z_stream_s") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · rw [show sizeofTy tags (.structTy "z_stream_s") = zStreamSchema.size from hs.layoutOK.sizeEq]
    exact hin
  · rw [show alignofTy tags (.structTy "z_stream_s") = zStreamSchema.align from hs.layoutOK.alignEq]
    exact hal

theorem d5_zs : zStreamSchema.size = 112 := by decide

/-- Lift an accumulated effect based at `m2` to the call-entry memory `m`. -/
theorem d5_from_m {m m2 mi : Mem} {os : OSState} {sb stBid : BlockId} {soff : Int64} {A : BlockId → Prop}
    (heff : LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun b => b = stBid) (fun _ => False))
    (hc : D5Can m2 mi os [(sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
      (stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)] A) :
    LocalEffect m mi os os [(sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
      (stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)]
      (fun _ => False) (fun b => b = stBid ∨ A b) (fun _ => False) := by
  refine d5_norm (heff.trans hc.1) ?_ ?_ ?_ ?_ ?_
  · rintro b (h | h | ⟨hn, _⟩) hsm
    · exact h
    · exact h
    · revert hn hsm; cases m.blocks b <;> simp
  · rintro b (⟨h, _⟩ | h)
    · exact Or.inl h
    · exact Or.inr h
  · intro b; simp
  · intro b i _ ⟨r, hr, h1⟩
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨_, List.mem_cons_self .., by rw [d5_zs]; exact h1⟩
    · exact ⟨r, h, h1⟩
  · intro b _ ⟨r, hr, h1⟩
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨_, List.mem_cons_self .., h1⟩
    · exact ⟨r, h, h1⟩

theorem d5_final {m mi mF : Mem} {os : OSState} {sb stBid : BlockId} {soff : Int64} {A fr : BlockId → Prop}
    (hL : LocalEffect m mi os os [(sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
      (stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)]
      (fun _ => False) A (fun _ => False))
    (hd : LocalEffect mi mF os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) fr)
    (hA : ∀ b, A b → fr b) (hfr : ∀ b, fr b → m.blocks b = none) (d1 : m.blocks stBid = none) :
    LocalEffect m mF os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun _ => False) := by
  refine d5_norm (hL.trans hd) ?_ ?_ ?_ ?_ ?_
  · rintro b (h | h | ⟨hn, _⟩) hsm
    · exact h
    · exact h
    · revert hn hsm; cases m.blocks b <;> simp
  · rintro b (⟨ha, hn⟩ | h)
    · exact hn (hA b ha)
    · exact h
  · intro b
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · rw [hfr b h1] at h2; cases h2
    · intro h; exact h.elim
  · intro b i hs ⟨r, hr, h1⟩
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., by rw [← d5_zs]; exact h1⟩
      · obtain ⟨hb, _⟩ := h1; dsimp only at hb; subst hb; rw [d1] at hs; cases hs
    · exact ⟨r, h, h1⟩
  · intro b hs ⟨r, hr, h1⟩
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, List.mem_cons_self .., h1⟩
      · dsimp only at h1; subst h1; rw [d1] at hs; cases hs
    · exact ⟨r, h, h1⟩

theorem d5_nt {m0 : Mem} {sb stBid b : BlockId} {soff : Int64}
    (hm0_sb : (m0.blocks sb).isNone = true) (d2 : (m0.blocks stBid).isNone = true)
    (hb : (m0.blocks b).isSome = true) :
    ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + zStreamSchema.size),
      (stBid, (0 : Int64).toInt.toNat, (0 : Int64).toInt.toNat + internalStateSchema.size)] b := by
  rintro ⟨r, hr, h1⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl <;> (dsimp only at h1; subst h1; revert hb; simp_all)

theorem di2Fail_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DI2Fail h userExt := by
  intro m m2 m3 os sb soff lv me wb ml st ss vb voff vlen op1 hsv lv' wb' wr stBid stBlk
    mw1 mw2 mp1 mp2 mh1 mh2 mx mb1 mz wv pv hv bv hlib hvstr htc hm0_sb hsb_ne hop1 heff hfq
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hhsv sh3 hfw shw hfp shp hfh shh shx hfb shz zzz hnull J
  obtain ⟨owin, rfl⟩ := d5_opt_of_alloc hfw
  obtain ⟨opv, rfl⟩ := d5_opt_of_alloc hfp
  obtain ⟨ohd, rfl⟩ := d5_opt_of_alloc hfh
  obtain ⟨opb, rfl⟩ := d5_opt_of_alloc hfb
  have c3 := d5_step_sh (d5_can_init m2 os _) sh3.eff
  have c4 := d5_step_al c3 hfw
  have c5 := d5_step_sh c4.1 shw.eff
  have c6 := d5_step_al c5 hfp
  have c7 := d5_step_sh c6.1 shp.eff
  have c8 := d5_step_al c7 hfh
  have c9 := d5_step_sh c8.1 shx.eff
  have c10 := d5_step_al c9 hfb
  have hne_tab_err : ∀ b_tab blk_tab, m0.blocks b_tab = some blk_tab → blk_tab.size = 80 →
      b_tab ≠ os0.errnoBlk := by
    intro b_tab blk_tab hb hsz heq
    obtain ⟨eblk, he, hesz, _⟩ := h.base.errno_blk
    subst heq; rw [hb] at he; cases he; rw [hsz] at hesz; exact absurd hesz (by decide)
  have hsb_m2 : ∃ blk, m2.blocks sb = some blk := by
    rcases htc with ⟨_, _, sblk, hp, hsb, _⟩; cases hp
    obtain ⟨blk', hb', _⟩ := d5_keep heff hsb; exact ⟨blk', hb'⟩
  have hsym_r : (deflateResetSpec h userExt).spec.sym = "deflateReset" := (deflateResetSpec h userExt).sym_eq
  have hsym_e : (deflateEndPartialSpec h userExt).spec.sym = "deflateEnd" := (deflateEndPartialSpec h userExt).sym_eq
  have hctr_end : (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "deflateEnd" =
      some (deflateEndPartialSpec h userExt).spec.toCallContract := by
    dsimp only [deflateInit2Specs]
    rw [SpecEnv.toContracts_apply,
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_r]; decide),
      ← hsym_e, Zlib.Proof.SpecEnv.insert_self]; rfl
  obtain ⟨b_mv, blk_mv, hstat, _⟩ := h.deflateInit2_statics_prop
  rw [hstat, h.globalEnv_eq]
  dsimp only [di2FailBlock, di2IfStmt, di2Stmts, deflateInit2Ann, deflateTU_fn_deflateInit2_, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.take, List.drop]
  simp only [di2Regs3]
  rw [vcStmtGen_block_cons_mk]
  -- `s->status = FINISH_STATE;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow shz.s2
  rw [vcExprR_lit_mk]
  eq2 shz , "status"
  intro mf1 shf1
  dsimp only
  -- `strm->msg = ERR_MSG(Z_MEM_ERROR);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow shf1.s1
  rw [vcExprR_index_mk, vcExprR_var_mk]
  rl_simp
  obtain ⟨b_tab, blk_tab, hlu_tab, hm0_tab, hperm_tab, hkind_tab, hsz_tab, hal_tab, hptrs⟩ := h.base.z_errmsg_prop
  dsimp only [vcVarCont]
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  rw [hlu_tab]
  dsimp only [vcReadHeapPlace, zErrmsgElemTy, CTy.unqual]
  vc_steps
  simp (config := { decide := true }) only [true_implies, false_implies, true_and, and_true]
  have hlib1 := LocalEffect.to_libGlobalsOk hlib (d5_from_m heff (d5_step_sh c10.1 shf1.eff))
    (fun b hb _ => ⟨d5_nt hm0_sb d2 hb, id, id⟩)
  have hm_tab : mf1.blocks b_tab = m0.blocks b_tab :=
    hlib1.2.2.roGlobals b_tab (by simp [hm0_tab]) (hne_tab_err b_tab blk_tab hm0_tab hsz_tab)
  obtain ⟨esb, elen, hrv_e, hstr_e⟩ := hptrs 6 (by decide)
  rw [d5_idx, d5_padd (hm_tab.trans hm0_tab) hsz_tab]
  dsimp only
  refine ⟨⟨_, hm_tab.trans hm0_tab⟩, ?_⟩
  rw [d5_rv hm_tab hrv_e]
  dsimp only
  eq1 shf1 , "msg"
  intro mf2 shf2
  dsimp only
  -- `deflateEnd(strm);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "deflateEnd" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "deflateEnd" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_deflateEnd]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt)).toContracts "deflateEnd" with
    | none => False | some spec => _
  rw [hctr_end]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_e, (deflateEndPartialSpec h userExt).retTy_eq.symm,
    by rw [(deflateEndPartialSpec h userExt).paramTys_eq]; rfl, (deflateEndPartialSpec h userExt).variadic_eq.symm, ?_⟩
  have hco : coerceCallArgs mf2 (deflateEndPartialSpec h userExt).spec.paramTys
      (deflateEndPartialSpec h userExt).spec.variadic
      [(Val.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [(deflateEndPartialSpec h userExt).paramTys_eq, (deflateEndPartialSpec h userExt).variadic_eq]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, deflateTU_fn_deflateEnd]
  rw [hco]; dsimp only; rw [(deflateEndPartialSpec h userExt).pre_eq]
  have c11 := d5_step_sh c10.1 shf2.eff
  have hLm2 := d5_from_m heff c11
  have hlib2 := LocalEffect.to_libGlobalsOk hlib hLm2 (fun b hb _ => ⟨d5_nt hm0_sb d2 hb, id, id⟩)
  have rf_state : readField? prog.tags mf2 (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0) :=
    structAt_readField?_eq shf2.s1 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  have rf_pb : readField? prog.tags mf2 (.ptr stBid 0) "internal_state" "pending_buf" = some (optPtr opb) :=
    structAt_readField?_eq shf2.s2 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  have rf_hd : readField? prog.tags mf2 (.ptr stBid 0) "internal_state" "head" = some (optPtr ohd) :=
    structAt_readField?_eq shf2.s2 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  have rf_pv : readField? prog.tags mf2 (.ptr stBid 0) "internal_state" "prev" = some (optPtr opv) :=
    structAt_readField?_eq shf2.s2 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  have rf_win : readField? prog.tags mf2 (.ptr stBid 0) "internal_state" "window" = some (optPtr owin) :=
    structAt_readField?_eq shf2.s2 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)
  have hrw_st : HeapRwBlock mf2 stBid 5968 8 := by
    obtain ⟨blk', hb', hmeta⟩ := d5_keep c11.1 d5
    exact ⟨blk', hb', hmeta.2.2.2.1.trans d6, hmeta.2.2.1.trans d7, by rw [hmeta.1]; exact d8,
      by rw [hmeta.2.1]; exact d9⟩
  refine ⟨⟨hlib2, sb, soff, stBid, opb, ohd, opv, owin, rfl, d5_tc shf2.s1,
    ⟨rf_state, structAt_readField?_eq shf2.s1 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac),
      structAt_readField?_eq shf2.s1 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac), hrw_st,
      structAt_readField?_eq shf2.s2 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac),
      666, by
        unfold readIntField?
        rw [structAt_readField?_eq shf2.s2 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac)]
        rfl, by decide⟩,
    fun e => d4 e.symm,
    ⟨op1, structAt_readField?_eq shf2.s1 rfl (by deflate_schema_field_tac) (by vc_field_vals_tac), hop1⟩,
    rf_pb, rf_hd, rf_pv, rf_win, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro o ho b hob
      have hA : _ := c11.2.1 b (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl <;> simp [d5_optPtr_eq, hob])
      have hA' := c11.2.2 b (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl <;> simp [d5_optPtr_eq, hob])
      obtain ⟨blk, hb, hk⟩ := hA
      refine ⟨blk, hb, hk, fun e => ?_, fun e => ?_⟩
      · subst e; obtain ⟨_, hs⟩ := hsb_m2; rw [hs] at hA'; cases hA'
      · subst e; rw [d5] at hA'; cases hA'
    · intro b hb
      have hn := c10.2 b (d5_optPtr_eq.mpr hb)
      simp only [d5_optPtr_eq] at hn
      exact ⟨fun e => hn (Or.inr e), fun e => hn (Or.inl (Or.inr e)), fun e => hn (Or.inl (Or.inl (Or.inr e)))⟩
    · intro b hb
      have hn := c8.2 b (d5_optPtr_eq.mpr hb)
      simp only [d5_optPtr_eq] at hn
      exact ⟨fun e => hn (Or.inr e), fun e => hn (Or.inl (Or.inr e))⟩
    · intro b hb
      have hn := c6.2 b (d5_optPtr_eq.mpr hb)
      simp only [d5_optPtr_eq] at hn
      exact fun e => hn (Or.inr e)
  intro rv mF osF hpo
  rw [(deflateEndPartialSpec h userExt).post_eq] at hpo
  obtain ⟨hosF, _, sb', soff', st', opb', ohd', opv', owin', r, hargs, hrst, hrpb, hrhd, hrpv, hrwin, _, _, hnullF,
    hle, hfldF⟩ := hpo
  subst hosF
  injection hargs with hargs1; injection hargs1 with hsb' hsoff'; subst hsb' hsoff'
  have e1 := rf_state.symm.trans hrst; injection e1 with e1; injection e1 with e1; subst e1
  have e2 := d5_optPtr_inj (Option.some.inj (rf_pb.symm.trans hrpb)); subst e2
  have e3 := d5_optPtr_inj (Option.some.inj (rf_hd.symm.trans hrhd)); subst e3
  have e4 := d5_optPtr_inj (Option.some.inj (rf_pv.symm.trans hrpv)); subst e4
  have e5 := d5_optPtr_inj (Option.some.inj (rf_win.symm.trans hrwin)); subst e5
  have hLF := d5_final hLm2 hle
    (by
      intro b hb; simp only [d5_optPtr_eq, false_or] at hb
      rcases hb with hb | (((hb | hb) | hb) | hb) <;> simp [hb])
    (by
      intro b hb
      rcases hb with rfl | hb
      · exact Option.isNone_iff_eq_none.mp d1
      · exact d5_none_of heff (c11.2.2 b (by
          simp only [d5_optPtr_eq, false_or]; rcases hb with hb | hb | hb | hb <;> simp [hb])))
    (Option.isNone_iff_eq_none.mp d1)
  have hcompZ := zStreamSchemaComplete_of_init h
  have sbs : ∀ {mm : Mem}, (∃ blk, mm.blocks sb = some blk) → (mm.blocks sb).isSome = true := by
    intro mm ⟨blk, hb⟩; simp [hb]
  have fpA : ∀ {mc m' : Mem} {os' : OSState} {wv : Val} {sz : Nat}, DI2AllocFact mc m' os' wv sz →
      (mc.blocks sb).isSome = true → DI2FP prog.tags mc m' sb soff := by
    intro mc m' os' wv sz hA hs
    rcases hA with ⟨_, hle'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hle', _⟩
    · exact DI2FP.of_le hle' hs
    · exact DI2FP.of_le hle' hs
  have fpF : DI2FP prog.tags m mF sb soff :=
    hfq.trans <| (DI2FP.of_sh2 sh3 hcompZ (by decide)).trans <| (fpA hfw (sbs sh3.s1.blk_some)).trans <|
    (DI2FP.of_sh2 shw hcompZ (by decide)).trans <| (fpA hfp (sbs shw.s1.blk_some)).trans <|
    (DI2FP.of_sh2 shp hcompZ (by decide)).trans <| (fpA hfh (sbs shp.s1.blk_some)).trans <|
    (DI2FP.of_sh2 shx hcompZ (by decide)).trans <| (fpA hfb (sbs shx.s1.blk_some)).trans <|
    (DI2FP.of_sh2 shf2 hcompZ (by decide)).trans <|
    (fun fld hf => hfldF fld (by intro e; subst e; simp [di2FPFlds] at hf))
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  exact di2_fail_of_le hlib htc hLF (by decide) (DI2FP.toAll hcompZ fpF) (Or.inr hnullF)

end Zlib.Proof
