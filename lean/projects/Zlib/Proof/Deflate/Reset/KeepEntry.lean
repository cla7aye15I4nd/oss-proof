import Zlib.Proof.Deflate.Reset.KeepVC

/-!
# `deflateResetKeep` body: entry segment (`Zlib.Proof.DeflateResetKeepEntry`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem mh_off_dr {soff : Int64} {a : Nat} (h0 : 0 ≤ soff.toInt) (hhi : soff.toInt + 112 < 2 ^ 63)
    (ha : a ≤ 112) : (Int64.ofInt (soff.toInt + a)).toInt = soff.toInt + a :=
  int64_ofInt_toInt (by omega) (by omega)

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

set_option hygiene false in
local macro "rk_eq1 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq1 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; right
       rw [mh_off_dr hsoff0 hsoffhi (by decide), mh_off_dr hsoff0 hsoffhi (by decide)]; omega))
  focus exact hsoff0
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rk_eq2 " sh:term " , " fld:term : tactic => `(tactic| (
  apply RKH.vc_eq2 $sh $fld
  focus deflate_schema_field_tac
  focus rfl
  focus rfl
  focus decide
  focus (first
    | (intro _ hp; cases hp; done)
    | (intro _p _hp; simp only [List.mem_singleton] at _hp; subst _hp; dsimp only; right; decide))
  focus decide
  focus cast_tac
  focus typed_tac))

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])


theorem vi32_rt_dr (w : Int) (hlo : -2 ≤ w) (hhi : w ≤ 2) :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits w))) = w := by
  show (BitVec.ofInt 32 (BitVec.ofInt 32 w).toInt).toInt = w
  rw [BitVec.ofInt_toInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_small_dr (w : Int) (hlo : -2 ≤ w) (hhi : w ≤ 2) :
    (BitVec.ofInt IntKind.i32.bits w).toInt = w := by
  show (BitVec.ofInt 32 w).toInt = w
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem inRange_neg_dr (w : Int) (hlo : -2 ≤ w) (hhi : w ≤ 2) :
    IntKind.i32.promote.inRange (-valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits w)) = true := by
  show IntKind.i32.inRange (-(BitVec.ofInt IntKind.i32.bits w).toInt) = true
  rw [toInt_small_dr w hlo hhi]
  have : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem wrapneg_dr (w : Int) (hlo : -2 ≤ w) (hhi : w ≤ 2) :
    Sem.ofIntCast .i32 (valIntNum IntKind.i32.promote
      (BitVec.ofInt IntKind.i32.promote.bits (-valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits w)))) =
      .int .i32 (BitVec.ofInt 32 (-w)) := by
  have : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

def rkRegs (sb : BlockId) (soff : Int64) (stBid : BlockId) : RegEnv :=
  [("s", Val.ptr stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Statements of `deflateResetKeep` after the `wrap < 0` fix-up. -/
def rkRest2 : List AnnStmt :=
  [AnnStmt.expr
    (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "status")
      ((CExpr.binary BinOp.eq ((CExpr.var "s").arrow "wrap") (CExpr.lit 2)).cond (CExpr.lit 57) (CExpr.lit 42))),
  AnnStmt.expr
    (CExpr.assign AssignOp.eq ((CExpr.var "strm").arrow "adler")
      ((CExpr.binary BinOp.eq ((CExpr.var "s").arrow "wrap") (CExpr.lit 2)).cond
        ((CExpr.var "crc32").call [CExpr.lit 0 IntKind.i64 LitSuffix.L, CExpr.lit 0, CExpr.lit 0])
        ((CExpr.var "adler32").call [CExpr.lit 0 IntKind.i64 LitSuffix.L, CExpr.lit 0, CExpr.lit 0]))),
  AnnStmt.expr
    (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "last_flush") (CExpr.unary UnOp.neg (CExpr.lit 2))),
  AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "gzhead") (CExpr.lit 0)),
  AnnStmt.block
    [AnnStmt.decl
        { name := "matches", ty := CTy.typedef "uInt" (CTy.int IntKind.u32),
          init? :=
            some
              (InitVal.expr
                ((CExpr.binary BinOp.eq ((CExpr.var "s").arrow "level") (CExpr.lit 0)).cond
                  ((CExpr.var "s").arrow "matches") (CExpr.lit 0))) },
      AnnStmt.expr ((CExpr.var "_tr_init").call [CExpr.var "s"]),
      AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "matches") (CExpr.var "matches"))],
  AnnStmt.expr
    (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "block_start")
      (CExpr.cast (CTy.int IntKind.i64) ((CExpr.var "s").arrow "strstart"))),
  AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "lookahead") (CExpr.lit 0)),
  AnnStmt.expr
    (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "match_length")
      (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "prev_length")
        (CExpr.binary BinOp.sub (CExpr.lit 3) (CExpr.lit 1)))),
  AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "s").arrow "match_available") (CExpr.lit 0)),
  AnnStmt.returnStmt (some (CExpr.lit 0))]

/-- Values of the `z_stream_s` fields reset by `deflateResetKeep`. -/
structure RKVals1 (v1 : FieldVals) (stBid : BlockId) : Prop where
  ti : v1 "total_in" = some (.int .u64 0)
  to : v1 "total_out" = some (.int .u64 0)
  msg : v1 "msg" = some .null
  dt : v1 "data_type" = some (.int .i32 2)
  st : v1 "state" = some (.ptr stBid 0)

/-- Values of the `internal_state` fields reset by `deflateResetKeep`. -/
structure RKVals2 (v2 : FieldVals) (pbufBid : BlockId) : Prop where
  pd : v2 "pending" = some (.int .u64 0)
  po : v2 "pending_out" = some (.ptr pbufBid 0)
  pb : v2 "pending_buf" = some (.ptr pbufBid 0)

theorem RKVals1.set {v1 : FieldVals} {stBid : BlockId} (h : RKVals1 v1 stBid) {fld : String} (v : Val)
    (h1 : "total_in" ≠ fld) (h2 : "total_out" ≠ fld) (h3 : "msg" ≠ fld) (h4 : "data_type" ≠ fld)
    (h5 : "state" ≠ fld) : RKVals1 (v1.set fld v) stBid :=
  ⟨by rw [fieldVals_set_ne_dw _ _ h1]; exact h.ti, by rw [fieldVals_set_ne_dw _ _ h2]; exact h.to,
   by rw [fieldVals_set_ne_dw _ _ h3]; exact h.msg, by rw [fieldVals_set_ne_dw _ _ h4]; exact h.dt,
   by rw [fieldVals_set_ne_dw _ _ h5]; exact h.st⟩

theorem RKVals2.set {v2 : FieldVals} {pbufBid : BlockId} (h : RKVals2 v2 pbufBid) {fld : String} (v : Val)
    (h1 : "pending" ≠ fld) (h2 : "pending_out" ≠ fld) (h3 : "pending_buf" ≠ fld) :
    RKVals2 (v2.set fld v) pbufBid :=
  ⟨by rw [fieldVals_set_ne_dw _ _ h1]; exact h.pd, by rw [fieldVals_set_ne_dw _ _ h2]; exact h.po,
   by rw [fieldVals_set_ne_dw _ _ h3]; exact h.pb⟩

/-- Remaining obligation of `deflateResetKeep`: everything after the `wrap < 0` fix-up. -/
def RKSeg2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m mc m6 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (k : ContPost)
    (v1 v2 : FieldVals) (w1 w2 : List String) (w0 wv : Int),
    LibGlobalsOk prog gEnv m0 os0 m os →
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") →
    DeflateAllocInv prog.tags m (.ptr sb soff) dw →
    sb ∉ dw.ownedList →
    HeapBlocksFreshFromLib m0 os0 dw.ownedList →
    MemBlocksUnchanged m mc →
    LibGlobalsOk prog gEnv m0 os0 mc os →
    readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "wrap" = some w0 →
    RKH prog.tags mc os m6 sb soff dw.stBid v1 w1 v2 w2 →
    (∀ x ∈ w1, x = "data_type" ∨ x = "msg" ∨ x = "total_in" ∨ x = "total_out") →
    (∀ x ∈ w2, x = "pending" ∨ x = "pending_out" ∨ x = "wrap") →
    RKVals1 v1 dw.stBid → RKVals2 v2 dw.pbufBid →
    v2 "wrap" = some (.int .i32 (BitVec.ofInt 32 wv)) → wv = (if w0 < 0 then -w0 else w0) →
    (∀ m', FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) m' os →
      k.onReturn (.int .i32 0) m' os) →
    vcStmtListGen true prog zlibPointerConfig (deflateResetKeepSpecs h userExt).toContracts gEnv (.int .i32) k
      { regs := rkRegs sb soff dw.stBid, stack := [], mem := m6, os := os } rkRest2

theorem deflateResetKeep_vcFn_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hseg2 : RKSeg2 h userExt) :
    vcFn prog zlibPointerConfig (deflateResetKeepSpecs h userExt)
      deflateTU_fn_deflateResetKeep deflateResetKeepAnn
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  have hsym_chk : fchk.spec.sym = "deflateStateCheck" := fchk.sym_eq
  have hsym_tr : (Zlib.Proof.TreesBuild.trInitSpec h userExt).spec.sym = "_tr_init" :=
    (Zlib.Proof.TreesBuild.trInitSpec h userExt).sym_eq
  have hsym_ad : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).sym = "adler32" := rfl
  have hsym_cr : (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).sym = "crc32" := rfl
  have hctr_chk : (deflateResetKeepSpecs h userExt).toContracts "deflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [deflateResetKeepSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tr]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_cr]; decide), Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_ad]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ hpre
  rcases hpre with ⟨hlib, strmPtr, sb, soff, dw, rfl, rfl, htc, halloc, hsb, hfresh⟩
  dsimp only [deflateTU_fn_deflateResetKeep, deflateResetKeepAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateResetKeep, List.nil_append, h.globalEnv_eq]
  -- `deflate_state *s;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  -- `if (deflateStateCheck(strm)) return Z_STREAM_ERROR;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_chk, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  rl_simp
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, halloc.2.1⟩⟩⟩, ?_⟩
  intro rv0 mc osc hpo0
  rw [fchk.post_eq] at hpo0
  rcases hpo0 with ⟨hmu, rfl, hlibc, strm', hargs', hdisj⟩
  injection hargs' with e; subst e
  have hrv0 : rv0 = .int .i32 0 := by
    rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
    · exfalso
      rcases hbad with h0 | h0 | h0 | h0
      · cases h0
      · rw [halloc.2.1.2.1] at h0; cases h0
      · rw [halloc.2.1.2.2.1] at h0; cases h0
      · rw [halloc.2.1.1] at h0; cases h0
    · exact hr
  subst hrv0
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
  -- symbolic heap at `mc`
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have htcc : TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨_, _, sblk, hp, hsblk, hperm, hin, hal⟩; cases hp
    exact ⟨sb, soff, sblk, rfl, (hmu.2 sb).trans hsblk, hperm, hin, hal⟩
  have hallocc : DeflateAllocInv prog.tags mc (.ptr sb soff) dw :=
    DeflateAllocInv.congr_blocks (hmu.2 sb) (fun b _ => hmu.2 b) halloc
  have hsb' : sb ≠ dw.stBid := fun e => hsb (e ▸ by simp [DeflateWitness.ownedList])
  have hsoff0 : 0 ≤ soff.toInt := by
    rcases htcc with ⟨_, _, sblk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hsoffhi : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨sblk, hsblk, _, hin, _⟩ := (typedCell_to_structAt_zStream h htcc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := sblk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  have hst_rv := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hallocc.2.1.1
  have hs1 := (typedCell_to_structAt_zStream h htcc).withField (fld := "state") (by deflate_schema_field_tac)
    (by exact hst_rv)
  obtain ⟨_, _, _, _, _, _, _, hpb_f, _⟩ := hallocc.2.2.2.2.2.2.2.1
  have hpb_rv := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hpb_f
  obtain ⟨w0, r_w0, hw0lo, hw0hi⟩ := hallocc.2.2.2.1
  obtain ⟨_, _, hw0_rv⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_w0
  have hs2 := ((DeflateStateCheckReady.to_structAt_empty h hallocc.2.1).withField (fld := "pending_buf")
    (by deflate_schema_field_tac) (by exact hpb_rv)).withField (fld := "wrap")
    (by deflate_schema_field_tac) (by exact hw0_rv)
  have rk0 := RKH.init (os := osc) hsb' hs1 hs2
  -- `strm->total_in = strm->total_out = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk0.sh.s1
  apply vcExprR_assign_arrow_var_structAt (sty := .typedef "z_stream" (.structTy "z_stream_s"))
    (by reg_lookup_tac) rk0.sh.s1 (by decide) (by str_not_mem_tac) rfl rfl (by deflate_schema_field_tac)
  rw [vcExprR_lit_mk]
  rk_eq1 rk0 , "total_out"
  intro m1 rk1
  dsimp only
  rk_eq1 rk1 , "total_in"
  intro m2 rk2
  dsimp only
  -- `strm->msg = Z_NULL;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk2.sh.s1
  rw [vcExprR_lit_mk]
  rk_eq1 rk2 , "msg"
  intro m3 rk3
  dsimp only
  -- `strm->data_type = Z_UNKNOWN;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk3.sh.s1
  rw [vcExprR_lit_mk]
  rk_eq1 rk3 , "data_type"
  intro m4 rk4
  dsimp only
  -- `s = (deflate_state *)strm->state;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  rl_simp
  rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk]
  rd_arrow rk4.sh.s1 , (by vc_field_vals_tac)
  refine vcCast_of_pure (rv := .ptr dw.stBid 0) rfl ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
  lk_simp
  refine ⟨trivial, ?_⟩
  refine vcCast_of_pure (rv := .ptr dw.stBid 0) rfl ?_
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  set_simp
  -- `s->pending = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk4.sh.s2
  rw [vcExprR_lit_mk]
  rk_eq2 rk4 , "pending"
  intro m5 rk5
  dsimp only
  -- `s->pending_out = s->pending_buf;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  wr_arrow rk5.sh.s2
  rd_arrow rk5.sh.s2 , (by vc_field_vals_tac)
  rk_eq2 rk5 , "pending_out"
  intro m6 rk6
  dsimp only
  -- `if (s->wrap < 0) s->wrap = -s->wrap;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  rd_arrow rk6.sh.s2 , (by vc_field_vals_tac)
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [vi32_rt_dr w0 hw0lo hw0hi, show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits
    (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 by decide]
  have hw1 : ∀ x ∈ ["data_type", "msg", "total_in", "total_out"], x = "data_type" ∨ x = "msg" ∨ x = "total_in" ∨ x = "total_out" := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx
  by_cases hneg : w0 < 0
  · rw [Zlib.Proof.TreesCore.cmpOrd_lt_true hneg]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    wr_arrow rk6.sh.s2
    rw [vcExprR_unary_mk]
    rd_arrow rk6.sh.s2 , (by vc_field_vals_tac)
    unfold vcUnary vcIntUnOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
    refine ⟨fun _ => inRange_neg_dr w0 hw0lo hw0hi, ?_⟩
    rk_eq2 rk6 , "wrap"
    intro m7 rk7
    dsimp only [SymState.exitBlock]
    simp only [List.length, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hseg2 m mc m7 osc sb soff dw _ _ _ _ _ w0 (-w0) hlib htc halloc hsb hfresh hmu hlibc r_w0 rk7 hw1
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp)
      ⟨by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac⟩
      ⟨by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac⟩
      (by rw [FieldVals.set_self, wrapneg_dr w0 hw0lo hw0hi]) (by simp [hneg])
      (fun m' hpo => hpo)
  · rw [Zlib.Proof.TreesCore.cmpOrd_lt_false hneg]
    unfold vcBranch vcTruthy; dsimp only
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hseg2 m mc m6 osc sb soff dw _ _ _ _ _ w0 w0 hlib htc halloc hsb hfresh hmu hlibc r_w0 rk6 hw1
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp)
      ⟨by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac⟩
      ⟨by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac⟩
      (by vc_field_vals_tac) (by simp [hneg])
      (fun m' hpo => hpo)

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflateResetKeepSpec`, given the remaining body obligation `RKSeg2`. -/
noncomputable def deflateResetKeepSpecOfSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hseg2 : RKSeg2 h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0) :=
  deflateResetKeepSpecOf h userExt (deflateResetKeep_vcFn_of h userExt hseg2)

/-- `deflateResetSpec`, given the remaining `deflateResetKeep` body obligation `RKSeg2`. -/
noncomputable def deflateResetSpecOfSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hseg2 : RKSeg2 h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateReset
      (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0) :=
  deflateResetSpecOf h userExt (deflateResetKeepSpecOfSeg h userExt hseg2)

end Zlib.Proof
