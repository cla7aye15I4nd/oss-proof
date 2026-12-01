import Zlib.Proof.Deflate.Api.Tune

/-!
# `deflateBound_z` (`ContractSafe`), part 1 (`Zlib.Proof.DeflateApiBound1`)
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Header fields used to compute the gzip wrapper length. -/
def BoundHeadOk (tags : TypeEnv) (m : Mem) (hd : Val) : Prop :=
  hd = .null ∨
  ((∃ b o blk, hd = .ptr b o ∧ m.blocks b = some blk) ∧
    (∃ v, readField? tags m hd "gz_header_s" "hcrc" = some v) ∧
    (∃ ep, readField? tags m hd "gz_header_s" "extra" = some ep ∧
      (ep = .null ∨ ∃ eb eoff elen, ep = .ptr eb eoff ∧
        readNatField? tags m hd "gz_header_s" "extra_len" = some elen)) ∧
    (∃ np, readField? tags m hd "gz_header_s" "name" = some np ∧ OptCString m np) ∧
    (∃ cp, readField? tags m hd "gz_header_s" "comment" = some cp ∧ OptCString m cp))


/-- Project the fields used by the bound calculation from its public contract. -/
theorem BoundHeadOk.of_call {tags : TypeEnv} {m : Mem} {owned : BlockSet} {v : ClientView}
    {strm st hd : Val} {sl : BitVec 64}
    (hp : Zlib.Deflate.deflateBound_z_contract.pre tags owned v m [strm, .int .u64 sl])
    (hfl : fieldLayout? tags (.structTy "gz_header_s") "hcrc" = some (68, .int .i32))
    (hn : strm ≠ .null) (hs : readField? tags m strm "z_stream_s" "state" = some st)
    (hh : readField? tags m st "internal_state" "gzhead" = some hd) : BoundHeadOk tags m hd := by
  rcases hp with ⟨_, hpre⟩
  rcases hpre with hnull | hpre
  · exact (hn hnull).elim
  rcases hpre st hs hd hh with hnull |
    ⟨hcrc, ⟨ep, he⟩, hExtra, ⟨np, hnptr⟩, hName, ⟨cp, hcptr⟩, hComment⟩
  · exact Or.inl hnull
  have hcell : ∃ b o blk, hd = .ptr b o ∧ m.blocks b = some blk := by
    obtain ⟨val, hv⟩ := hcrc
    cases hd <;> try contradiction <;> try simp [readField?] at hv
    rename_i b off
    cases hb : m.blocks b with
    | none => simp [readField?, hfl, Sem.readVal, CTy.unqual, CTy.intKind?, hb, bind, Option.bind] at hv
    | some blk => exact ⟨b, off, blk, rfl, hb⟩
  refine Or.inr ⟨hcell, hcrc, ⟨ep, he, ?_⟩, ⟨np, hnptr, hName np hnptr⟩,
    ⟨cp, hcptr, hComment cp hcptr⟩⟩
  obtain ⟨heShape, hlen⟩ := hExtra ep he
  rcases heShape with hnull | ⟨eb, eo, rfl⟩
  · exact Or.inl hnull
  obtain ⟨n, hread⟩ := hlen (by simp)
  exact Or.inr ⟨eb, eo, n, rfl, hread⟩

theorem BoundHeadOk.blocks {tags : TypeEnv} {m m' : Mem} {hd : Val}
    (hb : ∀ b, (m.blocks b).isSome = true → m'.blocks b = m.blocks b) (h : BoundHeadOk tags m hd) :
    BoundHeadOk tags m' hd := by
  rcases h with rfl | ⟨⟨hb0, hoff, blk, rfl, hblk⟩, hcrc, hex, hnm, hcm⟩
  · exact Or.inl rfl
  have hbe : m'.blocks hb0 = m.blocks hb0 := hb hb0 (by simp [hblk])
  have hstr : ∀ p, OptCString m p → OptCString m' p := by
    rintro p (rfl | ⟨b, off, len, rfl, hs⟩)
    · exact Or.inl rfl
    · obtain ⟨sblk, hsb, _⟩ := strlenAt_spec hs
      exact Or.inr ⟨b, off, len, rfl, strlenAt_congr_block (hb b (by simp [hsb])) hs⟩
  refine Or.inr ⟨⟨hb0, hoff, blk, rfl, hbe.trans hblk⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hcrc; exact ⟨v, (readField?_congr_block tags hbe).trans hv⟩
  · obtain ⟨ep, hp, hc⟩ := hex
    refine ⟨ep, (readField?_congr_block tags hbe).trans hp, hc.imp_right ?_⟩
    rintro ⟨b, off, n, he, hn⟩
    exact ⟨b, off, n, he, (readNatField?_congr_block tags hbe).trans hn⟩
  · obtain ⟨np, h1, h2⟩ := hnm; exact ⟨np, (readField?_congr_block tags hbe).trans h1, hstr np h2⟩
  · obtain ⟨cp, h1, h2⟩ := hcm; exact ⟨cp, (readField?_congr_block tags hbe).trans h1, hstr cp h2⟩

theorem BoundHeadOk.mu {tags : TypeEnv} {m m' : Mem} {hd : Val}
    (hmu : MemBlocksUnchanged m m') (h : BoundHeadOk tags m hd) : BoundHeadOk tags m' hd :=
  BoundHeadOk.blocks (fun b _ => hmu.2 b) h

def DeflateBoundZPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (strmPtr : Val) (sl : BitVec IntKind.u64.bits), args = [strmPtr, .int .u64 sl] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw hd, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧
       readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd ∧
       BoundHeadOk prog.tags m hd)

macro "bz_expr" : tactic => `(tactic| (
  try dsimp only [fnEntryState, fnEntryPost, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  try simp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk,
    contPost_normal_mk, contPost_onReturn_mk]
  try simp only [
    vcExprL_paren_mk, vcExprL_var_mk, vcExprL_deref_mk, vcExprL_index_mk, vcExprL_member_mk, vcExprL_arrow_mk,
    vcExprR_paren_mk, vcExprR_lit_mk, vcExprR_strLit_mk, vcExprR_sizeOfTy_mk, vcExprR_sizeOfExpr_mk,
    vcExprR_var_mk, vcVarCont_some, vcVarCont_none,
    vcExprR_unary_mk, vcExprR_cast_mk, vcExprR_binary_mk,
    vcExprR_logAnd_mk, vcExprR_logOr_mk, vcExprR_cond_mk, vcExprR_comma_mk,
    vcExprR_addrOf_mk, vcExprR_deref_mk, vcExprR_index_mk,
    vcExprR_incDec_var_mk, vcIncDecVarCont_some, vcIncDecVarCont_none,
    vcExprR_incDec_deref_mk, vcExprR_incDec_index_mk, vcExprR_incDec_member_mk, vcExprR_incDec_arrow_mk,
    vcExprR_assign_var_mk, vcAssignVarCont_some, vcAssignVarCont_none,
    vcAssignStepCont_some, vcAssignStepCont_none,
    vcExprR_assign_deref_mk, vcExprR_assign_index_mk, vcExprR_assign_member_mk, vcExprR_assign_arrow_mk,
    vcExprR_call_mk, vcExprR_vaStart_mk, vcExprR_vaEnd_mk,
    vcCallArgs_nil_mk, vcCallArgs_cons_mk,
    vcExprDiscard_paren_mk, vcExprDiscard_comma_mk, vcExprDiscard_cond_mk,
    vcExprDiscard_var_mk, vcDiscardVarCont_some, vcDiscardVarCont_none,
    vcExprDiscard_deref_mk, vcExprDiscard_index_mk, vcExprDiscard_member_mk, vcExprDiscard_arrow_mk,
    vcExprDiscard_assign_var_mk, vcDiscardAssignVarCont_some, vcDiscardAssignVarCont_none,
    vcDiscardAssignStepCont_some, vcDiscardAssignStepCont_none,
    vcExprDiscard_assign_deref_mk, vcExprDiscard_assign_index_mk,
    vcExprDiscard_lit_mk, vcExprDiscard_strLit_mk, vcExprDiscard_sizeOfTy_mk, vcExprDiscard_sizeOfExpr_mk,
    vcExprDiscard_unary_mk, vcExprDiscard_binary_mk, vcExprDiscard_logAnd_mk, vcExprDiscard_logOr_mk,
    vcExprDiscard_cast_mk, vcExprDiscard_addrOf_mk, vcExprDiscard_incDec_mk,
    vcExprDiscard_call_mk, vcExprDiscard_vaStart_mk, vcExprDiscard_vaEnd_mk,
    vcExprAgg_paren_mk, vcExprAgg_var_mk, vcExprAgg_deref_mk, vcExprAgg_index_mk,
    vcExprAgg_member_mk, vcExprAgg_arrow_mk, vcExprAgg_cond_mk, vcExprAgg_comma_mk, vcExprAgg_assign_mk
  ]
  try simp only [
    AnnStmt.ofCStmt, AnnStmt.ofCStmtList, AnnStmt.annHasLabel, AnnStmt.annHasLabelList,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    vcUnary_int_mk, vcUnary_ptr_logNot, vcUnary_null_logNot, vcUnary_fnPtr_logNot,
    vcUnBody_i32, vcUnBody_u32, vcUnBody_i64, vcUnBody_u64,
    vcCast_int, vcCast_null, vcCast_ptr, vcCast_fnPtr, vcPureCast?,
    vcBinary_int_mk, vcBinaryIntCont_some, intKind_beq_eq_decide, bv_ofInt_valIntNum,
    vcArithBody_i32, vcArithBody_u32, vcArithBody_i64, vcArithBody_u64,
    vcShiftBody_i32, vcShiftBody_u32, vcShiftBody_i64, vcShiftBody_u64,
    binOp_beq_shl, binOp_beq_shr, binOp_beq_eq, binOp_beq_ne,
    vcBinary_ptr_ptr_eq, vcBinary_ptr_ptr_ne, vcBinary_ptr_null_eq, vcBinary_ptr_null_ne,
    vcBinary_null_ptr_eq, vcBinary_null_ptr_ne, vcBinary_fnPtr_null_eq, vcBinary_fnPtr_null_ne,
    vcBinary_null_null_eq, vcBinary_null_null_ne, vcBinary_ptr_add_int,
    vcBinary_ptr_zero_eq, vcBinary_ptr_zero_ne, vcBinary_null_zero_eq, vcBinary_null_zero_ne,
    vcBinary_fnPtr_zero_eq, vcBinary_fnPtr_zero_ne, bv_ofInt_zero, bv_toNat_zero,
    vcBindVal_int, vcBindVal_ptr, vcBindVal_null, vcBindVal_fnPtr,
    vcReadDiscardPlace, vcReadAggPlace,
    vcWriteAggPlace, vcIncDecPlaceFinish,
    isAggTy, isNonAggRvalTy,
    isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_const,
    isScalarPlaceTy_ptr, isScalarPlaceTy_enum, isScalarPlaceTy_fnPtr, isScalarPlaceTy_vaList,
    isFnCTy_fnPtr, isFnCTy_typedef, isFnCTy_const, isFnCTy_ptr, isFnCTy_int, isFnCTy_enum, isFnCTy_void,
    promote_i8, promote_u8, promote_i16, promote_u16, promote_i32, promote_u32, promote_i64, promote_u64,
    usualArith_u64_l, usualArith_u64_r, usualArith_i64_i64, usualArith_i64_i32, usualArith_i32_i64,
    usualArith_i64_u32, usualArith_u32_i64, usualArith_u32_u32, usualArith_u32_i32, usualArith_i32_u32,
    usualArith_i32_i32, usualArith_i8_l, usualArith_i8_r, usualArith_u8_l, usualArith_u8_r,
    usualArith_i16_l, usualArith_i16_r, usualArith_u16_l, usualArith_u16_r,
    intKind?_int, intKind?_typedef, intKind?_const, intKind?_enum, intKind?_ptr, intKind?_fnPtr, intKind?_void,
    isVoid_void, isVoid_int, isVoid_typedef, isVoid_const, isVoid_ptr, isVoid_enum, isVoid_fnPtr,
    isPtr_ptr, isPtr_typedef, isPtr_const, isPtr_int, isPtr_enum, isPtr_fnPtr, isPtr_void,
    ofIntCast_valIntNum, valIntNum, Sem.valAsInt?, Sem.ofIntCast, Sem.assignOpToBin?, Sem.cmpOrd,
    CTy.decay, CTy.unqual, CTy.stripConst, CTy.isConst, CTy.isVaList,
    IntKind.bytes, IntKind.align, IntKind.signed, IntKind.inRange,
    RegEnv.lookup_nil, RegEnv.lookup_cons, RegEnv.set_cons, regEnv_set_nil,
    list_lookup_nil, list_lookup_cons,
    string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
    Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.not_true, Bool.not_false, ↓reduceIte, beq_self_eq_true, and_true, true_and
  ]
  try simp only [
    val_int_ne_undef, val_ptr_ne_undef, val_null_ne_undef, val_fnPtr_ne_undef,
    List.length_nil, List.length_cons, List.drop_zero, List.drop_succ_cons,
    List.take_zero, List.take_nil,
    List.not_mem_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    not_false_eq_true, false_implies, true_implies, implies_true, forall_const,
    ite_one_zero_ne_zero, bv32_ne_zero_iff, bitVec_ofInt_toNat, bitVec_ofInt_toInt, bv64_ofNat_toNat, bv_toInt_zero,
    decide_true, decide_false, exists_eq',
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.sub_zero,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceMod, Int.reduceNeg,
    Int.reduceLT, Int.reduceLE,
    Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, Bool.true_eq_false,
    Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.not_true, Bool.not_false,
    ↓reduceIte, beq_self_eq_true, and_true, true_and,
    Option.map_some, Option.map_none
  ]))

macro "bz_steps" : tactic => `(tactic| (
  bz_expr
  try simp only [forall_eq, eq_self, true_and, and_true]
  bz_expr
  try simp only [forall_eq, eq_self, true_and, and_true]
  bz_expr
  try simp only [forall_eq, eq_self, true_and, and_true]
  bz_expr
  try simp only [forall_eq, eq_self, true_and, and_true]))

macro "vc_conj" : tactic => `(tactic| repeat (first
  | (apply And.intro (by decide))
  | (apply And.intro (by exact ⟨_, rfl⟩))
  | (apply And.intro (by intro hc; cases hc))))

set_option hygiene false in
macro "vc_br" : tactic => `(tactic| (
  refine ⟨fun hc1 => ?_, fun hc2 => ?_⟩
  all_goals first | (exact False.elim (hc1 rfl)) | (exact False.elim (hc2 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0))) | skip))

set_option hygiene false in
macro "vc_auto" : tactic => `(tactic| (
  iterate 16 (all_goals (try vc_conj); all_goals (try dapi_steps); all_goals (try vc_br))))

theorem vcSwitchCont_of_eq {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost} {s1 : SymState}
    {iv : Int} {body tgt : AnnStmt}
    (h : AnnStmt.findSwitchAnnTarget iv body = some tgt)
    (h2 : Sem.findSwitchTarget iv body.erase = some tgt.erase)
    (hk : vcStmtGen strict prog cfg contracts baseEnv retTy { k with onBreak := k.normal } s1 tgt) :
    vcSwitchCont strict prog cfg contracts baseEnv retTy k s1 iv body
      (AnnStmt.findSwitchAnnTarget iv body) := by
  rw [h]; exact ⟨h2, hk⟩

theorem readField?_i32_of_readIntField?_is {tags : TypeEnv} {m : Mem} {b : BlockId}
    {fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags internalStateSchema)
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b 0) "internal_state" fld = some z) :
    readField? tags m (.ptr b 0) "internal_state" fld =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok rfl hf hfty hri
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl, hfl]
  simpa [bind, Option.bind] using hrv

set_option hygiene false in
macro "bz_rd" : tactic => `(tactic|
  refine vcExprR_arrow_readField?_schema hok_d rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) (by assumption) ?_)

set_option hygiene false in
macro "bz_fin" : tactic => `(tactic| first
  | exact ⟨hmu, hlib', _, rfl⟩
  | exact ⟨⟨by decide, by decide⟩, hmu, hlib', _, rfl⟩
  | exact ⟨hmu, rfl, hlib', _, rfl⟩
  | exact ⟨⟨by decide, by decide⟩, hmu, rfl, hlib', _, rfl⟩)

set_option hygiene false in
macro "bz_auto" : tactic => `(tactic| (
  iterate 12 (all_goals (try bz_rd); all_goals (try vc_conj); all_goals (try dapi_steps); all_goals (try vc_br))
  all_goals (try bz_fin)))

set_option hygiene false in
/-- After the `deflateStateCheck` call has been unfolded. -/
macro "bz_after_check" : tactic => `(tactic| (
  rcases hst_or with rfl | ⟨sb, soff, dw, hd, rfl, htc, hdw, hgz_f, hhd⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    vc_auto
    all_goals (first | exact ⟨hmu, hlib', _, rfl⟩ | exact ⟨⟨by decide, by decide⟩, hmu, hlib', _, rfl⟩ | exact ⟨hmu, rfl, hlib', _, rfl⟩)
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad), ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    dapi_steps
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_d := internalStateLayoutOK_of_init h
    have hdw_c : DeflateStateInv prog.tags gEnv m_chk (.ptr sb soff) dw := DeflateStateInv.congr_all hmu.2 hdw
    have hst_f := hdw_c.1.2.2.1
    refine vcExprR_arrow_readField?_schema hok_s
      (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
      (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      (fd := (zStreamSchema.field? "state").getD ⟨"", 0, .void, 0, 0⟩)
      rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hst_f ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨dw.stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
    dapi_steps
    exact hsw _ m_chk os sb soff dw hd fl stl sl hdw_c
      ((readField?_congr_block prog.tags (hmu.2 dw.stBid)).trans hgz_f)
      (BoundHeadOk.mu hmu hhd) (fun r => ⟨hmu, rfl, hlib', _, rfl⟩)))

def bzZT : CTy := .typedef "z_size_t" (.int .u64)

def bzRegs (fl stl : Val) (sl : BitVec IntKind.u64.bits) (strmPtr : Val) : RegEnv :=
  [("bound", .undef, .typedef "z_size_t" (.int .u64)),
   ("wraplen", .undef, .typedef "z_size_t" (.int .u64)),
   ("storelen", stl, .typedef "z_size_t" (.int .u64)),
   ("fixedlen", fl, .typedef "z_size_t" (.int .u64)),
   ("s", .undef, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("sourceLen", .int .u64 sl, .typedef "z_size_t" (.int .u64)),
   ("strm", strmPtr, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

def bzBodyList : List CStmt :=
  match deflateTU_fn_deflateBound_z.body with
  | .block l => l
  | _ => []

def bzPreC : List CStmt :=
  match bzBodyList with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: _ => [a0, a1, a2, a3, a4, a5, a6, a7]
  | _ => []

def bzSwitchC : CStmt :=
  match bzBodyList with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: a8 :: _ => a8
  | _ => .nop

def bzTailHdC : CStmt :=
  match bzBodyList with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: a9 :: _ => a9
  | _ => .nop

def bzTailRestC : List CStmt :=
  match bzBodyList with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => rest
  | _ => []

/-- Loop invariant of `do { wraplen++; } while (*str++);`: only `str` / `wraplen` change and
`str` stays inside the NUL-terminated string (remaining length `n`). -/
def bzStrInv : SymState → Nat → SymState → Prop := fun s0 n s1 =>
  s1.mem = s0.mem ∧ s1.os = s0.os ∧ s1.stack = s0.stack ∧
  ∃ (b : BlockId) (off : Int64) (w : BitVec IntKind.u64.bits),
    s1.regs = (s0.regs.set "wraplen" (.int .u64 w) (.typedef "z_size_t" (.int .u64))).set "str" (.ptr b off)
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) ∧
    s0.mem.strlenAt b off = some n

/-- Measure: remaining string length at `str`. -/
def bzStrMeas : SymState → Nat := fun s =>
  match s.regs.lookup "str" with
  | some (.ptr b off, _) => (s.mem.strlenAt b off).getD 0
  | _ => 0

/-- Annotation configuration: loops 0 / 1 are the `name` / `comment` scans. -/
def bzCfg : AnnConfig where
  loops := fun _ => some ⟨bzStrInv, bzStrMeas⟩

def bzPreAnn : List AnnStmt := (annotateCStmtListAux bzCfg 0 0 bzPreC).1
def bzSwScrut : CExpr := match bzSwitchC with | .switchStmt e _ => e | _ => .lit 0
def bzSwItems : List CStmt := match bzSwitchC with | .switchStmt _ (.block l) => l | _ => []
def bzSwPreC : List CStmt :=
  match bzSwItems with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: _ => [a0, a1, a2, a3, a4, a5, a6, a7]
  | _ => []
def bzGzCondC : CExpr :=
  match bzSwItems with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ifStmt c _ _ :: _ => c
  | _ => .lit 0
def bzGzBlockC : CStmt :=
  match bzSwItems with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ifStmt _ t _ :: _ => t
  | _ => .nop
def bzSwPostC : List CStmt :=
  match bzSwItems with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => rest
  | _ => []

/-- The `gzhead != Z_NULL` block (with the two string scans). -/
def bzGzBlock : AnnStmt := (annotateCStmtAux bzCfg 0 4 bzGzBlockC).1

def bzSwitchAnn : AnnStmt :=
  .switchStmt bzSwScrut (.block ((annotateCStmtListAux bzCfg 0 3 bzSwPreC).1 ++
    .ifStmt bzGzCondC bzGzBlock none :: (annotateCStmtListAux bzCfg 2 8 bzSwPostC).1))
def bzTailHd : AnnStmt := (annotateCStmtAux bzCfg 2 8 bzTailHdC).1
def bzTailRest : List AnnStmt := (annotateCStmtListAux bzCfg 2 9 bzTailRestC).1
def bzTailAnn : List AnnStmt := bzTailHd :: bzTailRest

def deflateBoundZAnn : AnnStmt := .block (bzPreAnn ++ bzSwitchAnn :: bzTailAnn)

theorem deflateBoundZAnn_erase : deflateBoundZAnn.erase = deflateTU_fn_deflateBound_z.body := by
  rfl

/-- Remaining segment: the `switch` on `wrap` (incl. the `gzhead` scans) and the final bound arithmetic. -/
def BzSwitchSeg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (mc : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (hd : Val)
    (fl stl sl : BitVec IntKind.u64.bits),
    DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw →
    readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd →
    BoundHeadOk prog.tags mc hd →
    (∀ r : BitVec IntKind.u64.bits, K.onReturn (.int .u64 r) mc os) →
    vcStmtListGen true prog zlibPointerConfig (chkSpecs h userExt).toContracts gEnv
      (.typedef "z_size_t" (.int .u64)) K
      { regs :=
          [("bound", .undef, .typedef "z_size_t" (.int .u64)),
           ("wraplen", .undef, .typedef "z_size_t" (.int .u64)),
           ("storelen", .int .u64 stl, .typedef "z_size_t" (.int .u64)),
           ("fixedlen", .int .u64 fl, .typedef "z_size_t" (.int .u64)),
           ("s", .ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
           ("sourceLen", .int .u64 sl, .typedef "z_size_t" (.int .u64)),
           ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))],
        stack := [], mem := mc, os := os }
      (bzSwitchAnn :: bzTailAnn)

set_option maxHeartbeats 12000000 in
theorem deflateBoundZ_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hsw : BzSwitchSeg h userExt) :
    vcFn prog zlibPointerConfig (chkSpecs h userExt)
      deflateTU_fn_deflateBound_z deflateBoundZAnn
      (DeflateBoundZPre prog gEnv m0 os0)
      (fun m os _ rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
        ∃ r : BitVec 64, rv = .int .u64 r) := by
  let fchk := deflateStateCheckSpec h userExt
  have hgz_chk : gEnv.lookup "deflateStateCheck" = none := h.base.gEnv_lookup_none "deflateStateCheck" (by decide)
  have hec_chk : Sem.enumConst? prog.tags "deflateStateCheck" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, sl, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflateBound_z, deflateBoundZAnn, bzPreAnn, bzPreC, bzBodyList, bzCfg,
    annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.cons_append, List.nil_append]
  vc_zlib_env h
  have hs8 : sizeofTy prog.tags (.typedef "z_size_t" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  have ha8 : alignofTy prog.tags (.typedef "z_size_t" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; rfl
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_none_mk, vcDeclList_reg_none_mk, vcDeclList_reg_none_mk, vcDeclList_reg_none_mk,
    vcDeclList_nil_mk]
  simp only [hs8, ha8, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, by decide, by decide, rfl, by decide, by decide, rfl,
    by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  bz_steps
  bz_steps
  vc_conj
  bz_steps
  -- `if (fixedlen < sourceLen) fixedlen = (z_size_t)-1;`
  refine vcStmtListGen_if_join (fun s' => s'.stack = [] ∧ s'.mem = m ∧ s'.os = os ∧
    ∃ v, s'.regs = bzRegs (.int .u64 v) .undef sl strmPtr) ?_ ?_
  · bz_steps
    refine ⟨fun _ => ?_, fun _ => (by first | exact ⟨rfl, rfl, rfl, _, rfl⟩ | exact ⟨_, rfl⟩ | exact ⟨rfl, _, rfl⟩)⟩
    rw [vcStmtGen_expr_mk]
    bz_steps
    vc_conj
    bz_steps
    dsimp only [kJoinOf]
    exact (by first | exact ⟨rfl, rfl, rfl, _, rfl⟩ | exact ⟨_, rfl⟩ | exact ⟨rfl, _, rfl⟩)
  rintro ⟨r, stk, mm, oo⟩ ⟨hstk, hmm, hoo, fl, hr⟩
  dsimp only at hstk hmm hoo hr
  subst stk mm oo r
  dsimp only [bzRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  bz_steps
  bz_steps
  vc_conj
  bz_steps
  refine vcStmtListGen_if_join (fun s' => s'.stack = [] ∧ s'.mem = m ∧ s'.os = os ∧
    ∃ v, s'.regs = bzRegs (.int .u64 fl) (.int .u64 v) sl strmPtr) ?_ ?_
  · bz_steps
    refine ⟨fun _ => ?_, fun _ => (by first | exact ⟨rfl, rfl, rfl, _, rfl⟩ | exact ⟨_, rfl⟩ | exact ⟨rfl, _, rfl⟩)⟩
    rw [vcStmtGen_expr_mk]
    bz_steps
    vc_conj
    bz_steps
    dsimp only [kJoinOf]
    exact (by first | exact ⟨rfl, rfl, rfl, _, rfl⟩ | exact ⟨_, rfl⟩ | exact ⟨rfl, _, rfl⟩)
  rintro ⟨r, stk, mm, oo⟩ ⟨hstk, hmm, hoo, stl, hr⟩
  dsimp only at hstk hmm hoo hr
  subst stk mm oo r
  dsimp only [bzRegs]
  dapi_steps
  simp only [hgz_chk, hec_chk, h.prog_fnProtos_deflateStateCheck]
  change match (chkSpecs h userExt).toContracts "deflateStateCheck" with
    | none => False | some spec => _
  rw [chkSpecs_ctr h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq]; rfl, fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  bz_after_check

end Zlib.Proof.DeflateApi
