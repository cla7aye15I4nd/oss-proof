import Zlib.Proof.DeflateApiParams8
import Zlib.Proof.GzlibCore

/-!
# `deflateParams` segment 3c (`Zlib.Proof.DeflateApiParams9`): `int err = deflate(strm, Z_BLOCK);`,
`if (err == Z_STREAM_ERROR) return err;`, `if (strm->avail_in || …) return Z_BUF_ERROR;`
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.GzlibCore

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

/-- P1: the entry facts of `DeflatePreW` that neither `DeflateStateInv` nor `DeflateParamsPre` carries. -/
structure DapExtra (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  zerr : ZErrmsgReady prog.tags gEnv m0
  lfRange : ∀ m os sb soff (lv st : BitVec IntKind.i32.bits) dw,
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5
  m11 : ∀ m os sb soff (lv st : BitVec IntKind.i32.bits) dw,
    DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw

/-- `DeflatePreW` for the S6a call `deflate(strm, Z_BLOCK)` at the call memory `mc`. -/
theorem dap_preW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (X : DapExtra prog gEnv m0 os0)
    {m mc : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {lv st : BitVec IntKind.i32.bits}
    {dw : DeflateWitness}
    (hpre : DeflateParamsPre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 lv, .int .i32 st])
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os) :
    DeflatePreW prog gEnv m0 os0 mc os [.ptr sb soff, .int .i32 5] := by
  have hb := hmu.2
  have hpd : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 5] := (dap_pre_iff (fl := 5)).1 hpre
  have hinvc : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw := DeflateApi.DeflateStateInv.congr_all hb hinv
  have hpdc : DeflatePre prog gEnv m0 os0 mc os [.ptr sb soff, .int .i32 5] :=
    dm_pre_congr hpd hinv hinvc (fun x _ => hb x) hlibc (readField?_congr_block _ (hb _))
      (readIntField?_congr_block _ (hb _)) (readNatField?_congr_block _ (hb _))
      ((dm_pre_slack hpd hinv).congr_block (hb _))
  refine ⟨hpdc, dap_dmextra X.zerr hpdc (fun dw' hi lf hlf => ?_) (fun dw' hi lvl mt hl hm hc => ?_)⟩
  · have e := deflateStateInv_unique_de hinvc hi; subst e
    exact X.lfRange m os sb soff lv st dw hpre hinv lf ((readIntField?_congr_block _ (hb _)).symm.trans hlf)
  · have e := deflateStateInv_unique_de hinvc hi; subst e
    exact dmM11_congr (hb _) (hb _) (X.m11 m os sb soff lv st dw hpre hinv lvl mt
      ((readIntField?_congr_block _ (hb _)).symm.trans hl) ((readNatField?_congr_block _ (hb _)).symm.trans hm) hc)

theorem dap_coerce_deflate {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {gEnv : Env} {m0 m : Mem}
    {os0 : OSState}
    (D : FrozenCallSpec prog cfg ext Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0)) (sb : BlockId) (soff : Int64)
    (flush : BitVec IntKind.i32.bits) (t1 t2 : CTy) :
    Sem.coerceCallArgs m D.spec.paramTys D.spec.variadic
      [(.ptr sb soff, t1), (.int .i32 flush, t2)] = some [.ptr sb soff, .int .i32 flush] := by
  rw [D.paramTys_eq, D.variadic_eq]
  simp [Zlib.Deflate.deflateTU_fn_deflate, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
    Sem.ofIntCast, IntKind.signed, guard]

theorem dap_rf_i64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {stg fld : String}
    {schema : StructSchema} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stg) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i64) (h : readIntField? tags m (.ptr b off) stg fld = some z) :
    readField? tags m (.ptr b off) stg fld = some (.int .i64 (BitVec.ofInt IntKind.i64.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i64_of_readIntField?_schema hok hty hf hfty h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stg) fld = some (fd.off, fd.ty) := by
    rw [← hname, ← hty]; exact hok.fieldLayoutSome fd hmem
  unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv

/-- The `deflateParams` post does not constrain the return value of a non-null stream. -/
theorem dap_post_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {sp : Val} {lv st r : BitVec 32}
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 m os [sp, .int .i32 lv, .int .i32 st] (.int .i32 r) m' os')
    (hnn : sp ≠ .null) (r' : BitVec 32) :
    FrozenDeflateParamsPost prog gEnv m0 os0 m os [sp, .int .i32 lv, .int .i32 st] (.int .i32 r') m' os' := by
  rcases hpo with ⟨⟨hos, hlib, strm, lv0, st0, r0, hargs, _, hor⟩, rest⟩
  refine ⟨⟨hos, hlib, strm, lv0, st0, r', hargs, rfl, ?_⟩, rest⟩
  rcases hor with ⟨h1, _⟩ | h2
  · injection hargs with e1 _; subst e1; exact absurd h1 hnn
  · exact Or.inr h2

theorem dap_toInt_ofInt64 {a : Int} (h0 : -(2 ^ 62 : Int) ≤ a) (h1 : a < 2 ^ 62) :
    (BitVec.ofInt 64 a).toInt = a := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem dap_toInt_sub64 {a b : Int} (ha0 : -(2 ^ 62 : Int) ≤ a) (ha1 : a < 2 ^ 62)
    (hb0 : -(2 ^ 62 : Int) ≤ b) (hb1 : b < 2 ^ 62) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt = a - b := by
  rw [BitVec.toInt_sub, dap_toInt_ofInt64 ha0 ha1, dap_toInt_ofInt64 hb0 hb1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem dap_toInt_add64 {a b : Int} (ha0 : -(2 ^ 62 : Int) ≤ a) (ha1 : a < 2 ^ 62)
    (hb0 : -(2 ^ 62 : Int) ≤ b) (hb1 : b < 2 ^ 62) :
    (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a + b := by
  rw [BitVec.toInt_add, dap_toInt_ofInt64 ha0 ha1, dap_toInt_ofInt64 hb0 hb1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `s->strstart - s->block_start` (`uInt - long`). -/
theorem dap_sub_vc {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t1 t2 : CTy} {ss : Nat} {bs : Int}
    {K : Val → CTy → Prop}
    (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .i64)
    (hss : ss < 2 ^ 32) (hb0 : -(2 ^ 62 : Int) ≤ bs) (hb1 : bs < 2 ^ 62)
    (hd0 : 0 ≤ (ss : Int) - bs) (hd1 : (ss : Int) - bs ≤ 2 ^ 30)
    (hk : ∀ v : BitVec 64, v.toInt = (ss : Int) - bs → K (.int .i64 v) (.int .i64)) :
    vcBinary cfg tags m .sub (.int .u32 (BitVec.ofNat 32 ss)) t1 (.int .i64 (BitVec.ofInt IntKind.i64.bits bs)) t2
      K := by
  unfold vcBinary; rw [ht1, ht2]
  dsimp only [vcIntBinOp]
  rw [show IntKind.u32.usualArith .i64 = .i64 from rfl]
  have hv1 : valIntNum .u32 (BitVec.ofNat 32 ss) = ss := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    show (((BitVec.ofNat 32 ss).toNat : Nat) : Int) = ss
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss]
  have hv2 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs) = bs := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact dap_toInt_ofInt64 hb0 hb1
  rw [hv1, hv2]
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (ss : Int)) = ss := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact dap_toInt_ofInt64 (by omega) (by omega)
  rw [e1, hv2]
  refine ⟨fun _ => ?_, hk _ (dap_toInt_sub64 (by omega) (by omega) hb0 hb1)⟩
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- `(…) + s->lookahead` (`long + uInt`). -/
theorem dap_add_vc {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t2 : CTy} {v : BitVec 64} {d : Int}
    {look : Nat} {K : Val → CTy → Prop}
    (ht2 : t2.intKind? = some .u32) (hv : v.toInt = d) (hd0 : 0 ≤ d) (hd1 : d ≤ 2 ^ 30) (hl : look < 2 ^ 32)
    (hk : ∀ w : BitVec 64, w.toInt = d + look → K (.int .i64 w) (.int .i64)) :
    vcBinary cfg tags m .add (.int .i64 v) (.int .i64) (.int .u32 (BitVec.ofNat 32 look)) t2 K := by
  unfold vcBinary; rw [ht2]
  dsimp only [vcIntBinOp, CTy.intKind?, CTy.unqual]
  rw [show IntKind.i64.usualArith .u32 = .i64 from rfl]
  have hv1 : valIntNum .i64 v = d := by simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact hv
  have hv2 : valIntNum .u32 (BitVec.ofNat 32 look) = look := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    show (((BitVec.ofNat 32 look).toNat : Nat) : Int) = look
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  rw [hv1, hv2]
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits d) = d := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact dap_toInt_ofInt64 (by omega) (by omega)
  have e2 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (look : Int)) = look := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact dap_toInt_ofInt64 (by omega) (by omega)
  rw [e1, e2]
  refine ⟨fun _ => ?_, hk _ (dap_toInt_add64 (by omega) (by omega) (by omega) (by omega))⟩
  unfold IntKind.inRange IntKind.minVal IntKind.maxVal
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem dapFlushBlock_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) (X : DapExtra prog gEnv m0 os0) :
    DapFlushBlock h userExt fd := by
  intro m mc os sb soff lv st lv' dw k hpre hinv hmu hlibc a1 a2 a3 a4 hlv hk9 hnf
  have hpreW := dap_preW X hpre hinv hmu hlibc
  dsimp only [dapFlushThen, dapStmts, dapAnn, dapCfg, deflateTU_fn_deflateParams, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  simp only [List.drop]
  rw [vcStmtGen_block_cons_mk' (by intro hc; cases hc)]
  rw [vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflate ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [dap_ctr_deflate h userExt fd]
  dsimp only [CallSpec.toCallContract]
  refine ⟨by first | exact fd.sym_eq | exact fd.sym_eq.symm, fd.retTy_eq.symm, by rw [fd.paramTys_eq],
    fd.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [dapRegs3, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay, Sem.ofIntCast]
  rw [List.singleton_append, dap_coerce_deflate fd sb soff]
  dsimp only
  rw [fd.pre_eq]
  refine ⟨hpreW, fun rv m' os' hpo => ?_⟩
  rw [fd.post_eq] at hpo
  have e5 : (BitVec.ofInt IntKind.i32.bits 5) = (5 : BitVec IntKind.i32.bits) := by decide
  rw [e5] at hpo
  obtain ⟨hos', _, sp1, fl1, r, hargs1, hret, _⟩ := hpo.1.1
  subst hret hos'
  refine vcCast_of_pure (rv := Sem.ofIntCast .i32 (valIntNum .i32 r)) (by rfl) ?_
  refine ⟨by simp only [sizeofTy_int, ptrDiffLimit_val]; decide, by simp only [alignofTy_int]; decide, rfl,
    ⟨_, rfl⟩, ?_⟩
  dsimp only [vcBindVal, Sem.ofIntCast]
  intro _ hbv; subst hbv
  rw [vcDeclList_nil_mk]
  dsimp only
  have hpost : FrozenDeflateParamsPost prog gEnv m0 os0 m os' [.ptr sb soff, .int .i32 lv, .int .i32 st] (.int .i32 r) m' os' :=
    dap_post_pre_mu hmu (dap_post_ofC hpo.1)
  rw [vcStmtListGen_cons_mk]
  try simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_paren_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte, CTy.decay]
  refine vcBinary_i32_eq (a := BitVec.ofInt IntKind.i32.bits r.toInt) (b := BitVec.ofInt IntKind.i32.bits (-2)) ?_
  by_cases hr : (BitVec.ofInt 32 r.toInt).toInt = (BitVec.ofInt 32 (-2)).toInt
  · rw [decide_eq_true hr]
    simp only [↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    vc_steps
    exact dap_post_ret hpost Val.noConfusion _
  · rw [decide_eq_false hr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    have hok_s := zStreamLayoutOK_of_init h
    have hok_d := internalStateLayoutOK_of_init h
    have hinvc : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw :=
      DeflateApi.DeflateStateInv.congr_all hmu.2 hinv
    obtain ⟨_, _, sp1, fl1, r1, hargs1, hret1, hor⟩ := hpo.1.1
    injection hargs1 with ea1 eb1; injection eb1 with eb1 _; injection eb1 with _ eb1
    subst ea1
    rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, e, hinv0, hinv',
      _, _, _, _, _, _, _, _, _, _, hai', _⟩
    · cases hbad
    injection e with e1 e2; subst e1 e2
    have e3 := deflateStateInv_unique_de hinvc hinv0; subst e3
    have rAI := dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai'
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk]
    apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in") (b := sb)
      (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
      (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
    · exact rAI
    obtain ⟨hai32, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hai'
    by_cases hz : aI' = 0
    · subst hz
      refine vcBranch_int_eq_zero rfl ?_
      vc_steps
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bs, _, _, _, ss, _, look, _, _, _, _, _, _,
        _, _, _, rbs, _, _, _, rss, _, rlook, _, _, _, _, _, _, _, _, _, _, _, _, hbs0, hbs1, _⟩ :=
        hinv'.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have rSS := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl rss
      have rBS := dap_rf_i64 hok_d rfl (by deflate_schema_field_tac) rfl rbs
      have rLK := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl rlook
      apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "strstart")
        (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
      · exact rSS
      apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "block_start")
        (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
      · exact rBS
      obtain ⟨hss32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl rss
      obtain ⟨hlk32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl rlook
      obtain ⟨hbsl, hbsh, _⟩ := readVal_i64_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl rbs
      refine dap_sub_vc rfl rfl hss32 (by omega) (by omega) hbs0 hbs1 fun v hv => ?_
      apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "lookahead")
        (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
        (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
      · exact rLK
      refine dap_add_vc rfl hv hbs0 hbs1 hlk32 fun w hw => ?_
      by_cases hw0 : w = 0
      · subst hw0
        refine vcBranch_int_eq_zero rfl ?_
        have hrI : (BitVec.ofInt 32 r.toInt).toInt = r.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := r))
        have hr2 : r.toInt ≠ -2 := fun hc => hr (by rw [hrI, hc]; decide)
        have hzero : (ss : Int) - bs + look = 0 := by rw [← hw]; decide
        exact ⟨fun hc => absurd rfl hc,
          fun _ => ⟨m', rfl, Or.inr ⟨r, hr2, hpo, hai', ss, look, bs, rss, rbs, rlook, hzero⟩⟩⟩
      · refine vcBranch_int_ne_zero hw0 ?_
        refine ⟨fun _ => ?_, fun hc => absurd (by decide) hc⟩
        vc_steps
        exact ⟨⟨by decide, by decide⟩, dap_post_ret hpost Val.noConfusion _⟩
    · have hnz : (BitVec.ofNat 32 aI') ≠ 0 := by
        intro h0; apply hz
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      refine vcBranch_int_ne_zero hnz ?_
      refine vcBranch_int_ne_zero (by decide) ?_
      vc_steps
      exact ⟨⟨by decide, by decide⟩, dap_post_ret hpost Val.noConfusion _⟩

end Zlib.Proof.DeflateApiParams
