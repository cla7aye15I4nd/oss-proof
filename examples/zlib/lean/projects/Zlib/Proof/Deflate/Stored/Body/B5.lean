import Zlib.Proof.Deflate.Stored.Body.B4

/-!
# `deflate_stored` segment 2b-v: statement 17's `zmemcpy(s->strm->next_out, s->window + s->block_start, left)`
(`Zlib.Proof.DeflateStoredBodyB5`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dsS17b : AnnStmt := .expr ((CExpr.var "memcpy").call
  [((CExpr.var "s").arrow "strm").arrow "next_out",
   CExpr.binary .add ((CExpr.var "s").arrow "window") ((CExpr.var "s").arrow "block_start"),
   CExpr.var "left"])

theorem dsSpecs_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dsSpecs h userExt).toContracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).toCallContract := by
  dsimp only [dsSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(readBufSpec h userExt).sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(flushPendingSpec h userExt).sym_eq]; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(TreesCore.trStoredBlockSpec' h userExt).sym_eq]; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _
    (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt))
    (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).sym) = _
  rw [Zlib.Proof.SpecEnv.insert_self]; rfl

theorem ds_rf_i64b {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int .i64)
    (hri : readIntField? tags m (.ptr b off) stTag fld = some z) :
    -2 ^ 63 ≤ z ∧ z < 2 ^ 63 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .i64 (BitVec.ofInt IntKind.i64.bits z)) := by
  obtain ⟨h1, h2, hrv⟩ := readVal_i64_of_readIntField?_dw hok hty hf hfty hri
  refine ⟨h1, h2, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem ds_i64_toInt (bks : Int) (h1 : -2 ^ 63 ≤ bks) (h2 : bks < 2 ^ 63) :
    (BitVec.ofInt IntKind.i64.bits bks).toInt = bks :=
  BitVec.toInt_ofInt_eq_self (by decide) h1 h2

/-- `zmemcpy(s->strm->next_out, s->window + s->block_start, left);` -/
theorem ds_memcpy_win_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid winBid sb ob : BlockId} {soff ooff : Int64} {lft : BitVec IntKind.u32.bits} {bks : Int}
    {wblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hleft : r.lookup "left" = some (.int .u32 lft, .int .u32))
    (hregmc : r.lookup "memcpy" = none) (hstkmc : stk.lookup "memcpy" = none)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hno : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff))
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hbks : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bks)
    (hbks0 : 0 ≤ bks) (hwb : m.blocks winBid = some wblk) (hbks_sz : bks ≤ (wblk.size : Int))
    (hread : Readable m (.ptr winBid (Int64.ofNat bks.toNat)) lft.toNat)
    (hwrit : Writable m (.ptr ob ooff) lft.toNat) (hne : winBid ≠ ob)
    (hk : ∀ m2, MemcpyPost m os [.ptr ob ooff, .ptr winBid (Int64.ofNat bks.toNat),
        .int .u64 (BitVec.ofNat 64 lft.toNat)] (.ptr ob ooff) m2 os →
      Kc.normal (SymState.mk r stk m2 os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r stk m os) dsS17b := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64b hok rfl (by deflate_schema_field_tac) rfl hbks
  have hn64 : (BitVec.ofNat 64 lft.toNat).toNat = lft.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lft.isLt (by decide))
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, _, _, hmc_pre⟩ :=
    memcpy_pre_of_readable_writable (os := os) hread (Nat.le_refl _) hwrit hne hn64
  unfold dsS17b
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hregmc hstkmc memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_memcpy]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_strm_ds h hsr List.not_mem_nil hstrm rfl (by decide) hno ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hbs_rf ?_
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr winBid (Int64.ofNat 0))
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) bks = some (.ptr winBid (Int64.ofNat bks.toNat)) := by
    rw [ds_evalPtrAdd_u8 hwb rfl (Nat.zero_le _) (by omega) (by omega)]
    congr 3; omega
  have hbt := ds_i64_toInt bks hb1 hb2
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl, hbt,
    show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl, hadd, Option.map]
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hleft, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hco_mc : Sem.coerceCallArgs m fmemcpy.paramTys fmemcpy.variadic
      [(.ptr ob ooff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.ptr winBid (Int64.ofNat bks.toNat), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.int .u32 lft, .int .u32)] =
      some [.ptr ob ooff, .ptr winBid (Int64.ofNat bks.toNat), .int .u64 (BitVec.ofNat 64 lft.toNat)] := by
    have hp_m : fmemcpy.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv_m : fmemcpy.variadic = false := rfl
    rw [hp_m, hv_m]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed]
  rw [hco_mc]; dsimp only; refine ⟨hmc_pre, fun rv m2 os2 hpost => ?_⟩
  have hpost' := hpost
  obtain ⟨bd, bs, od, os_, n, hargs_mc, hrv, hos2, _⟩ := hpost'
  subst hos2
  have e := congrArg List.head? hargs_mc
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  subst hrv
  exact hk m2 hpost

end Zlib.Proof
