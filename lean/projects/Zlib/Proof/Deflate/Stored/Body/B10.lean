import Zlib.Proof.Deflate.Stored.Body.B9

/-!
# `deflate_stored` segment 2b-x: statement 18 assembly (`Zlib.Proof.DeflateStoredBodyB10`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The three `z_stream` updates after `read_buf`. -/
theorem ds_s18_updates {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid sb ob : BlockId} {soff ooff : Int64} {len : BitVec IntKind.u32.bits} {aO to_ : Nat}
    {v1 v2 : FieldVals}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hlen : r.lookup "len" = some (.int .u32 len, .int .u32))
    (sh : SymHeap2 prog.tags m os m os sb soff zStreamSchema v1 [] stBid 0 internalStateSchema v2 [])
    (hv_strm : v2 "strm" = some (.ptr sb soff))
    (hv_no : v1 "next_out" = some (.ptr ob ooff))
    (hv_ao : v1 "avail_out" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits aO)))
    (hv_to : v1 "total_out" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits to_)))
    (hread : Readable m (.ptr ob ooff) len.toNat)
    (hk : ∀ m' cvA cvT, SymHeap2 prog.tags m os m' os sb soff zStreamSchema
        (((v1.set "next_out" (.ptr ob (Int64.ofInt (ooff.toInt + len.toNat)))).set "avail_out" cvA).set
          "total_out" cvT) ["total_out", "avail_out", "next_out"]
        stBid 0 internalStateSchema v2 [] →
      (∀ x, x ≠ sb → m'.blocks x = m.blocks x) →
      cvA = .int .u32 (BitVec.ofNat IntKind.u32.bits aO - len) → (∃ w, cvT = .int .u64 w) →
      Kc.normal (SymState.mk r stk m' os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r stk m os) [dsS18b, dsS18c, dsS18d] := by
  have hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    sh.s2.readField?_eq rfl (by deflate_schema_field_tac) hv_strm
  obtain ⟨hro, hooff0⟩ := readable_roByteBuf_dr hread
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr ob ooff)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) ((@BitVec.toNat IntKind.u32.bits len : Nat) : Int) =
      some (.ptr ob (Int64.ofInt (ooff.toInt + len.toNat))) :=
    hro.evalPtrAdd_nat (Int.toNat_of_nonneg hooff0).symm (Nat.le_refl _) rfl
  -- `s->strm->next_out += len;`
  rw [vcStmtListGen_cons_mk, dsS18b, vcStmtGen_expr_mk]
  refine ds_vcExprDiscard_assign_strm h hsr hstrm rfl (by decide) ?_
  rw [vcExprR_var_mk, hlen, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound1 (s := SymState.mk r stk m os) sh rfl rfl rfl (by decide) hv_no
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd, Option.map]
  refine vcCast_of_pure (rv := .ptr ob (Int64.ofInt (ooff.toInt + len.toNat))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨ob, _, rfl⟩, fun m1 sh1 he1 => ?_⟩
  -- `s->strm->avail_out -= len;`
  rw [vcStmtListGen_cons_mk, dsS18c, vcStmtGen_expr_mk]
  refine ds_vcExprDiscard_assign_strm h hsr (sh1.s2.readField?_eq rfl (by deflate_schema_field_tac) hv_strm)
    rfl (by decide) ?_
  rw [vcExprR_var_mk, hlen, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound1 (s := SymState.mk r stk m1 os) (fld := "avail_out") sh1 rfl rfl rfl (by decide)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_ao) (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 _ _ _ (Or.inl rfl), ?_⟩
  rw [show (vcIntBinOp .sub .u32 (BitVec.ofNat IntKind.u32.bits aO) .u32 len).2.1 =
    .int .u32 (BitVec.ofNat IntKind.u32.bits aO - len) from congrArg Prod.fst (ds_v_sub _ _)]
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits aO - len)) ?_ ?_
  · simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, ofIntCast,
      Bool.false_eq_true, ↓reduceIte]
    rw [ds_u32_cast_id]
  refine ⟨⟨_, rfl⟩, fun m2 sh2 he2 => ?_⟩
  -- `s->strm->total_out += len;`
  rw [vcStmtListGen_singleton_mk, dsS18d, vcStmtGen_expr_mk]
  refine ds_vcExprDiscard_assign_strm h hsr (sh2.s2.readField?_eq rfl (by deflate_schema_field_tac) hv_strm)
    rfl (by decide) ?_
  rw [vcExprR_var_mk, hlen, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound1 (s := SymState.mk r stk m2 os) (fld := "total_out") sh2 rfl rfl rfl (by decide)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_to)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m3 sh3 he3 => ?_⟩
  exact hk m3 _ _ sh3 (fun x hx => (he3 x hx).trans ((he2 x hx).trans (he1 x hx))) rfl ⟨_, rfl⟩

end Zlib.Proof
