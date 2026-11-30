import Zlib.Proof.Deflate.Stored.Entry

/-!
# `deflate_stored`: the entry declarations (`min_block`, `last`, `all`, `len`, `left`, `have`, `used`)
and the body VC from the narrowed obligations (`Zlib.Proof.DeflateStoredDecls`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem ds_rf_u64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u64)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 64 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  obtain ⟨hlt, hrv⟩ := TreesCore.readVal_u64_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem ds_rf_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem ds_vin_u64_ofNat (n : Nat) (h : n < 2 ^ 64) :
    valIntNum .u64 (BitVec.ofNat IntKind.u64.bits n) = (n : Int) := by
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact congrArg _ (Nat.mod_eq_of_lt h)

theorem ds_vin_u32_ofNat (n : Nat) (h : n < 2 ^ 32) :
    valIntNum .u32 (BitVec.ofNat IntKind.u32.bits n) = (n : Int) := by
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact congrArg _ (Nat.mod_eq_of_lt h)

theorem ds_vin_u64_ofInt (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    valIntNum .u64 (BitVec.ofInt IntKind.u64.bits x) = x := by
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  have : x % ((2 ^ IntKind.u64.bits : Nat) : Int) = x := Int.emod_eq_of_lt h0 (by simpa using h)
  rw [this]; omega

theorem ds_vin_u32_ofInt (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 32) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits x) = x := by
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  have : x % ((2 ^ IntKind.u32.bits : Nat) : Int) = x := Int.emod_eq_of_lt h0 (by simpa using h)
  rw [this]; omega

theorem ds_vin_i32_5 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 5) = 5 := by decide

theorem ds_u64_sub5 (pbs : Nat) (h5 : 5 ≤ pbs) (h64 : pbs < 2 ^ 64) :
    valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (pbs : Int) - BitVec.ofInt IntKind.u64.bits 5) =
      ((pbs - 5 : Nat) : Int) := by
  show ((BitVec.ofInt 64 (pbs : Int) - BitVec.ofInt 64 5 : BitVec 64).toNat : Int) = _
  rw [BitVec.ofInt_natCast, show BitVec.ofInt 64 5 = BitVec.ofNat 64 5 from rfl, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h64' : pbs < 18446744073709551616 := h64
  simp only [Nat.reducePow]
  omega

theorem ds_mb_lhs (pbs : Nat) (h5 : 5 ≤ pbs) (h64 : pbs < 2 ^ 64) :
    valIntNum (IntKind.usualArith (IntKind.usualArith .u64 .i32) .u32)
      (BitVec.ofInt (IntKind.usualArith (IntKind.usualArith .u64 .i32) .u32).bits
        (valIntNum (IntKind.usualArith .u64 .i32)
          (BitVec.ofInt (IntKind.usualArith .u64 .i32).bits (pbs : Int) -
            BitVec.ofInt (IntKind.usualArith .u64 .i32).bits 5))) = ((pbs - 5 : Nat) : Int) := by
  show valIntNum .u64 (BitVec.ofInt IntKind.u64.bits
    (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (pbs : Int) - BitVec.ofInt IntKind.u64.bits 5))) = _
  rw [ds_u64_sub5 pbs h5 h64, ds_vin_u64_ofInt _ (by omega) (by omega)]

theorem ds_mb_rhs (wsize : Nat) (h32 : wsize < 2 ^ 32) :
    valIntNum (IntKind.usualArith (IntKind.usualArith .u64 .i32) .u32)
      (BitVec.ofInt (IntKind.usualArith (IntKind.usualArith .u64 .i32) .u32).bits (wsize : Int)) =
      (wsize : Int) := by
  show valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (wsize : Int)) = _
  rw [ds_vin_u64_ofInt _ (by omega) (by omega)]

theorem ds_mb_val (pbs : Nat) (h5 : 5 ≤ pbs) (h64 : pbs < 2 ^ 64) (h32 : pbs - 5 < 2 ^ 32) :
    (BitVec.ofInt IntKind.u32.bits
      (valIntNum (IntKind.usualArith .u64 .i32)
        (BitVec.ofInt (IntKind.usualArith .u64 .i32).bits (pbs : Int) -
          BitVec.ofInt (IntKind.usualArith .u64 .i32).bits 5))).toNat = pbs - 5 := by
  show (BitVec.ofInt IntKind.u32.bits
    (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (pbs : Int) - BitVec.ofInt IntKind.u64.bits 5))).toNat = _
  rw [ds_u64_sub5 pbs h5 h64, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h32

theorem ds_u32_ofInt_toNat (n : Nat) (h32 : n < 2 ^ 32) :
    (BitVec.ofInt IntKind.u32.bits (n : Int)).toNat = n := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h32

theorem ds_ite_ne {c : Bool} (h : (if c = true then (1 : BitVec 32) else 0) ≠ 0) : c = true := by
  cases c
  · exact absurd rfl h
  · rfl

theorem ds_ite_not_ne {c : Bool} (h : ¬ (if c = true then (1 : BitVec 32) else 0) ≠ 0) : c = false := by
  cases c
  · rfl
  · exact absurd (by decide) h

/-- `min_block = (unsigned)MIN(s->pending_buf_size - 5, s->w_size)`. -/
theorem ds_minBlock_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {stBid : BlockId} {pbs wsize : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hpbs : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbs)
    (hws : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsize)
    (hp5 : 5 ≤ pbs)
    (hk : ∀ v : BitVec IntKind.u32.bits, v.toNat = min (pbs - 5) wsize →
      K (.int .u32 v) (.int .u32) { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] dsMinBlockExpr K := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hpbs64, hpbs_rf⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hpbs
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws
  unfold dsMinBlockExpr
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk,
    vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hpbs_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?, ofIntCast]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [vcExprR_paren_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf ?_
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [vcExprR_paren_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hws_rf ?_
    unfold vcCast vcPureCast?
    dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?, CTy.isVoid, ofIntCast]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hk _ ?_
    simp only [ds_vin_u64_ofNat pbs hpbs64, ds_vin_i32_5, ds_vin_u32_ofNat wsize hws32] at hc ⊢
    rw [ds_mb_lhs pbs hp5 hpbs64, ds_mb_rhs wsize hws32] at hc
    have hc' := ds_ite_ne hc
    simp only [cmpOrd, decide_eq_true_eq] at hc'
    rw [ds_u32_ofInt_toNat wsize hws32]
    omega
  · rw [vcExprR_paren_mk, vcExprR_paren_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hpbs_rf ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary
    dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?, ofIntCast]
    refine ⟨fun hc => absurd hc (by decide), ?_⟩
    unfold vcCast vcPureCast?
    dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?, CTy.isVoid, ofIntCast, vcIntBinOp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hk _ ?_
    simp only [ds_vin_u64_ofNat pbs hpbs64, ds_vin_i32_5, ds_vin_u32_ofNat wsize hws32] at hc ⊢
    rw [ds_mb_lhs pbs hp5 hpbs64, ds_mb_rhs wsize hws32] at hc
    have hc' := ds_ite_not_ne hc
    simp only [cmpOrd, decide_eq_false_iff_not] at hc'
    rw [ds_mb_val pbs hp5 hpbs64 (by omega)]
    omega

theorem ds_readVal_nonAgg_some_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {v : Val}
    (hna : isNonAggRvalTy ty = true)
    (hrd : Sem.readVal tags m b off ty = some v) :
    ∃ blk, m.blocks b = some blk := by
  cases hb : m.blocks b with
  | some blk => exact ⟨blk, rfl⟩
  | none =>
    exfalso
    unfold isNonAggRvalTy at hna
    unfold Sem.readVal Mem.readBytes at hrd
    cases hu : ty.unqual <;> simp [hu, hb, CTy.intKind?, CTy.unqual] at hna hrd

/-- `s->strm->fld` read (copy of the block-function helper for `deflate_stored`'s register type). -/
theorem vcExprR_arrow_strm_ds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv : List String} {stBid sb : BlockId} {soff : Int64}
    {fld : String} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy)) (hnmv : "s" ∉ mv)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hf : zStreamSchema.field? fld = some fd) (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hrf : readField? prog.tags m (.ptr sb soff) "z_stream_s" fld = some v)
    (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv []
      (.arrow (.arrow (.var "s") "strm") fld) K := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hrd := readVal_of_readField?_schema hokz rfl hf hrf
  obtain ⟨blk, hblk⟩ := ds_readVal_nonAgg_some_blk hnonAgg hrd
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual, show (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).unqual = zStreamSchema.ty from rfl,
      ← hname_fd]
    exact hokz.fieldLayoutSome fd hmem_fd
  rw [vcExprR_arrow_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) hnmv rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual]
  rw [hfl]; dsimp only
  unfold vcReadHeapPlace
  have hbody :
      isNonAggRvalTy fd.ty ∧
      (∃ blk, m.blocks sb = some blk) ∧
      (∀ p ∈ ([] : List (BlockId × Int64 × Nat)),
        p.1 ≠ sb ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (soff.toInt + fd.off)).toInt ∨
          (Int64.ofInt (soff.toInt + fd.off)).toInt + (sizeofTy prog.tags fd.ty : Int) ≤ p.2.1.toInt) ∧
      match Sem.readVal prog.tags m sb (Int64.ofInt (soff.toInt + fd.off)) fd.ty with
      | some rv => K rv fd.ty.decay { regs := r, stack := stk, mem := m, os := os } mv []
      | none => False :=
    ⟨hnonAgg, ⟨blk, hblk⟩, (fun _ hp => by cases hp), by rw [hrd]; exact hk⟩
  cases htu : fd.ty.unqual with
  | array _ _ => exfalso; simp [isNonAggRvalTy, htu] at hnonAgg
  | _ => exact hbody

theorem ds_u32_cast_toNat (v : BitVec IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 v)).toNat = v.toNat := by
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ds_i32_zero_cast :
    BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)) = 0 := by decide

/-- Function entry, the four declarations, and the loop/tail glue: `DeflateStoredVC` from the
narrowed body and tail obligations. -/
theorem deflateStoredVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hbody : DsBodyVC h userExt) (htail : DsTailVC h userExt) :
    DeflateStoredVC h userExt := by
  unfold DeflateStoredVC
  rw [vcFn_nonVoid rfl rfl rfl, deflateStoredAnn_shape]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_stored, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  -- facts from the precondition
  have hp' := hp
  rcases hp' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, _, _, _, _, _, _, r_ai, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have core := hinv.1
  have hstrm := core.2.2.2.2.2.2.2.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, _⟩
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, _⟩
  have hp5 : 5 ≤ pbs := by omega
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 (zStreamLayoutOK_of_init h) rfl (by deflate_schema_field_tac) rfl r_ai
  have hsz : ∀ k : IntKind, max 1 (sizeofTy prog.tags (CTy.int k)) < ptrDiffLimit := by
    intro k; cases k <;> simp [ptrDiffLimit_val] <;> decide
  have hal : ∀ k : IntKind, 0 < max 1 (alignofTy prog.tags (CTy.int k)) := by
    intro k; cases k <;> simp <;> decide
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  refine ds_minBlock_vc h rfl r2 w2 hp5 ?_
  intro v hv
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, CTy.stripConst, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hsz _, hal _, rfl, ⟨_, rfl⟩, ?_⟩
  intro mb hmb
  rw [vcDeclList_nil_mk]
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, CTy.stripConst, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hsz _, hal _, rfl, ⟨_, rfl⟩, ?_⟩
  intro l0 hl0
  rw [ds_i32_zero_cast] at hl0
  subst hl0
  rw [vcDeclList_reg_none_mk]
  refine ⟨hsz _, hal _, rfl, ?_⟩
  rw [vcDeclList_nil_mk]
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_none_mk]
  refine ⟨hsz _, hal _, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨hsz _, hal _, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨hsz _, hal _, rfl, ?_⟩
  rw [vcDeclList_nil_mk]
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, dsUsedDecl, vcDeclList_reg_expr_mk]
  refine vcExprR_arrow_strm_ds h rfl List.not_mem_nil hstrm rfl (by decide) hai_rf ?_
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, CTy.stripConst, ofIntCast, FieldDesc.ty, CTy.decay]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hsz _, hal _, rfl, ⟨_, rfl⟩, ?_⟩
  intro used hused
  rw [vcDeclList_nil_mk]
  dsimp only
  refine dsLoopTail_vc hbody htail ⟨hp, sb, soff, pbs, wsize, aI, hstrm, r2, w2, r_ai, ?_, ?_⟩
    (fun _ _ _ h => h)
  · rw [hmb, ds_u32_cast_toNat, hv]
  · rw [hused, ds_u32_cast_toNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hai32

end Zlib.Proof
