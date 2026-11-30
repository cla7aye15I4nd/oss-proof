import Zlib.Proof.Deflate.Stored.Body.B5

/-!
# `deflate_stored` segment 2b-vi: field updates `s->strm->fld op= x` / `s->fld op= x` against a
`SymHeap2` (`z_stream_s` at `(sb, soff)`, `internal_state` at `(stBid, 0)`) (`Zlib.Proof.DeflateStoredBodyB6`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- `s->strm->fld op= rhs;` : the lvalue goes through the `strm` pointer stored in `internal_state`. -/
theorem ds_vcExprDiscard_assign_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {op : AssignOp} {fld : String} {rhs : CExpr}
    {stBid sb : BlockId} {soff : Int64} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hf : zStreamSchema.field? fld = some fd) (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv (SymState.mk r stk m os) [] [] rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 sb (Int64.ofInt (soff.toInt + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv (SymState.mk r stk m os) [] []
      (.assign op (.arrow (.arrow (.var "s") "strm") fld) rhs) K := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld = some (fd.off, fd.ty) := by
    rw [← fieldLayout?_unqual, show (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).unqual = zStreamSchema.ty from rfl,
      ← hname_fd]
    exact hokz.fieldLayoutSome fd hmem_fd
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual]
  rw [hfl]; dsimp only
  simp only [hnotAgg, Bool.false_eq_true, ↓reduceIte]
  exact hrhs

/-- Compound write into the first struct of a `SymHeap2`. -/
theorem ds_sh2_compound1
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {osI : OSState} {b1 b2 : BlockId} {addr off1 off2 : Int64} {sc1 sc2 : StructSchema}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fld : String} {fd : FieldDesc} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mI osI s.mem s.os b1 off1 sc1 v1 w1 b2 off2 sc2 v2 w2)
    (hbop : Sem.assignOpToBin? op = some bop) (hf : sc1.field? fld = some fd)
    (haddr : addr = Int64.ofInt (off1.toInt + fd.off)) (hnc : fd.ty.isConst = false) (hv : v1 fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b1 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off1.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off1.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ => ValScalarTyped fd.ty cv ∧
        ∀ m', SymHeap2 prog.tags mI osI m' s.os b1 off1 sc1 (v1.set fld cv) (fld :: w1) b2 off2 sc2 v2 w2 →
          (∀ x, x ≠ b1 → m'.blocks x = s.mem.blocks x) →
          K cv fd.ty { s with mem := m' } mv ((b1, Int64.ofInt (off1.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b1 addr fd.ty rval rty K := by
  refine sh.s1.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  refine vcBinary_mono hbin (fun rawV _ hcast => ?_)
  exact vcCast_mono hcast (fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
    hk m' (sh.step_writeField1 hf hs' hmut) hmut.2.1⟩)

/-- Compound write into the second struct of a `SymHeap2`. -/
theorem ds_sh2_compound2
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {mI : Mem} {osI : OSState} {b1 b2 : BlockId} {addr off1 off2 : Int64} {sc1 sc2 : StructSchema}
    {v1 v2 : FieldVals} {w1 w2 : List String}
    {fld : String} {fd : FieldDesc} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mI osI s.mem s.os b1 off1 sc1 v1 w1 b2 off2 sc2 v2 w2)
    (hbop : Sem.assignOpToBin? op = some bop) (hf : sc2.field? fld = some fd)
    (haddr : addr = Int64.ofInt (off2.toInt + fd.off)) (hnc : fd.ty.isConst = false) (hv : v2 fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b2 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off2.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off2.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ => ValScalarTyped fd.ty cv ∧
        ∀ m', SymHeap2 prog.tags mI osI m' s.os b1 off1 sc1 v1 w1 b2 off2 sc2 (v2.set fld cv) (fld :: w2) →
          MemMutRange s.mem m' b2 (off2.toInt.toNat + fd.off) (off2.toInt.toNat + fd.off + fd.sz) →
          K cv fd.ty { s with mem := m' } mv ((b2, Int64.ofInt (off2.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b2 addr fd.ty rval rty K := by
  refine sh.s2.vc_compound_write_match_at hbop hf haddr hnc hv hmh ?_
  refine vcBinary_mono hbin (fun rawV _ hcast => ?_)
  exact vcCast_mono hcast (fun cv _ ⟨ht, hk⟩ => ⟨ht, fun m' _ hs' hmut =>
    hk m' (sh.step_writeField2 hf hs' hmut) hmut⟩)

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def dsS17c : AnnStmt := .expr (.assign .addEq (((CExpr.var "s").arrow "strm").arrow "next_out") (.var "left"))
def dsS17d : AnnStmt := .expr (.assign .subEq (((CExpr.var "s").arrow "strm").arrow "avail_out") (.var "left"))
def dsS17e : AnnStmt := .expr (.assign .addEq (((CExpr.var "s").arrow "strm").arrow "total_out") (.var "left"))
def dsS17f : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "block_start") (.var "left"))
def dsS17g : AnnStmt := .expr (.assign .subEq (.var "len") (.var "left"))

theorem ds_s17f_side (bks : Int) (lft : BitVec IntKind.u32.bits) (h0 : 0 ≤ bks) (h1 : bks < 2 ^ 62) :
    (vcIntBinOp .add .i64 (BitVec.ofInt IntKind.i64.bits bks) .u32 lft).1 := by
  show IntKind.i64.signed = true → IntKind.i64.inRange
    (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks))) +
      valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 lft))) = true
  intro _
  have hl : lft.toNat < 4294967296 := lft.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks) = bks :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 lft)) = (lft.toNat : Int) := by
    show (BitVec.ofInt IntKind.i64.bits (lft.toNat : Int)).toInt = _
    exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e1, e1, e2]
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq]
  show -(2 ^ 63 : Int) ≤ _ ∧ _ ≤ (2 ^ 63 : Int) - 1
  omega

/-- `x -= e;` for an `unsigned` register (local copy of the tail lemma). -/
theorem ds_subEq_u32_stmt' {prog cfg contracts baseEnv retTy} {r : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} {x : String} {e : CExpr} {old a : BitVec IntKind.u32.bits} {t : CTy} {Kc : ContPost}
    (hx : r.lookup x = some (.int .u32 old, .int .u32))
    (he : DsEval prog cfg contracts baseEnv (SymState.mk r stk m os) e (.int .u32 a) t)
    (ht : t.intKind? = some .u32)
    (hk : Kc.normal (SymState.mk (r.set x (.int .u32 (old - a)) (.int .u32)) stk m os)) :
    vcStmtGen true prog cfg contracts baseEnv retTy Kc (SymState.mk r stk m os)
      (.expr (.assign .subEq (.var x) e)) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hx, vcDiscardAssignVarCont_some]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv, ht'⟩ => ?_) he
  subst hs hmv hmh hv ht'
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only
  rw [hx, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, ?_⟩
  unfold vcBinary
  rw [ht]
  dsimp only [CTy.intKind?]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [show (vcIntBinOp .sub .u32 old .u32 a).2.1 = .int .u32 (old - a) from congrArg Prod.fst (ds_v_sub old a)]
  unfold vcCast vcPureCast?
  dsimp only [CTy.unqual, CTy.intKind?, CTy.isVoid, ofIntCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  rw [ds_u32_cast_id]
  exact hk

/-- Statements c-g of the `if (left)` block: the three `z_stream` updates, `block_start += left`,
`len -= left`, against a `SymHeap2` started after the `zmemcpy`. -/
theorem ds_copy_updates {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid sb ob : BlockId} {soff ooff : Int64} {lft len : BitVec IntKind.u32.bits} {aO to_ : Nat} {bks : Int}
    {v1 v2 : FieldVals}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hleft : r.lookup "left" = some (.int .u32 lft, .int .u32))
    (hlen : r.lookup "len" = some (.int .u32 len, .int .u32))
    (sh : SymHeap2 prog.tags m os m os sb soff zStreamSchema v1 [] stBid 0 internalStateSchema v2 [])
    (hv_strm : v2 "strm" = some (.ptr sb soff))
    (hv_no : v1 "next_out" = some (.ptr ob ooff))
    (hv_ao : v1 "avail_out" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits aO)))
    (hv_to : v1 "total_out" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits to_)))
    (hv_bs : v2 "block_start" = some (.int .i64 (BitVec.ofInt IntKind.i64.bits bks)))
    (hread : Readable m (.ptr ob ooff) lft.toNat)
    (hbks0 : 0 ≤ bks) (hbks1 : bks < 2 ^ 62)
    (hk : ∀ m' cvA cvT cvB, SymHeap2 prog.tags m os m' os sb soff zStreamSchema
        (((v1.set "next_out" (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat)))).set "avail_out" cvA).set
          "total_out" cvT) ["total_out", "avail_out", "next_out"]
        stBid 0 internalStateSchema (v2.set "block_start" cvB) ["block_start"] →
      (∃ m3, (∀ x, x ≠ sb → m3.blocks x = m.blocks x) ∧ MemMutRange m3 m' stBid 152 160) →
      (∃ w, cvT = .int .u64 w) →
      cvA = .int .u32 (BitVec.ofNat IntKind.u32.bits aO - lft) →
      cvB = .int .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64
        (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks)) +
          BitVec.ofInt IntKind.i64.bits (valIntNum .u32 lft)))) →
      Kc.normal (SymState.mk (r.set "len" (.int .u32 (len - lft)) (.int .u32)) stk m' os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r stk m os) [dsS17c, dsS17d, dsS17e, dsS17f, dsS17g] := by
  have hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    sh.s2.readField?_eq rfl (by deflate_schema_field_tac) hv_strm
  obtain ⟨hro, hooff0⟩ := readable_roByteBuf_dr hread
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr ob ooff)
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) ((@BitVec.toNat IntKind.u32.bits lft : Nat) : Int) =
      some (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) :=
    hro.evalPtrAdd_nat (Int.toNat_of_nonneg hooff0).symm (Nat.le_refl _) rfl
  -- `s->strm->next_out += left;`
  rw [vcStmtListGen_cons_mk, dsS17c, vcStmtGen_expr_mk]
  refine ds_vcExprDiscard_assign_strm h hsr hstrm rfl (by decide) ?_
  rw [vcExprR_var_mk, hleft, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound1 (s := SymState.mk r stk m os) sh rfl rfl rfl (by decide) hv_no
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    hadd, Option.map]
  refine vcCast_of_pure (rv := .ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) rfl ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨ob, _, rfl⟩, fun m1 sh1 he1 => ?_⟩
  -- `s->strm->avail_out -= left;`
  rw [vcStmtListGen_cons_mk, dsS17d, vcStmtGen_expr_mk]
  refine ds_vcExprDiscard_assign_strm h hsr (sh1.s2.readField?_eq rfl (by deflate_schema_field_tac) hv_strm)
    rfl (by decide) ?_
  rw [vcExprR_var_mk, hleft, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound1 (s := SymState.mk r stk m1 os) (fld := "avail_out") sh1 rfl rfl rfl (by decide)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_ao) (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 _ _ _ (Or.inl rfl), ?_⟩
  rw [show (vcIntBinOp .sub .u32 (BitVec.ofNat IntKind.u32.bits aO) .u32 lft).2.1 =
    .int .u32 (BitVec.ofNat IntKind.u32.bits aO - lft) from congrArg Prod.fst (ds_v_sub _ _)]
  refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits aO - lft)) ?_ ?_
  · simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, ofIntCast,
      Bool.false_eq_true, ↓reduceIte]
    rw [ds_u32_cast_id]
  refine ⟨⟨_, rfl⟩, fun m2 sh2 he2 => ?_⟩
  -- `s->strm->total_out += left;`
  rw [vcStmtListGen_cons_mk, dsS17e, vcStmtGen_expr_mk]
  refine ds_vcExprDiscard_assign_strm h hsr (sh2.s2.readField?_eq rfl (by deflate_schema_field_tac) hv_strm)
    rfl (by decide) ?_
  rw [vcExprR_var_mk, hleft, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound1 (s := SymState.mk r stk m2 os) (fld := "total_out") sh2 rfl rfl rfl (by decide)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact hv_to)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m3 sh3 he3 => ?_⟩
  -- `s->block_start += left;`
  rw [vcStmtListGen_cons_mk, dsS17f, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh3.s2
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_var_mk, hleft, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound2 (s := SymState.mk r stk m3 os) (fld := "block_start") sh3 rfl (by deflate_schema_field_tac) rfl (by decide)
    hv_bs (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s17f_side bks lft hbks0 hbks1, ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m4 sh4 hmut4 => ?_⟩
  -- `len -= left;`
  rw [vcStmtListGen_singleton_mk, dsS17g]
  exact ds_subEq_u32_stmt' hlen (dsEval_var_mk hleft rfl Val.noConfusion) rfl (hk m4 _ _ _ sh4 ⟨m3, fun x hx => (he3 x hx).trans ((he2 x hx).trans (he1 x hx)), hmut4⟩ ⟨_, rfl⟩ rfl rfl)

end Zlib.Proof
