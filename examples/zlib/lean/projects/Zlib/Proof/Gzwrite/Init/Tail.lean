import Zlib.Proof.Gzwrite.Init.VC4

/-! # `gz_init`, segment 5: the final stores and `return 0` (`Zlib.Proof.GzwriteInitTail`)

```
strm->next_in = NULL; state->size = state->want;
if (!state->direct) { strm->avail_out = state->size; strm->next_out = state->out; state->x.next = strm->next_out; }
return 0;
```
reduced to return obligations on the final memory, described by the chain of single-field stores. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem structAt_readField?_eq_i {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem bv_ofInt_toNat_self {n : Nat} (w : BitVec n) : BitVec.ofInt n (w.toNat : Int) = w := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bv_ofInt_valIntNum_u32 (w : BitVec IntKind.u32.bits) :
    BitVec.ofInt IntKind.u32.bits (valIntNum .u32 w) = w :=
  bv_ofInt_toNat_self w

theorem ofIntCast_u32_val (w : BitVec IntKind.u32.bits) : Sem.ofIntCast .u32 (valIntNum .u32 w) = .int .u32 w := by
  show Val.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 w)) = _
  rw [bv_ofInt_valIntNum_u32]

theorem sh_vcExprR_arrow_i
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hx : s.regs.lookup x = some (.ptr b off, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K :=
  vcExprR_arrow_var_structAt hx hpty hnmv hptr hu hs hf hnonAgg hmh hv hk

theorem gzInit_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {vals : FieldVals}
    {w : BitVec IntKind.u32.bits} {d : BitVec IntKind.i32.bits} {rv0 : Val}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hst : StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty)
    (hvw : vals "want" = some (.int .u32 w)) (hvd : vals "direct" = some (.int .i32 d))
    (hvo : d = 0 → ∃ ob, vals "out" = some (.ptr ob 0))
    (F : ∀ m1 m2, MemMutRange m m1 gz 136 144 →
      readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "next_in" = some .null →
      MemMutRange m1 m2 gz 40 44 →
      readField? prog.tags m2 (.ptr gz 0) "gz_state" "size" = some (.int .u32 w) →
      (d ≠ 0 → ∀ rv : Val, rv = .int .i32 0 → K.onReturn rv m2 os) ∧
      (d = 0 → ∀ ob, vals "out" = some (.ptr ob 0) → ∀ m3 m4 m5, MemMutRange m2 m3 gz 168 172 →
        readField? prog.tags m3 (.ptr gz 136) "z_stream_s" "avail_out" = some (.int .u32 w) →
        MemMutRange m3 m4 gz 160 168 →
        readField? prog.tags m4 (.ptr gz 136) "z_stream_s" "next_out" = some (.ptr ob 0) →
        MemMutRange m4 m5 gz 8 16 →
        readField? prog.tags m5 (.ptr gz 0) "gzFile_s" "next" = some (.ptr ob 0) →
        ∀ rv : Val, rv = .int .i32 0 → K.onReturn rv m5 os)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz 136, gzwStrmTy), ("ret", rv0, .int .i32), ("state", .ptr gz 0, gzwStateTy)],
        stack := [], mem := m, os := os } (gzInitBodyList.drop 5) := by
  have hok_x := gzFileLayoutOK_of_init h
  dsimp only [gzInitBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_init]
  simp only [List.drop]
  -- `strm->next_in = NULL;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at hst (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) rfl rfl
    (fun _ hp => by cases hp) ?_
  refine vcCast_zero_ptr rfl ⟨vst_null, fun m1 _ hst1 hmut1 => ?_⟩
  have hni1 := structAt_readField?_eq_i hst1 rfl (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    (by vc_field_vals_tac)
  have hsat1 := hsat.of_memMut_field hmut1 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
    (by decide) (by decide)
  try dsimp only
  -- `state->size = state->want;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) ?_
  gz_read h, hsat1, "want"
  refine gzState_vc_write hsat1 (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_int rfl ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
  have hsz2 := structAt_readField?_eq_i hsat2 rfl (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by vc_field_vals_tac)
  have hst2 := hst1.of_memMut_disjoint hmut2 (Or.inl (by decide))
  obtain ⟨Fd, F0⟩ := F m1 m2 hmut1 hni1 hmut2 (by rw [hsz2, ofIntCast_u32_val])
  try dsimp only
  -- `if (!state->direct) { ... }`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_unary_mk]
  gz_read h, hsat2, "direct"
  erw [vcUnary_int_mk]
  dsimp only [vcUnBody]
  refine ⟨trivial, ?_⟩
  by_cases hd : d = 0
  · subst hd
    refine vcBranch_int_ne_zero (by decide) ?_
    obtain ⟨ob, hvo'⟩ := hvo rfl
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst2
      (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl ?_
    gz_read h, hsat2, "size"
    refine StructAt.vc_write_match_at hst2 (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _) rfl rfl
      (fun _ hp => by cases hp) ?_
    refine vcCast_int rfl ⟨vst_int _, fun m3 _ hst3 hmut3 => ?_⟩
    have hao3 := structAt_readField?_eq_i hst3 rfl (by gz_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
      (by vc_field_vals_tac)
    have hsat3 := hsat2.of_memMut_field hmut3 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst3
      (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _) rfl ?_
    gz_read h, hsat3, "out"
    refine StructAt.vc_write_match_at hst3 (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _) rfl rfl
      (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m4 _ hst4 hmut4 => ?_⟩
    have hno4 := structAt_readField?_eq_i hst4 rfl (by gz_schema_field_tac : zStreamSchema.field? "next_out" = some _)
      (by vc_field_vals_tac)
    have hsat4 := hsat3.of_memMut_field hmut4 (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)
      (by decide) (by decide)
    have hsx4 : StructAt prog.tags m4 gz 0 gzFileSchema true FieldVals.empty := by
      simpa using gzState_x_member hsat4 hok_x
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
      (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) ?_
    refine sh_vcExprR_arrow_i hst4 rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m4, os := os }) hsx4
      (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
      (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m5 _ hsx5 hmut5 => ?_⟩
    have hxn5 := structAt_readField?_eq_i hsx5 rfl (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
      (by vc_field_vals_tac)
    try dsimp only
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil]
    exact F0 rfl ob hvo' m3 m4 m5 hmut3 (by rw [hao3, bv_ofInt_valIntNum_u32, ofIntCast_u32_val]) hmut4 hno4 hmut5 hxn5 _ rfl
  · refine vcBranch_int_eq_zero ?_ ?_
    · have : (d == 0) = false := beq_false_of_ne hd
      simp only [this, Bool.false_eq_true, ↓reduceIte]
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil]
    exact Fd hd _ rfl

end Zlib.Proof
