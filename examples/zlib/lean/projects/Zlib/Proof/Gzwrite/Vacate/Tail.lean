import Zlib.Proof.Gzwrite.Vacate.CallVC

/-! # `gz_vacate`, segment 6: after `gz_comp` (`Zlib.Proof.GzwriteVacateTail`)

```
if (strm->avail_in == 0) { strm->next_in = state->in; return 0; }
memmove(state->in, strm->next_in, strm->avail_in);
strm->next_in = state->in;
return strm->avail_in > state->size;
```

`gzVacate_tail` reduces `GzVacateAfterVC` (from the memory facts `GzVacateMid` after the call) to the two
return obligations `F0` (`avail_in == 0`) and `F1` (after `memmove`), which only mention the final memory. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Memory facts after `gz_comp` that the rest of `gz_vacate` needs. -/
def GzVacateMid (prog : Prog) (m1 : Mem) (gz ib : BlockId) (sz a q : Nat) (blk : Block) : Prop :=
  StructAt prog.tags m1 gz 0 gzStateSchema true FieldVals.empty ∧
  StructAt prog.tags m1 gz 136 zStreamSchema true FieldVals.empty ∧
  readNatField? prog.tags m1 (.ptr gz 0) "gz_state" "size" = some sz ∧
  readField? prog.tags m1 (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0) ∧
  readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat q)) ∧
  readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a ∧
  m1.blocks ib = some blk ∧ blk.perm = .rw ∧ q + a ≤ 2 * sz ∧ 2 * sz ≤ blk.size ∧ ib ≠ gz

theorem structAt_readField?_eq_w {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

theorem vcBinary_u32_lit0_eq_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {sz : Nat} (hsz : (BitVec.ofNat 32 sz).toNat = sz) {t1 : CTy} (ht1 : t1.intKind? = some .u32) {T F : Prop}
    (heq : sz = 0 → T) (hne : sz ≠ 0 → F) :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat 32 sz)) t1 (Sem.ofIntCast .i32 0) (.int .i32)
      (fun v _ => vcBranch v T F) := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, hsz,
    show (BitVec.ofInt 32 0).toInt = 0 by decide, show (BitVec.ofInt 32 0).toNat = 0 by decide]
  refine ⟨trivial, ?_⟩
  by_cases hc : sz = 0
  · subst hc; simp only [Sem.cmpOrd, beq_self_eq_true, decide_true, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (heq rfl)
  · have hne_i : ((sz : Int) == ((0 : Nat) : Int)) = false := beq_false_of_ne (by omega)
    simp only [Sem.cmpOrd, hne_i, Bool.false_eq_true]; exact vcBranch_int_eq_zero rfl (hne hc)

theorem gzVacate_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m1 : Mem} {os1 : OSState} {gz ib : BlockId} {sz a q : Nat} {blk : Block}
    (hmid : GzVacateMid prog m1 gz ib sz a q blk)
    (F0 : a = 0 → ∀ m2, MemMutRange m1 m2 gz 136 144 →
      readField? prog.tags m2 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
      k.onReturn (.int .i32 0) m2 os1)
    (REST : a ≠ 0 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
        { regs := gzVacateRegs gz, stack := [], mem := m1, os := os1 } (gzVacateBodyList.drop 5)) :
    GzVacateAfterVC prog contracts gEnv k m1 os1 gz := by
  obtain ⟨hsat0, hst0, hsz, hin, hni, hav, hib, hperm, hqa, h2sz, hne⟩ := hmid
  have hok_g := gzStateLayoutOK_of_init h
  have hok_z := zStreamLayoutOK_of_init h
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)
  have hst := (hst0.withField (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      (readVal_of_readField?_schema hok_z rfl (by gz_schema_field_tac) hni)).withField
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
      (readVal_u32_of_readNatField?_schema hok_z rfl (by gz_schema_field_tac) rfl hav).2
  have hav_lt := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl hav
  have hav_nat : (BitVec.ofNat 32 a).toNat = a := Nat.mod_eq_of_lt hav_lt
  unfold GzVacateAfterVC
  dsimp only [gzVacateBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_vacate]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine sh_vcExprR_arrow hst rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_w hav_nat rfl (fun ha0 => ?_) (fun ha0 => REST ha0)
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) rfl ?_
  gz_read h, hsat, "in"
  refine StructAt.vc_write_match_at hst (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) rfl rfl (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m2 _ hst2 hmut2 => ?_⟩
  have hni2 : readField? prog.tags m2 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0) := by
    exact structAt_readField?_eq_w hst2 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  dsimp only [CTy.isVoid, Bool.false_eq_true, ↓reduceIte]
  unfold vcCast
  have hpc : vcPureCast? (CTy.int .i32) (Sem.ofIntCast .i32 0) = some (.int .i32 0) := by
    simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
  rw [hpc]
  dsimp only [gzwKBlk, SymState.exitFn, freeStack_nil]
  exact F0 ha0 m2 hmut2 hni2

end Zlib.Proof
