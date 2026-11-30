import Zlib.Proof.Gzread.Rd.Loop.Loop30

/-! # `gz_read` loop: the accounting `len -= n; buf = (char *)buf + n; got += n; state->x.pos += n;` (VC part)
(`Zlib.Proof.GzreadRdLoop31`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_vcBinary_u64_u32_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {b : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .u64 (a + BitVec.setWidth 64 b)) (.int .u64)) :
    vcBinary cfg tags m .add (.int .u64 a) t1 (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u64.usualArith IntKind.u32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  exact ⟨fun h => absurd h (by decide), hk⟩

theorem gzrd_vcBinary_u64_u32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {b : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .u64) {K : Val → CTy → Prop}
    (hk : K (.int .u64 (a - BitVec.setWidth 64 b)) (.int .u64)) :
    vcBinary cfg tags m .sub (.int .u64 a) t1 (.int .u32 b) (.int .u32) K := by
  have hua : IntKind.u64.usualArith IntKind.u32 = .u64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  exact ⟨fun h => absurd h (by decide), hk⟩

theorem gzrd_vcBinary_i64_add_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {nb : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt + nb.toNat) = true)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (p + BitVec.ofNat 64 nb.toNat)) (.int .i64)) :
    vcBinary cfg tags m .add (.int .i64 p) t1 (.int .u32 nb) (.int .u32) K := by
  have hua : IntKind.i64.usualArith IntKind.u32 = .i64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  have e2 : (BitVec.ofNat 64 nb.toNat).toInt = (nb.toNat : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; have := nb.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨fun _ => by rw [e2]; exact hr, hk⟩

theorem gzrd_vcBinary_ptr_add_i8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {k : BitVec 32} {blk : Block}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hle : off.toInt + k.toNat ≤ blk.size) {K : Val → CTy → Prop}
    (hk : ∀ off' : Int64, off'.toInt = off.toInt + k.toNat → K (.ptr b off') (.ptr (.int .i8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b off) (.ptr (.int .i8)) (.int .u32 k) (.int .u32) K := by
  change match Option.map (·, CTy.ptr (.int .i8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b off) (.int .i8) ↑k.toNat) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  by_cases hn0 : k.toNat = 0
  · have hz : ((↑(0 : Nat) : Int) == 0 && true) = true := rfl
    simp only [zlibPointerConfig, hn0, hz, ↓reduceIte, Option.map]
    exact hk off (by omega)
  · have hnz : ((↑k.toNat : Int) == 0 && true) = false := by simp [beq_false_of_ne (by omega : (↑k.toNat : Int) ≠ 0)]
    have hsz1 : (max 1 (sizeofTy tags (.int .i8)) : Int) = 1 := by rw [sizeofTy_int]; decide
    have hg : (0 ≤ off.toInt + ↑k.toNat && off.toInt + ↑k.toNat ≤ ↑blk.size) = true := by simp; omega
    have hlt := blk.sizeLt
    have hlim : ptrDiffLimit = 2 ^ 63 := rfl
    simp only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, hsz1, Int.mul_one,
      bind, Option.bind, guard, hg, pure, Pure.pure, Option.map]
    exact hk _ (int64_ofInt_toInt (by omega) (by omega))

def gzrdXPosFd : FieldDesc := { name := "pos", off := 16, ty := .typedef "z_off64_t" (.int .i64), sz := 8, align := 8 }
theorem gzrd_field_x_pos : gzFileSchema.field? "pos" = some gzrdXPosFd := by gz_schema_field_tac

theorem gzrd_acct_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz bb bid : BlockId} {boffC : Int64}
    {lenC got : BitVec 64} {e : BitVec 32} {m3 : Mem} {os3 : OSState} {k : BitVec 32} {bblk : Block}
    {vx : FieldVals} {p : BitVec 64}
    (hs : GzrdSlotOK m3 bid) (hk : Sem.readVal prog.tags m3 bid 0 (.int .u32) = some (.int .u32 k))
    (hbb : m3.blocks bb = some bblk) (h0 : 0 ≤ boffC.toInt) (hle : boffC.toInt + k.toNat ≤ bblk.size)
    (hsx : StructAt prog.tags m3 gz 0 gzFileSchema true vx) (hvp : vx "pos" = some (.int .i64 p))
    (hr : IntKind.i64.inRange (p.toInt + k.toNat) = true)
    (H : ∀ (off' : Int64) (m4 : Mem), off'.toInt = boffC.toInt + k.toNat →
      StructAt prog.tags m4 gz 0 gzFileSchema true
        (vx.set "pos" (Sem.ofIntCast .i64 (valIntNum .i64 (p + BitVec.ofNat 64 k.toNat)))) →
      MemMutRange m3 m4 gz 16 24 →
      K.normal
        { regs := gzrdReadRegs gz (.ptr bb off') (lenC - BitVec.setWidth 64 k)
            (.int .u64 (got + BitVec.setWidth 64 k)) (.int .i32 e),
          stack := [("n", bid, .int .u32)], mem := m4, os := os3 }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 e),
        stack := [("n", bid, .int .u32)], mem := m3, os := os3 } gzrdAcct := by
  have hblk : ∃ blk, m3.blocks bid = some blk := let ⟨blk, hb, _⟩ := hs; ⟨blk, hb⟩
  -- `len -= n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  refine gzrd_nRead rfl hblk hk ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, gzrd_vcBinary_u64_u32_sub rfl ?_⟩
  refine vcCast_u64 ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `buf = (char *)buf + n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_cast_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  refine vcCast_ptr_ptr ?_
  refine gzrd_nRead rfl hblk hk ?_
  refine gzrd_vcBinary_ptr_add_i8 hbb h0 hle (fun off' hoff' => ?_)
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, vcBindVal_ptr_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `got += n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  refine gzrd_nRead rfl hblk hk ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, gzrd_vcBinary_u64_u32_add rfl ?_⟩
  refine vcCast_u64 ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `state->x.pos += n;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXPosFd) h rfl List.not_mem_nil gzrd_field_x_pos rfl ?_
  refine gzrd_nRead rfl hblk hk ?_
  refine StructAt.vc_compound_write_match_at (fd := gzrdXPosFd) (off := 0) rfl hsx gzrd_field_x_pos rfl rfl hvp
    (fun _ hp => by cases hp) ?_
  refine gzrd_vcBinary_i64_add_u32 rfl hr ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m4 _ hs4 hmut4 => ?_⟩
  have e : (Int64.toInt 0).toNat = 0 := by decide
  rw [e] at hmut4
  exact H off' m4 hoff' hs4 hmut4

end Zlib.Proof.GzreadRd
