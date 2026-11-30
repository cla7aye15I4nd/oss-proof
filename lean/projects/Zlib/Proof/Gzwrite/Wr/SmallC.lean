import Zlib.Proof.Gzwrite.Wr.SmallB

/-! # `gz_write`, small-write loop body, part 3 (`Zlib.Proof.GzwriteWrSmallC`)

`memcpy(state->in + have, buf, copy);`: destination `[have, have + copy) ⊆ [0, size]` of the `in` buffer
(`have + copy ≤ size ≤ 2·size`), source `copy ≤ len` readable bytes of the user buffer (a different block). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwwSmallBodyRest6 (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwSmallBody L with
  | .block ss => ss.drop 6
  | _ => []

theorem gzww_small_s5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {contracts : ContractEnv}
    (hlu_m : contracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_memcpy
        (gzww_zlibExt_memcpy_iff userExt)).toCallContract)
    {L : Nat → Option LoopAnn}
    {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {l len : BitVec 64} {roomV : Val} {m1 : Mem} {oss : OSState} {k' : ContPost}
    {gz ib bb : BlockId} {blk bblk : Block} {X : Nat} {hv cp : BitVec 32}
    (hsat0 : StructAt prog.tags m1 gz 0 gzStateSchema true FieldVals.empty)
    (hin : readField? prog.tags m1 (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hblk : m1.blocks ib = some blk) (hperm : blk.perm = .rw) (hle : hv.toNat + cp.toNat ≤ blk.size)
    (hbblk : m1.blocks bb = some bblk) (hbin : X + cp.toNat ≤ bblk.size) (hbib : bb ≠ ib)
    (hbby : ∀ j < cp.toNat, ∃ u : UInt8, bblk.bytes (X + j) = .byte u)
    (H6 : ∀ m2, MemMutRange m1 m2 ib hv.toNat (hv.toNat + cp.toNat) → (∀ x, x ≠ ib → m2.blocks x = m1.blocks x) →
      (∀ blk2, m2.blocks ib = some blk2 → ∀ j < cp.toNat, ∃ u : UInt8, blk2.bytes (hv.toNat + j) = .byte u) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
        { regs := gzwwSRegs gz (.ptr bb (Int64.ofNat X)) l len roomV (.int .u32 hv) (.int .u32 cp), stack := [],
          mem := m2, os := oss } (gzwwSmallBodyRest6 L)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := gzwwSRegs gz (.ptr bb (Int64.ofNat X)) l len roomV (.int .u32 hv) (.int .u32 cp), stack := [],
        mem := m1, os := oss } (gzwwSmallBodyRest5 L) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)
  unfold gzwwSmallBodyRest6 gzwwSmallBody gzwwSmall at H6
  unfold gzwwSmallBodyRest5 gzwwSmallBody gzwwSmall
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at H6 ⊢
  simp only [hl0, List.drop] at H6 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_memcpy ?_
  (try dsimp only [CTy.unqual]); rw [hlu_m]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  gz_read h, hsat, "in"
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  rw [show (Val.ptr ib 0) = Val.ptr ib (Int64.ofNat 0) from rfl]
  refine vcBinary_ptr_add_byte_u32 rfl (by rw [sizeofTy_int]; rfl) hblk (by omega) ?_
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  have hp : (memcpySpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_memcpy
      (gzww_zlibExt_memcpy_iff userExt)).paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
  have hvv : (memcpySpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_memcpy
      (gzww_zlibExt_memcpy_iff userExt)).variadic = false := rfl
  rw [hp, hvv]
  simp only [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, Sem.ofIntCast,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.length_cons, List.length_nil, bind, Option.bind, guard,
    Pure.pure, List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux,
    BitVec.ofInt_natCast]
  try simp only [Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hN : (BitVec.ofNat 64 cp.toNat).toNat = cp.toNat := by
    have := cp.isLt; simp only [BitVec.toNat_ofNat]; omega
  have hvT := int64_ofNat_toInt_of_lt (x := 0 + hv.toNat) (by have := block_size_lt_2_63 blk; omega)
  have hXT := int64_ofNat_toInt_of_lt (x := X) (by have := block_size_lt_2_63 bblk; omega)
  have hrd := readBytes_of_bounds (m := m1) (off := Int64.ofNat X) (len := cp.toNat) hbblk
    (inBounds_iff.mpr ⟨by rw [hXT]; omega, by rw [hXT]; simp; omega⟩)
  have hwr : Libc.validWritableRange m1 ib (Int64.ofNat (0 + hv.toNat)) cp.toNat = true :=
    validWritableRange_iff.mpr ⟨blk, hblk, hperm, inBounds_iff.mpr ⟨by rw [hvT]; omega, by rw [hvT]; simp; omega⟩⟩
  refine ⟨⟨ib, bb, _, _, _, _, rfl, by simp [Libc.ptrDisjointOrEq, Ne.symm hbib],
    by show m1.readBytes bb (Int64.ofNat X) (BitVec.ofNat 64 cp.toNat).toNat = _; rw [hN]; exact hrd,
    by show Libc.validWritableRange m1 ib (Int64.ofNat (0 + hv.toNat)) (BitVec.ofNat 64 cp.toNat).toNat = true
       rw [hN]; exact hwr⟩, ?_⟩
  rintro rv2 m2 os2 ⟨bd1, bs1, od1, os1_, n1, hargs, _, hos, hnext, hoth, hwr2⟩
  subst os2
  injection hargs with ha1 ha23; injection ha1 with e1 e2; subst e1 e2
  injection ha23 with ha2 ha3; injection ha2 with e1 e2; subst e1 e2
  injection ha3 with ha3'; injection ha3' with _ hn1; subst hn1
  obtain ⟨blk2, hb2, hwa⟩ := hwr2 blk _ hblk
    (by show m1.readBytes bb (Int64.ofNat X) (BitVec.ofNat 64 cp.toNat).toNat = _; rw [hN]; exact hrd)
  have e1 : (Int64.ofNat (0 + hv.toNat)).toInt.toNat = hv.toNat := by rw [hvT]; omega
  have e2 : (Int64.ofNat X).toInt.toNat = X := by rw [hXT]; omega
  refine H6 m2 (MemMutRange.of_blockWrittenAt (pos := hv.toNat)
    (bs := (List.range cp.toNat).map fun i => bblk.bytes ((Int64.ofNat X).toInt.toNat + i)) hnext hoth
    (by rw [hvT]; omega) (Nat.le_refl _)
    (by simp) (fun blk' hb' => by rw [hblk] at hb'; cases hb'; exact ⟨blk2, hb2, hwa⟩)) hoth
    (fun blk2' hb2' j hj => ?_)
  obtain ⟨u, hu⟩ := hbby j hj
  refine ⟨u, ?_⟩
  rw [hb2] at hb2'; cases hb2'
  rw [hwa.2]
  simp only [e1, e2, List.length_map, List.length_range]
  simp only [show hv.toNat ≤ hv.toNat + j ∧ hv.toNat + j < hv.toNat + cp.toNat from ⟨by omega, by omega⟩,
    and_self, ↓reduceIte]
  simp [hj, hu]

/-- A change of the `in` buffer bytes only (`memcpy` into `in`): a relaxed write step. -/
theorem gzww_in_bytes_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c : Bool}
    {mm m1 m2 : Mem} {oss : OSState} {gA gB : GzWitness} {ib : BlockId} {lo hi : Nat}
    (F : FrozenGzWriteStepPostCore c prog gEnv m0 os0 mm oss gA m1 oss gB) (hinw : gB.in? = some ib)
    (hmut : MemMutRange m1 m2 ib lo hi) :
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 mm oss gA m2 oss gB := by
  have hpre1 := gzww_pre_of_post F.1
  obtain ⟨hlib1, hinv1, hmode1, hfresh1, _, _⟩ := hpre1
  have hnd := hinv1.1
  have hib_ne : gB.gzBid ≠ ib := gzw_ne_in hnd hinw (by simp [GzWitness.ownedList])
  have hgzeq : m2.blocks gB.gzBid = m1.blocks gB.gzBid := hmut.2.1 _ hib_ne
  have hmode2 : readIntField? prog.tags m2 (.ptr gB.gzBid 0) "gz_state" "mode" = some 31153 := by
    rw [readIntField?_congr_block prog.tags hgzeq]; exact hmode1
  obtain ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩ := id hinv1
  have hinv2 : GzStateInvBase true true false prog.tags gEnv m2 gB := by
    by_cases hs0 : size = 0
    · -- no buffers: `in? = none`, contradiction with `hinw`
      subst hs0
      obtain ⟨_, _, _, _, _, _, size', _, _, _, _, _, _, _, _, _, _, _, _, f3', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsz0, _⟩ := id hinv1
      rw [f3] at f3'; cases f3'
      rw [(hsz0 rfl).1] at hinw; cases hinw
    obtain ⟨ib', _, hinw', _, _, hin1⟩ := gzww_in_field hinv1 hmode1 f3 (by omega)
    rw [hinw] at hinw'; cases hinw'
    exact gzwInv_transfer hinv1 hmode1 f3 (by omega) hin1 (fun _ _ _ _ _ _ => readField?_congr_block prog.tags hgzeq)
      (fun _ _ => readField?_congr_block prog.tags hgzeq)
      (fun s p hs hp => ⟨s, p, by rw [readIntField?_congr_block prog.tags hgzeq]; exact hs,
        by rw [readIntField?_congr_block prog.tags hgzeq]; exact hp, rfl, by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, b6, _⟩ := id hinv1
          rw [f10] at hs; cases hs; exact b6, Int.le_refl _⟩)
      (fun _ _ _ _ => readField?_congr_block prog.tags hgzeq)
      (HeapRwBlock.congr_blocks hgzeq hinv1.2.1)
      (fun b _ _ hb => hmut.2.1 b hb)
      (fun blk1 hb => by
        obtain ⟨blk3, hb3, hmeta, _⟩ := hmut.2.2 blk1 hb
        exact ⟨blk3, hb3, hmeta, fun hc => by cases hc⟩)
  have hib_own : ib ∈ gB.ownedList := by simp [GzWitness.ownedList, hinw]
  have hibS : (m1.blocks ib).isSome = true := by
    obtain ⟨blk, hb, _⟩ := hinv1.owned_heap ib hib_own; rw [hb]; rfl
  have E : OSLocalEffect m1 m2 oss oss [(ib, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    (OSLocalEffect.refl_mr m1 oss _).step_range_mem hmut hibS (.head _) (Nat.le_refl _) (Nat.le_refl _)
  have S := gzw_frozenStep_local (gzww_pre_of_post F.1) E
    (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hib_own)
    hinv2 hmode2 (gzStrmMsgSafe_of_write hmode2)
  exact gzw_frozenStepPost_trans F S

end Zlib.Proof.GzwriteWr
