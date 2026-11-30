import Zlib.Proof.Inflate.Main.Tbl.Lt

/-!
# `Zlib.Proof.InflateMainTblLt2` — `state->lens[state->have++] = rhs;` (CODELENS)

Port of `InfbackModesTable21.vc_lens_have_assign` with `IfCore`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_vc_lens_have_assign {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {ik : IntKind} {bw : BitVec ik.bits}
    (hc : IfCore ctx rv sf sv s) (hh : sf.shave.toNat < 320)
    (hrhs : ∀ (s2 : SymState), IfCore ctx rv { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } sv s2 →
      ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      "len" ∉ mv → (∀ p ∈ mh, p.1 = ctx.iw.stBid) → K (.int ik bw) (.int ik) s2 mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s2 mv mh rhs K)
    (hk : ∀ (s' : SymState) (m1 : Mem),
      IfCore ctx rv { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } sv s' → s'.os = s.os →
      MemMutRange s.mem m1 ctx.iw.stBid 156 160 →
      MemMutRange m1 s'.mem ctx.iw.stBid (168 + 2 * sf.shave.toNat) (168 + 2 * sf.shave.toNat + 2) →
      Sem.readVal ctx.prog.tags s'.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * sf.shave.toNat)) (.int .u16) =
        some (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.index (.arrow (.var "state") "lens")
        (.incDec .postInc (.arrow (.var "state") "have"))) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have r14 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hc.base.st_meta
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_lens : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "lens" =
      some (168, .array (.int .u16) (some 320)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "lens" = some _)
  have hfl_have := if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_arrow_mk,
    vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_lens]
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual, CTy.decay]
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_have]
  try dsimp only
  unfold vcIncDecPlaceFinish
  try dsimp only
  have h156 : Int64.ofInt ((0 : Int64).toInt + (156 : Nat)) = Int64.ofNat 156 := rfl
  rw [h156]
  have hrd_h : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.shave.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact r14
  rw [hrd_h]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  erw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [Zlib.Proof.Infback.ib_bv_add_small (x := sf.shave.toNat) (c := 1)]
  obtain ⟨m1, hwr1, hrd1, hmut1⟩ :=
    writeVal_st_scalar (m := m) hc.base.st_meta 156 (.int .u32)
      (.int .u32 (BitVec.ofNat 32 (sf.shave.toNat + 1))) (by rw [sizeofTy_int]; decide)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  have hmut1' : MemMutRange m m1 ctx.iw.stBid 156 160 := by
    rw [sizeofTy_int] at hmut1; exact hmut1
  erw [hwr1]
  try dsimp only
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 sf.shave.toNat)) =
      some (.u32, (sf.shave.toNat : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 sf.shave.toNat).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tl_bv32_toNat_lt sf.shave)]
  rw [hv]
  try dsimp only
  have hsa1 : IfStateAt ctx m1 { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } :=
    IfStateAt.write1 (off := 156) (sz := 4) hc.state_at hc.base.st_meta hmut1' hrd1
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc1 := hc.step_st_mut hmut1' hsa1
  obtain ⟨stblk1, hstb1, _, _, hstsz1, _⟩ := hc1.base.st_meta
  have h168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [h168]
  rw [Zlib.Proof.Infback.ib_evalPtrAdd_u16 hstb1 (by decide)
    (by change 168 + 2 * sf.shave.toNat ≤ _; omega)]
  try dsimp only
  have hoff2 : Int64.ofInt ((Int64.ofNat 168).toInt + (sf.shave.toNat : Int) * 2) =
      Int64.ofNat (168 + 2 * sf.shave.toNat) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + (sf.shave.toNat : Int) * 2 = ((168 + 2 * sf.shave.toNat : Nat) : Int) by omega]
    exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
  rw [hoff2]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hrhs _ hc1 _ _ _ (by simp) (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have ho2 : (Int64.ofNat (168 + 2 * sf.shave.toNat)).toInt = ((168 + 2 * sf.shave.toNat : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  refine ⟨⟨stblk1, hstb1⟩, fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    refine Or.inr (Or.inl ?_)
    rw [ho2, sizeofTy_int]
    change (Int64.ofNat 156).toInt + (4 : Nat) ≤ _
    rw [show (Int64.ofNat 156).toInt = 156 from rfl]; omega, ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m2, hwr2, hrd2, hmut2⟩ :=
    writeVal_st_scalar (m := m1) hc1.base.st_meta
      (168 + 2 * sf.shave.toNat) (.int .u16)
      (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      ⟨4, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; change _ % 2 = 0; omega) rfl ⟨_, rfl⟩
  have hmut2' : MemMutRange m1 m2 ctx.iw.stBid (168 + 2 * sf.shave.toNat) (168 + 2 * sf.shave.toNat + 2) := by
    rw [sizeofTy_int] at hmut2; exact hmut2
  erw [hwr2]
  have hsa2 : IfStateAt ctx m2 { sf with shave := BitVec.ofNat 32 (sf.shave.toNat + 1) } :=
    hsa1.of_mut hc1.base.st_meta hmut2' (fun _ _ _ => rfl) (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (by dsimp only; omega) hnd)
  have hc2 := hc1.step_st_mut hmut2' hsa2
  exact hk _ m1 hc2 rfl hmut1' hmut2' hrd2

end Zlib.Proof.InflateMain.Tbl
