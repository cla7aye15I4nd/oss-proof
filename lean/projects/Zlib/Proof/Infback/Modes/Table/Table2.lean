import Zlib.Proof.Infback.Modes.Table.Basic

/-!
# `Zlib.Proof.InfbackModesTable2` — `TABLE` Case, Part 2 (code-length codes)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `IbStateAt` is unaffected by state writes at offsets `≥ 168` (`lens`, `work`, `codes`). -/
theorem IbStateAt.congr_hi {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {lo hi : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid lo hi) (hlo168 : 168 ≤ lo) :
    IbStateAt ctx m' sf := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 168) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl (by omega))
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    b10,
    b11,
    b12,
    t1,
    t2,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hlo 140 _ (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hlo 144 _ (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hlo 148 _ (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hlo 152 _ (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hlo 156 _ (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hlo 160 _ (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem ib_evalPtrAdd_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + 2 * k ≤ blk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) (.int .u16) k =
      some (.ptr b (Int64.ofInt (off.toInt + k * 2))) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hmax : max (1 : Int) (sizeofTy tags (.int .u16) : Int) = 2 := by rw [hsz_ty]; rfl
  unfold Sem.evalPtrAdd
  rw [hmax]
  have h2 : (0 : Int) ≤ off.toInt + (k : Int) * 2 ∧ off.toInt + (k : Int) * 2 ≤ (blk.size : Int) := by
    omega
  simp only [hb, h2, Option.bind_eq_bind, Option.bind_some,
    guard, ↓reduceIte, Option.pure_def, decide_true, Bool.and_self]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · by_cases hallow : cfg.allowAddZeroAny = true <;> simp [hallow]
  · have hzero : (((k : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hk_ne : ((k : Int) == 0) = false := beq_false_of_ne (by omega)
      simp [hk_ne]
    simp [hzero]

/-- The static `order[19]` table in the current memory. -/
theorem ib_order_facts (ctx : IbCtx) {m : Mem} {os : OSState}
    (hlib : LibGlobalsOk ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os) :
    ∃ blk, m.blocks ctx.b_ord = some blk ∧ blk.size = 38 ∧
      ∀ j < 19, ∃ bv : BitVec 16,
        Sem.readVal ctx.prog.tags m ctx.b_ord (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 bv) ∧
        bv = BitVec.ofInt 16 inflateOrderVals[j]! ∧ bv.toNat < 19 := by
  obtain ⟨b, blk, hst, hm0, _, _, hsz, _, _, hrd⟩ := ctx.h.inflateBack_statics_prop
  have hb : ctx.b_ord = b := by
    have h := ctx.hord_lu.symm.trans hst
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    exact h.1.2.1
  subst hb
  have hmb : m.blocks ctx.b_ord = some blk :=
    BaseInv.global_block_eq_of_m0_size_ne ctx.h.base hlib.2.2 hm0 (by omega)
  refine ⟨blk, hmb, hsz, fun j hj => ?_⟩
  obtain ⟨bv, h1, h2, h3⟩ := hrd j hj
  exact ⟨bv, (readVal_eq_of_blocks_eq ctx.prog.tags (hmb.trans hm0.symm) _ _).trans h1, h2, h3⟩

theorem ib_i64_ofInt_nat (n : Nat) (h : (n : Int) < 2 ^ 63) : Int64.ofInt (n : Int) = Int64.ofNat n := by
  calc Int64.ofInt (n : Int) = Int64.ofInt (Int64.ofNat n).toInt := by rw [int64_ofNat_toInt h]
    _ = Int64.ofNat n := int64_ofInt_toInt_self _

/-- Initialized `lens[i]` entries (`i ∈ P`) bounded by `bound`. -/
def LensOk (ctx : IbCtx) (m : Mem) (P : Nat → Prop) (bound : Nat) : Prop :=
  ∀ i, P i → i < 320 ∧ ∃ v : BitVec 16,
    Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
      some (.int .u16 v) ∧ v.toNat ≤ bound

/-- `state->lens[order[state->have++]] = rhs;` -/
theorem vc_lens_order_assign {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {ik : IntKind} {bw : BitVec ik.bits}
    (hc : IbCore ctx strict rv sf sv s) (hh : sf.shave < 19)
    (hrhs : ∀ (s2 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      s2.regs = s.regs → "hold" ∉ mv → K (.int ik bw) (.int ik) s2 mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s2 mv mh rhs K)
    (hk : ∀ (o : Nat) (s' : SymState), o < 19 →
      o = (BitVec.ofInt 16 inflateOrderVals[sf.shave]!).toNat →
      IbCore ctx strict rv { sf with shave := sf.shave + 1 } sv s' → s'.os = s.os →
      Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * o)) (.int .u16) =
        some (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) →
      (∀ i, i < 320 → i ≠ o →
        Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
          Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16)) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.index (.arrow (.var "state") "lens")
        (.index (.var "order") (.incDec .postInc (.arrow (.var "state") "have")))) rhs)) := by
  obtain ⟨oblk, hob, hosz, hord⟩ := ib_order_facts ctx hc.frame.libOk
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, r14, _⟩ := hc.state_at
  have hb12 : sf.shave < 2 ^ 32 := by omega
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hc.ibw_inv.1
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  have hfl_lens : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "lens" =
      some (168, .array (.int .u16) (some 320)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "lens" = some _)
  have hfl_have := ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk, vcExprL_index_mk, vcExprR_arrow_mk,
    vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_lens]
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual, CTy.decay]
  rw [vcExprR_index_mk, vcExprR_var_mk]
  have hlu_o : (mkIbRegs ctx rv).lookup "order" = none := rfl
  have hlu_os : ctx.stkEnv.lookup "order" = none := rfl
  have hlu_ob : ctx.baseEnv.lookup "order" = some (ctx.b_ord, .array (.const_ (.int .u16)) (some 19)) := by
    simp [IbCtx.baseEnv]
  rw [hlu_o, vcVarCont_none]
  try dsimp only
  rw [hlu_os]
  try dsimp only
  rw [hlu_ob]
  try dsimp only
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
  have hrd_h : Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.shave)) := r14 hb12
  rw [hrd_h]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  erw [vcBinary_add_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [ib_bv_add_small (x := sf.shave) (c := 1)]
  have hh32 : sf.shave + 1 < 2 ^ 32 := by omega
  obtain ⟨m1, hwr1, hrd1, hmut1⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 156 (.int .u32)
      (.int .u32 (BitVec.ofNat 32 (sf.shave + 1))) (by rw [sizeofTy_int]; decide)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  have hmut1' : MemMutRange m m1 ctx.ibw.stBid 156 160 := by
    rw [sizeofTy_int] at hmut1; exact hmut1
  erw [hwr1]
  try dsimp only
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 sf.shave)) = some (.u32, (sf.shave : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 sf.shave).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb12]
  rw [hv]
  try dsimp only
  have hne_ord : ctx.b_ord ≠ ctx.ibw.stBid := fun h => by
    rw [h, hstb] at hob; cases hob; omega
  have hob1 : m1.blocks ctx.b_ord = some oblk := (hmut1'.2.1 _ hne_ord).trans hob
  rw [evalPtrAdd_const_u16 hob1 (by omega)]
  try dsimp only [CTy.unqual]
  obtain ⟨bv, hrdo, hbv_eq, hbv_lt⟩ := hord sf.shave hh
  have hrdo1 : Sem.readVal ctx.prog.tags m1 ctx.b_ord (Int64.ofNat (2 * sf.shave)) (.const_ (.int .u16)) =
      some (.int .u16 bv) := by
    rw [← hrdo]; exact (readVal_eq_of_blocks_eq _ (hmut1'.2.1 _ hne_ord) _ _).trans rfl
  refine ⟨rfl, ⟨oblk, hob1⟩, fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hne_ord.symm, ?_⟩
  rw [hrdo1]
  try dsimp only
  have hv2 : Sem.valAsInt? (.int .u16 bv) = some (.u16, (bv.toNat : Int)) := rfl
  rw [hv2]
  try dsimp only
  obtain ⟨stblk1, hstb1, hmeta1, _⟩ := hmut1'.2.2 stblk hstb
  have h168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [h168]
  rw [ib_evalPtrAdd_u16 hstb1 (by decide) (by rw [hmeta1.1]; change 168 + 2 * bv.toNat ≤ _; omega)]
  try dsimp only
  have hoff2 : Int64.ofInt ((Int64.ofNat 168).toInt + (bv.toNat : Int) * 2) =
      Int64.ofNat (168 + 2 * bv.toNat) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + (bv.toNat : Int) * 2 = ((168 + 2 * bv.toNat : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  rw [hoff2]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hrhs _ _ _ _ rfl (by simp) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have ho2 : (Int64.ofNat (168 + 2 * bv.toNat)).toInt = ((168 + 2 * bv.toNat : Nat) : Int) :=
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
  have hc1 : IbCore ctx strict rv { sf with shave := sf.shave + 1 } sv
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os } :=
    hc.step_st_mut hmut1' (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩)))
      (IbStateAt.set_shave hc.ibw_inv hc.state_at hmut1' hrd1 hh32)
      (hc.win_ok.congr_win (hmut1'.2.1 _ ctx.blocks_disj.2.2))
  obtain ⟨m2, hwr2, hrd2, hmut2⟩ :=
    writeVal_state_scalar (m := m1) hc1.ibw_inv
      (168 + 2 * bv.toNat) (.int .u16)
      (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega)
      ⟨4, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; change _ % 2 = 0; omega) rfl ⟨_, rfl⟩
  have hmut2' : MemMutRange m1 m2 ctx.ibw.stBid (168 + 2 * bv.toNat) (168 + 2 * bv.toNat + 2) := by
    rw [sizeofTy_int] at hmut2; exact hmut2
  erw [hwr2]
  have hc2 := hc1.step_st_mut hmut2' (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    (IbStateAt.congr_hi hc1.ibw_inv hc1.state_at hmut2' (by omega))
    (hc1.win_ok.congr_win (hmut2'.2.1 _ ctx.blocks_disj.2.2))
  refine hk bv.toNat _ hbv_lt (by rw [hbv_eq]) hc2 rfl hrd2 (fun i hi hne => ?_)
  have e1 := state_readVal_disj (m1 := m1) hc1.ibw_inv hmut2' (168 + 2 * i) (.int .u16)
    (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega)
    (by rw [sizeofTy_int]; change _ + 2 ≤ _ ∨ _; omega)
  have e2 := state_readVal_disj (m1 := m) hc.ibw_inv hmut1' (168 + 2 * i) (.int .u16)
    (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega) (Or.inr (by omega))
  exact e1.trans e2

/-! ## Code-length-code loop body -/

def ibLensOrderStmt (rhs : CExpr) : AnnStmt :=
  .expr (.assign .eq (.index (.arrow (.var "state") "lens")
    (.index (.var "order") (.incDec .postInc (.arrow (.var "state") "have")))) rhs)

def ibTableCLBody (ctx : IbCtx) (strict : Bool) : AnnStmt :=
  .block [ibNeedAnn ctx strict (fun _ => 3) (.lit 3),
    ibLensOrderStmt (.cast (.int .u16) (ibBitsE (.lit 3))), ibDropAnn (.lit 3)]

/-- `(unsigned short)BITS(3)`. -/
theorem ib_cast_bits3_expr {ctx : IbCtx} {contracts : ContractEnv}
    {rv : IbRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIbRegs ctx rv) (hh64 : rv.hold < 2 ^ 64) (hmv : "hold" ∉ mv)
    (hK : K (.int .u16 (BitVec.ofInt IntKind.u16.bits ((rv.hold % 2 ^ 3 : Nat) : Int))) (.int .u16) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.cast (.int .u16) (ibBitsE (.lit 3))) K := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_cast_mk]
  unfold ibBitsE
  refine vc_bits_expr (n := 3) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 3)
    hregs hh64 (by decide) (by decide) hmv (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  have hv : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits (rv.hold % 2 ^ 3)) = ((rv.hold % 2 ^ 3 : Nat) : Int) := by
    have h8 : rv.hold % 2 ^ 3 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    change ((BitVec.ofNat 32 (rv.hold % 2 ^ 3)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]
  erw [hv]
  exact hK

theorem ib_u16_small (x : Nat) (hx : x < 2 ^ 15) :
    (BitVec.ofInt 16 (valIntNum .u16 (BitVec.ofInt IntKind.u16.bits (x : Int)))).toNat = x := by
  change (BitVec.ofInt 16 ((BitVec.ofInt 16 (x : Int)).toNat : Int)).toNat = x
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- `LensOk` after `lens[o] = v` with `v ≤ bound` and everything else unchanged. -/
theorem LensOk.extend {ctx : IbCtx} {m m' : Mem} {P : Nat → Prop} {bound o : Nat} {v : BitVec 16}
    (hl : LensOk ctx m P bound) (ho : o < 320)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat (168 + 2 * o)) (.int .u16) =
      some (.int .u16 v)) (hv : v.toNat ≤ bound)
    (hoth : ∀ i, i < 320 → i ≠ o →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16)) :
    LensOk ctx m' (fun i => P i ∨ i = o) bound := by
  intro i hi
  by_cases hio : i = o
  · subst hio; exact ⟨ho, v, hrd, hv⟩
  · rcases hi with hi | hi
    · obtain ⟨hlt, w, hw, hwb⟩ := hl i hi
      exact ⟨hlt, w, (hoth i hlt hio).trans hw, hwb⟩
    · exact absurd hi hio

theorem LensOk.congr {ctx : IbCtx} {m m' : Mem} {P : Nat → Prop} {bound : Nat}
    (hl : LensOk ctx m P bound) (heq : m'.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid) :
    LensOk ctx m' P bound := fun i hi => by
  obtain ⟨hlt, w, hw, hwb⟩ := hl i hi
  exact ⟨hlt, w, (readVal_eq_of_blocks_eq _ heq _ _).trans hw, hwb⟩

def ordIdx (j : Nat) : Nat := (BitVec.ofInt 16 inflateOrderVals[j]!).toNat

/-- One iteration body of `while (state->have < state->ncode) { NEEDBITS(3); ...; DROPBITS(3); }`. -/
theorem vc_tbl_cl_body {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hbits : rv.bits ≤ 7) (hh : sf.shave < 19)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ rv' sv' s', IbCore ctx strict rv' { sf with shave := sf.shave + 1 } sv' s' → rv'.bits ≤ 7 →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ infbackProgMeas s.os rv.have_ rv.bits) →
      (∀ P, LensOk ctx s.mem P 7 → LensOk ctx s'.mem (fun i => P i ∨ i = ordIdx sf.shave) 7) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (ibTableCLBody ctx strict) := by
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  unfold ibTableCLBody
  rw [vcStmtGen_block_cons_mk]
  -- `NEEDBITS(3);`
  refine ib_seq1 (fun s' => ∃ rv1 nx1, IbCore ctx strict rv1 sf { sv with next := nx1 } s' ∧
      3 ≤ rv1.bits ∧ rv1.bits ≤ 10 ∧
      (strict = true → infbackProgMeas s'.os rv1.have_ rv1.bits ≤ infbackProgMeas os rv.have_ rv.bits) ∧
      (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (m.blocks b).isSome = true → s'.mem.blocks b = m.blocks b))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine vc_needbits (e := .lit 3) (nValFn := fun _ => 3) (ik := .i32)
      (nbv := BitVec.ofInt IntKind.i32.bits 3) hc (Nat.le_of_ble_eq_true rfl) rfl
      (fun rv1 sv1 s1 K _ _ _ _ hK => ib_lit_vc hK) (fun s_g h => by
        show k.onGoto "inf_leave" (s_g.exitBlock regs.length stk.length)
        have h' := h
        obtain ⟨_, _, _, _, _, hcg⟩ := h'
        rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
        exact hg _ h) ?_
    · intro rv' nx' s' hc' hlo hhi _ hpres hpm
      exact ⟨rv', nx', hc', hlo, by omega, hpm, hpres⟩
  rintro s1 ⟨rv1, nx1, hc1, hb1lo, hb1hi, hpm1, hpres1⟩
  have hst_ne : ctx.ibw.stBid ≠ ctx.nextBid := (IbFrame.st_ne_stk ctx).1
  have hst_some : (m.blocks ctx.ibw.stBid).isSome = true := by
    obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1; rw [hstb]; rfl
  have hst1 : s1.mem.blocks ctx.ibw.stBid = m.blocks ctx.ibw.stBid := hpres1 _ hst_ne (Or.inr (Or.inl rfl)) hst_some
  -- lens assignment
  refine ib_seq1 (fun s' => ∃ o, o = ordIdx sf.shave ∧
      IbCore ctx strict rv1 { sf with shave := sf.shave + 1 } { sv with next := nx1 } s' ∧
      s'.os = s1.os ∧
      (∀ P, LensOk ctx m P 7 → LensOk ctx s'.mem (fun i => P i ∨ i = o) 7))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · refine vc_lens_order_assign hc1 hh
      (fun s2 K mv mh hr2 hmv hK => ib_cast_bits3_expr (hr2.trans hc1.regs_eq) (ib_hold64 hc1) hmv hK)
      (fun o s' ho hoeq hc' hos hrd hoth => ⟨o, hoeq, hc', hos, fun P hP => ?_⟩)
    have hm8 : rv1.hold % 2 ^ 3 < 2 ^ 15 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    refine LensOk.extend (hP.congr hst1) (by omega) hrd ?_ hoth
    erw [ib_u16_small _ hm8]
    have : rv1.hold % 2 ^ 3 < 8 := Nat.mod_lt _ (by decide)
    omega
  rintro s2 ⟨o, hoeq, hc2, hos2, hlens2⟩
  -- `DROPBITS(3);`
  rcases s2 with ⟨r2, st2, mm2, o2⟩
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 3) hc2 hb1lo
    (by decide) (fun s0 K _ _ _ _ hK => ib_lit_vc hK) (fun s' hc' hm hos => ?_)
  show k.normal (s'.exitBlock regs.length stk.length)
  rw [exitBlock_same_len (hc'.regs_len.trans hrl.symm) (hc'.stack_len.trans hsl.symm)]
  refine hk _ _ _ hc' (by show rv1.bits - 3 ≤ 7; omega) (fun hs => ?_) (fun P hP => ?_)
  · have h1 := hpm1 hs
    have e1 := ib_meas_bits s1.os rv1.have_ rv1.bits
    have e2 := ib_meas_bits s'.os rv1.have_ (rv1.bits - 3)
    have ho' : s'.os = s1.os := hos.trans hos2
    rw [ho'] at e2 ⊢
    show infbackProgMeas s1.os rv1.have_ (rv1.bits - 3) ≤ infbackProgMeas os rv.have_ rv.bits
    omega
  · have := hlens2 P hP
    rw [hoeq] at this
    rw [hm]; exact this

/-! ## The two code-length-code loops at the `ModeW` level -/

/-- Common `TABLE` facts while filling `lens`. -/
def TblSt (ctx : IbCtx) (strict : Bool) (M : Nat) (bound : Nat) (P : IbFields → Nat → Prop)
    (rv : IbRegs) (sf : IbFields) (sv : IbStkVals) (s : SymState) : Prop :=
  IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_TABLE ∧
  257 ≤ sf.nlen ∧ sf.nlen ≤ 286 ∧ 1 ≤ sf.ndist ∧ sf.ndist ≤ 30 ∧ 4 ≤ sf.ncode ∧ sf.ncode ≤ 19 ∧
  rv.bits ≤ 7 ∧ LensOk ctx s.mem (P sf) bound ∧
  (strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M)

/-- Entries written by the `order[]` loops so far. -/
def ordSet (sf : IbFields) (i : Nat) : Prop := ∃ j, j < sf.shave ∧ i = ordIdx j

theorem IbCore.readNat_shave {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.shave < 2 ^ 32) :
    readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "have" = some sf.shave := by
  unfold readNatField?
  rw [readField?_inflate_state_eq]
  dsimp only
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 156) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.shave)) :=
    hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hkn
  rw [hrd]
  simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
  dsimp only [IntKind.bits]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkn]

noncomputable def ibShaveMeas (ctx : IbCtx) (s : SymState) : Nat :=
  19 - (readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "have").getD 0

theorem ordSet_succ (sf : IbFields) (i : Nat) :
    ordSet { sf with shave := sf.shave + 1 } i ↔ ordSet sf i ∨ i = ordIdx sf.shave := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjs : j = sf.shave
    · exact Or.inr (by rw [hjs])
    · exact Or.inl ⟨j, by dsimp only at hj; omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by dsimp only; omega, rfl⟩
    · exact ⟨sf.shave, by dsimp only; omega, rfl⟩

theorem LensOk.mono {ctx : IbCtx} {m : Mem} {P Q : Nat → Prop} {bound : Nat}
    (hl : LensOk ctx m P bound) (hPQ : ∀ i, Q i → P i) : LensOk ctx m Q bound :=
  fun i hi => hl i (hPQ i hi)

/-- Loop condition `state->have < state->ncode`. -/
theorem vc_have_lt_ncode {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {Kt Kf : SymState → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hb9 : sf.ncode < 2 ^ 32) (hb12 : sf.shave < 2 ^ 32)
    (hT : sf.shave < sf.ncode → Kt s) (hF : ¬ sf.shave < sf.ncode → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.binary .lt (.arrow (.var "state") "have") (.arrow (.var "state") "ncode")) fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r11, _, _, r14, _⟩ := hc.state_at
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) (r14 hb12) (by simp) rfl ?_
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "ncode" 144 (by zlib_schema_field_tac)) (r11 hb9) (by simp) rfl ?_
  dsimp only [CTy.decay]
  erw [vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits sf.shave).toNat = sf.shave := by
    change (BitVec.ofNat 32 sf.shave).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb12]
  have e2 : (BitVec.ofNat IntKind.u32.bits sf.ncode).toNat = sf.ncode := by
    change (BitVec.ofNat 32 sf.ncode).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb9]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · refine Classical.byContradiction fun hcon => ?_
    have : ¬ ((sf.shave : Int) < sf.ncode) := by omega
    apply hne; simp [Sem.cmpOrd, this]
  · intro hlt
    have : ((sf.shave : Int) < sf.ncode) := by omega
    apply heq; simp [Sem.cmpOrd, this, IntKind.bits]

theorem vcBinary_lt_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .lt (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .lt
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

/-- Loop condition `state->have < 19`. -/
theorem vc_have_lt_19 {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {Kt Kf : SymState → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hb12 : sf.shave < 2 ^ 32)
    (hT : sf.shave < 19 → Kt s) (hF : ¬ sf.shave < 19 → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.binary .lt (.arrow (.var "state") "have") (.lit 19)) fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, r14, _⟩ := hc.state_at
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) (r14 hb12) (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_lt_u32_i32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits sf.shave).toNat = sf.shave := by
    change (BitVec.ofNat 32 sf.shave).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb12]
  have h19 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 19).toInt).toNat = 19 := rfl
  erw [e1, h19]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · refine Classical.byContradiction fun hcon => ?_
    have : ¬ ((sf.shave : Int) < 19) := by omega
    apply hne; simp [Sem.cmpOrd, this]
  · intro hlt
    have : ((sf.shave : Int) < 19) := by omega
    apply heq; simp [Sem.cmpOrd, this, IntKind.bits]

def ibCLCond : CExpr := .binary .lt (.arrow (.var "state") "have") (.arrow (.var "state") "ncode")
def ibZeroCond : CExpr := .binary .lt (.arrow (.var "state") "have") (.lit 19)

theorem ibShaveMeas_eq {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    (hc : IbCore ctx strict rv sf sv s) (hkn : sf.shave < 2 ^ 32) : ibShaveMeas ctx s = 19 - sf.shave := by
  unfold ibShaveMeas; rw [hc.readNat_shave hkn]; rfl

/-- `while (state->have < state->ncode) { NEEDBITS(3); state->lens[order[state->have++]] = ...; DROPBITS(3); }` -/
theorem tbl_cl_loop_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (h0 : TblSt ctx strict M 7 ordSet rv sf sv s) (hsh : sf.shave ≤ sf.ncode)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hnext : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      TblSt ctx strict M 7 ordSet rv' sf' sv' s' → sf'.shave = sf'.ncode →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (.whileStmt ibCLCond (ibTableCLBody ctx strict).erase :: rest) k)) := by
  let Inv : Nat → SymState → Prop := fun n s' => ∃ rv' sf' sv', TblSt ctx strict M 7 ordSet rv' sf' sv' s' ∧
    sf'.shave ≤ sf'.ncode ∧ (strict = true → n = 19 - sf'.shave)
  let BodyPre : Nat → SymState → Prop := fun n s' => ∃ rv' sf' sv', TblSt ctx strict M 7 ordSet rv' sf' sv' s' ∧
    sf'.shave < sf'.ncode ∧ (strict = true → n = 19 - sf'.shave)
  let P : SymState → Prop := fun s' => ∃ rv' sf' sv', TblSt ctx strict M 7 ordSet rv' sf' sv' s' ∧
    sf'.shave = sf'.ncode
  refine wpMode_cons_while hm ibCLCond (ibTableCLBody ctx strict).erase rest P Inv BodyPre
    (ibShaveMeas ctx) (fun lbl e b rk => AnnStmt.annHasLabel_erase_none rfl e b rk) hrest hk hr ?_ ?_ ?_ ?_
  · cases strict
    · exact ⟨rv, sf, sv, h0, hsh, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, h0, hsh, fun _ => ibShaveMeas_eq h0.1
        (by have := h0.2.2.2.2.2.2.2.1; omega)⟩
  · intro n s1 hinv
    have hinv' : Inv n s1 := by
      cases strict
      · rw [hinv.1]; exact hinv.2
      · exact hinv
    obtain ⟨rv1, sf1, sv1, hst1, hle1, hn1⟩ := hinv'
    have h19 := hst1.2.2.2.2.2.2.2.1
    exact vc_have_lt_ncode hst1.1 (by omega) (by omega) (fun hlt => ⟨rv1, sf1, sv1, hst1, hlt, hn1⟩)
      (fun hge => ⟨rv1, sf1, sv1, hst1, by omega⟩)
  · intro W' hm' n kpB cur2 s2 env2 blks2 m2 hnorm _ _ hgoto hkB hr2 hpre
    obtain ⟨rv2, sf2, sv2, ⟨hc2, hmo2, h1, h2, h3, h4, h5, h6, hb2, hl2, hme2⟩, hlt2, hn2⟩ := hpre
    refine vcStmtGen_mode_sound hm' ctx.inSpecs hkB hr2
      (vc_tbl_cl_body hc2 hb2 (by omega) (fun s_g hgl => by rw [hgoto]; exact hg s_g hgl)
        (fun rv' sv' s' hc' hb' hme' hlens' => ?_))
    have hst' : TblSt ctx strict M 7 ordSet rv' { sf2 with shave := sf2.shave + 1 } sv' s' :=
      ⟨hc', hmo2, h1, h2, h3, h4, h5, h6, hb', (hlens' _ hl2).mono (fun i hi => (ordSet_succ sf2 i).mp hi),
        fun hs => Nat.le_trans (hme' hs) (hme2 hs)⟩
    rw [hnorm]
    have hmeas' := ibShaveMeas_eq hc' (by dsimp only; omega)
    cases strict
    · exact ⟨_, _, _, hst', by dsimp only; omega, fun h => Bool.noConfusion h⟩
    · refine ⟨?_, ⟨_, _, _, hst', by dsimp only; omega, fun _ => hmeas'⟩⟩
      rw [hmeas', hn2 rfl]; dsimp only; omega
  · rintro cur3 s3 env3 blks3 m3 hr3 ⟨rv3, sf3, sv3, hst3, heq3⟩
    exact hnext rv3 sf3 sv3 s3 cur3 env3 blks3 m3 hr3 hst3 heq3

/-- `while (state->have < 19) state->lens[order[state->have++]] = 0;` -/
theorem tbl_zero_loop_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (h0 : TblSt ctx strict M 7 ordSet rv sf sv s) (hsh : sf.shave ≤ 19)
    (hnext : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      TblSt ctx strict M 7 ordSet rv' sf' sv' s' → sf'.shave = 19 →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (.whileStmt ibZeroCond (ibLensOrderStmt (.lit 0)).erase :: rest) k)) := by
  let Inv : Nat → SymState → Prop := fun n s' => ∃ rv' sf' sv', TblSt ctx strict M 7 ordSet rv' sf' sv' s' ∧
    sf'.shave ≤ 19 ∧ (strict = true → n = 19 - sf'.shave)
  let BodyPre : Nat → SymState → Prop := fun n s' => ∃ rv' sf' sv', TblSt ctx strict M 7 ordSet rv' sf' sv' s' ∧
    sf'.shave < 19 ∧ (strict = true → n = 19 - sf'.shave)
  let P : SymState → Prop := fun s' => ∃ rv' sf' sv', TblSt ctx strict M 7 ordSet rv' sf' sv' s' ∧
    sf'.shave = 19
  refine wpMode_cons_while hm ibZeroCond (ibLensOrderStmt (.lit 0)).erase rest P Inv BodyPre
    (ibShaveMeas ctx) (fun lbl e b rk => AnnStmt.annHasLabel_erase_none rfl e b rk) hrest hk hr ?_ ?_ ?_ ?_
  · cases strict
    · exact ⟨rv, sf, sv, h0, hsh, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, h0, hsh, fun _ => ibShaveMeas_eq h0.1
        (by have := h0.2.2.2.2.2.2.2.1; omega)⟩
  · intro n s1 hinv
    have hinv' : Inv n s1 := by
      cases strict
      · rw [hinv.1]; exact hinv.2
      · exact hinv
    obtain ⟨rv1, sf1, sv1, hst1, hle1, hn1⟩ := hinv'
    exact vc_have_lt_19 hst1.1 (by omega) (fun hlt => ⟨rv1, sf1, sv1, hst1, hlt, hn1⟩)
      (fun hge => ⟨rv1, sf1, sv1, hst1, by omega⟩)
  · intro W' hm' n kpB cur2 s2 env2 blks2 m2 hnorm _ _ _ hkB hr2 hpre
    obtain ⟨rv2, sf2, sv2, ⟨hc2, hmo2, h1, h2, h3, h4, h5, h6, hb2, hl2, hme2⟩, hlt2, hn2⟩ := hpre
    refine vcStmtGen_mode_sound hm' ctx.inSpecs hkB hr2
      (vc_lens_order_assign (ik := .i32) (bw := BitVec.ofInt IntKind.i32.bits 0) hc2 hlt2
        (fun s3 K mv mh _ _ hK => by rcases s3 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
        (fun o s' ho hoeq hc' hos hrd hoth => ?_))
    have hlens' : LensOk ctx s'.mem (fun i => ordSet sf2 i ∨ i = o) 7 :=
      LensOk.extend hl2 (by omega) hrd (by decide) hoth
    have hst' : TblSt ctx strict M 7 ordSet rv2 { sf2 with shave := sf2.shave + 1 } sv2 s' :=
      ⟨hc', hmo2, h1, h2, h3, h4, h5, h6, hb2,
        hlens'.mono (fun i hi => by rw [hoeq]; exact (ordSet_succ sf2 i).mp hi),
        fun hs => by rw [hos]; exact hme2 hs⟩
    rw [hnorm]
    have hmeas' := ibShaveMeas_eq hc' (by dsimp only; omega)
    cases strict
    · exact ⟨_, _, _, hst', by dsimp only; omega, fun h => Bool.noConfusion h⟩
    · refine ⟨?_, ⟨_, _, _, hst', by dsimp only; omega, fun _ => hmeas'⟩⟩
      rw [hmeas', hn2 rfl]; dsimp only; omega
  · rintro cur3 s3 env3 blks3 m3 hr3 ⟨rv3, sf3, sv3, hst3, heq3⟩
    exact hnext rv3 sf3 sv3 s3 cur3 env3 blks3 m3 hr3 hst3 heq3

/-! ## Field writes before `inflate_table(CODES, ...)` -/

theorem IbStateAt.set_snext {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {v : Val}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 160 168)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 160) (.ptr codeCTy) = some v)
    (hty : ValScalarTyped (.ptr codeCTy) v) :
    IbStateAt ctx m' { sf with snext := v } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, _,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, _⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 160) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    b10,
    b11,
    b12,
    t1,
    t2,
    Or.inl hty,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hlo 120 _ (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hlo 128 _ (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hlo 136 _ (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hlo 140 _ (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hlo 144 _ (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hlo 148 _ (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hlo 152 _ (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hlo 156 _ (by rw [sizeofTy_int]; decide)) r14,
    fun _ => hrd⟩

theorem IbStateAt.set_lencode {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {v : Val}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 120 128)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 120) (.ptr codeConstTy) = some v)
    (hty : ValScalarTyped (.ptr codeConstTy) v) :
    IbStateAt ctx m' { sf with lencode := v } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, _, t2, t3,
    r1, r2, r3, r4, r5, r6, _, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 120) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 128 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1,
    b2,
    b3,
    b4,
    b5,
    b6,
    b7,
    b8,
    b9,
    b10,
    b11,
    b12,
    Or.inl hty,
    t2,
    t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    IbRdK.congr (hlo 116 _ (by rw [sizeofTy_int]; decide)) r6,
    fun _ => hrd,
    IbRdK.congr (hhi 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hhi 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hhi 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem ordSet_all {sf : IbFields} (h : sf.shave = 19) : ∀ i < 19, ordSet sf i := by
  have hall : ∀ i < 19, ∃ j, j < 19 ∧ i = ordIdx j := by decide
  intro i hi
  obtain ⟨j, hj, he⟩ := hall i hi
  exact ⟨j, by rw [h]; exact hj, he⟩

theorem ib_lit_i32_vc {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {v : Int}
    {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hK : K (.int .i32 (BitVec.ofInt IntKind.i32.bits v)) (.int .i32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.lit v .i32 sfx lb raw) K := by
  cases s; rw [vcExprR_lit_mk]; exact hK

/-- `state->fld = c;` for a `u32` field and a small `int` literal `c`. -/
theorem vc_set_state_lit {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {fld : String} {off c : Nat} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hoff : Int64.ofInt ((0 : Int64).toInt + (off : Nat)) = Int64.ofNat off)
    {m3 : Mem}
    (hwr3 : Sem.writeVal s.mem ctx.ibw.stBid (Int64.ofNat off) (.int .u32)
        (.int .u32 (BitVec.ofNat 32 c)) = some m3)
    (hk : k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld) (.lit c .i32 sfx lb raw))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine ib_lit_i32_vc ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  rw [hoff]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ?_⟩
  have hcast : vcCast m (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits (c : Int))) =
      fun K => K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      Sem.ofIntCast, valIntNum, IntKind.signed]
    have : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (c : Int)).toInt =
        BitVec.ofNat 32 c := by
      change BitVec.ofInt 32 (BitVec.ofInt 32 (c : Int)).toInt = _
      rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
    rw [this]
  rw [hcast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  dsimp only at hwr3
  rw [hwr3]
  exact hk

/-- `state->fld = rhs;` for a pointer field. -/
theorem vc_set_state_ptr {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {fld : String} {rhs : CExpr} {off : Nat} {fty pty : CTy} {pb : BlockId} {po : Int64}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .ptr fty))
    (hoff : Int64.ofInt ((0 : Int64).toInt + (off : Nat)) = Int64.ofNat off)
    (hrhs : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.ptr pb po) pty s mv [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] rhs K)
    {m3 : Mem}
    (hwr3 : Sem.writeVal s.mem ctx.ibw.stBid (Int64.ofNat off) (.ptr fty) (.ptr pb po) = some m3)
    (hk : k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hrhs _ _ (by simp) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  rw [hoff]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  dsimp only at hwr3
  rw [hwr3]
  exact hk

theorem ib_write_state_ptr {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf sf' : IbFields} {sv : IbStkVals} {regs : RegEnv} {stk : Env} {m : Mem}
    {os : OSState} (off : Nat) (fty : CTy) (v : Val)
    (hc : IbCore ctx strict rv sf sv ⟨regs, stk, m, os⟩)
    (hlo : 96 ≤ off) (hhi : off + 8 ≤ 808) (hal : off % 8 = 0) (hv : ValScalarTyped (.ptr fty) v)
    (hsf : ∀ m', MemMutRange m m' ctx.ibw.stBid off (off + 8) →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat off) (.ptr fty) = some v → IbStateAt ctx m' sf')
    (hwh : sf'.whave = sf.whave) :
    ∃ m3, Sem.writeVal m ctx.ibw.stBid (Int64.ofNat off) (.ptr fty) v = some m3 ∧
      IbCore ctx strict rv sf' sv ⟨regs, stk, m3, os⟩ ∧
      (∀ b, b ≠ ctx.ibw.stBid → m3.blocks b = m.blocks b) ∧
      MemMutRange m m3 ctx.ibw.stBid off (off + 8) := by
  obtain ⟨m3, hwr, hrd, hmut⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv off (.ptr fty) v (by rw [sizeofTy_ptr]; exact hhi)
      ⟨1, by unfold alignofTy alignofAux; rfl⟩ (by unfold alignofTy alignofAux; exact hal) rfl hv
  have hmut' : MemMutRange m m3 ctx.ibw.stBid off (off + 8) := by
    rw [sizeofTy_ptr] at hmut; exact hmut
  have hsf3 := hsf m3 hmut' hrd
  obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
  have hwin3 : IbWin ctx m3 sf'.whave rv.left rv.put := by
    rw [hwh]; exact hc.win_ok.congr_win (hmut'.2.1 _ hwin_ne_st)
  have hc3 := hc.step_st_mut hmut' (Or.inr (Or.inr (Or.inr ⟨hlo, by omega⟩))) hsf3 hwin3
  exact ⟨m3, hwr, hc3, fun b hb => hmut'.2.1 b hb, hmut'⟩

theorem LensOk.mut {ctx : IbCtx} {m m' : Mem} {P : Nat → Prop} {bound lo hi : Nat}
    (hl : LensOk ctx m P bound) (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hmut : MemMutRange m m' ctx.ibw.stBid lo hi) (hhi : hi ≤ 168) : LensOk ctx m' P bound := by
  intro i hi'
  obtain ⟨hlt, w, hw, hwb⟩ := hl i hi'
  refine ⟨hlt, w, ?_, hwb⟩
  rw [state_readVal_disj hibw hmut (168 + 2 * i) (.int .u16)
    (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega) (Or.inr (by omega))]
  exact hw

theorem ib_read_state_arr {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat}
    {elt : CTy} {n : Option Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .array elt n))
    (hmv : "state" ∉ mv)
    (hK : K (.ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))) (CTy.array elt n).decay s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual]
  exact hK

theorem ib_read_state_ptrf {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat}
    {pt : CTy} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .ptr pt))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.ptr pt) = some v)
    (hmv : "state" ∉ mv) (hmh : mh = [])
    (hK : K v (.ptr pt) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") fld) K := by
  subst hmh
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  dsimp only at hrd
  rw [hrd]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK⟩

/-! ## Part 2a assembly: `state->have = 0;` ... `state->lenbits = 7;` -/

def ibTableCLList (ctx : IbCtx) (strict : Bool) : List AnnStmt :=
  [ .expr (.assign .eq (.arrow (.var "state") "have") (.lit 0)),
    .whileLoop ibCLCond (ibTableCLBody ctx strict) (fun _ _ _ => True) (fun _ => 0),
    .whileLoop ibZeroCond (ibLensOrderStmt (.lit 0)) (fun _ _ _ => True) (fun _ => 0),
    .expr (.assign .eq (.arrow (.var "state") "next") (.arrow (.var "state") "codes")),
    .expr (.assign .eq (.arrow (.var "state") "lencode")
      (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next")))),
    .expr (.assign .eq (.arrow (.var "state") "lenbits") (.lit 7)) ]

theorem ibSwitchList_table_cl (ctx : IbCtx) (strict : Bool) :
    (ibSwitchList.drop 26).take 6 = AnnStmt.eraseList (ibTableCLList ctx strict) := rfl

/-- `TABLE` from after the symbol-count check through `state->lenbits = 7;` (just before the
first `inflate_table` call): `lens[0..18]` initialized with values `≤ 7`. -/
theorem vc_table_cl_W {ctx : IbCtx} {strict : Bool}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {M : Nat}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {rest : List CStmt}
    (hrest : ∀ lbl e b rk, Sem.findInStmts lbl e b rk rest = none)
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hc : IbCore ctx strict rv sf sv s) (hmode : sf.mode = MODE_TABLE)
    (h1 : 257 ≤ sf.nlen) (h2 : sf.nlen ≤ 286) (h3 : 1 ≤ sf.ndist) (h4 : sf.ndist ≤ 30)
    (h5 : 4 ≤ sf.ncode) (h6 : sf.ncode ≤ 19) (hbits : rv.bits ≤ 7)
    (hmeas : strict = true → infbackProgMeas s.os rv.have_ rv.bits ≤ M)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hnext : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      TblSt ctx strict M 7 ordSet rv' sf' sv' s' → sf'.shave = 19 →
      sf'.snext = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) →
      sf'.lencode = .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat))) →
      sf'.lenbits = 7 →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts rest k))) :
    W Q (.running (.stmt .nop) env blks m s.os
      (.stmts (AnnStmt.eraseList (ibTableCLList ctx strict) ++ rest) k)) := by
  -- `state->have = 0;`
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr (.assign .eq (.arrow (.var "state") "have") (.lit 0))) _
    (fun s' => IbCore ctx strict rv { sf with shave := 0 } sv s' ∧ s'.os = s.os)
    (ib_nolbl_append hrest ((ibTableCLList ctx strict).drop 1) (fun _ => rfl)) hk hr ?_ ?_
  · rcases s with ⟨regs, stk, mm, os⟩
    obtain ⟨m3, hwr, hc3, _, _⟩ := ib_write_state_u32 (sf' := { sf with shave := 0 }) 156 0 hc
      (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_shave hc.ibw_inv hc.state_at hmut hrd (by decide)) rfl
    exact vc_set_state_lit hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) rfl
      hwr ⟨hc3, rfl⟩
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hc1, hos1⟩
  have hst1 : TblSt ctx strict M 7 ordSet rv { sf with shave := 0 } sv s1 :=
    ⟨hc1, hmode, h1, h2, h3, h4, h5, h6, hbits, fun i ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
      fun hs => by rw [hos1]; exact hmeas hs⟩
  -- code-length-code loop
  refine tbl_cl_loop_W hm (ib_nolbl_append hrest ((ibTableCLList ctx strict).drop 2) (fun _ => rfl))
    hk hr1 hst1 (Nat.zero_le _) hg (fun rv2 sf2 sv2 s2 cur2 env2 blks2 m2 hr2 hst2 heq2 => ?_)
  -- zero-fill loop
  refine tbl_zero_loop_W hm (ib_nolbl_append hrest ((ibTableCLList ctx strict).drop 3) (fun _ => rfl))
    hk hr2 hst2 (by rw [heq2]; exact hst2.2.2.2.2.2.2.2.1)
    (fun rv3 sf3 sv3 s3 cur3 env3 blks3 m3 hr3 hst3 heq3 => ?_)
  obtain ⟨hc3, hmo3, g1, g2, g3, g4, g5, g6, hb3, hl3, hme3⟩ := hst3
  -- `state->next = state->codes;`
  let pc : Val := .ptr ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (1384 : Nat)))
  have hfl_codes : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "codes" =
      some (1384, .array codeCTy (some 1732)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "codes" = some _)
  have hfl_next : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "next" =
      some (160, .ptr codeCTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "next" = some _)
  have hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "lencode" =
      some (120, .ptr codeConstTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "lencode" = some _)
  refine wpMode_cons_stmt hm ctx.inSpecs
    (.expr (.assign .eq (.arrow (.var "state") "next") (.arrow (.var "state") "codes"))) _
    (fun s' => IbCore ctx strict rv3 { sf3 with snext := pc } sv3 s' ∧ s'.os = s3.os ∧
      LensOk ctx s'.mem (ordSet sf3) 7)
    (ib_nolbl_append hrest ((ibTableCLList ctx strict).drop 4) (fun _ => rfl)) hk hr3 ?_ ?_
  · rcases s3 with ⟨regs, stk, mm, os⟩
    obtain ⟨m4, hwr, hc4, _, hmut4⟩ := ib_write_state_ptr (sf' := { sf3 with snext := pc }) 160 codeCTy pc
      hc3 (by decide) (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
      (fun m' hmut hrd => IbStateAt.set_snext hc3.ibw_inv hc3.state_at hmut hrd (Or.inr ⟨_, _, rfl⟩)) rfl
    exact vc_set_state_ptr hc3 hfl_next rfl
      (fun K mv hmv hK => ib_read_state_arr hc3 hfl_codes hmv hK) hwr
      ⟨hc4, rfl, hl3.mut hc3.ibw_inv hmut4 (by decide)⟩
  rintro cur4 s4 env4 blks4 m4 hr4 ⟨hc4, hos4, hl4⟩
  -- `state->lencode = (code const *)(state->next);`
  refine wpMode_cons_stmt hm ctx.inSpecs
    (.expr (.assign .eq (.arrow (.var "state") "lencode")
      (.cast (.ptr codeConstTy) (.paren (.arrow (.var "state") "next"))))) _
    (fun s' => IbCore ctx strict rv3 { sf3 with snext := pc, lencode := pc } sv3 s' ∧ s'.os = s3.os ∧
      LensOk ctx s'.mem (ordSet sf3) 7)
    (ib_nolbl_append hrest ((ibTableCLList ctx strict).drop 5) (fun _ => rfl)) hk hr4 ?_ ?_
  · rcases s4 with ⟨regs, stk, mm, os⟩
    obtain ⟨m5, hwr, hc5, _, hmut5⟩ := ib_write_state_ptr (sf' := { sf3 with snext := pc, lencode := pc })
      120 codeConstTy pc hc4 (by decide) (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
      (fun m' hmut hrd => IbStateAt.set_lencode hc4.ibw_inv hc4.state_at hmut hrd (Or.inr ⟨_, _, rfl⟩)) rfl
    have hrd160 : Sem.readVal ctx.prog.tags mm ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (160 : Nat)))
        (.ptr codeCTy) = some pc := hc4.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (fun h => by cases h)
    refine vc_set_state_ptr (pty := .ptr codeConstTy) hc4 hfl_lc rfl (fun K mv hmv hK => ?_) hwr
      ⟨hc5, hos4, hl4.mut hc4.ibw_inv hmut5 (by decide)⟩
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine ib_read_state_ptrf hc4 hfl_next hrd160 hmv rfl ?_
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
    exact hK
  rintro cur5 s5 env5 blks5 m5 hr5 ⟨hc5, hos5, hl5⟩
  -- `state->lenbits = 7;`
  refine wpMode_cons_stmt hm ctx.inSpecs (.expr (.assign .eq (.arrow (.var "state") "lenbits") (.lit 7))) _
    (fun s' => IbCore ctx strict rv3 { sf3 with snext := pc, lencode := pc, lenbits := 7 } sv3 s' ∧
      s'.os = s3.os ∧ LensOk ctx s'.mem (ordSet sf3) 7)
    (ib_nolbl_append hrest ((ibTableCLList ctx strict).drop 6) (fun _ => rfl)) hk hr5 ?_ ?_
  · rcases s5 with ⟨regs, stk, mm, os⟩
    obtain ⟨m6, hwr, hc6, _, hmut6⟩ := ib_write_state_u32 (sf' := { sf3 with snext := pc, lencode := pc, lenbits := 7 })
      136 7 hc5 (by decide) (by decide) (by decide)
      (fun m' hmut hrd => IbStateAt.set_lenbits hc5.ibw_inv hc5.state_at hmut hrd (by decide)) rfl
    exact vc_set_state_lit hc5 (ib_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) rfl hwr
      ⟨hc6, hos5, hl5.mut hc5.ibw_inv hmut6 (by decide)⟩
  rintro cur6 s6 env6 blks6 m6 hr6 ⟨hc6, hos6, hl6⟩
  exact hnext _ _ _ _ cur6 env6 blks6 m6 hr6
    ⟨hc6, hmo3, g1, g2, g3, g4, g5, g6, hb3, hl6, fun hs => by rw [hos6]; exact hme3 hs⟩
    heq3 rfl rfl rfl

end Zlib.Proof.Infback
