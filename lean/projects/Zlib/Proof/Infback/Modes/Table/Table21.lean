import Zlib.Proof.Infback.Modes.Table.Table20

/-!
# `Zlib.Proof.InfbackModesTable21` — `DROPBITS(here.bits)` and `state->lens[state->have++] = rhs;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Copy of `vc_dropbits_expr` whose expression hypothesis also receives the register shape. -/
theorem vc_dropbits_expr' {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {ik : IntKind} {nbv : BitVec ik.bits} {n : Nat}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hn_le : n ≤ rv.bits)
    (hnbv : valIntNum ik nbv = (n : Int))
    (he : ∀ (s0 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      (∃ rv', s0.regs = mkIbRegs ctx rv') →
      s0.regs.lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) →
      s0.stack = ctx.stkEnv → s0.mem = s.mem → s0.os = s.os →
      K (.int ik nbv) (.int ik) s0 [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s0 [] [] e K)
    (hk : ∀ s',
      IbCore ctx strict { rv with hold := rv.hold / 2 ^ n, bits := rv.bits - n } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .shrEq (.var "hold") (.paren e)),
          .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren e))) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hn_lt64 : n < 64 := by have := hc.bits_le; omega
  have hn_lt32 : n < 2 ^ 32 := by omega
  obtain ⟨hshr_nat, hhold'_lt⟩ := bv64_dropbits_toNat hc.hold_lt (by have := hc.bits_le; omega) hn_le
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIbRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [hlu_h]
  dsimp only
  refine he _ _ ⟨_, rfl⟩ rfl rfl rfl rfl ?_
  rw [hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_shr_u64, hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (n : Int) < 64; omega⟩, ?_⟩
  have hshr_eq : (BitVec.ofNat IntKind.u64.bits rv.hold >>> n) =
      BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 rv.hold >>> n).toNat = (BitVec.ofNat 64 (rv.hold / 2 ^ n)).toNat
    rw [hshr_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le hhold'_lt (Nat.pow_le_pow_right (by omega) (by have := hc.bits_le; omega)))]
  rw [hshr_eq, vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ n }
  have hset_h : (mkIbRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ n))) (.int .u64) =
      mkIbRegs ctx rv1 := rfl
  rw [hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIbRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_paren_mk]
  refine he _ _ ⟨_, rfl⟩ rfl rfl rfl rfl ?_
  rw [hlu_b1]
  have hcast_n : vcCast m (.int .u32) (.int ik nbv) =
      fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) (.int .u32) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
    rw [hnbv, BitVec.ofInt_natCast]
  rw [hcast_n]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_sub_u32_u32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hsub_eq : BitVec.ofNat IntKind.u32.bits rv.bits - BitVec.ofNat IntKind.u32.bits n =
      BitVec.ofNat IntKind.u32.bits (rv.bits - n) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 rv.bits - BitVec.ofNat 32 n).toNat =
      (BitVec.ofNat 32 (rv.bits - n)).toNat
    rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32]; exact hn_le),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_eq, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ n, bits := rv.bits - n }
  have hset_b : (mkIbRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - n))) (.int .u32) =
      mkIbRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) hhold'_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl⟩


/-- `here.fld` read from any state with `IbCore`-shaped registers and stack. -/
theorem ib_read_here' {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {ik : IntKind}
    {v : BitVec ik.bits} {hblk : Block}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : ∃ rv', s.regs = mkIbRegs ctx rv') (hstk : s.stack = ctx.stkEnv)
    (hhb : s.mem.blocks ctx.hereBid = some hblk)
    (hfl : fieldLayout? ctx.prog.tags codeCTy fld = some (off, .int ik))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.hereBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int ik) = some (.int ik v))
    (hmh : ∀ p ∈ mh, p.1 ≠ ctx.hereBid)
    (hK : K (.int ik v) (.int ik) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.member (.var "here") fld) K := by
  obtain ⟨rv', hr⟩ := hregs
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hr hstk hhb hrd hK
  subst hr hstk
  rw [vcExprR_member_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  have hlu : ctx.stkEnv.lookup "here" = some (ctx.hereBid, codeCTy) := rfl
  rw [hlu]
  try dsimp only
  rw [hfl]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  exact ⟨rfl, ⟨hblk, hhb⟩, fun p hp => Or.inl (hmh p hp), hK⟩

theorem vc_lens_have_assign {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {ik : IntKind} {bw : BitVec ik.bits}
    (hc : IbCore ctx strict rv sf sv s) (hh : sf.shave < 320)
    (hrhs : ∀ (s2 : SymState), IbCore ctx strict rv { sf with shave := sf.shave + 1 } sv s2 →
      ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      "len" ∉ mv → (∀ p ∈ mh, p.1 = ctx.ibw.stBid) → K (.int ik bw) (.int ik) s2 mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s2 mv mh rhs K)
    (hk : ∀ (s' : SymState),
      IbCore ctx strict rv { sf with shave := sf.shave + 1 } sv s' → s'.os = s.os →
      Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * sf.shave)) (.int .u16) =
        some (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) →
      (∀ i, i < 320 → i ≠ sf.shave →
        Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
          Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16)) →
      (∀ (o : Nat) (ty : CTy), 808 ≤ o → o + sizeofTy ctx.prog.tags ty ≤ 8328 →
        Sem.readVal ctx.prog.tags s'.mem ctx.ibw.stBid (Int64.ofNat o) ty =
          Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat o) ty) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.index (.arrow (.var "state") "lens")
        (.incDec .postInc (.arrow (.var "state") "have"))) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, r14, _⟩ := hc.state_at
  have hb12 : sf.shave < 2 ^ 32 := by omega
  have r14 := r14 hb12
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
      some (.int .u32 (BitVec.ofNat 32 sf.shave)) := r14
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
  have hc1 : IbCore ctx strict rv { sf with shave := sf.shave + 1 } sv
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m1, os := os } :=
    hc.step_st_mut hmut1' (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩)))
      (IbStateAt.set_shave hc.ibw_inv hc.state_at hmut1' hrd1 hh32)
      (hc.win_ok.congr_win (hmut1'.2.1 _ ctx.blocks_disj.2.2))
  obtain ⟨stblk1, hstb1, hmeta1, _⟩ := hmut1'.2.2 stblk hstb
  have h168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [h168]
  rw [ib_evalPtrAdd_u16 hstb1 (by decide) (by rw [hmeta1.1]; change 168 + 2 * sf.shave ≤ _; omega)]
  try dsimp only
  have hoff2 : Int64.ofInt ((Int64.ofNat 168).toInt + (sf.shave : Int) * 2) =
      Int64.ofNat (168 + 2 * sf.shave) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + (sf.shave : Int) * 2 = ((168 + 2 * sf.shave : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  rw [hoff2]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hrhs _ hc1 _ _ _ (by simp) (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]) ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have ho2 : (Int64.ofNat (168 + 2 * sf.shave)).toInt = ((168 + 2 * sf.shave : Nat) : Int) :=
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
    writeVal_state_scalar (m := m1) hc1.ibw_inv
      (168 + 2 * sf.shave) (.int .u16)
      (.int .u16 (BitVec.ofInt 16 (valIntNum ik bw))) (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega)
      ⟨4, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; change _ % 2 = 0; omega) rfl ⟨_, rfl⟩
  have hmut2' : MemMutRange m1 m2 ctx.ibw.stBid (168 + 2 * sf.shave) (168 + 2 * sf.shave + 2) := by
    rw [sizeofTy_int] at hmut2; exact hmut2
  erw [hwr2]
  have hc2 := hc1.step_st_mut hmut2' (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    (IbStateAt.congr_hi hc1.ibw_inv hc1.state_at hmut2' (by omega))
    (hc1.win_ok.congr_win (hmut2'.2.1 _ ctx.blocks_disj.2.2))
  refine hk _ hc2 rfl hrd2 (fun i hi hne => ?_) (fun o ty h1 h2 => ?_)
  rotate_left
  · have hsz' : 8328 ≤ stblk1.size := by rw [hmeta1.1]; exact hstsz
    rw [ib_st_readVal_pres_mut hmut2' hstb1 hsz' o ty (by omega) h2,
      ib_st_readVal_pres_mut hmut1' hstb hstsz o ty (by omega) h2]
  have e1 := state_readVal_disj (m1 := m1) hc1.ibw_inv hmut2' (168 + 2 * i) (.int .u16)
    (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega)
    (by rw [sizeofTy_int]; change _ + 2 ≤ _ ∨ _; omega)
  have e2 := state_readVal_disj (m1 := m) hc.ibw_inv hmut1' (168 + 2 * i) (.int .u16)
    (by rw [sizeofTy_int]; change _ + 2 ≤ 808; omega) (Or.inr (by omega))
  exact e1.trans e2


end Zlib.Proof.Infback
