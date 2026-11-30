import Zlib.Proof.Infback.Modes.Table.Table17

/-!
# `Zlib.Proof.InfbackModesTable18` — decode-body helpers: `here` field reads and
`here = state->lencode[BITS(state->lenbits)];`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_fl_code (ctx : IbCtx) :
    fieldLayout? ctx.prog.tags codeCTy "op" = some (0, .int .u8) ∧
    fieldLayout? ctx.prog.tags codeCTy "bits" = some (1, .int .u8) ∧
    fieldLayout? ctx.prog.tags codeCTy "val" = some (2, .int .u16) :=
  ⟨(codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema]),
   (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema]),
   (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])⟩

/-- `here.fld` read (`fld ∈ {bits, val}`). -/
theorem ib_read_here {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {ik : IntKind}
    {v : BitVec ik.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags codeCTy fld = some (off, .int ik))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.hereBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int ik) = some (.int ik v))
    (hmh : ∀ p ∈ mh, p.1 ≠ ctx.hereBid)
    (hK : K (.int ik v) (.int ik) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.member (.var "here") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  obtain ⟨_, _, ⟨⟨hblk, hhb, _⟩, _⟩, _⟩ := hc.stk_at
  rw [vcExprR_member_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  have hlu : ctx.stkEnv.lookup "here" = some (ctx.hereBid, codeCTy) := rfl
  rw [hlu]
  try dsimp only
  rw [hfl]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  dsimp only at hrd
  rw [hrd]
  exact ⟨rfl, ⟨hblk, hhb⟩, fun p hp => Or.inl (hmh p hp), hK⟩

theorem vcBinary_le_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .le (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .le (bv1.toNat : Int) (bv2.toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb1 : (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat = bv1.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat = bv2.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .le ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb1, hb2]

theorem ib_evalPtrAdd_code {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + 4 * k ≤ blk.size) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) codeConstTy k =
      some (.ptr b (Int64.ofInt (off.toInt + k * 4))) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags codeConstTy = 4 := by
    rw [← sizeofTy_unqual, show codeConstTy.unqual = codeCTy.unqual from rfl, sizeofTy_unqual]
    exact sizeofTy_codeCTy tags
  have hmax : max (1 : Int) (sizeofTy tags codeConstTy : Int) = 4 := by rw [hsz_ty]; rfl
  unfold Sem.evalPtrAdd
  rw [hmax]
  have h2 : (0 : Int) ≤ off.toInt + (k : Int) * 4 ∧ off.toInt + (k : Int) * 4 ≤ (blk.size : Int) := by
    omega
  simp only [hb, h2, Option.bind_eq_bind, Option.bind_some,
    guard, ↓reduceIte, Option.pure_def, decide_true, Bool.and_self]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · by_cases hallow : cfg.allowAddZeroAny = true <;> simp [hallow]
  · have hzero : (((k : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hk_ne : ((k : Int) == 0) = false := beq_false_of_ne (by omega)
      simp [hk_ne]
    simp [hzero]

end Zlib.Proof.Infback
