import Zlib.Proof.Infback.Modes.Len.Len58

/-!
# `Zlib.Proof.InfbackModesLen59` — one byte of the window copy: `*put++ = *from++;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_readVal_u8_of_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    {u : UInt8} (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hin : Mem.inBounds blk off 1 = true)
    (hby : blk.bytes off.toInt.toNat = .byte u) :
    ∃ bv, Sem.readVal tags m b off (.int .u8) = some (.int .u8 bv) := by
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb]
  have hal : Mem.isAligned blk off IntKind.u8.align = true := isAligned_one h0
  simp only [hal, guard_true]
  have hbytes1 : IntKind.u8.bytes = 1 := rfl
  rw [hbytes1]
  have hrb := readBytes_of_bounds hb hin
  change m.readBytes b off 1 = some [blk.bytes (off.toInt.toNat + 0)] at hrb
  rw [hrb, Nat.add_zero, hby]
  simp [Mem.decodeInt, Mem.decodeInt.go, guard, bind, Option.bind, IntKind.bytes, IntKind.bits]
  exact ⟨_, rfl⟩

/-- `*put++ = *from++;` with `put` at window index `2^wbits - L` and `from` an initialised window
byte. -/
theorem vc_byte_copy_store {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {m : Mem} {os : OSState} {k : ContPost} {L wh : Nat} {fo : Int64} {wblk : Block}
    (hwin : IbWin ctx m wh L rv.put)
    (hwb : m.blocks ctx.ibw.winBid = some wblk) (hwp : wblk.perm = .rw)
    (hwinb : Mem.inBounds wblk ctx.ibw.winOff (2 ^ ctx.ibw.wbits) = true)
    (hl1 : 1 ≤ L)
    (hfrom : rv.from_ = .ptr ctx.ibw.winBid fo)
    (hfo0 : 0 ≤ fo.toInt) (hfoB : fo.toInt.toNat < wblk.size)
    (hfrd : ∃ u, wblk.bytes fo.toInt.toNat = .byte u)
    (hk : ∀ m',
      MemMutRange m m' ctx.ibw.winBid
        (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - L))
        (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - L) + 1) →
      (∃ wblk', m'.blocks ctx.ibw.winBid = some wblk' ∧
        ∃ u, wblk'.bytes (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - L)) = .byte u) →
      k.normal { regs := mkIbRegs ctx { rv with put := .ptr ctx.ibw.winBid (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat))).toInt + 1)), from_ := .ptr ctx.ibw.winBid (Int64.ofInt (fo.toInt + 1)) }, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
        (.deref (.incDec .postInc (.var "from"))))) := by
  obtain ⟨_, hleft, hput, _⟩ := hwin
  obtain ⟨h0w, hbw⟩ := inBounds_iff.mp hwinb
  have hsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hpos : 0 < 2 ^ ctx.ibw.wbits := Nat.two_pow_pos _
  have hoff0 : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat))).toInt =
      ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoffN : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat))).toInt.toNat =
      ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - L) := by
    rw [hoff0]; omega
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk, vcExprR_incDec_var_mk]
  have hlu : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [hlu, vcIncDecVarCont_some, hput]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  refine vcBinary_ptr_add1_u8 hwb (by rw [hoff0]; omega) (by rw [hoffN]; omega) ?_
  unfold vcCast
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  try dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  -- rhs: `*from++`
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk]
  have hluf : ((mkIbRegs ctx rv).set "put" (.ptr ctx.ibw.winBid (Int64.ofInt ((Int64.ofInt
      (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat))).toInt + 1))) (.ptr (.int .u8))).lookup "from" =
      some (rv.from_, .ptr (.int .u8)) := rfl
  rw [hluf, vcIncDecVarCont_some, hfrom]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  refine vcBinary_ptr_add1_u8 hwb hfo0 hfoB ?_
  unfold vcCast
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off2 hoff2 => ?_⟩
  subst hoff2
  try dsimp only
  unfold vcReadDerefPlace
  simp only [CTy.unqual]
  obtain ⟨u, hu⟩ := hfrd
  have hinF : Mem.inBounds wblk fo 1 = true := inBounds_iff.mpr ⟨hfo0, by omega⟩
  obtain ⟨bvF, hrdF⟩ := ib_readVal_u8_of_byte (tags := ctx.prog.tags) hwb hfo0 hinF hu
  refine ⟨rfl, ⟨wblk, hwb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrdF]
  try dsimp only [CTy.decay]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨wblk, hwb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hin1 : Mem.inBounds wblk (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat))) 1 = true :=
    inBounds_iff.mpr ⟨by rw [hoff0]; omega, by rw [hoffN]; omega⟩
  obtain ⟨m', hwr, hrd', hmut⟩ := writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
    (ty := .int .u8) hwb hwp (by rw [sizeofTy_int]; exact hin1)
    (by rw [alignofTy_int]; exact isAligned_one (by rw [hoff0]; omega))
    rfl ⟨_, rfl⟩
  rw [hwr]
  try dsimp only
  have hmut' : MemMutRange m m' ctx.ibw.winBid
      (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - L))
      (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - L) + 1) := by
    rw [sizeofTy_int, hoffN] at hmut; exact hmut
  obtain ⟨wblk', hwb', hmeta, _⟩ := hmut'.2.2 wblk hwb
  have hin1' : Mem.inBounds wblk' (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - L : Nat))) 1 = true := by
    simpa [Mem.inBounds, hmeta.1] using hin1
  obtain ⟨u', hu'⟩ := ib_readVal_u8_byte hwb' hin1' hrd'
  exact hk m' hmut' ⟨wblk', hwb', u', by rw [← hoffN]; exact hu'⟩

end Zlib.Proof.Infback
