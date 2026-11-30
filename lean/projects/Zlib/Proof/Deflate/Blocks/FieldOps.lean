import Zlib.Proof.Deflate.Blocks.HuffRest

/-!
# Statement-level VC lemmas for `s->fld++` / `s->fld--` on `uInt` state fields
(`Zlib.Proof.DeflateBlocksFieldOps`)

Generic versions (any `uInt` field at a 4-aligned offset of `internal_state`) of the private
`vcD_stField_inc_u32` of `Zlib.Proof.TreesTallyDetect`, for `s->strstart++` / `s->lookahead--` in
`deflate_huff` / `deflate_rle`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesBuild (BlkMut writeVal_int_blkMut)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem i64_ofInt_zero_add_bl (off : Nat) :
    Int64.ofInt ((0 : Int64).toInt + (off : Int)) = Int64.ofNat off := by
  rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 (off : Int)⟩ = Int64.ofUInt64 ⟨BitVec.ofNat 64 off⟩
  rw [BitVec.ofInt_natCast]

theorem vc_stField_postInc_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {oldV : BitVec IntKind.u32.bits} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 oldV))
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (oldV + BitVec.ofNat IntKind.u32.bits 1)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec .postInc (.arrow (.var "s") fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [i64_ofInt_zero_add_bl, hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd' : Sem.readVal prog.tags m stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 oldV) := by
    simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hid : BitVec.ofInt IntKind.u32.bits (oldV.toNat : Int) = oldV := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits 1 := rfl
  rw [hid, h1]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (oldV + BitVec.ofNat IntKind.u32.bits 1) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

theorem vc_stField_postDec_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {oldV : BitVec IntKind.u32.bits} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 oldV))
    (hpos : 1 ≤ oldV.toNat)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1))) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.incDec .postDec (.arrow (.var "s") fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcIncDecPlaceFinish
  rw [i64_ofInt_zero_add_bl, hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd' : Sem.readVal prog.tags m stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 oldV) := by
    simpa [Sem.readVal, CTy.unqual] using hrd
  rw [hrd']; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, valIntNum]
  rw [usualArith_u32_i32]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
  simp only [show IntKind.u32.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hid : BitVec.ofInt IntKind.u32.bits (oldV.toNat : Int) = oldV := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : oldV + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt).toNat = 4294967295 := rfl
    have hlt : oldV.toNat < 4294967296 := oldV.isLt
    have h2 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, h2]; omega
  rw [hid, hsub]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (BitVec.ofNat IntKind.u32.bits (oldV.toNat - 1)) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

/-- `s->fld = 0` on a `uInt` state field (`match_length = 0`, `insert = 0`). -/
theorem vc_stField_assign0_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 0) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) (.lit 0)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .int .u32 0) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?,
    Sem.ofIntCast, IntKind.signed, valIntNum]) ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) 0 rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

end Zlib.Proof
