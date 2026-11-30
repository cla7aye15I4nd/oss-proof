import Zlib.Proof.Deflate.Blocks.FieldAssign

/-!
# `s->fld -= rhs` / `s->fld += rhs` for a `uInt` state field (`Zlib.Proof.DeflateBlocksFieldCompound`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

theorem bv_u32_rt_fc (x : BitVec 32) : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 x) = x := by
  show BitVec.ofInt 32 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem vc_stField_subEq_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {rhs : CExpr} {w old : BitVec 32}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hold : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 old))
    (hR : ∀ Kr : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      Kr (.int .u32 w) (.int .u32) s [] [] → vcExprR prog cfg contracts baseEnv s [] [] rhs Kr)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (old - w)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .subEq (.arrow (.var "s") fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hR _ ?_
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  rw [show Sem.readVal prog.tags m stBid (Int64.ofNat off) (CTy.typedef "uInt" (CTy.int IntKind.u32)) =
    some (.int .u32 old) from hold]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [bv_u32_rt_fc old, bv_u32_rt_fc w]
  refine vcCast_of_pure (rv := .int .u32 (old - w)) (fa_pure_uInt _) ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (old - w) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1



theorem vc_stField_addEq_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {rhs : CExpr} {w old : BitVec 32}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hold : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
      some (.int .u32 old))
    (hR : ∀ Kr : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      Kr (.int .u32 w) (.int .u32) s [] [] → vcExprR prog cfg contracts baseEnv s [] [] rhs Kr)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (old + w)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .addEq (.arrow (.var "s") fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hR _ ?_
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  rw [show Sem.readVal prog.tags m stBid (Int64.ofNat off) (CTy.typedef "uInt" (CTy.int IntKind.u32)) =
    some (.int .u32 old) from hold]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [bv_u32_rt_fc old, bv_u32_rt_fc w]
  refine vcCast_of_pure (rv := .int .u32 (old + w)) (fa_pure_uInt _) ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (old + w) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1



end Zlib.Proof
