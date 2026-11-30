import Zlib.Proof.Gzwrite.Comp.DirWrite

/-! # `x->fld -= v` on an `unsigned` struct field, as a standalone value lemma (`Zlib.Proof.GzwriteStoreU32`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem vcBinary_u32_sub_t {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {t1 t2 : CTy} (ht1 : t1.intKind? = some .u32) (ht2 : t2.intKind? = some .u32)
    {K : Val → CTy → Prop} (hk : K (.int .u32 (a - b)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) t1 (.int .u32 b) t2 K := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 (↑b.toNat) = a - b by simp) ▸ hk

/-- `p->fld -= x` for an `unsigned` field holding `old`: one write of `old - x`. -/
theorem vcAssignPlaceFinish_u32_subEq {prog : Prog} {s : SymState} {b : BlockId} {off : Int64}
    {schema : StructSchema} {vals : FieldVals} {fld : String} {fd : FieldDesc} {old x : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema true vals) (hf : schema.field? fld = some fd)
    (hty : fd.ty.unqual = .int .u32) (hk1 : fd.ty.intKind? = some .u32) (hnc : fd.ty.isConst = false)
    (hv : vals fld = some (.int .u32 old))
    (hk : ∀ m', Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty (.int .u32 (old - x)) = some m' →
      StructAt prog.tags m' b off schema true (vals.set fld (.int .u32 (old - x))) →
      MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
      K (.int .u32 (old - x)) fd.ty { s with mem := m' } [] [(b, Int64.ofInt (off.toInt + fd.off), fd.sz)]) :
    vcAssignPlaceFinish prog zlibPointerConfig .subEq s [] [] b (Int64.ofInt (off.toInt + fd.off)) fd.ty
      (.int .u32 x) (.int .u32) K := by
  have hut : UnqualEq fd.ty (.int .u32) := ⟨hty⟩
  refine StructAt.vc_compound_write_match_at rfl hs hf rfl hnc hv (fun _ hp => by cases hp) ?_
  refine vcBinary_u32_sub_t hk1 rfl ?_
  refine vcCast_int hty ?_
  have hc : Sem.ofIntCast .u32 (valIntNum .u32 (old - x)) = .int .u32 (old - x) := by
    simp only [Sem.ofIntCast, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast]
    exact congrArg (Val.int IntKind.u32) (BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 32 (old - x).toNat).toNat = (old - x).toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (old - x).isLt))
  rw [hc]
  exact ⟨vst_int _, hk⟩

end Zlib.Proof
