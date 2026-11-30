import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc11
import Zlib.Proof.Gzread.Pub.StepOwned

/-! # `gzungetc` store helpers: `state->x.fld` places, `++`/`--` on `gzFile_s` fields
(`Zlib.Proof.GzreadPubUngetc12`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_i64_ofNat_toInt {x : Nat} (hx : x < 2 ^ 63) : (Int64.ofNat x).toInt = (x : Int) := by
  change (BitVec.ofNat 64 x).toInt = (x : Int)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzrp_blk_size_lt (blk : Block) : blk.size < 2 ^ 63 := by
  have h := blk.sizeLt; have hlim : ptrDiffLimit = 2 ^ 63 := rfl; omega

theorem vcExprL_member_arrow_gzFile {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {x fld : String} {b : BlockId} {fd : FieldDesc}
    {K : BlockId → Int64 → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hnmv : x ∉ mv) (hf : gzFileSchema.field? fld = some fd)
    (hk : K b (Int64.ofInt (Int64.toInt 0 + fd.off)) fd.ty { regs := r, stack := stk, mem := m, os := os } mv mh) :
    vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.member (.arrow (.var x) "x") fld) K := by
  unfold vcExprL; unfold vcExprL; unfold vcExprR; rw [hx]; refine ⟨rfl, hnmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "x" = some _)]
  dsimp only; rw [fieldLayout?_gzFile_of_field h hf]; exact hk

/-- `state->x.fld++` / `state->x.fld--` as a statement, on a tracked `gzFile_s` field. -/
theorem gzrp_incDec_gzFile {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {op : IncDecOp} {x fld : String} {b : BlockId} {fd : FieldDesc} {vals : FieldVals} {oldV newV : Val} {rt : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hx : r.lookup x = some (.ptr b 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hf : gzFileSchema.field? fld = some fd) (hs : StructAt prog.tags m b 0 gzFileSchema true vals)
    (hv : vals fld = some oldV) (hnc : fd.ty.isConst = false)
    (hbin : ∀ {Q : Val → CTy → Prop}, Q newV rt →
      vcBinary cfg prog.tags m .add oldV fd.ty
        (.int .i32 (BitVec.ofInt IntKind.i32.bits (match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)))
        (.int .i32) Q)
    (ht : ValScalarTyped fd.ty newV)
    (H : ∀ m' mh', StructAt prog.tags m' b 0 gzFileSchema true (vals.set fld newV) →
      MemMutRange m m' b ((0 : Int64).toInt.toNat + fd.off) ((0 : Int64).toInt.toNat + fd.off + fd.sz) →
      K { regs := r, stack := stk, mem := m', os := os } [] mh') :
    vcExprDiscard prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.incDec op (.member (.arrow (.var x) "x") fld)) K := by
  rw [vcExprDiscard_incDec_mk, vcExprR_incDec_member_mk]
  refine vcExprL_member_arrow_gzFile h hx List.not_mem_nil hf ?_
  unfold vcIncDecPlaceFinish
  refine ⟨hs.blk_some, fun _ hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only
  rw [hs.readField hf hv]
  dsimp only
  refine hbin ?_
  obtain ⟨m', hwr, hs', hmut⟩ := hs.writeField_some hf hnc ht
  rw [hwr]
  exact H m' _ hs' hmut

theorem gzrp_vcBinary_u32_add_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a + BitVec.ofInt 32 b.toInt)) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u32 a) (.int .u32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) + BitVec.ofInt 32 b.toInt = a + BitVec.ofInt 32 b.toInt by simp) ▸ hk

theorem gzrp_vcBinary_ptr_add_m1 {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (h1 : 1 ≤ o) (hle : o ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (o - 1))) (.ptr (.int .u8))) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat o)) (.ptr (.int .u8))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) (.int .i32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat o))
      (.int .u8) (BitVec.ofInt IntKind.i32.bits (-1)).toInt) with
    | some (rv, rt) => K rv rt | none => False
  have hm1 : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by decide
  rw [hm1]
  unfold Sem.evalPtrAdd
  have hxo : (Int64.ofNat o).toInt = (o : Int) :=
    gzrp_i64_ofNat_toInt (Nat.lt_of_le_of_lt hle (gzrp_blk_size_lt blk))
  have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; rfl
  have hg : (0 ≤ (o : Int) + -1 * 1 && (o : Int) + -1 * 1 ≤ ↑blk.size) = true := by simp; omega
  have hadd : Int64.ofInt ((o : Int) + -1 * 1) = Int64.ofNat (o - 1) := by
    have hc : (o : Int) + -1 * 1 = ↑(o - 1) := by omega
    rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  simpa only [zlibPointerConfig, hb, hxo, hsz1, bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd,
    show ((-1 : Int) == 0 && true) = false from rfl, Bool.false_eq_true, ↓reduceIte] using hk

end Zlib.Proof.GzreadPub
