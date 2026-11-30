import Zlib.Proof.Inflate.Main.Dx.Inv

/-!
# `Zlib.Proof.InflateMainDxStore` — statement lemmas shared by LENEXT / DISTEXT

* `dx_vc_st_add_u32`: `state->fld += e;` for a `u32` field and a pure `u32` right side;
* `dx_vc_back_add`: `state->back += e;` (`int` field, `unsigned` right side);
* `dx_vc_bits_e`: `BITS(e)` for a pure `e` with value `n < 32`.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

theorem dx_vcBinary_add_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) K =
      ((vcIntBinOp .add .u32 a .u32 b).1 ∧
        K (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 a) +
          BitVec.ofInt IntKind.u32.bits (valIntNum .u32 b))) (.int .u32)) := rfl

theorem dx_vcBinary_add_i32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a : BitVec IntKind.i32.bits) (b : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .u32 b) (.int .u32) K =
      ((vcIntBinOp .add .i32 a .u32 b).1 ∧
        K (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 a) +
          BitVec.ofInt IntKind.u32.bits (valIntNum .u32 b))) (.int .u32)) := rfl

/-- `state->fld += e;` for a `u32` field at `foff` (value `old`) and a pure `u32` right side `w`. -/
theorem dx_vc_st_add_u32 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf sf' : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld : String} {e : CExpr} {foff : Nat} {old w : BitVec 32}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, .int .u32))
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .u32 w) (.int .u32) s [] [] → vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hold : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat foff) (.int .u32) = some (.int .u32 old))
    (hal : foff % 4 = 0) (hfit : foff + 4 ≤ 8328)
    (hsame : ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ foff ∨ foff + 4 ≤ e.1) → e.2.2.2 sf' = e.2.2.2 sf)
    (hnew : ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ foff ∨ foff + 4 ≤ e.1) →
      e.1 = foff ∧ e.2.2.1 = .int .u32 ∧ e.2.2.2 sf' = .int .u32 (old + w))
    (hk : ∀ s', IfCore ctx rv sf' sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid foff (foff + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "state") fld) e)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy]
  refine he _ ?_
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + (foff : Int)) = Int64.ofNat foff := by
    have : (0 : Int64).toInt = 0 := rfl
    rw [this, Int.zero_add]; rfl
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  rw [h0]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only at hold
  rw [hold]
  dsimp only
  erw [dx_vcBinary_add_u32_u32]
  refine ⟨by first | trivial | exact (fun h => absurd h (by decide)) | exact (fun h => Bool.noConfusion h), ?_⟩
  have hsum : BitVec.ofInt IntKind.u32.bits (valIntNum .u32 old) +
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 w) = old + w := by
    show BitVec.ofInt 32 (old.toNat : Int) + BitVec.ofInt 32 (w.toNat : Int) = old + w
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq]
  rw [hsum]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  have hsz4 : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
  have hal4 : alignofTy ctx.prog.tags (.int .u32) = 4 := alignofTy_int _ _
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta foff (.int .u32) (.int .u32 (old + w))
    (by rw [hsz4]; exact hfit) (by rw [hal4]; decide) (by rw [hal4]; exact hal) rfl ⟨_, rfl⟩
  rw [hsz4] at hmut
  have hsa := IfStateAt.write1 (sf' := sf') (off := foff) (sz := 4) hc.state_at hmeta hmut hrd hsame hnew
  have hc2 := hc.step_st_mut hmut hsa
  refine ⟨⟨_, rfl⟩, ?_⟩
  erw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut

/-- The value `state->back += w` stores (`int + unsigned`, converted back to `int`). -/
def dxBackAdd (b w : BitVec 32) : BitVec 32 := BitVec.ofInt 32 ((BitVec.ofInt 32 b.toInt + w).toNat : Int)

theorem dxBackAdd_toInt {b w : BitVec 32} (h0 : 0 ≤ b.toInt) (hlt : b.toInt + w.toNat < 2 ^ 31) :
    (dxBackAdd b w).toInt = b.toInt + w.toNat := by
  have hbl := b.isLt
  have hbn : b.toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at h0 ⊢; split at h0 <;> simp_all <;> omega
  have hsum : (BitVec.ofInt 32 b.toInt + w).toNat = b.toNat + w.toNat := by
    rw [BitVec.toNat_add, hbn, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    have := b.isLt; have := w.isLt
    omega
  unfold dxBackAdd
  rw [hsum, BitVec.toInt_ofInt, hbn]
  have hlt' : b.toNat + w.toNat < 2 ^ 31 := by omega
  simp only [Int.bmod]
  have h32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
  rw [h32]
  have hx : ((b.toNat + w.toNat : Nat) : Int) % 4294967296 = ((b.toNat + w.toNat : Nat) : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hx]
  split <;> omega

/-- `state->back += e;` (`int` field at 8316, value `old`) for a pure `u32` right side `w`. -/
theorem dx_vc_back_add {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {w : BitVec 32}
    (hc : IfCore ctx rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .u32 w) (.int .u32) s [] [] → vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s', IfCore ctx rv { sf with back := dxBackAdd sf.back w } sv s' →
      s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid 8316 (8316 + 4) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "state") "back") e)) := by
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "back" = some (8316, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "back" = some _)
  have hold : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 8316) (.int .i32) =
      some (.int .i32 sf.back) := hc.state_at (8316, 4, .int .i32, fun sf => .int .i32 sf.back) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy]
  refine he _ ?_
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + ((8316 : Nat) : Int)) = Int64.ofNat 8316 := rfl
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  rw [h0]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only at hold
  rw [hold]
  dsimp only
  erw [dx_vcBinary_add_i32_u32]
  refine ⟨by first | trivial | exact (fun h => absurd h (by decide)) | exact (fun h => Bool.noConfusion h), ?_⟩
  have hsum : BitVec.ofInt IntKind.u32.bits (valIntNum .i32 sf.back) +
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 w) = BitVec.ofInt 32 sf.back.toInt + w := by
    show BitVec.ofInt 32 sf.back.toInt + BitVec.ofInt 32 (w.toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hsum]
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  have hsz4 : sizeofTy ctx.prog.tags (.int .i32) = 4 := sizeofTy_int _ _
  have hal4 : alignofTy ctx.prog.tags (.int .i32) = 4 := alignofTy_int _ _
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta 8316 (.int .i32)
    (.int .i32 (dxBackAdd sf.back w))
    (by rw [hsz4]; decide) (by rw [hal4]; decide) (by rw [hal4]) rfl ⟨_, rfl⟩
  rw [hsz4] at hmut
  have hsa := IfStateAt.write1 (sf' := { sf with back := dxBackAdd sf.back w }) (off := 8316) (sz := 4) hc.state_at hmeta hmut hrd
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc2 := hc.step_st_mut hmut hsa
  refine ⟨⟨_, rfl⟩, ?_⟩
  erw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut

/-- `BITS(e)` for a pure `e` with value `n < 32` (IfCore register file). -/
theorem dx_vc_bits_e {ctx : IfCtx} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {hold : Nat}
    {e : CExpr} {ik : IntKind} {nbv : BitVec ik.bits} {n : Nat}
    {sfx1 sfx2 : LitSuffix} {lb1 lb2 : LitRadix} {raw1 raw2 : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlu_h : s.regs.lookup "hold" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits hold), .int .u64))
    (hh64 : hold < 2 ^ 64)
    (hn_lt : n < 32)
    (hnbv : valIntNum ik nbv = (n : Int))
    (hmv_hold : "hold" ∉ mv)
    (he : ∀ K', K' (.int ik nbv) (.int ik) s mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh e K')
    (hK : K (.int .u32 (BitVec.ofNat 32 (hold % 2 ^ n))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.paren (.binary .bitAnd
        (.cast (.int .u32) (.var "hold"))
        (.paren (.binary .sub
          (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren e)))
          (.lit 1 .i32 sfx2 lb2 raw2))))) K := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu_h
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, hmv_hold, Val.noConfusion, ?_⟩
  unfold vcCast vcPureCast?
  have hv_hold : valIntNum .u64 (BitVec.ofNat IntKind.u64.bits hold) = (hold : Int) := by
    change ((BitVec.ofNat 64 hold).toNat : Int) = (hold : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  rw [hv_hold]
  dsimp only [Sem.ofIntCast]
  rw [BitVec.ofInt_natCast]
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_lit_mk, vcExprR_paren_mk]
  refine he _ ?_
  have h1_u32 : Sem.ofIntCast .u32 1 = .int .u32 (BitVec.ofNat IntKind.u32.bits 1) := rfl
  rw [h1_u32, Zlib.Proof.Infback.vcBinary_shl_u32, hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (n : Int) < 32; omega⟩, ?_⟩
  rw [vcExprR_lit_mk]
  have h1_i32 : Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) := rfl
  rw [h1_i32, Zlib.Proof.Infback.vcBinary_sub_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_bitAnd_u32_u32]
  refine ⟨trivial, ?_⟩
  have hpow32 : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hn_lt
  have h1_le : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have h1_cast : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits 1 := rfl
  rw [h1_cast]
  have hres_eq : (BitVec.ofNat IntKind.u32.bits hold &&&
      ((BitVec.ofNat IntKind.u32.bits 1 <<< n) - BitVec.ofNat IntKind.u32.bits 1)) =
      BitVec.ofNat IntKind.u32.bits (hold % 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [IntKind.bits]
    change (BitVec.ofNat 32 hold &&& ((1#32 <<< n) - 1#32)).toNat = _
    rw [Zlib.Proof.Infback.bv32_bits_mask_toNat hold n hn_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h1_le) hpow32)]
  rw [hres_eq]
  exact hK

/-- A code table disjoint from the written range `[lo, hi)` survives the write. -/
theorem dx_ctv_of_mut {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo hi : Nat}
    {p : Val} {root count : Nat} {isDist : Bool}
    (hmut : MemMutRange m m' b lo hi)
    (hd : ∀ off, p = .ptr b off → (hi : Int) ≤ off.toInt ∨ off.toInt + 4 * count ≤ lo)
    (h : CodeTableValid tags m p root count isDist) :
    CodeTableValid tags m' p root count isDist := by
  rcases h with ⟨h1, h2, h3, h4, b', off, blk, rfl, hb, hin, hal, hslots⟩
  by_cases hbb : b' = b
  · subst hbb
    have hd' := hd off rfl
    obtain ⟨blk', hb', ⟨ms, ma, _, _, mba⟩, _⟩ := hmut.2.2 blk hb
    have hsz := blk.sizeLt
    rw [ptrDiffLimit_val] at hsz
    obtain ⟨hoff0, hoffsz⟩ := inBounds_iff.mp hin
    refine ⟨h1, h2, h3, h4, b', off, blk', rfl, hb', ?_, ?_, fun i hi => ?_⟩
    · rw [inBounds_iff, ms]; exact ⟨hoff0, hoffsz⟩
    · simpa [Mem.isAligned, mba] using hal
    · rcases hslots i hi with ⟨op, bits, val, r0, r1, r2, b0, b1, b2, hv⟩
      have hl : ∀ k : Nat, k ≤ 2 →
          (Int64.ofInt (off.toInt + 4 * (i : Int) + k)).toInt = off.toInt + 4 * i + k :=
        fun k _ => int64_ofInt_toInt (by omega) (by omega)
      have hl0 : (Int64.ofInt (off.toInt + 4 * (i : Int))).toInt = off.toInt + 4 * i :=
        int64_ofInt_toInt (by omega) (by omega)
      have hl1 := hl 1 (by omega)
      have hl2 := hl 2 (by omega)
      push_cast at hl1 hl2
      refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2, hv⟩
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl0]; omega)
          (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl0, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r0
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl1]; omega)
          (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl1, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r1
      · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hb (by rw [hl2]; omega)
          (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
          (by rw [hl2, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)]
        exact r2
  · exact CodeTableValid.congr_block rfl (hmut.2.1 b' hbb)
      ⟨h1, h2, h3, h4, b', off, blk, rfl, hb, hin, hal, hslots⟩

end Zlib.Proof.InflateMain.Dx
