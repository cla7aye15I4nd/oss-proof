import Zlib.Proof.Inflate.Main.Env

/-!
# `Zlib.Proof.InflateMainMacros` — Bit-Buffer Macro VCs for `inflate()`

Ports of the `InfbackMacros` VCs to the `inflate` register file (`mkIfRegs`; `next` is a register,
not a stack cell, and input comes from `strm->next_in` so `PULLBYTE` exits through
`goto inf_leave` instead of calling `in()`):

* `vc_initbits` — `INITBITS()`
* `vc_bytebits` — `BYTEBITS()`
* `vc_dropbits_expr` — `DROPBITS(e)`
* `vc_pullbyte` — `PULLBYTE()` (`if (have == 0) goto inf_leave; have--; hold += *next++ << bits; bits += 8;`)

All lemmas are stated for an arbitrary `contracts` environment and `strict` flag (no calls).
`hold` is tracked modulo `2^64` (gap G2: no `hold < 2^bits` on entry).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (CodeVal CodeCellAt u8ConstPtrTy strmParamTy infStatePtrTy
  vcStmtGen_doWhileZero)

set_option maxRecDepth 200000

/-! ## 0. `u64` arithmetic helpers -/

theorem bv64_shr_toNat {hold n : Nat} (hh : hold < 2 ^ 64) :
    (BitVec.ofNat 64 hold >>> n).toNat = hold / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, Nat.shiftRight_eq_div_pow]

theorem div_pow_lt64 {hold n : Nat} (hh : hold < 2 ^ 64) : hold / 2 ^ n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hh

theorem bv64_shr_eq {hold n : Nat} (hh : hold < 2 ^ 64) :
    BitVec.ofNat IntKind.u64.bits hold >>> n = BitVec.ofNat IntKind.u64.bits (hold / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 hold >>> n).toNat = (BitVec.ofNat 64 (hold / 2 ^ n)).toNat
  rw [bv64_shr_toNat hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (div_pow_lt64 hh)]

theorem bv64_add_shl_eq {hold b n : Nat} (hh : hold < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat IntKind.u64.bits hold + (BitVec.ofNat IntKind.u64.bits b <<< n) =
      BitVec.ofNat IntKind.u64.bits ((hold + b * 2 ^ n) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 hold + (BitVec.ofNat 64 b <<< n)).toNat =
    (BitVec.ofNat 64 ((hold + b * 2 ^ n) % 2 ^ 64)).toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.shiftLeft_eq,
    Nat.add_mod_mod, BitVec.toNat_ofNat, Nat.mod_mod]

/-! ## 1. `INITBITS()` -/

/-- `INITBITS()` (`do { hold = 0; bits = 0; } while (0);`). -/
theorem vc_initbits {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s',
      IfCore ctx { rv with hold := 0, bits := 0 } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .eq (.var "hold") (.lit 0 .i32 sfx1 lb1 raw1)),
          .expr (.assign .eq (.var "bits") (.lit 0 .i32 sfx2 lb2 raw2)) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat 64 rv.hold), .int .u64) := rfl
  rw [hlu_h]
  simp only [Sem.ofIntCast, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have h0_u64 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  have hset_h : (mkIfRegs ctx rv).set "hold" (.int .u64 0) (.int .u64) =
      mkIfRegs ctx { rv with hold := 0 } := rfl
  rw [h0_u64, hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b : (mkIfRegs ctx { rv with hold := 0 }).lookup "bits" =
      some (.int .u32 (BitVec.ofNat 32 rv.bits), .int .u32) := rfl
  rw [hlu_b]
  simp only [Sem.ofIntCast, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := 0, bits := 0 }
  have h0_u32 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  have hset_b : (mkIfRegs ctx { rv with hold := 0 }).set "bits" (.int .u32 0) (.int .u32) =
      mkIfRegs ctx rv' := rfl
  rw [h0_u32, hset_b]
  exact ⟨rfl, trivial, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; decide) (by dsimp [rv']; decide)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl⟩

/-! ## 2. `BYTEBITS()` -/

/-- `BYTEBITS()` (`do { hold >>= bits & 7; bits -= bits & 7; } while (0);`). -/
theorem vc_bytebits {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s',
      IfCore ctx
        { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .shrEq (.var "hold") (.binary .bitAnd (.var "bits") (.lit 7 .i32 sfx1 lb1 raw1))),
          .expr (.assign .subEq (.var "bits") (.binary .bitAnd (.var "bits") (.lit 7 .i32 sfx2 lb2 raw2))) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hrem_le : rv.bits % 8 ≤ rv.bits := Nat.mod_le _ _
  have hrem_lt32 : rv.bits % 8 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)
  have hand7 : BitVec.ofNat IntKind.u32.bits rv.bits &&&
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 7).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.bits % 8) := by
    apply BitVec.eq_of_toNat_eq
    have h7 : (BitVec.ofInt 32 (BitVec.ofInt 32 7).toInt).toNat = 2 ^ 3 - 1 := rfl
    change (BitVec.ofNat 32 rv.bits &&& BitVec.ofInt 32 (BitVec.ofInt 32 7).toInt).toNat =
      (BitVec.ofNat 32 (rv.bits % 8)).toNat
    rw [BitVec.toNat_and, h7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt32]
  have hrem_toNat : (BitVec.ofNat IntKind.u32.bits (rv.bits % 8)).toNat = rv.bits % 8 := by
    change (BitVec.ofNat 32 (rv.bits % 8)).toNat = rv.bits % 8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt32]
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hlu_b : (mkIfRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_h]
  dsimp only
  rw [vcExprR_var_mk, hlu_b, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rw [Zlib.Proof.Infback.vcBinary_bitAnd_u32_i32]
  refine ⟨trivial, ?_⟩
  rw [hand7, hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_shr_u64]
  have hv_rem : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits % 8)) = ((rv.bits % 8 : Nat) : Int) := by
    change ((BitVec.ofNat IntKind.u32.bits (rv.bits % 8)).toNat : Int) = _; rw [hrem_toNat]
  rw [hv_rem, Int.toNat_natCast]
  have hrem_lt8 : rv.bits % 8 < 8 := Nat.mod_lt _ (by omega)
  refine ⟨⟨by omega, by change ((rv.bits % 8 : Nat) : Int) < 64; omega⟩, ?_⟩
  rw [bv64_shr_eq hc.hold_lt, Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ (rv.bits % 8) }
  have hset_h : (mkIfRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ (rv.bits % 8)))) (.int .u64) =
      mkIfRegs ctx rv1 := rfl
  rw [hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIfRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_var_mk, hlu_b1, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rw [Zlib.Proof.Infback.vcBinary_bitAnd_u32_i32]
  refine ⟨trivial, ?_⟩
  rw [hand7, hlu_b1]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hsub_eq : BitVec.ofNat IntKind.u32.bits rv.bits - BitVec.ofNat IntKind.u32.bits (rv.bits % 8) =
      BitVec.ofNat IntKind.u32.bits (rv.bits - rv.bits % 8) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 rv.bits - BitVec.ofNat 32 (rv.bits % 8)).toNat =
      (BitVec.ofNat 32 (rv.bits - rv.bits % 8)).toNat
    have hb_tn : (BitVec.ofNat 32 rv.bits).toNat = rv.bits := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32]
    have hr_tn : (BitVec.ofNat 32 (rv.bits % 8)).toNat = rv.bits % 8 := hrem_toNat
    have hd_tn : (BitVec.ofNat 32 (rv.bits - rv.bits % 8)).toNat = rv.bits - rv.bits % 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hr_tn, hb_tn]; exact hrem_le), hb_tn, hr_tn, hd_tn]
  rw [hsub_eq, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
  have hset_b : (mkIfRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - rv.bits % 8))) (.int .u32) =
      mkIfRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) (div_pow_lt64 hc.hold_lt)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl⟩

/-! ## 3. `DROPBITS(e)` -/

/-- `DROPBITS(e)` (`do { hold >>= (e); bits -= (unsigned)(e); } while (0);`) for any
side-effect-free integer expression `e` evaluating to `n ≤ rv.bits`. -/
theorem vc_dropbits_expr {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {ik : IntKind} {nbv : BitVec ik.bits} {n : Nat}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hn_le : n ≤ rv.bits)
    (hnbv : valIntNum ik nbv = (n : Int))
    (he : ∀ (s0 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      s0.regs.lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) →
      s0.stack = ctx.stkEnv → s0.mem = s.mem → s0.os = s.os →
      K (.int ik nbv) (.int ik) s0 [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s0 [] [] e K)
    (hk : ∀ s',
      IfCore ctx { rv with hold := rv.hold / 2 ^ n, bits := rv.bits - n } sf sv s' →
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
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hn_lt64 : n < 64 := by have := hc.bits_le; omega
  have hn_lt32 : n < 2 ^ 32 := by omega
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [hlu_h]
  dsimp only
  refine he _ _ rfl rfl rfl rfl ?_
  rw [hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_shr_u64, hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (n : Int) < 64; omega⟩, ?_⟩
  rw [bv64_shr_eq hc.hold_lt, Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ n }
  have hset_h : (mkIfRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ n))) (.int .u64) =
      mkIfRegs ctx rv1 := rfl
  rw [hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIfRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_paren_mk]
  refine he _ _ rfl rfl rfl rfl ?_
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
  rw [Zlib.Proof.Infback.vcBinary_sub_u32_u32]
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
  rw [hsub_eq, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ n, bits := rv.bits - n }
  have hset_b : (mkIfRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - n))) (.int .u32) =
      mkIfRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) (div_pow_lt64 hc.hold_lt)
      hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl⟩

/-! ## 4. `PULLBYTE()` -/

/-- Annotated `PULLBYTE()` of `inflate.c`. -/
def ifPullbyteAnn (sfx0 sfx1 sfx2 : LitSuffix) (lb0 lb1 lb2 : LitRadix)
    (raw0 raw1 raw2 : Option String) : AnnStmt :=
  .doWhileLoop
    (.block [
      .ifStmt (.binary .eq (.var "have") (.lit 0 .i32 sfx1 lb1 raw1)) (.gotoStmt "inf_leave") none,
      .expr (.incDec .postDec (.var "have")),
      .expr (.assign .addEq (.var "hold")
        (.binary .shl
          (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "next")))))
          (.var "bits"))),
      .expr (.assign .addEq (.var "bits") (.lit 8 .i32 sfx2 lb2 raw2)) ])
    (.lit 0 .i32 sfx0 lb0 raw0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- Registers after one successful `PULLBYTE()`. -/
def pullRegs (rv : IfRegs) (byte : Nat) (nx' : Val) : IfRegs :=
  { rv with have_ := rv.have_ - 1, hold := (rv.hold + byte * 2 ^ rv.bits) % 2 ^ 64,
            bits := rv.bits + 8, next := nx' }

/-- `PULLBYTE()` when `bits < 32`: either `have == 0` and the state goes to `inf_leave`
unchanged, or one input byte is shifted into `hold`. -/
theorem vc_pullbyte {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IfCore ctx rv sf sv s) (hbits : rv.bits < 32)
    (hg : rv.have_ = 0 → k.onGoto "inf_leave" s)
    (hk : ∀ byte nx' s', 0 < rv.have_ → byte < 256 →
      IfCore ctx (pullRegs rv byte nx') sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifPullbyteAnn sfx0 sfx1 sfx2 lb0 lb1 lb2 raw0 raw1 raw2) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ifPullbyteAnn
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_hv : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  rw [hlu_hv, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  rw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  have h0_tn : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  have hhv_tn : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = rv.have_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.have_lt]
  rw [h0_tn, hhv_tn]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun h_eq0 => ?_, fun h_ne0 => ?_⟩
  · have hhv0 : rv.have_ = 0 := by
      by_cases hz : rv.have_ = 0
      · exact hz
      · revert h_eq0; simp [Sem.cmpOrd, hz]
    rw [vcStmtGen_gotoStmt_mk]
    show _ = false ∧ (_ ∧ _ ∧ _)
    exact ⟨rfl, rfl, rfl, hg hhv0⟩
  have hpos : 0 < rv.have_ := by
    by_cases hz : rv.have_ = 0
    · revert h_ne0; simp [Sem.cmpOrd, hz, IntKind.bits]
    · omega
  obtain ⟨ib, io, hnx, hbs, hib'⟩ := hc.in_buf.advance1 hpos
  -- `have--;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
  rw [hlu_hv, vcIncDecVarCont_some]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hhv_lt : rv.have_ < 2 ^ 32 := hc.have_lt
  have hdec_hv : BitVec.ofNat IntKind.u32.bits rv.have_ +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.have_ - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 rv.have_ + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (rv.have_ - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhv_lt]
    have hsum : rv.have_ + (2 ^ 32 - 1) = (rv.have_ - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  rw [hdec_hv, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv_h hbv_h => ?_⟩
  subst hbv_h
  let rv2 := { rv with have_ := rv.have_ - 1 }
  have hset_hv2 : (mkIfRegs ctx rv).set "have"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.have_ - 1))) (.int .u32) = mkIfRegs ctx rv2 := rfl
  rw [hset_hv2]
  try dsimp only
  -- `hold += (unsigned long)(*next++) << bits;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_hold2 : (mkIfRegs ctx rv2).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hlu_nx2 : (mkIfRegs ctx rv2).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
  rw [hlu_hold2, vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_cast_mk,
    vcExprR_paren_mk, vcExprR_deref_mk, vcExprR_incDec_var_mk, hlu_nx2, vcIncDecVarCont_some]
  rw [hnx]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  try dsimp only
  have hadv_bin := BufSlice.applyBinary_add_nat (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
    (k := 1) hbs hpos (pty := u8ConstPtrTy) (el := .const_ (.int .u8)) rfl rfl (by decide)
  rw [Int.natCast_one] at hadv_bin
  rw [vcBinary_ptr_add_int, hadv_bin]
  try dsimp only
  rw [vcCast_ptr]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  let nx' : Val := .ptr ib (Int64.ofInt (io.toInt + 1))
  let rv2' := { rv2 with next := nx' }
  have hset_nx : (mkIfRegs ctx rv2).set "next" nx' u8ConstPtrTy = mkIfRegs ctx rv2' := rfl
  try dsimp only
  rw [hset_nx]
  obtain ⟨iblk, hiblk, hrd_b0⟩ := BufSlice.read_byte_0 (tags := ctx.prog.tags) hbs hpos
    (el := .const_ (.int .u8)) rfl
  let byteBv : BitVec 8 := blockByteAt iblk io 0
  unfold vcReadDerefPlace
  try dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd_b0]
  refine ⟨rfl, ⟨iblk, hiblk⟩, (fun p hp => by simp at hp), ?_⟩
  have hcast_b : vcCast m (.int .u64) (.int .u8 byteBv) =
      fun K => K (.int .u64 (BitVec.ofNat IntKind.u64.bits byteBv.toNat)) (.int .u64) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      Sem.ofIntCast, valIntNum, IntKind.signed, BitVec.ofInt_natCast]
    rfl
  try dsimp only
  rw [hcast_b]
  try dsimp only
  rw [vcExprR_var_mk]
  have hlu_bits2 : (mkIfRegs ctx rv2').lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_bits2, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay]
  rw [Zlib.Proof.Infback.vcBinary_shl_u64]
  have hv_bits : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits rv.bits) = (rv.bits : Int) := by
    change ((BitVec.ofNat 32 rv.bits).toNat : Int) = (rv.bits : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hv_bits, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (rv.bits : Int) < 64; omega⟩, by decide, by decide, ?_⟩
  have hlu_hold2' : (mkIfRegs ctx rv2').lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [hlu_hold2', vcDiscardAssignStepCont_some]
  try dsimp only [Sem.assignOpToBin?]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_add_u64_u64]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hbyte_lt : byteBv.toNat < 2 ^ 64 := Nat.lt_trans byteBv.isLt (by decide)
  rw [bv64_add_shl_eq hc.hold_lt hbyte_lt, Zlib.Proof.Infback.vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv_hd hbv_hd => ?_⟩
  subst hbv_hd
  let rv3 := { rv2' with hold := (rv.hold + byteBv.toNat * 2 ^ rv.bits) % 2 ^ 64 }
  have hset_hold3 : (mkIfRegs ctx rv2').set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits ((rv.hold + byteBv.toNat * 2 ^ rv.bits) % 2 ^ 64)))
      (.int .u64) = mkIfRegs ctx rv3 := rfl
  rw [hset_hold3]
  -- `bits += 8;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_bits3 : (mkIfRegs ctx rv3).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_bits3, vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨by decide, by decide, ?_⟩
  rw [hlu_bits3, vcDiscardAssignStepCont_some]
  try dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hadd_bits : BitVec.ofNat IntKind.u32.bits rv.bits +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.bits + 8) := by
    apply BitVec.eq_of_toNat_eq
    have h8_tn : (BitVec.ofInt 32 (BitVec.ofInt 32 8).toInt).toNat = 8 := rfl
    change (BitVec.ofNat 32 rv.bits + BitVec.ofInt 32 (BitVec.ofInt 32 8).toInt).toNat =
      (BitVec.ofNat 32 (rv.bits + 8)).toNat
    rw [BitVec.toNat_add, h8_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hadd_bits, Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv_bi hbv_bi => ?_⟩
  subst bv_bi
  let rv4 := { rv3 with bits := rv.bits + 8 }
  have hset_bits4 : (mkIfRegs ctx rv3).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits + 8))) (.int .u32) = mkIfRegs ctx rv4 := rfl
  rw [hset_bits4]
  have hc4 : IfCore ctx rv4 sf sv { regs := mkIfRegs ctx rv4, stack := ctx.stkEnv, mem := m, os := os } :=
    hc.with_regs rv4 hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty (by dsimp [rv4]; omega)
      (Nat.mod_lt _ (by decide)) hc.in_eq hc.left_le hc.out_le hib' hc.out_buf
  exact ⟨rfl, rfl, hk byteBv.toNat nx' _ hpos byteBv.isLt hc4 rfl rfl⟩

/-! ## 5. Register uniqueness and `NEEDBITS(n)` -/

theorem bv_ofNat_inj {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The flat registers are determined by the symbolic register file. -/
theorem IfCore.regs_unique {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields}
    {sv sv' : IfStkVals} {s : SymState}
    (h1 : IfCore ctx rv sf sv s) (h2 : IfCore ctx rv' sf' sv' s) : rv = rv' := by
  have h := h1.regs_eq.symm.trans h2.regs_eq
  unfold mkIfRegs at h
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  obtain ⟨hret, hlen, hfrom, hcopy, hout, hin, hbi, hho, hle, hhv, hpu, hnx⟩ := h
  have e_out := bv_ofNat_inj (Nat.lt_of_le_of_lt h1.out_le h1.out_lt)
    (Nat.lt_of_le_of_lt h2.out_le h2.out_lt) (eq_of_heq (Val.int.inj hout).2)
  have e_in := bv_ofNat_inj (by rw [h1.in_eq]; exact h1.in_lt) (by rw [h2.in_eq]; exact h2.in_lt)
    (eq_of_heq (Val.int.inj hin).2)
  have e_bi := bv_ofNat_inj (w := 32) (by have := h1.bits_le; omega) (by have := h2.bits_le; omega)
    (eq_of_heq (Val.int.inj hbi).2)
  have e_ho := bv_ofNat_inj h1.hold_lt h2.hold_lt (eq_of_heq (Val.int.inj hho).2)
  have e_le := bv_ofNat_inj h1.left_lt h2.left_lt (eq_of_heq (Val.int.inj hle).2)
  have e_hv := bv_ofNat_inj h1.have_lt h2.have_lt (eq_of_heq (Val.int.inj hhv).2)
  cases rv; cases rv'
  dsimp only at hret hlen hfrom hcopy hpu hnx e_out e_in e_bi e_ho e_le e_hv
  subst hret hlen hfrom hcopy hpu hnx e_out e_in e_bi e_ho e_le e_hv
  rfl

/-- Registers that `NEEDBITS` leaves alone, plus conservation of `8 * have + bits`. -/
def NbAgree (rv rv' : IfRegs) : Prop :=
  rv'.ret = rv.ret ∧ rv'.len = rv.len ∧ rv'.from_ = rv.from_ ∧ rv'.copy = rv.copy ∧
  rv'.out = rv.out ∧ rv'.in_ = rv.in_ ∧ rv'.left = rv.left ∧ rv'.put = rv.put ∧
  8 * rv'.have_ + rv'.bits = 8 * rv.have_ + rv.bits

theorem NbAgree.refl (rv : IfRegs) : NbAgree rv rv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ifNeedbitsMeas (s : SymState) : Nat :=
  32 - match s.regs.lookup "bits" with
    | some (.int .u32 bv, _) => bv.toNat
    | _ => 0

theorem ifNeedbitsMeas_eq {ctx : IfCtx} {rv : IfRegs} {stk : Env} {m : Mem} {os : OSState}
    (hbits : rv.bits ≤ 39) :
    ifNeedbitsMeas { regs := mkIfRegs ctx rv, stack := stk, mem := m, os := os } = 32 - rv.bits := by
  unfold ifNeedbitsMeas
  have hlu : (mkIfRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu]
  change 32 - (BitVec.ofNat 32 rv.bits).toNat = 32 - rv.bits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Loop invariant of `while (bits < (unsigned)(n)) PULLBYTE();` relative to the entry state `s0`. -/
def ifNeedbitsInv (ctx : IfCtx) (strict : Bool) (nValFn : SymState → Nat)
    (s0 : SymState) (m_iter : Nat) (s1 : SymState) : Prop :=
  ∃ rv0 rv1 sf sv,
    nValFn s0 ≤ 32 ∧
    IfCore ctx rv0 sf sv s0 ∧ IfCore ctx rv1 sf sv s1 ∧
    (strict = true → m_iter = 32 - rv1.bits) ∧
    NbAgree rv0 rv1 ∧ rv1.bits ≤ max rv0.bits (nValFn s0 + 7) ∧
    s1.mem = s0.mem ∧ s1.os = s0.os

/-- `NEEDBITS(e)` (`do { while (bits < (unsigned)(e)) PULLBYTE(); } while (0);`) for any
side-effect-free integer expression `e` evaluating to `nValFn s ≤ 32`.  Out of input it reaches
`inf_leave` with `have = 0` and `bits < n`. -/
theorem vc_needbits {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {nValFn : SymState → Nat} {ik : IntKind} {nbv : BitVec ik.bits}
    {sfx0 sfx1 sfx2 sfx3 : LitSuffix} {lb0 lb1 lb2 lb3 : LitRadix}
    {raw0 raw1 raw2 raw3 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hn_le : nValFn s ≤ 32)
    (hnbv : valIntNum ik nbv = (nValFn s : Int))
    (he : ∀ (rv1 : IfRegs) (s1 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      IfCore ctx rv1 sf sv s1 → s1.mem = s.mem → s1.os = s.os →
      K (.int ik nbv) (.int ik) s1 [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s1 [] [] e K)
    (hg : ∀ rv' s', IfCore ctx rv' sf sv s' → rv'.have_ = 0 → rv'.bits < nValFn s →
      NbAgree rv rv' → s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s')
    (hk : ∀ rv' s', IfCore ctx rv' sf sv s' → nValFn s ≤ rv'.bits →
      rv'.bits ≤ max rv.bits (nValFn s + 7) → NbAgree rv rv' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .whileLoop
            (.binary .lt (.var "bits") (.cast (.int .u32) (.paren e)))
            (ifPullbyteAnn sfx0 sfx1 sfx2 lb0 lb1 lb2 raw0 raw1 raw2)
            (ifNeedbitsInv ctx strict nValFn) ifNeedbitsMeas ])
        (.lit 0 .i32 sfx3 lb3 raw3)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  let s0 : SymState := { regs := mkIfRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
  let nVal := nValFn s0
  change nVal ≤ 32 at hn_le
  change valIntNum ik nbv = (nVal : Int) at hnbv
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_singleton_mk, vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun m_iter s1 hinv => ?_⟩
  · have hmeas0 := ifNeedbitsMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m) (os := os) hc.bits_le
    cases strict
    · exact ⟨rv, rv, sf, sv, hn_le, hc, hc, (fun h => Bool.noConfusion h),
        NbAgree.refl rv, Nat.le_max_left _ _, rfl, rfl⟩
    · simp only [↓reduceIte, hmeas0]
      exact ⟨rv, rv, sf, sv, hn_le, hc, hc, (fun _ => rfl),
        NbAgree.refl rv, Nat.le_max_left _ _, rfl, rfl⟩
  · have hinv' : ifNeedbitsInv ctx strict nValFn s0 m_iter s1 := by
      cases strict
      · have h' : m_iter = 0 ∧ ifNeedbitsInv ctx false nValFn s0 0 s1 := hinv
        obtain ⟨h0, h⟩ := h'; subst h0; exact h
      · exact hinv
    rcases hinv' with ⟨rv0, rv1, sf1, sv1, _, hc0, hc1, hm_eq, hagree, hbits_max, hmem1, hos1⟩
    have hrv0 : rv0 = rv := IfCore.regs_unique hc0 hc
    subst rv0
    have hsa : IfStateAt ctx s1.mem sf := by rw [hmem1]; exact hc.state_at
    have hstk : IfStkAt ctx s1.mem sv := by rw [hmem1]; exact hc.stk_at
    have hc1' : IfCore ctx rv1 sf sv s1 := { hc1 with state_at := hsa, stk_at := hstk }
    clear hc1
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    have hr1 : regs1 = mkIfRegs ctx rv1 := hc1'.regs_eq
    have hs1 : stk1 = ctx.stkEnv := hc1'.stack_eq
    subst hr1 hs1
    change m1 = m at hmem1
    change os1 = os at hos1
    subst m1 os1
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    have hlu_b1 : (mkIfRegs ctx rv1).lookup "bits" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv1.bits), .int .u32) := rfl
    rw [hlu_b1, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine he rv1 _ _ hc1' rfl rfl ?_
    have hcast_n : vcCast m (.int .u32) (.int ik nbv) =
        fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits nVal)) (.int .u32) := by
      funext K
      unfold vcCast vcPureCast?
      simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
      rw [hnbv, BitVec.ofInt_natCast]
    try dsimp only [CTy.decay]
    rw [hcast_n]
    try dsimp only
    rw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
    have hb1_tn : (BitVec.ofNat IntKind.u32.bits rv1.bits).toNat = rv1.bits := by
      change (BitVec.ofNat 32 rv1.bits).toNat = rv1.bits
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc1'.bits_le; omega)]
    have hn_tn : (BitVec.ofNat IntKind.u32.bits nVal).toNat = nVal := by
      change (BitVec.ofNat 32 nVal).toNat = nVal
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hb1_tn, hn_tn]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    try dsimp only
    refine ⟨fun h_lt => ?_, fun h_ge => ?_⟩
    · have hbits_lt_n : rv1.bits < nVal := by
        by_cases hlt : rv1.bits < nVal
        · exact hlt
        · revert h_lt; simp [Sem.cmpOrd, hlt]
      refine vc_pullbyte hc1' (by omega)
        (fun h0 => ⟨rfl, rfl, rfl, hg rv1 _ hc1' h0 hbits_lt_n hagree rfl rfl⟩)
        (fun byte nx2 s2 hpos _ hc2 hmem2 hos2 => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      have hr2 : regs2 = mkIfRegs ctx (pullRegs rv1 byte nx2) := hc2.regs_eq
      have hs2 : stk2 = ctx.stkEnv := hc2.stack_eq
      subst hr2 hs2
      change m2 = m at hmem2
      change os2 = os at hos2
      subst m2 os2
      have hmeas_s2 := ifNeedbitsMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m) (os := os)
        hc2.bits_le
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hagree
      have hagree2 : NbAgree rv (pullRegs rv1 byte nx2) :=
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, by unfold pullRegs; dsimp only; omega⟩
      have hbits_step : (pullRegs rv1 byte nx2).bits ≤ max rv.bits (nVal + 7) :=
        Nat.le_trans (by unfold pullRegs; dsimp only; omega) (Nat.le_max_right _ _)
      cases strict
      · exact ⟨rv, _, sf, sv, hn_le, hc, hc2, (fun h => Bool.noConfusion h),
          hagree2, hbits_step, rfl, rfl⟩
      · simp only [↓reduceIte, hmeas_s2, hm_eq rfl]
        refine ⟨by unfold pullRegs; dsimp only; omega, rv, _, sf, sv, hn_le, hc, hc2, (fun _ => rfl),
          hagree2, hbits_step, rfl, rfl⟩
    · have hn_le_bits : nVal ≤ rv1.bits := by
        by_cases hlt : rv1.bits < nVal
        · revert h_ge; simp [Sem.cmpOrd, hlt, IntKind.bits]
        · omega
      exact ⟨rfl, rfl, hk rv1 _ hc1' hn_le_bits hbits_max hagree rfl rfl⟩

/-! ## 6. `state` scalar writes and `state->mode = NAME;` -/

theorem writeVal_st_scalar {ctx : IfCtx} {m : Mem}
    (hmeta : StBlockMeta m ctx.iw.stBid)
    (foff : Nat) (fty : CTy) (v : Val)
    (hbound : foff + sizeofTy ctx.prog.tags fty ≤ 8328)
    (hal_dvd : alignofTy ctx.prog.tags fty ∣ 8)
    (hal_off : foff % alignofTy ctx.prog.tags fty = 0)
    (hnconst : fty.isConst = false)
    (hvt : ValScalarTyped fty v) :
    ∃ m', Sem.writeVal m ctx.iw.stBid (Int64.ofNat foff) fty v = some m' ∧
      Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat foff) fty = some v ∧
      MemMutRange m m' ctx.iw.stBid foff (foff + sizeofTy ctx.prog.tags fty) := by
  obtain ⟨stblk, hstb, _, hperm, hsz, _, hba⟩ := hmeta
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have hoff_int : (Int64.ofNat foff).toInt = (foff : Int) := int64_ofNat_toInt (by omega)
  have hin : Mem.inBounds stblk (Int64.ofNat foff) (sizeofTy ctx.prog.tags fty) = true := by
    rw [inBounds_iff, hoff_int]; omega
  have hal : Mem.isAligned stblk (Int64.ofNat foff) (alignofTy ctx.prog.tags fty) = true := by
    rcases hal_dvd with ⟨q, hq⟩
    unfold Mem.isAligned
    rw [hoff_int]
    by_cases ha0 : alignofTy ctx.prog.tags fty = 0
    · rw [ha0, Nat.zero_mul] at hq; cases hq
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int.toNat_natCast]
      have hdvd_ba : alignofTy ctx.prog.tags fty ∣ stblk.baseAddr.toNat :=
        Nat.dvd_trans ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero hba)
      have hdvd_sum : alignofTy ctx.prog.tags fty ∣ (stblk.baseAddr.toNat + foff) :=
        Nat.dvd_add hdvd_ba (Nat.dvd_of_mod_eq_zero hal_off)
      exact ⟨⟨Int.natCast_nonneg foff, Nat.pos_of_ne_zero ha0⟩, Nat.mod_eq_zero_of_dvd hdvd_sum⟩
  obtain ⟨m', hwr, hrd, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) hstb hperm hin hal
      hnconst hvt
  have htn : (Int64.ofNat foff).toInt.toNat = foff := by rw [hoff_int]; rfl
  rw [htn] at hmut
  exact ⟨m', hwr, hrd, hmut⟩

/-- One-field update of the flat state table. -/
theorem IfStateAt.write1 {ctx : IfCtx} {m m' : Mem} {sf sf' : IfFields}
    {off sz : Nat} {ty : CTy} {v : Val}
    (h : IfStateAt ctx m sf) (hmeta : StBlockMeta m ctx.iw.stBid)
    (hmut : MemMutRange m m' ctx.iw.stBid off (off + sz))
    (hrd : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat off) ty = some v)
    (hsame : ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ off ∨ off + sz ≤ e.1) → e.2.2.2 sf' = e.2.2.2 sf)
    (hnew : ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ off ∨ off + sz ≤ e.1) →
      e.1 = off ∧ e.2.2.1 = ty ∧ e.2.2.2 sf' = v) :
    IfStateAt ctx m' sf' :=
  h.of_mut hmeta hmut hsame (fun e he hnd => by
    obtain ⟨h1, h2, h3⟩ := hnew e he hnd
    rw [h1, h2, h3]; exact hrd)

/-- `state->mode = NAME;` for an enum constant `NAME` with value `mv`. -/
theorem vc_set_mode {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hlu_r : (mkIfRegs ctx rv).lookup name = none)
    (hlu_s : ctx.stkEnv.lookup name = none)
    (hlu_g : ctx.baseEnv.lookup name = none)
    (henum : Sem.enumConst? ctx.prog.tags name = some (mv : Int))
    (_hmv : mv < 2 ^ 31)
    (hk : ∀ s',
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 mv } sv s' →
      s'.os = s.os →
      (∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_r, vcVarCont_none]
  rw [hlu_s, hlu_g, henum]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  rw [h8]
  have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (mv : Int)).toInt =
      BitVec.ofNat 32 mv := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 (mv : Int)).toInt = BitVec.ofNat 32 mv
    rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rw [hbv]
  have hmeta := hc.base.st_meta
  obtain ⟨stblk2, hstb2, _⟩ := id hmeta
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr_mode, hrd_mode, hmut_mode⟩ :=
    writeVal_st_scalar (m := m) hmeta 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 mv)) (by rw [hsz_m]; decide)
      ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut_mode
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m ctx.iw.stBid 8 (.typedef "inflate_mode" (.int .u32))
    (.int .u32 (BitVec.ofNat 32 mv)) = some m3 at hwr_mode
  rw [hwr_mode]
  try dsimp only
  have hrd_u32 : Sem.readVal ctx.prog.tags m3 ctx.iw.stBid (Int64.ofNat 8) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 mv)) := by
    simpa [Sem.readVal, CTy.unqual] using hrd_mode
  have hsf3 : IfStateAt ctx m3 { sf with mode := BitVec.ofNat 32 mv } :=
    IfStateAt.write1 (sf' := { sf with mode := BitVec.ofNat 32 mv }) (off := 8) (sz := 4)
      hc.state_at hmeta hmut_mode hrd_u32
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc3 := hc.step_st_mut hmut_mode hsf3
  exact hk _ hc3 rfl (fun b hb => hmut_mode.2.1 b hb)

/-! ## 7. `strm->msg = (z_const char *)"..."; state->mode = BAD; break;` -/

private theorem allocAt_roExt' (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : al > 0) (hba : base.toNat % al = 0) :
    ROExt m (allocAt m bid hle sz al .ro .global base init hsz hal hba) := by
  refine ⟨by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid),
    fun b hb => allocAt_blocks_ne m bid hle sz al .ro .global base init hsz hal hba
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle)),
    fun b blk hge hs => ?_⟩
  by_cases heq : b = bid
  · subst heq; rw [allocAt_blocks_eq] at hs; injection hs with hblk; subst hblk; exact ⟨rfl, rfl⟩
  · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs

/-- `strm->msg = (z_const char *)str; state->mode = BAD; break;`.  Exports the freshness of the
literal's block (needed for the gz-side `GzStrmMsgSafe`: `msg'` is the old `msg` or a block that
did not exist at call entry). -/
theorem vc_bad_msg {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
        .breakStmt ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  try dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := allocAt_roExt' m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  try dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  obtain ⟨sblk1, hsb1, hsp1, h0, hsize, hal1⟩ := hc1.strm_bounds
  have hsz := sblk1.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ho48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt = ctx.soff.toInt + 48 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := sizeofTy_ptr _ _
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [inBounds_iff, ho48, hsz_p]; omega
  have hal48 : Mem.isAligned sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_p]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho48]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m2, hwr_msg, hrd_msg, hmut_msg⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 48 := by rw [ho48]; omega
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (by omega) (by omega) (Or.inl (by omega))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  try dsimp only
  have hlu_bad_r : (mkIfRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bad_s : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bad_g : ctx.baseEnv.lookup "BAD" = none := by
    simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
    rw [lookup_cons_ne _ (by decide)]
    exact ctx.h.base.gEnv_lookup_none "BAD" (by decide)
  have henum_bad : Sem.enumConst? ctx.prog.tags "BAD" = some ((M_BAD : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [vcStmtListGen_cons_mk]
  refine vc_set_mode hc2 hlu_bad_r hlu_bad_s hlu_bad_g henum_bad (by decide)
    (fun s3 hc3 hos3 hblk3 => ?_)
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx rv := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have hbid_m : m.blocks bid = none := m.fresh bid hle
  have hbid_in : ctx.mIn.blocks bid = none :=
    ctx.mIn.fresh bid (Nat.le_trans hc.frame.next_le hle)
  obtain ⟨stblk0, hstb0, _⟩ := hc.base.st_meta
  obtain ⟨sblk0, hsb0, _⟩ := hc.strm_bounds
  have hbid_st : bid ≠ ctx.iw.stBid := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.iw.stBid = none at hbid_m
    rw [hbid_m] at hstb0; cases hstb0
  have hbid_sb : bid ≠ ctx.sb := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.sb = none at hbid_m
    rw [hbid_m] at hsb0; cases hsb0
  have hm3_bid : m3.blocks bid = m2.blocks bid := hblk3 bid hbid_st
  have hm2_bid : m2.blocks bid = m1.blocks bid := hmut_msg.2.1 bid hbid_sb
  have hrd_msg3 : readField? ctx.prog.tags m3 ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) := by
    have hsb3 : m3.blocks ctx.sb = m2.blocks ctx.sb := hblk3 _ ctx.sb_ne_st
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb3]
    rw [show (Val.ptr ctx.sb ctx.soff) = ctx.strm from rfl, readField?_strm_eq]
    exact hrd_msg
  exact hk_brk _ bid hc3 hos3 rfl rfl hbid_m hbid_in hrd_msg3
    ⟨_, by rw [hm3_bid, hm2_bid]; exact allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl⟩

/-! ## 8. `strm->fld = x;` (building block of `RESTORE()`) -/

/-- `strm->fld = x;` for a register `x` whose value casts to `cv` at the field type, with the
field inside `[0, 56)` or `[88, 112)` of `z_stream` (all fields `RESTORE` / CHECK / the epilogue
write: `next_in`, `avail_in`, `total_in`, `next_out`, `avail_out`, `total_out`, `msg`,
`data_type`, `adler`). -/
theorem vc_strm_set {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld x : String} {foff sz al : Nat} {fty vty : CTy} {v cv : Val}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld =
      some (foff, fty))
    (hagg : isAggTy fty = false)
    (hlu_x : (mkIfRegs ctx rv).lookup x = some (v, vty))
    (hsc : isScalarPlaceTy vty = true)
    (hv_ne : v ≠ .undef)
    (hcast : ∀ (m : Mem) (K : Val → CTy → Prop), vcCast m fty v K = K cv fty)
    (hvt : ValScalarTyped fty cv) (hnc : fty.isConst = false)
    (hsz : sizeofTy ctx.prog.tags fty = sz) (hal : alignofTy ctx.prog.tags fty = al)
    (hal8 : al ∣ 8) (hal0 : 0 < al) (hoff_al : foff % al = 0)
    (hfit : foff + sz ≤ 56 ∨ (88 ≤ foff ∧ foff + sz ≤ 112))
    (hk : ∀ s', IfCore ctx rv sf sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.sb (ctx.soff.toInt.toNat + foff) (ctx.soff.toInt.toNat + foff + sz) →
      Sem.readVal ctx.prog.tags s'.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + (foff : Int))) fty = some cv →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "strm") fld) (.var x))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [hagg, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_x, vcVarCont_some]
  refine ⟨hsc, List.not_mem_nil, hv_ne, ?_⟩
  obtain ⟨sblk, hsb, hsp, h0, hsize, hal1⟩ := hc.strm_bounds
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have hfoff : foff + sz ≤ 112 := by omega
  have ho : (Int64.ofInt (ctx.soff.toInt + (foff : Int))).toInt = ctx.soff.toInt + foff :=
    int64_ofInt_toInt (by omega) (by omega)
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + (foff : Int)))
      (sizeofTy ctx.prog.tags fty) = true := by
    rw [inBounds_iff, ho, hsz]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + (foff : Int)))
      (alignofTy ctx.prog.tags fty) = true := by
    rw [hal]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    obtain ⟨q, hq⟩ := hal8
    refine ⟨⟨by omega, hal0⟩, ?_⟩
    have h1 : (sblk.baseAddr.toNat + ctx.soff.toInt.toNat) % 8 = 0 := hal1.2
    have h2 : (ctx.soff.toInt + (foff : Int)).toNat = ctx.soff.toInt.toNat + foff := by omega
    rw [h2]
    have hdvd : al ∣ sblk.baseAddr.toNat + ctx.soff.toInt.toNat :=
      Nat.dvd_trans ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero h1)
    have hdvd2 : al ∣ foff := Nat.dvd_of_mod_eq_zero hoff_al
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hdvd hdvd2)
  obtain ⟨m2, hwr, hrd, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + (foff : Int))) (ty := fty) (v := cv)
      hsb hsp hin halg hnc hvt
  have htn : (Int64.ofInt (ctx.soff.toInt + (foff : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + foff := by rw [ho]; omega
  rw [htn, hsz] at hmut
  have hc2 := hc.step_sb_mut hmut (by omega) (by omega) (by omega)
  unfold vcAssignPlaceFinish
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hcast]
  refine ⟨hvt, ?_⟩
  rw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut hrd

theorem vcCast_uInt_u32 (m : Mem) (bv : BitVec 32) (K : Val → CTy → Prop) :
    vcCast m (.typedef "uInt" (.int .u32)) (.int .u32 bv) K =
      K (.int .u32 bv) (.typedef "uInt" (.int .u32)) := by
  have hb : BitVec.ofNat IntKind.u32.bits bv.toNat = bv := by
    change BitVec.ofNat 32 bv.toNat = bv; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold vcCast vcPureCast?
  simp [CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed,
    BitVec.ofInt_natCast]
  have key : ∀ b1 b2 : BitVec 32, b1 = b2 →
      (K (.int .u32 b1) (.typedef "uInt" (.int .u32)) ↔ K (.int .u32 b2) (.typedef "uInt" (.int .u32))) := by
    intro b1 b2 h; rw [h]
  exact key _ _ hb

/-- `strm->fld = x;` for a `uInt` field in `[0, 56)` and a `u32` register holding `n`
(`RESTORE`'s `avail_out = left`, `avail_in = have`). -/
theorem vc_strm_set_u32 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld x : String} {foff n : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld =
      some (foff, .typedef "uInt" (.int .u32)))
    (hlu_x : (mkIfRegs ctx rv).lookup x = some (.int .u32 (BitVec.ofNat 32 n), .int .u32))
    (hoff_al : foff % 4 = 0) (hfit : foff + 4 ≤ 56)
    (hk : ∀ s', IfCore ctx rv sf sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.sb (ctx.soff.toInt.toNat + foff) (ctx.soff.toInt.toNat + foff + 4) →
      Sem.readVal ctx.prog.tags s'.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + (foff : Int)))
        (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 n)) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "strm") fld) (.var x))) :=
  vc_strm_set hc hfl rfl hlu_x rfl Val.noConfusion
    (fun m K => vcCast_uInt_u32 m _ K) ⟨_, rfl⟩ rfl
    (by rw [← sizeofTy_unqual]; exact sizeofTy_int _ _)
    (by rw [← alignofTy_unqual]; exact alignofTy_int _ _)
    ⟨2, rfl⟩ (by decide) hoff_al (Or.inl hfit) hk

/-- `strm->avail_out = left;` (first `uInt` store of `RESTORE()`). -/
theorem vc_restore_avail_out {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx rv sf sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.sb (ctx.soff.toInt.toNat + 32) (ctx.soff.toInt.toNat + 32 + 4) →
      readNatField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "avail_out" = some rv.left →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "strm") "avail_out") (.var "left"))) := by
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  refine vc_strm_set_u32 (n := rv.left) hc hfl rfl (by decide) (by decide)
    (fun s' hc' hr hs ho hmut hrd => hk s' hc' hr hs ho hmut ?_)
  unfold readNatField?
  rw [readField?_strm_eq]
  have hrd' : Sem.readVal ctx.prog.tags s'.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 rv.left)) := hrd
  simp only [hrd', bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
  show (BitVec.ofNat 32 rv.left).toNat = rv.left
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.left_lt]

/-- Pointer-to-pointer casts are the identity on `NULL` and on block pointers. -/
theorem vcCast_ptrTy_id (m : Mem) (t : CTy) (v : Val) (hv : v = .null ∨ ∃ b o, v = .ptr b o)
    (K : Val → CTy → Prop) : vcCast m (.ptr t) v K = K v (.ptr t) := by
  rcases hv with rfl | ⟨b, o, rfl⟩
  · rw [vcCast_null]; rfl
  · rw [vcCast_ptr]; rfl

/-- `strm->fld = x;` for a pointer field in `[0, 56)` (`RESTORE`'s `next_out = put`,
`next_in = next`). -/
theorem vc_strm_set_ptr {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld x : String} {foff : Nat} {t vty : CTy} {v : Val}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld =
      some (foff, .ptr t))
    (hlu_x : (mkIfRegs ctx rv).lookup x = some (v, vty))
    (hsc : isScalarPlaceTy vty = true)
    (hv : v = .null ∨ ∃ b o, v = .ptr b o)
    (hoff_al : foff % 8 = 0) (hfit : foff + 8 ≤ 56)
    (hk : ∀ s', IfCore ctx rv sf sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.sb (ctx.soff.toInt.toNat + foff) (ctx.soff.toInt.toNat + foff + 8) →
      Sem.readVal ctx.prog.tags s'.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + (foff : Int)))
        (.ptr t) = some v →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "strm") fld) (.var x))) :=
  vc_strm_set hc hfl rfl hlu_x hsc (by rcases hv with rfl | ⟨_, _, rfl⟩ <;> exact Val.noConfusion)
    (fun m K => vcCast_ptrTy_id m t v hv K)
    (by rcases hv with rfl | ⟨_, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨_, _, rfl⟩)
    rfl (sizeofTy_ptr _ _) (by unfold alignofTy alignofAux; rfl)
    ⟨1, rfl⟩ (by decide) hoff_al (Or.inl hfit) hk

/-! ## 9. `state->fld = x;` (`RESTORE`'s `state->hold = hold; state->bits = bits;`) -/

/-- `state->fld = x;` for a register `x` whose value casts to `cv` at the field type; the
flat table is updated by the caller-supplied `sf'` (`hsame`/`hnew` as in `IfStateAt.write1`). -/
theorem vc_st_set {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf sf' : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld x : String} {foff sz al : Nat} {fty vty : CTy} {v cv : Val}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (foff, fty))
    (hagg : isAggTy fty = false)
    (hlu_x : (mkIfRegs ctx rv).lookup x = some (v, vty))
    (hsc : isScalarPlaceTy vty = true)
    (hv_ne : v ≠ .undef)
    (hcast : ∀ (m : Mem) (K : Val → CTy → Prop), vcCast m fty v K = K cv fty)
    (hvt : ValScalarTyped fty cv) (hnc : fty.isConst = false)
    (hsz : sizeofTy ctx.prog.tags fty = sz) (hal : alignofTy ctx.prog.tags fty = al)
    (hal8 : al ∣ 8) (hoff_al : foff % al = 0) (hfit : foff + sz ≤ 8328)
    (hsame : ∀ e ∈ ifFieldTable, (e.1 + e.2.1 ≤ foff ∨ foff + sz ≤ e.1) → e.2.2.2 sf' = e.2.2.2 sf)
    (hnew : ∀ e ∈ ifFieldTable, ¬ (e.1 + e.2.1 ≤ foff ∨ foff + sz ≤ e.1) →
      e.1 = foff ∧ e.2.2.1 = fty ∧ e.2.2.2 sf' = cv)
    (hk : ∀ s', IfCore ctx rv sf' sv s' → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s'.os = s.os → MemMutRange s.mem s'.mem ctx.iw.stBid foff (foff + sz) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") fld) (.var x))) := by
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
  simp only [hagg, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_x, vcVarCont_some]
  refine ⟨hsc, List.not_mem_nil, hv_ne, ?_⟩
  have hmeta := hc.base.st_meta
  obtain ⟨stblk, hstb, _⟩ := id hmeta
  have h0 : Int64.ofInt ((0 : Int64).toInt + (foff : Int)) = Int64.ofNat foff := by
    have : (0 : Int64).toInt = 0 := rfl
    rw [this, Int.zero_add]; rfl
  rw [h0]
  obtain ⟨m2, hwr, hrd, hmut⟩ := writeVal_st_scalar (m := m) hmeta foff fty cv
    (by rw [hsz]; exact hfit) (by rw [hal]; exact hal8) (by rw [hal]; exact hoff_al) hnc hvt
  rw [hsz] at hmut
  have hsa := IfStateAt.write1 (sf' := sf') (off := foff) (sz := sz)
    hc.state_at hmeta hmut hrd hsame hnew
  have hc2 := hc.step_st_mut hmut hsa
  unfold vcAssignPlaceFinish
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hcast]
  refine ⟨hvt, ?_⟩
  rw [hwr]
  try dsimp only
  exact hk _ hc2 rfl rfl rfl hmut

/-! ## 10. `RESTORE()` -/

/-- A `readVal` inside the stream cell survives a disjoint write of the stream cell. -/
theorem IfCore.strm_rd_pres {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {lo hi foff : Nat} {ty : CTy} {v : Val}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ctx.sb lo hi)
    (hfit : foff + sizeofTy ctx.prog.tags ty ≤ 112)
    (hd : hi ≤ ctx.soff.toInt.toNat + foff ∨ ctx.soff.toInt.toNat + foff + sizeofTy ctx.prog.tags ty ≤ lo)
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.sb (Int64.ofInt (ctx.soff.toInt + (foff : Int))) ty = some v) :
    Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + (foff : Int))) ty = some v := by
  obtain ⟨sblk, hsb, _, h0, hsize, _⟩ := hc.strm_bounds
  have hsz := sblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ht : (Int64.ofInt (ctx.soff.toInt + (foff : Int))).toInt = ctx.soff.toInt + foff :=
    int64_ofInt_toInt (by omega) (by omega)
  rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hsb (by rw [ht]; omega)
    (by rw [ht]; omega) (by rw [ht]; omega)]
  exact hrd

/-- What `RESTORE()` leaves in the stream cell. -/
def IfRestored (ctx : IfCtx) (rv : IfRegs) (m : Mem) : Prop :=
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
    (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put ∧
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
    (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 rv.left)) ∧
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((0 : Nat) : Int)))
    (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some rv.next ∧
  Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
    (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 rv.have_))

/-- Flat state after `RESTORE()`. -/
def restoreFields (rv : IfRegs) (sf : IfFields) : IfFields :=
  { sf with shold := BitVec.ofNat 64 rv.hold, sbits := BitVec.ofNat 32 rv.bits }

/-- `RESTORE()` (`do { strm->next_out = put; strm->avail_out = left; strm->next_in = next;
strm->avail_in = have; state->hold = hold; state->bits = bits; } while (0);`). -/
theorem vc_restore {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hput : rv.put = .null ∨ ∃ b o, rv.put = .ptr b o)
    (hnext : rv.next = .null ∨ ∃ b o, rv.next = .ptr b o)
    (hk : ∀ s', IfCore ctx rv (restoreFields rv sf) sv s' → s'.regs = mkIfRegs ctx rv →
      s'.stack = ctx.stkEnv → s'.os = s.os → IfRestored ctx rv s'.mem →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .eq (.arrow (.var "strm") "next_out") (.var "put")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.var "left")),
          .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
          .expr (.assign .eq (.arrow (.var "state") "hold") (.var "hold")),
          .expr (.assign .eq (.arrow (.var "state") "bits") (.var "bits")) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hzs := zStreamLayoutOK_of_init ctx.h
  have hfl_no : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hfl_ao : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  have hfl_ni : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  have his := inflateStateLayoutOK_of_init ctx.h
  have hfl_ho : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  have hfl_bi : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have h4u : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  -- next_out = put
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_ptr hc hfl_no rfl rfl hput (by decide) (by decide)
    (fun s1 hc1 hr1 hs1 ho1 hmut1 hrd1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  simp only at hr1 hs1 ho1; subst hr1 hs1 ho1
  try dsimp only
  -- avail_out = left
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_u32 (n := rv.left) hc1 hfl_ao rfl (by decide) (by decide)
    (fun s2 hc2 hr2 hs2 ho2 hmut2 hrd2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  simp only at hr2 hs2 ho2; subst hr2 hs2 ho2
  try dsimp only
  -- next_in = next
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_ptr hc2 hfl_ni rfl rfl hnext (by decide) (by decide)
    (fun s3 hc3 hr3 hs3 ho3 hmut3 hrd3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  simp only at hr3 hs3 ho3; subst hr3 hs3 ho3
  try dsimp only
  -- avail_in = have
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_u32 (n := rv.have_) hc3 hfl_ai rfl (by decide) (by decide)
    (fun s4 hc4 hr4 hs4 ho4 hmut4 hrd4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  simp only at hr4 hs4 ho4; subst hr4 hs4 ho4
  try dsimp only
  -- state->hold = hold
  rw [vcStmtListGen_cons_mk]
  refine vc_st_set (sf' := { sf with shold := BitVec.ofNat 64 rv.hold }) hc4 hfl_ho rfl rfl rfl
    Val.noConfusion (fun m K => Zlib.Proof.Infback.vcCast_u64_id _) ⟨_, rfl⟩ rfl
    (sizeofTy_int _ _) (alignofTy_int _ _) ⟨1, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s5 hc5 hr5 hs5 ho5 hmut5 => ?_)
  rcases s5 with ⟨r5, st5, m5, os5⟩
  simp only at hr5 hs5 ho5; subst hr5 hs5 ho5
  try dsimp only
  -- state->bits = bits
  rw [vcStmtListGen_singleton_mk]
  refine vc_st_set (sf' := restoreFields rv sf) hc5 hfl_bi rfl rfl rfl
    Val.noConfusion (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl
    (sizeofTy_int _ _) (alignofTy_int _ _) ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s6 hc6 hr6 hs6 ho6 hmut6 => ?_)
  rcases s6 with ⟨r6, st6, m6, os6⟩
  simp only at hr6 hs6 ho6; subst hr6 hs6 ho6
  refine ⟨rfl, rfl, hk _ hc6 rfl rfl rfl ?_⟩
  -- readbacks: strm cell untouched by the two state writes
  have hsb56 : m6.blocks ctx.sb = m4.blocks ctx.sb :=
    (hmut6.2.1 _ ctx.sb_ne_st).trans (hmut5.2.1 _ ctx.sb_ne_st)
  have rw6 := fun off ty => readVal_eq_of_blocks_eq ctx.prog.tags hsb56 off ty
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rw6]
    refine hc3.strm_rd_pres hmut4 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    refine hc2.strm_rd_pres hmut3 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    refine hc1.strm_rd_pres hmut2 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    exact hrd1
  · rw [rw6]
    refine hc3.strm_rd_pres hmut4 (by rw [h4u]; decide) (by rw [h4u]; omega) ?_
    refine hc2.strm_rd_pres hmut3 (by rw [h4u]; decide) (by rw [h4u]; omega) ?_
    exact hrd2
  · rw [rw6]
    refine hc3.strm_rd_pres hmut4 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    exact hrd3
  · rw [rw6]; exact hrd4

/-! ## 11. `x = strm->fld;` / `x = state->fld;` (building blocks of `LOAD()`) -/

theorem vcBindVal_self {v : Val} {K : Val → Prop} (h : K v) : vcBindVal v K := by
  cases v with
  | «int» k bv => exact fun _ heq => heq ▸ h
  | ptr b o => exact fun _ heq => heq ▸ h
  | _ => exact h

/-- `x = base->fld;` for a register file `r` (no `IfCore` needed: usable at entry and after
`inflate_fast`), where `base` is a register holding `.ptr b boff` of pointer-to-struct type. -/
theorem vc_reg_load_field {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {k : ContPost}
    {x base : String} {fld : String} {b : BlockId} {boff : Int64} {bty sty : CTy}
    {foff : Nat} {fty lty : CTy} {old v : Val}
    (hlu_b : r.lookup base = some (.ptr b boff, bty))
    (hbty : bty.decay.unqual = .ptr sty) (hsc_b : isScalarPlaceTy bty = true)
    (hlu_x : r.lookup x = some (old, lty))
    (hfl : fieldLayout? ctx.prog.tags sty fld = some (foff, fty))
    (hnarr : ∀ a n, fty.unqual ≠ .array a n)
    (hnagg : isNonAggRvalTy fty = true)
    (hblk : ∃ blk, m.blocks b = some blk)
    (hrd : Sem.readVal ctx.prog.tags m b (Int64.ofInt (boff.toInt + (foff : Int))) fty = some v)
    (hcast : ∀ (m : Mem) (K : Val → CTy → Prop), vcCast m lty v K = K v lty)
    (hvt : ValScalarTyped lty v) (hnc : lty.isConst = false)
    (hk : k.normal { regs := r.set x v lty, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var x) (.arrow (.var base) fld))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_x, vcDiscardAssignVarCont_some,
    vcExprR_arrow_mk, vcExprR_var_mk, hlu_b, vcVarCont_some]
  refine ⟨hsc_b, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [hbty]
  try dsimp only
  rw [hfl]
  try dsimp only
  unfold vcReadHeapPlace
  split
  · rename_i heq; exact absurd heq (hnarr _ _)
  refine ⟨hnagg, hblk, (fun _ hp => by cases hp), ?_⟩
  rw [hrd]
  try dsimp only
  refine ⟨List.not_mem_nil, hnc, ?_⟩
  rw [hlu_x, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [hcast]
  exact ⟨hvt, vcBindVal_self hk⟩

/-- Registers after `LOAD()`. -/
def loadRegs (rv : IfRegs) (vput : Val) (nl : Nat) (vnext : Val) (nh nho nbi : Nat) : IfRegs :=
  { rv with put := vput, left := nl, next := vnext, have_ := nh, hold := nho, bits := nbi }

/-- `LOAD()` (`do { put = strm->next_out; left = strm->avail_out; next = strm->next_in;
have = strm->avail_in; hold = state->hold; bits = state->bits; } while (0);`) from any register
values `rv`; the loaded values are given by the field reads. -/
theorem vc_load {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    {vput vnext : Val} {nl nh nho nbi : Nat}
    (hsb : ∃ blk, m.blocks ctx.sb = some blk)
    (hst : ∃ blk, m.blocks ctx.iw.stBid = some blk)
    (hno : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some vput)
    (hao : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 nl)))
    (hni : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((0 : Nat) : Int)))
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some vnext)
    (hai : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 nh)))
    (hho : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 nho)))
    (hbi : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 nbi)))
    (hvput : vput = .null ∨ ∃ b o, vput = .ptr b o)
    (hvnext : vnext = .null ∨ ∃ b o, vnext = .ptr b o)
    (hk : k.normal
      ⟨mkIfRegs ctx (loadRegs rv vput nl vnext nh nho nbi), stk, m, os⟩) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIfRegs ctx rv, stack := stk, mem := m, os := os }
      (.doWhileLoop
        (.block [
          .expr (.assign .eq (.var "put") (.arrow (.var "strm") "next_out")),
          .expr (.assign .eq (.var "left") (.arrow (.var "strm") "avail_out")),
          .expr (.assign .eq (.var "next") (.arrow (.var "strm") "next_in")),
          .expr (.assign .eq (.var "have") (.arrow (.var "strm") "avail_in")),
          .expr (.assign .eq (.var "hold") (.arrow (.var "state") "hold")),
          .expr (.assign .eq (.var "bits") (.arrow (.var "state") "bits")) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  have hzs := zStreamLayoutOK_of_init ctx.h
  have hfl_no : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hfl_ao : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  have hfl_ni : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  have his := inflateStateLayoutOK_of_init ctx.h
  have hfl_ho : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  have hfl_bi : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  have hho' : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((96 : Nat) : Int)))
      (.int .u64) = some (.int .u64 (BitVec.ofNat 64 nho)) := hho
  have hbi' : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((104 : Nat) : Int)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 nbi)) := hbi
  have hvtp : ∀ v : Val, (v = .null ∨ ∃ b o, v = .ptr b o) → ValScalarTyped (.ptr (.int .u8)) v := by
    intro v hv; rcases hv with rfl | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  have hvtc : ∀ v : Val, (v = .null ∨ ∃ b o, v = .ptr b o) → ValScalarTyped u8ConstPtrTy v := by
    intro v hv; rcases hv with rfl | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_no (by intro a n h; cases h) rfl hsb hno
    (fun m K => vcCast_ptrTy_id m _ vput hvput K) (hvtp _ hvput) rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ao (by intro a n h; cases h) rfl hsb hao
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ni (by intro a n h; cases h) rfl hsb hni
    (fun m K => vcCast_ptrTy_id m _ vnext hvnext K) (hvtc _ hvnext) rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ai (by intro a n h; cases h) rfl hsb hai
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_ho (by intro a n h; cases h) rfl hst hho'
    (fun m K => Zlib.Proof.Infback.vcCast_u64_id _) ⟨_, rfl⟩ rfl ?_
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  refine vc_reg_load_field (ctx := ctx) rfl rfl rfl rfl hfl_bi (by intro a n h; cases h) rfl hst hbi'
    (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl ?_
  exact ⟨rfl, rfl, hk⟩

/-! ## 12. `ret = e; goto inf_leave;` (DONE / BAD) -/

theorem vcCast_i32_id (m : Mem) (r : BitVec 32) (K : Val → CTy → Prop) :
    vcCast m (.int .i32) (.int .i32 r) K = K (.int .i32 r) (.int .i32) := by
  have hb : BitVec.ofInt IntKind.i32.bits r.toInt = r := BitVec.ofInt_toInt
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast,
    valIntNum, IntKind.signed]
  have key : ∀ b1 b2 : BitVec 32, b1 = b2 →
      K (.int .i32 b1) (.int .i32) = K (.int .i32 b2) (.int .i32) := by
    intro b1 b2 h; rw [h]
  exact key _ _ hb

/-- `ret = e; goto inf_leave;` for a side-effect-free `e` evaluating to `.int .i32 r`. -/
theorem vc_ret_goto {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {r : BitVec 32}
    (hc : IfCore ctx rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .i32 r) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s', IfCore ctx { rv with ret := .int .i32 r } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.var "ret") e), .gotoStmt "inf_leave" ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  rw [hlu, vcDiscardAssignVarCont_some]
  refine he _ ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [vcCast_i32_id]
  refine ⟨⟨_, rfl⟩, vcBindVal_self ?_⟩
  have hset : (mkIfRegs ctx rv).set "ret" (.int .i32 r) (.int .i32) =
      mkIfRegs ctx { rv with ret := .int .i32 r } := rfl
  try dsimp only
  rw [hset, vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
  have hc' := hc.with_regs { rv with ret := .int .i32 r } (Or.inl ⟨_, rfl⟩) hc.len_ty hc.from_ty
    hc.copy_ty hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  exact hk _ hc' rfl rfl

end Zlib.Proof.InflateMain
