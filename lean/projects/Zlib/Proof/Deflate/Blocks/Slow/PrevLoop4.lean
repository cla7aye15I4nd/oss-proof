import Zlib.Proof.Deflate.Blocks.Slow.PrevLoop3
import Zlib.Proof.Deflate.Blocks.Fast.InsLoop

/-!
# `deflate_slow` prev-match arm: insert-loop building blocks (`Zlib.Proof.DeflateBlocksSlowPrevLoop4`)

The slow `max_insert` loop is
`do { if (++s->strstart <= max_insert) INSERT_STRING(s, s->strstart, hash_head); } while (--s->prev_length != 0);`
(`dbH3_loopStmt_shape`). This leaf proves its statement-level pieces: the `++s->strstart` R-value
(`dbH3_vcR_preInc_u32`), the guard (`dbH3_guard_vc`) and the loop condition on `prev_length` (`dbH3_cond_vc`).
The do-while assembly against `dbH2_insInv` (entry hash state via `dbD4_P_init` + frames, per-iteration
`dbD4_step_P` resp. bound monotonicity on the no-insert branch, window-byte bounds) is NOT done here.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The slow insert-loop body `{ if (++strstart <= max_insert) { INSERT_STRING } }`. -/
def dbH3_body : AnnStmt :=
  .block [.ifStmt (.binary .le (.incDec .preInc ((CExpr.var "s").arrow "strstart")) (.var "max_insert"))
    (.block [.expr fastInsExpr]) none]

/-- The loop condition `--s->prev_length != 0`. -/
def dbH3_cond : CExpr := .binary .ne (.incDec .preDec ((CExpr.var "s").arrow "prev_length")) (.lit 0)

theorem dbH3_loopStmt_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbG4_loopStmt prog gEnv m0 os0 insInv insMeas = .doWhileLoop dbH3_body dbH3_cond insInv insMeas := rfl

/-- `++s->fld` in R-position on a `uInt` state field (result: the incremented value). -/
theorem dbH3_vcR_preInc_u32
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {oldV : BitVec IntKind.u32.bits} {fld : String} {off : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 oldV))
    (hlt : oldV.toNat + 1 < 2 ^ 32)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits (oldV.toNat + 1))) →
      K (.int .u32 (BitVec.ofNat IntKind.u32.bits (oldV.toNat + 1))) (.typedef "uInt" (.int .u32))
        { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprR prog cfg contracts baseEnv s [] [] (.incDec .preInc (.arrow (.var "s") fld)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_incDec_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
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
  have hadd : oldV + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (oldV.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := rfl
    have h2 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
    have : oldV.toNat + 1 < 4294967296 := hlt
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, h2]
    try omega
  rw [hid, hadd]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (BitVec.ofNat IntKind.u32.bits (oldV.toNat + 1)) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1

/-- The guard `++s->strstart <= max_insert` (`max_insert` a `uInt` register). -/
theorem dbH3_guard_vc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {c : Nat} {MI : BitVec 32}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "strstart" =
      some (172, .typedef "uInt" (.int .u32)))
    (hmi : s.regs.lookup "max_insert" = some (.int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c)))
    (hc32 : c + 1 < 2 ^ 32)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 172) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 (c + 1))) →
      ∀ t, K (.int .i32 (if c + 1 ≤ MI.toNat then 1 else 0)) t { s with mem := m' } [] [(stBid, Int64.ofNat 172, 4)]) :
    vcExprR prog cfg contracts baseEnv s [] []
      (.binary .le (.incDec .preInc ((CExpr.var "s").arrow "strstart")) (.var "max_insert")) K := by
  have hct : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine dbH3_vcR_preInc_u32 hlook hfl (by decide) (by decide) hsb hsrw hssz hsba hrd (by erw [hct]; omega)
    (fun m' hbm hrd' => ?_)
  erw [hct] at hrd' ⊢
  dsimp only
  rw [vcExprR_var_mk, hmi, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  have e : valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits (c + 1)) = ((c + 1 : Nat) : Int) := by
    show ((BitVec.ofNat 32 (c + 1)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eM : valIntNum IntKind.u32 MI = (MI.toNat : Int) := rfl
  rw [e, eM]
  have e2 : ∀ x : Nat, x < 2 ^ 32 → valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (x : Int)) = (x : Int) := by
    intro x hx
    show ((BitVec.ofInt 32 (x : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [e2 (c + 1) (by omega), e2 MI.toNat MI.isLt]
  have hk' := hk m' hbm hrd' (CTy.int IntKind.i32)
  by_cases hle : c + 1 ≤ MI.toNat
  · have hc : Sem.cmpOrd .le ((c + 1 : Nat) : Int) (MI.toNat : Int) = true := by
      simp [Sem.cmpOrd]; omega
    simp only [hle, ↓reduceIte] at hk'
    rw [hc]; simpa using hk'
  · have hc : Sem.cmpOrd .le ((c + 1 : Nat) : Int) (MI.toNat : Int) = false := by
      simp [Sem.cmpOrd]; omega
    simp only [hle, ↓reduceIte] at hk'
    rw [hc]; simpa using hk'

/-- The loop condition `--s->prev_length != 0`. -/
theorem dbH3_cond_vc
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {j : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) "prev_length" =
      some (184, .typedef "uInt" (.int .u32)))
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hrd : Sem.readVal prog.tags s.mem stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 j)))
    (hj1 : 1 ≤ j) (hj32 : j < 2 ^ 32)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 184) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 (j - 1))) →
      ∀ t, K (.int .i32 (if (j - 1 ≠ 0) then 1 else 0)) t { s with mem := m' } [] [(stBid, Int64.ofNat 184, 4)]) :
    vcExprR prog cfg contracts baseEnv s [] [] dbH3_cond K := by
  have hjt : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32]
  unfold dbH3_cond
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprR_binary_mk]
  refine dbP3_vcR_preDec_u32 hlook hfl (by decide) (by decide) hsb hsrw hssz hsba hrd (by erw [hjt]; omega)
    (fun m' hbm hrd' => ?_)
  erw [hjt] at hrd' ⊢
  dsimp only
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  have e : valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits (j - 1)) = ((j - 1 : Nat) : Int) := by
    show ((BitVec.ofNat 32 (j - 1)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e0 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
    decide
  rw [e, e0]
  have e2 : valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits ((j - 1 : Nat) : Int)) = ((j - 1 : Nat) : Int) := by
    show ((BitVec.ofInt 32 ((j - 1 : Nat) : Int)).toNat : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  try rw [e2]
  have hk' := hk m' hbm hrd' (CTy.int IntKind.i32)
  by_cases hz : j - 1 = 0
  · have hc : Sem.cmpOrd .ne ((j - 1 : Nat) : Int) 0 = false := by simp [Sem.cmpOrd, hz]
    simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte] at hk'
    rw [hc]; simpa using hk'
  · have hc : Sem.cmpOrd .ne ((j - 1 : Nat) : Int) 0 = true := by simp [Sem.cmpOrd]; omega
    simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte] at hk'
    rw [hc]; simpa using hk'

end Zlib.Proof
