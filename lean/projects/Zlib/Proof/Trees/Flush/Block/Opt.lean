import Zlib.Proof.Trees.Flush.Block.Final

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem tfbPosTail_eq : tfbPosTail =
    [.expr (.assign .eq (.var "opt_lenb") (.binary .shr
        (.paren (.binary .add (.binary .add (.arrow (.var "s") "opt_len") (.lit 3)) (.lit 7))) (.lit 3))),
     .expr (.assign .eq (.var "static_lenb") (.binary .shr
        (.paren (.binary .add (.binary .add (.arrow (.var "s") "static_len") (.lit 3)) (.lit 7))) (.lit 3))),
     .ifStmt (.logOr (.binary .le (.var "static_lenb") (.var "opt_lenb"))
        (.binary .eq (.arrow (.var "s") "strategy") (.lit 4)))
      (.expr (.assign .eq (.var "opt_lenb") (.var "static_lenb"))) none] := rfl

/-- `(x + 3 + 7) >> 3` as computed by the VC. -/
def tfbLenb (x : BV64) : BV64 :=
  (x + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 3).toInt +
    BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 7).toInt) >>>
    (BitVec.ofInt IntKind.i32.bits 3).toInt.toNat

def tfbRegsMin (st : BlockId) (bufPtr : Val) (storedLen : BV64) (last bv : BV32) (olb slb : BV64) : RegEnv :=
  ("max_blindex", .int .i32 bv, .int .i32) ::
  ("static_lenb", .int .u64 slb, .typedef "ulg" (.int .u64)) ::
  ("opt_lenb", .int .u64 olb, .typedef "ulg" (.int .u64)) ::
  tfbParamRegs st bufPtr storedLen last

theorem tfb_u64_id (x : BitVec IntKind.u64.bits) : BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x) = x := by
  have hx : ∀ y : BitVec 64, BitVec.ofInt 64 (y.toNat : Int) = y := fun y => by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hx x

theorem tfb_tail3_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m4 : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last bv : BV32}
    {ol sl : BV64} {stg : BV32}
    (hol : readField? prog.tags m4 (.ptr st 0) "internal_state" "opt_len" = some (.int .u64 ol))
    (hsl : readField? prog.tags m4 (.ptr st 0) "internal_state" "static_len" = some (.int .u64 sl))
    (hstg : readField? prog.tags m4 (.ptr st 0) "internal_state" "strategy" = some (.int .i32 stg))
    (hk : ∀ olb : BV64, (olb = tfbLenb sl ∨ olb = tfbLenb ol) →
      ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4 → olb = tfbLenb sl) →
      (¬((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) → olb = tfbLenb ol) →
      J { regs := tfbRegsMin st bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }) :
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbBlkK J) { regs := tfbRegsBl st bufPtr storedLen last bv, stack := [], mem := m4, os := os } tfbPosTail := by
  rw [tfbPosTail_eq, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [tfbRegsBl, tfbParamRegs]
  vc_steps
  refine vcExprR_arrow_readField?_schema (x := "s") (b := st) (off := 0)
    (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
    rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) hol ?_
  vc_steps
  refine ⟨by decide, ⟨_, rfl⟩, ?_⟩
  refine vcExprR_arrow_readField?_schema (x := "s") (b := st) (off := 0)
    (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
    rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) hsl ?_
  vc_steps
  refine ⟨by decide, ⟨_, rfl⟩, ?_⟩
  vc_steps
  have hfin : ∀ olb : BV64, (olb = tfbLenb sl ∨ olb = tfbLenb ol) →
      ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4 → olb = tfbLenb sl) →
      (¬((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) → olb = tfbLenb ol) →
      (tfbBlkK J).normal { regs := tfbRegsMin st bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os } := by
    intro olb h1 h2 h3
    have := hk olb h1 h2 h3
    simpa [tfbBlkK, SymState.exitBlock, tfbRegsMin, tfbParamRegs] using this
  refine ⟨fun hc => ⟨fun _ => ?_, fun hh => absurd (by decide) hh⟩, fun hc => ?_⟩
  · split at hc
    · rename_i hd
      have hle : (tfbLenb sl).toNat ≤ (tfbLenb ol).toNat := Int.ofNat_le.mp (of_decide_eq_true hd)
      rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩; dsimp only [Sem.assignOpToBin?]
      refine TreesBuild.vcCast_int_pure (k2 := .u64) rfl ⟨⟨_, rfl⟩, fun _ hv => ?_⟩
      subst hv
      have hf := hfin (tfbLenb sl) (Or.inl rfl) (fun _ => rfl) (fun hn => absurd (Or.inl hle) hn)
      simp only [RegEnv.set, tfbRegsMin, tfbParamRegs, tfb_u64_id, tfbLenb, beq_iff_eq, String.reduceEq,
        ↓reduceIte] at hf ⊢
      exact hf
    · exact absurd rfl hc
  · split at hc
    · exact absurd (by decide) hc
    · rename_i hd
      have hnle : ¬ (tfbLenb sl).toNat ≤ (tfbLenb ol).toNat := fun hle => hd (decide_eq_true (Int.ofNat_le.mpr hle))
      refine vcExprR_arrow_readField?_schema (x := "s") (b := st) (off := 0)
        (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
        rfl (by decide) (by decide) rfl rfl rfl (by zlib_schema_field_tac) (by decide) hstg ?_
      vc_steps
      refine ⟨fun hc2 => ⟨fun _ => ?_, fun hh => absurd (by decide) hh⟩, fun hc2 => ?_⟩
      · split at hc2
        · rename_i hd2
          have hs4 : stg.toInt = 4 := by
            have h' := beq_iff_eq.mp (of_decide_eq_true hd2)
            exact h'.trans rfl
          rw [vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩; dsimp only [Sem.assignOpToBin?]
          refine TreesBuild.vcCast_int_pure (k2 := .u64) rfl ⟨⟨_, rfl⟩, fun _ hv => ?_⟩
          subst hv
          have hf := hfin (tfbLenb sl) (Or.inl rfl) (fun _ => rfl) (fun hn => absurd (Or.inr hs4) hn)
          simp only [RegEnv.set, tfbRegsMin, tfbParamRegs, tfb_u64_id, tfbLenb, beq_iff_eq, String.reduceEq,
            ↓reduceIte] at hf ⊢
          exact hf
        · exact absurd rfl hc2
      · split at hc2
        · exact absurd (by decide) hc2
        · rename_i hd2
          have hs4 : ¬ stg.toInt = 4 := fun he => hd2 (decide_eq_true (beq_iff_eq.mpr (he.trans rfl)))
          have hf := hfin (tfbLenb ol) (Or.inr rfl)
            (fun hc3 => absurd hc3 (fun hh => hh.elim hnle hs4)) (fun _ => rfl)
          exact ⟨fun hh => absurd rfl hh, fun _ => hf⟩

end Zlib.Proof.TreesFlushBlock
