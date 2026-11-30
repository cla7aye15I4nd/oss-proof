import Zlib.Proof.Trees.Flush.Block.TopStatic

/-!
# `_tr_flush_block`, `level > 0`: dynamic-arm statements (`Zlib.Proof.TreesFlushBlockDyn`)
-/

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

def tfbSendD : AnnStmt :=
  match tfbDyn4 with
  | .block (x :: _) => x
  | _ => .nop

def tfbSAT : AnnStmt :=
  match tfbDyn4 with
  | .block [_, y, _] => y
  | _ => .nop

def tfbCallD : AnnStmt :=
  match tfbDyn4 with
  | .block [_, _, z] => z
  | _ => .nop

theorem tfbDyn4_eq : tfbDyn4 = .block [tfbSendD, tfbSAT, tfbCallD] := rfl

theorem tfbSAT_eq : tfbSAT =
    .expr (.call (.var "send_all_trees") [.var "s",
      .binary .add (.member (.arrow (.var "s") "l_desc") "max_code") (.lit 1 .i32 .none .dec none),
      .binary .add (.member (.arrow (.var "s") "d_desc") "max_code") (.lit 1 .i32 .none .dec none),
      .binary .add (.var "max_blindex") (.lit 1 .i32 .none .dec none)]) := rfl

theorem tfbCallD_eq : tfbCallD =
    .expr (.call (.var "compress_block") [.var "s", .cast (.ptr ctDataConstTy) (.arrow (.var "s") "dyn_ltree"),
      .cast (.ptr ctDataConstTy) (.arrow (.var "s") "dyn_dtree")]) := rfl

/-- `send_bits(s, (DYN_TREES << 1) + last, 3)` followed by `send_all_trees` and `compress_block`. -/
theorem tfb_dyn_send {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m4 : Mem} {os : OSState} {st pbuf : BlockId} {bufPtr : Val} {storedLen : BV64} {last bvx : BV32}
    {olb slb : BV64} {pbsz pend : Nat} {biBuf : BV16} {bv : Nat}
    (hlast : last.toInt = 0 ∨ last.toInt = 1)
    (sh0 : BitStreamHeap prog.tags m4 os m4 os st pbuf pbsz pend pend biBuf bv [])
    (hcap : 16 - 3 < bv → pend + 2 ≤ pbsz)
    (hcall : ∀ m5 biBuf5, BitStreamHeap prog.tags m4 os m5 os st pbuf pbsz pend
        (if 16 - 3 < bv then pend + 2 else pend) biBuf5
        (if 16 - 3 < bv then bv + 3 - 16 else bv + 3) ["bi_valid", "bi_buf", "pending"] →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (fun s => s.regs = tfbRegsMin st bufPtr storedLen last bvx olb slb ∧ s.stack = [] ∧
          vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
            (kJ (fun s' => J (s'.exitBlock 7 0))) s tfbCallD))
        { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m5, os := os }
        tfbSAT) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m4, os := os }
      tfbDyn4 := by
  rw [tfbDyn4_eq, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  dsimp only [tfbRegsMin, tfbParamRegs] at hcall ⊢
  refine sh0.vc_send_bits (sVar := "s") rfl (by decide) (by decide) rfl rfl (lenVal := 3) (by decide) (by decide)
    hcap
    (by rw [vcExprR_lit_mk]; exact ⟨rfl, .i32, _, rfl, rfl⟩)
    (by
      rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.i32.promote = .i32 from rfl]
      dsimp only [valIntNum]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
      rw [vcExprR_var_mk]; simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
      rw [show IntKind.usualArith .i32 .i32 = .i32 from rfl]
      simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte]
      have h0i : (BitVec.ofInt IntKind.i32.bits
          (BitVec.ofInt IntKind.i32.bits
            ((BitVec.ofInt IntKind.i32.bits 2).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat)).toInt).toInt = 4 := by decide
      have hli : (BitVec.ofInt IntKind.i32.bits last.toInt).toInt = last.toInt := by
        rw [BitVec.ofInt_toInt]
      refine ⟨fun _ => ?_, trivial, trivial, trivial, .i32, _, rfl, ?_⟩
      · unfold IntKind.inRange
        rw [show IntKind.i32.minVal = -2147483648 from by decide,
          show IntKind.i32.maxVal = 2147483647 from by decide,
          h0i, hli, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      · change (BitVec.ofInt IntKind.u16.bits _).toNat < 2 ^ 15
        simp only [IntKind.signed, ↓reduceIte]
        have h0_bv : BitVec.ofInt IntKind.i32.bits
            (BitVec.ofInt IntKind.i32.bits ((BitVec.ofInt IntKind.i32.bits 2).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat)).toInt =
            (4 : BitVec IntKind.i32.bits) := by decide
        rw [h0_bv, BitVec.ofInt_toInt]
        rcases hlast with h0 | h1
        · rw [show last = 0 from BitVec.eq_of_toInt_eq (by rw [h0]; rfl)]; decide
        · rw [show last = 1 from BitVec.eq_of_toInt_eq (by rw [h1]; rfl)]; decide)
    (fun m5 biBuf5 sh1 => ?_)
  dsimp only; rw [vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => ?_)) (hcall m5 biBuf5 sh1)
  rcases s with ⟨r, stk, mm, oo⟩
  obtain ⟨hr, hs, hv⟩ := hs
  dsimp only at hr hs; subst hr hs
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact vcStmtGen_mono (kJ_le _ _ (fun _ hq => hq)) hv

end Zlib.Proof.TreesFlushBlock
