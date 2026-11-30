import Zlib.Proof.Trees.Flush.Block.ArmPre3
import Zlib.Proof.Trees.Flush.Block.StoredNeg

/-!
# `_tr_flush_block` stage (iii), `level > 0`: the stored arm (`Zlib.Proof.TreesFlushBlockStoredPos`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The `_tr_stored_block(s, buf, stored_len, last)` call statement from any register state of the
`tfbRegsMin` shape. -/
theorem tfb_stored_call {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m4 : Mem} {os : OSState} {st pbuf pb : BlockId} {poff : Int64} {storedLen : BV64} {last bvx : BV32}
    {olb slb : BV64} {pbsz pend : Nat} {biBuf : BV16} {bv : Nat} {pblk : Block}
    (hlast : last.toInt = 0 ∨ last.toInt = 1) (hne : st ≠ pbuf)
    (hstAt : StructAt prog.tags m4 st 0 internalStateSchema true FieldVals.empty)
    (hpb_rv : Sem.readVal prog.tags m4 st 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbuf 0))
    (hpend_rv : Sem.readVal prog.tags m4 st 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)))
    (hbb_rv : Sem.readVal prog.tags m4 st 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf))
    (hbv_rv : Sem.readVal prog.tags m4 st 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv : Int))))
    (hpblk : m4.blocks pbuf = some pblk) (hprw : pblk.perm = .rw) (hpsz : pbsz ≤ pblk.size)
    (hroom : pend + (bv + 10) / 8 + 4 + storedLen.toNat ≤ pbsz) (hbv16 : bv ≤ 16) (hpbszlt : pbsz < 2 ^ 63)
    (hbuf : storedLen.toNat = 0 ∨ (Readable m4 (.ptr pb poff) storedLen.toNat ∧
      DisjointFrom (.ptr pb poff) (fun b => b = st ∨ b = pbuf)))
    (hk : ∀ m', BitStreamHeap prog.tags m4 os m' os st pbuf pbsz pend
        (pend + (bv + 10) / 8 + 4 + storedLen.toNat) 0#16 0 tfbBsNames →
      (∃ bu, readIntField? prog.tags m' (.ptr st 0) "internal_state" "bi_used" = some bu) →
      J { regs := tfbRegsMin st (.ptr pb poff) storedLen last bvx olb slb, stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st (.ptr pb poff) storedLen last bvx olb slb, stack := [], mem := m4, os := os }
      tfbThen3 := by
  dsimp only [tfbRegsMin, tfbParamRegs]
  let fst := trStoredBlockRawSpec h userExt
  rw [tfbThen3_eq, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
    vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos__tr_stored_block ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_stored h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fst.sym_eq.symm, fst.retTy_eq.symm, by rw [fst.paramTys_eq], fst.variadic_eq.symm, ?_⟩
  vc_steps
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m4 fst.spec.paramTys fst.spec.variadic
      [(Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (Val.ptr pb poff, (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr),
        (Val.int IntKind.u64 storedLen, CTy.int IntKind.u64), (Val.int IntKind.i32 last, CTy.int IntKind.i32)] =
      some [.ptr st 0, .ptr pb poff, .int .u64 storedLen, .int .i32 last] := by
    rw [fst.paramTys_eq, fst.variadic_eq]
    simp [treesTU_fn__tr_stored_block, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    exact ⟨congrArg _ (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt storedLen.isLt)),
      congrArg _ BitVec.ofInt_toInt⟩
  rw [hco]; dsimp only; rw [fst.pre_eq]
  refine ⟨⟨st, pbuf, .ptr pb poff, storedLen, last, pbsz, pend, biBuf, bv, rfl, hlast, hne, hstAt,
    hpb_rv, hpend_rv, hbb_rv, hbv_rv, ⟨pblk, hpblk, hprw, hpsz⟩, hroom, hbv16, hpbszlt,
    hbuf⟩, ?_⟩
  intro rv m' os' hpost
  rw [fst.post_eq] at hpost
  rcases hpost with ⟨_, hos, st', pb', _, sl', _, pbsz', pend', _, bv', harg, hpend_rv', _, hbv_rv', _, hbu, sh⟩
  subst hos
  injection harg with hp1 t1; injection hp1 with hst' _; subst hst'
  injection t1 with _ t2; injection t2 with hsl _; injection hsl with _ hsl'; subst hsl'
  have hpend_eq : pend' = pend := by
    have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend' < 2 ^ 64 := by have := sh.pendMono; have := sh.pendLe; have := sh.pbszLt; omega
    have hlt2 : pend < 2 ^ 64 := by omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  subst pend'
  have hbv_eq : bv' = bv := by
    have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    have := sh.bvLe
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  subst bv'
  obtain ⟨s4, hs4⟩ := hstAt.blk_some
  have hpbuf_eq : pb' = pbuf := by
    have hpb2' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m4 st 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pb' 0) := by
      have := sh.readVal_st_unchanged_range hs4 (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb2'
    have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  subst hpbuf_eq
  have sh' := sh.with_pbsz hpblk hroom hpsz hpbszlt
  exact hk m' sh' hbu

end Zlib.Proof.TreesFlushBlock
