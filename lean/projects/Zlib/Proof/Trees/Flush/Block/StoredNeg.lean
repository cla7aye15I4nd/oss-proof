import Zlib.Proof.Trees.Flush.Block.ArmBs
import Zlib.Proof.Trees.Flush.Block.Pro

/-!
# `_tr_flush_block` stage (iii), `level <= 0`: the stored-block arm (`Zlib.Proof.TreesFlushBlockStoredNeg`)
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

def tfbThen3 : AnnStmt :=
  match tfbIf3 with
  | .ifStmt _ t _ => t
  | _ => .nop

def tfbElse3 : AnnStmt :=
  match tfbIf3 with
  | .ifStmt _ _ (some e) => e
  | _ => .nop

theorem tfbIf3_eq : tfbIf3 =
    .ifStmt (.logAnd (.binary .le (.binary .add (.var "stored_len") (.lit 4)) (.var "opt_lenb"))
      (.binary .ne (.var "buf") (.cast (.ptr (.int .i8)) (.lit 0)))) tfbThen3 (some tfbElse3) := rfl

theorem tfbThen3_eq : tfbThen3 =
    .block [.expr (.call (.var "_tr_stored_block") [.var "s", .var "buf", .var "stored_len", .var "last"])] := rfl

theorem tfb_ctr_stored {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "_tr_stored_block" =
      some (trStoredBlockRawSpec h userExt).spec.toCallContract := by
  have e1 : (biWindupSpec h userExt).spec.sym = "bi_windup" := (biWindupSpec h userExt).sym_eq
  have e2 : (initBlockSpec h userExt).spec.sym = "init_block" := (initBlockSpec h userExt).sym_eq
  have e3 : (TreesSend.sendAllTreesSpec h userExt).spec.sym = "send_all_trees" := (TreesSend.sendAllTreesSpec h userExt).sym_eq
  have e4 : (TreesCompress.compressBlockSpec h userExt).spec.sym = "compress_block" := (TreesCompress.compressBlockSpec h userExt).sym_eq
  have e5 : (trStoredBlockRawSpec h userExt).spec.sym = "_tr_stored_block" := (trStoredBlockRawSpec h userExt).sym_eq
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv, Zlib.Proof.SpecEnv.insert, insertSpec]
  rw [e1, e2, e3, e4, e5]
  simp

theorem tfb_cmp_neg {storedLen : BV64} (hsl : storedLen.toNat + 5 < 2 ^ 64) :
    (storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat ≤
      (tfbVNeg storedLen).toNat := by
  have h4 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt =
      BitVec.ofNat IntKind.u64.bits 4 := rfl
  have h5 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 5).toInt =
      BitVec.ofNat IntKind.u64.bits 5 := rfl
  unfold tfbVNeg; rw [h4, h5]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show IntKind.u64.bits = 64 from rfl,
    Nat.reducePow, Nat.reduceMod] at hsl ⊢
  omega

theorem tfb_arm_neg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∀ m os dw bufPtr storedLen last,
      TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ lvl ≤ 0) →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
        { regs := tfbRegsNeg dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbIf3 := by
  intro m os dw bufPtr storedLen last hpre ⟨lv, hlv, hlv0⟩
  rcases hpre with ⟨hlib, sPtr, bufPtr', storedLen', last', strmPtr, sb, soff, dw', lvl, pend, bv, pbsz,
    hargs, hlast, hsp, hstrm, hinv, _, _, hlvl, _, hsb_own, hpo, hpend, hbv, hpbsz, _, hlvl0, _, hbuf⟩
  subst hsp hstrm
  injection hargs with e1 t1; injection e1 with e1'
  injection t1 with e2 t2; subst e2
  injection t2 with e3 t3; injection e3 with _ e3'; subst e3'
  injection t3 with e4 _; injection e4 with _ e4'; subst e4'
  have hdwE : dw'.stBid = dw.stBid := e1'.symm
  have hlvE : lv = lvl := Option.some.inj (hlv.symm.trans (hdwE ▸ hlvl))
  subst hlvE
  obtain ⟨_, ⟨bb, bo, rfl⟩, hroom⟩ := hlvl0 hlv0
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16,
    hpbszlt⟩ := deflateCore_bitStream_setup h hinv.1 hpend hbv hpbsz
  have hsl5 : storedLen.toNat + 5 < 2 ^ 64 := by omega
  rw [← hdwE, tfbIf3_eq]
  dsimp only [tfbRegsNeg, tfbParamRegs]
  vc_steps
  have hcmp : (if decide (((storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat : Int) ≤
      ((tfbVNeg storedLen).toNat : Int)) = true then (1 : BitVec 32) else 0) ≠ 0 := by
    have hle : (((storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat : Nat) : Int) ≤
        (((tfbVNeg storedLen).toNat : Nat) : Int) := by exact_mod_cast tfb_cmp_neg hsl5
    simp only [hle, decide_true, ↓reduceIte]; decide
  refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, fun hh => absurd (by decide) hh⟩, fun hh => absurd (by decide) hh⟩,
    fun hh => absurd hcmp hh⟩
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
  have hco : Sem.coerceCallArgs m fst.spec.paramTys fst.spec.variadic
      [(Val.ptr dw'.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (Val.ptr bb bo, (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr),
        (Val.int IntKind.u64 storedLen, CTy.int IntKind.u64), (Val.int IntKind.i32 last, CTy.int IntKind.i32)] =
      some [.ptr dw'.stBid 0, .ptr bb bo, .int .u64 storedLen, .int .i32 last] := by
    rw [fst.paramTys_eq, fst.variadic_eq]
    simp [treesTU_fn__tr_stored_block, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    exact ⟨congrArg _ (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt storedLen.isLt)),
      congrArg _ BitVec.ofInt_toInt⟩
  rw [hco]; dsimp only; rw [fst.pre_eq]
  refine ⟨⟨dw'.stBid, dw'.pbufBid, .ptr bb bo, storedLen, last, pbsz, pend, biBuf, bv, rfl, hlast, hne, hstAt,
    hpb_rv, hpend_rv, hbb_rv, hbv_rv, ⟨pblk, hpblk, hprw, hpsz⟩, hroom, hbv16, hpbszlt,
    hbuf.elim Or.inl (fun h2 => h2.elim (fun hn => absurd hn (by simp))
      (fun ⟨hr, hd⟩ => Or.inr ⟨hr, fun b hp hb => hd b hp (hb.imp id Or.inl)⟩))⟩, ?_⟩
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
  have hpbuf_eq : pb' = dw'.pbufBid := by
    have hpb2' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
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
  dsimp only [kJ, TfbJ3]
  refine ⟨rfl, rfl, ⟨_, _, _, by rw [← hdwE]; rfl⟩, sb, soff, dw', hdwE, hinv,
    tfb_armDone_bs h hlib hinv hsb_own hpo hpbsz hpend sh' hbu (by omega)⟩

end Zlib.Proof.TreesFlushBlock
