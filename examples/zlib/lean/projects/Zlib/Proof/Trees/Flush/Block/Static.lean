import Zlib.Proof.Trees.Flush.Block.TopPos

/-!
# `_tr_flush_block`, `level > 0`: the `static_lenb == opt_lenb` split (`Zlib.Proof.TreesFlushBlockStatic`)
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

def tfbStat4 : AnnStmt :=
  match tfbElse3 with
  | .ifStmt _ t _ => t
  | _ => .nop

def tfbDyn4 : AnnStmt :=
  match tfbElse3 with
  | .ifStmt _ _ (some e) => e
  | _ => .nop

theorem tfbElse3_eq : tfbElse3 =
    .ifStmt (.binary .eq (.var "static_lenb") (.var "opt_lenb")) tfbStat4 (some tfbDyn4) := rfl

def tfbSendS : AnnStmt :=
  match tfbStat4 with
  | .block (x :: _) => x
  | _ => .nop

def tfbCallS : AnnStmt :=
  match tfbStat4 with
  | .block [_, y] => y
  | _ => .nop

theorem tfbStat4_eq : tfbStat4 = .block [tfbSendS, tfbCallS] := rfl

theorem tfbCallS_eq : tfbCallS =
    .expr (.call (.var "compress_block") [.var "s", .cast (.ptr ctDataConstTy)
      (.var "static_ltree"), .cast (.ptr ctDataConstTy) (.var "static_dtree")]) := rfl

/-- Evaluation of `static_lenb == opt_lenb`. -/
theorem tfb_else3_split {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m4 : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last bv : BV32} {olb slb : BV64}
    (hS : slb = olb →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bv olb slb, stack := [], mem := m4, os := os } tfbStat4)
    (hD : slb ≠ olb →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bv olb slb, stack := [], mem := m4, os := os } tfbDyn4) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bv olb slb, stack := [], mem := m4, os := os } tfbElse3 := by
  rw [tfbElse3_eq]
  dsimp only [tfbRegsMin, tfbParamRegs] at hS hD ⊢
  vc_steps
  refine ⟨fun hc => hS ?_, fun hc => hD (fun he => by subst he; simp at hc)⟩
  split at hc
  · rename_i hd
    have h1 := beq_iff_eq.mp (of_decide_eq_true hd)
    exact BitVec.eq_of_toNat_eq (by omega)
  · exact absurd rfl hc

/-- `send_bits(s, (STATIC_TREES << 1) + last, 3)` followed by the `compress_block` statement. -/
theorem tfb_static_send {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
        (kJ (fun s' => J (s'.exitBlock 7 0)))
        { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m5, os := os }
        tfbCallS) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m4, os := os }
      tfbStat4 := by
  rw [tfbStat4_eq, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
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
            ((BitVec.ofInt IntKind.i32.bits 1).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat)).toInt).toInt = 2 := by decide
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
            (BitVec.ofInt IntKind.i32.bits ((BitVec.ofInt IntKind.i32.bits 1).toInt * 2 ^ (BitVec.ofInt IntKind.i32.bits 1).toInt.toNat)).toInt =
            (2 : BitVec IntKind.i32.bits) := by decide
        rw [h0_bv, BitVec.ofInt_toInt]
        rcases hlast with h0 | h1
        · rw [show last = 0 from BitVec.eq_of_toInt_eq (by rw [h0]; rfl)]; decide
        · rw [show last = 1 from BitVec.eq_of_toInt_eq (by rw [h1]; rfl)]; decide)
    (fun m5 biBuf5 sh1 => ?_)
  dsimp only; rw [vcStmtListGen_singleton_mk]
  exact vcStmtGen_mono (kJ_le _ _ (fun _ hs => hs)) (hcall m5 biBuf5 sh1)

theorem tfb_ctr_compress {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "compress_block" =
      some (TreesCompress.compressBlockSpec h userExt).spec.toCallContract := by
  have e1 : (biWindupSpec h userExt).spec.sym = "bi_windup" := (biWindupSpec h userExt).sym_eq
  have e2 : (initBlockSpec h userExt).spec.sym = "init_block" := (initBlockSpec h userExt).sym_eq
  have e3 : (TreesSend.sendAllTreesSpec h userExt).spec.sym = "send_all_trees" := (TreesSend.sendAllTreesSpec h userExt).sym_eq
  have e4 : (TreesCompress.compressBlockSpec h userExt).spec.sym = "compress_block" := (TreesCompress.compressBlockSpec h userExt).sym_eq
  have e5 : (trStoredBlockRawSpec h userExt).spec.sym = "_tr_stored_block" := (trStoredBlockRawSpec h userExt).sym_eq
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv, Zlib.Proof.SpecEnv.insert, insertSpec]
  rw [e1, e2, e3, e4, e5]
  simp

/-- The `compress_block(s, static_ltree, static_dtree)` call. -/
theorem tfb_static_call {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m5 : Mem} {os : OSState} {st bl bd : BlockId} {bufPtr : Val} {storedLen : BV64} {last bvx : BV32}
    {olb slb : BV64}
    (hlu_l : gEnv.lookup "static_ltree" = some (bl, ctDataConstTy.array (some 288)))
    (hlu_d : gEnv.lookup "static_dtree" = some (bd, ctDataConstTy.array (some 30)))
    (hpre : TreesCompress.CompressBlockPre prog gEnv m0 os0 m5 os [.ptr st 0, .ptr bl 0, .ptr bd 0])
    (hk : ∀ m6, TreesCompress.CompressBlockPost prog gEnv m0 os0 m5 os [.ptr st 0, .ptr bl 0, .ptr bd 0] .void m6 os →
      J { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m6, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m5, os := os }
      tfbCallS := by
  let fcb := TreesCompress.compressBlockSpec h userExt
  rw [tfbCallS_eq, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_compress_block ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_compress h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fcb.sym_eq.symm, fcb.retTy_eq.symm, by rw [fcb.paramTys_eq], fcb.variadic_eq.symm, ?_⟩
  dsimp only [tfbRegsMin, tfbParamRegs]
  vc_steps
  have hl' : List.lookup "static_ltree" gEnv = some (bl, ctDataConstTy.array (some 288)) := hlu_l
  have hd' : List.lookup "static_dtree" gEnv = some (bd, ctDataConstTy.array (some 30)) := hlu_d
  simp only [hl']
  unfold vcReadHeapPlace; dsimp only [ctDataConstTy, ctDataCTy, CTy.unqual, CTy.decay]
  rw [vcCast_ptr]; dsimp only [vcPureCast?]
  vc_steps
  try simp only [hd']
  try (unfold vcReadHeapPlace; dsimp only [ctDataConstTy, ctDataCTy, CTy.unqual, CTy.decay])
  try (rw [vcCast_ptr]; dsimp only [vcPureCast?])
  vc_steps
  have hco : Sem.coerceCallArgs m5 fcb.spec.paramTys fcb.spec.variadic
      [(Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (Val.ptr bl 0, (CTy.typedef "ct_data" (CTy.structTy "ct_data_s")).const_.ptr),
        (Val.ptr bd 0, (CTy.typedef "ct_data" (CTy.structTy "ct_data_s")).const_.ptr)] =
      some [.ptr st 0, .ptr bl 0, .ptr bd 0] := by
    rw [fcb.paramTys_eq, fcb.variadic_eq]
    simp [treesTU_fn_compress_block, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed]
  rw [hco]; dsimp only; rw [fcb.pre_eq]
  refine ⟨hpre, fun rv m' os' hpost => ?_⟩
  rw [fcb.post_eq] at hpost
  have hpost' := hpost
  obtain ⟨hrv, hos, _⟩ := hpost'
  subst hrv hos
  exact hk m' hpost

end Zlib.Proof.TreesFlushBlock
