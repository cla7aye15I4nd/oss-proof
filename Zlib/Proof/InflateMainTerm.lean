import Zlib.Proof.InflateMainLeave

/-!
# `Zlib.Proof.InflateMainTerm` — `BITS(n)` and the Terminal Cases of `inflate()`

* `vc_bits_reg`: `BITS(e)` (`((unsigned)hold & ((1U << (e)) - 1))`) over any register file.
* `ifSwAnn i`: annotated switch-item list from index `i` (`annotateInfbackListAux ifAnnCfg0`).
* `vc_ret_goto_tail`: `ret = e; goto inf_leave; …rest` (rest unreachable).
* Case VCs (target lists `ifSwAnn (i+1)` after the `case` label at item `i`):
  `if_case_done` (item 181), `if_case_bad` (184), `if_case_mem` (187), `if_case_sync` (189),
  `if_case_default` (190).
* `IfReturnErr`: open obligation for the two in-loop `return`s (`Z_MEM_ERROR`, `Z_STREAM_ERROR`):
  the post at the current state.  It is the same "core ⇒ `FrozenInflatePostL`" lemma that the
  epilogue needs, without `RESTORE`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (annotateInfbackListAux)

set_option maxRecDepth 200000

/-! ## 1. `BITS(e)` -/

/-- `BITS(e)` for any register file where `hold` holds `hold < 2^64`, and any side-effect-free
`e` evaluating to `n < 32`. -/
theorem vc_bits_reg {ctx : IfCtx} {contracts : ContractEnv}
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

/-! ## 2. Annotated switch items and `ret = e; goto inf_leave;` -/

/-- Annotated switch items from index `i` on. -/
def ifSwAnn (i : Nat) : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop i)).1

/-- `ret = e; goto inf_leave; hd2; …tl` (the statements after the `goto` are unreachable). -/
theorem vc_ret_goto_tail {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {r : BitVec 32} {hd2 : AnnStmt} {tl : List AnnStmt}
    (hc : IfCore ctx rv sf sv s)
    (htl1 : AnnStmt.findGotoAnnList "inf_leave" (hd2 :: tl) = none)
    (htl2 : AnnStmt.annHasLabelList "inf_leave" (hd2 :: tl) = false)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .i32 r) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s', IfCore ctx { rv with ret := .int .i32 r } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "ret") e) :: .gotoStmt "inf_leave" :: hd2 :: tl) := by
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
  rw [hset, vcStmtListGen_cons_mk, vcStmtGen_gotoStmt_mk]
  have hc' := hc.with_regs { rv with ret := .int .i32 r } (Or.inl ⟨_, rfl⟩) hc.len_ty hc.from_ty
    hc.copy_ty hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  try dsimp only
  split
  · rename_i heq; rw [htl1] at heq; cases heq
  · exact ⟨htl2, hk _ hc' rfl rfl⟩

/-! ## 3. DONE / BAD -/

/-- Facts available at the head of an iteration (the loop invariant without the measure). -/
structure IfHead (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) :
    Prop where
  core : IfCore ctx rv sf sv s
  inv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw
  ghost : IfGhost ctx rv sf
  msg : IfMsgOk ctx s.mem
  /-- G9: `ret` is `Z_OK` at every loop head except in BAD (after a failed `inflate_table`);
  missing from `IfLoopInv` (Env), needed by the TYPE / NEEDBITS leave posts (`IfRetOk`). -/
  ret0 : sf.mode.toNat ≠ M_BAD → rv.ret = .int .i32 0
  /-- G12a: `state->head` is never stored by `inflate()`. -/
  head_eq : sf.head = ctx.head0
  /-- G13: HEAD is only seen before any input was consumed in this call. -/
  headIn : sf.mode.toNat = M_HEAD → rv.have_ = ctx.availIn0
  /-- G12b/G12c: the contract's `gz_header` facts at the current memory (including the EXTRA
  clause `length ≤ extra_len ≤ 65535`, now loop-carried). -/
  headC : IfHeadContract ctx.prog.tags ctx.iw ctx.strm ctx.nextIn0 ctx.nextOut0
    ctx.availIn0 ctx.availOut0 s.mem ctx.head0
  /-- G12b: the header's pointer / capacity fields are unchanged since entry. -/
  headFix : ∀ f ∈ (["extra", "extra_max", "name", "name_max", "comment", "comm_max"] : List String),
    readField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f

/-- The shared loop invariant of `for (;;) switch (state->mode)` (supersedes `IfLoopInv`): all
`IfHead` facts plus the measure. -/
def IfLoopInvS (ctx : IfCtx) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv, IfHead ctx rv sf sv s ∧ n = ifMeas ctx s

/-- `case DONE: ret = Z_STREAM_END; goto inf_leave;` -/
theorem if_case_done {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = M_DONE)
    (hk : ∀ s', IfLeavePost ctx s' → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 182) := by
  refine vc_ret_goto_tail (r := BitVec.ofInt 32 1) hh.core rfl rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s' hc' hm ho => hk s' ⟨_, sf, sv, hc', hm ▸ hh.inv, ⟨hh.ghost.noInput, hh.ghost.outReset⟩, hm ▸ hh.msg, ?_, ?_⟩)
  · exact ⟨BitVec.ofInt 32 1, rfl, fun h => absurd h (by decide), Or.inr (Or.inl (by decide))⟩
  · intro r hr _ hm0 hb0
    have hr' : r = BitVec.ofInt 32 1 := by injection hr with _ h; exact h.symm
    have hle := hh.core.in_buf.1
    rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
    · exact hlt
    · obtain ⟨_, _, hmd⟩ := hh.ghost.noInput hm0 hb0 (by omega)
      rw [hmode] at hmd; rcases hmd with h | h <;> cases h

/-- `case BAD: ret = Z_DATA_ERROR; goto inf_leave;` -/
theorem if_case_bad {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s)
    (hk : ∀ s', IfLeavePost ctx s' → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 185) := by
  refine vc_ret_goto_tail (r := BitVec.ofInt 32 (-3)) hh.core rfl rfl
    (fun K hK => by
      rcases s with ⟨_, _, _, _⟩
      rw [vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
      dsimp only [Sem.ofIntCast]
      rw [vcUnary_int_mk]
      dsimp only [vcUnBody]
      have hv3 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) = 3 := by decide
      rw [hv3]
      refine ⟨fun _ => by decide, ?_⟩
      change K (.int .i32 (BitVec.ofInt 32 (-3))) (.int .i32) _ _ _
      exact hK)
    (fun s' hc' hm ho => hk s' ⟨_, sf, sv, hc', hm ▸ hh.inv, ⟨hh.ghost.noInput, hh.ghost.outReset⟩, hm ▸ hh.msg, ?_, ?_⟩)
  · exact ⟨BitVec.ofInt 32 (-3), rfl, fun h => absurd h (by decide), Or.inr (Or.inr (by decide))⟩
  · intro r hr h1
    have hr' : r = BitVec.ofInt 32 (-3) := by injection hr with _ h; exact h.symm
    subst hr'; exact absurd h1 (by decide)

/-! ## 4. MEM / SYNC / default: `return` from inside the loop -/

/-- **Open obligation.**  The in-loop error returns (`Z_MEM_ERROR` from MEM, `Z_STREAM_ERROR` from
SYNC/default) establish the call post `R` at the current state, stack frame popped. -/
def IfReturnErr (ctx : IfCtx) (R : Val → Mem → OSState → Prop) : Prop :=
  ∀ rv sf sv s (r : BitVec 32), IfHead ctx rv sf sv s → (r.toInt = -4 ∨ r.toInt = -2) →
    R (.int .i32 r) s.exitFn s.os

theorem vc_return_neg_lit {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {n : Nat} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hn : n < 2 ^ 31) (hrange : IntKind.i32.inRange (-(n : Int)) = true)
    (hk : k.onReturn (.int .i32 (BitVec.ofInt 32 (-(n : Int)))) s.exitFn s.os) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.returnStmt (some (.paren (.unary .neg (.lit n .i32 sfx lb raw))))) := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast]
  rw [vcUnary_int_mk]
  have hv : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) = (n : Int) := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  dsimp only [vcUnBody]
  rw [hv]
  refine ⟨fun _ => hrange, ?_⟩
  split
  · rename_i h; exact absurd h (by decide)
  change vcCast _ (.int .i32) (.int .i32 (BitVec.ofInt 32 (-(n : Int)))) _
  rw [vcCast_i32_id]
  exact hk

/-- `case MEM: return Z_MEM_ERROR;` -/
theorem if_case_mem {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hR : IfReturnErr ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 188) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  exact vc_return_neg_lit (n := 4) (by decide) (by decide) (hR rv sf sv _ _ hh (Or.inl (by decide)))

/-- `case SYNC: default: return Z_STREAM_ERROR;` (SYNC target, item 189). -/
theorem if_case_sync {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hR : IfReturnErr ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 190) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    [AnnStmt.defaultStmt .nop, _]
  rw [vcStmtListGen_cons_mk, vcStmtGen_defaultStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 2) (by decide) (by decide) (hR rv sf sv _ _ hh (Or.inr (by decide)))

/-- `default: return Z_STREAM_ERROR;` (item 190's body, target list from 191). -/
theorem if_case_default {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hR : IfReturnErr ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 191) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ [_]
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 2) (by decide) (by decide) (hR rv sf sv _ _ hh (Or.inr (by decide)))

end Zlib.Proof.InflateMain
