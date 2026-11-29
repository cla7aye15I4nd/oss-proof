import Zlib.Proof.InflateMainHeadExlen

/-!
# `Zlib.Proof.InflateMainHeadExtra` — `case EXTRA:` of `inflate()` (falls through into NAME)

The outer `if (state->flags & 0x0400)` test, `state->length = 0` and `state->mode = NAME` are
proved; the body of the `if` (copy computation, the `zmemcpy` into `head->extra`, `crc32` over
`next`, the `have`/`next`/`length` updates and `if (state->length) goto inf_leave`) is the open
hypothesis `hG17`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy annotateInfbackListAux)

set_option maxRecDepth 200000

/-- The `if (state->flags & 0x0400) { ... }` statement as the epilogue annotates it. -/
def extraIf : AnnStmt :=
  ((annotateInfbackListAux ifAnnCfg0 0 0 ((ifSwitchList.drop 42).take 1)).1).headD .nop

/-- Body of `extraIf`. -/
def extraBody : AnnStmt :=
  match extraIf with
  | .ifStmt _ b _ => b
  | _ => .nop

theorem extraIf_eq : extraIf =
    .ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 1024 .i32 .none .hex)) extraBody none :=
  rfl

def extraTail : List AnnStmt :=
  [ extraIf, .expr (.assign .eq (.arrow (.var "state") "length") (.lit 0)), .expr (hdSetMode "NAME") ]

theorem ifSwitchList_extra :
    (ifSwitchList.drop 41).take 4 = .caseStmt 16185 .nop :: AnnStmt.eraseList extraTail :=
  rfl

set_option linter.unusedSimpArgs false in
/-- `case EXTRA:` -/
theorem vc_extra_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (_hmode : sf.mode.toNat = 16185)
    (hG17 : hdrFlagX sf → vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := fun s' => ∃ rv' sf', HdrState ctx n rv' sf' sv s' } s extraBody)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16186 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (extraTail ++ rest) := by
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_ln : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  refine if_seq1 (fun s1 => ∃ rv1 sf1, HdrState ctx n rv1 sf1 sv s1) (fun _ => rfl)
    (fun lbl => hrest lbl) ?_ ?_
  · have helse : ∃ rv1 sf1, HdrState ctx n rv1 sf1 sv s := ⟨rv, sf, h⟩
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := h.core.regs_eq
    subst hregs0
    have hlu_st : (mkIfRegs ctx rv).lookup "state" =
        some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
    have hrd_fl : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 28) (.int .i32) =
        some (.int .i32 (BitVec.ofNat IntKind.i32.bits sf.flags.toNat)) := by
      rw [h.core.state_at.rd_flags]
      have he : BitVec.ofNat IntKind.i32.bits sf.flags.toNat = sf.flags :=
        BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sf.flags.isLt))
      rw [he]
    obtain ⟨stblk, hstb, _⟩ := h.core.base.st_meta
    rw [extraIf_eq, vcStmtGen_ifStmt_none_mk]
    simp only [vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
      infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl, vcReadHeapPlace, h28, hrd_fl, vcExprR_lit_mk,
      Sem.ofIntCast, vcBinary_bitAnd_i32_any']
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
      fun _ h => absurd h List.not_mem_nil, trivial, ?_⟩
    unfold vcBranch vcTruthy
    exact ⟨fun hX => hG17 hX, fun _ => helse⟩
  rintro s1 ⟨rv1, sf1, h1⟩
  -- `state->length = 0;`
  refine if_seq1 (fun s2 => IfCore ctx rv1 { sf1 with length := 0 } sv s2 ∧ SetFr ctx s1 s2)
    (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · refine hd_vc_st_set_e (P := fun v t => v = Sem.ofIntCast .i32 0 ∧ t = .int .i32)
      (cvf := fun _ => .int .u32 0) (sff := fun _ => { sf1 with length := 0 }) (rty := .int .u32)
      h1.core hfl_ln rfl ?_
      (fun v t hP m K => by obtain ⟨rfl, rfl⟩ := hP; rfl)
      (fun v t hP => ⟨_, rfl⟩) rfl
      (sizeofTy_int _ _) (alignofTy_int _ _) ⟨2, rfl⟩ rfl (by decide)
      (fun _ _ _ e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun _ => rfl)
      (fun v t hP e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun v t s' _ hc' hfr => ⟨hc', hfr⟩)
    intro K hK
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    rw [vcExprR_lit_mk]
    exact hK _ _ ⟨rfl, rfl⟩
  rintro s2 ⟨hc2, hfr2⟩
  have h2 : HdrState ctx n rv1 { sf1 with length := 0 } sv s2 :=
    hdr_step h1 hc2 rfl h1.lo h1.hi (h1.msg.of_fr h1.core.frame hfr2) (h1.headOk.of_fr hfr2)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  -- `state->mode = NAME;`
  have hlu_g : ctx.baseEnv.lookup "NAME" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "NAME" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "NAME" = some ((16186 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_NAME
  rcases s2 with ⟨regs2, stk2, m2, os2⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "NAME") :: rest)
  refine if_seq1 (fun s3 => IfCore ctx rv1 { { sf1 with length := 0 } with mode := BitVec.ofNat 32 16186 } sv s3 ∧
      SetFr ctx ⟨regs2, stk2, m2, os2⟩ s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode h2.core rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s3 ⟨hc3, hfr3⟩
  exact hnext _ _ s3 (hdr_step h2 hc3 rfl (by dsimp only; decide) (by dsimp only; decide)
    (h2.msg.of_fr h2.core.frame hfr3) (h2.headOk.of_fr hfr3) (Nat.le_refl _) (Nat.le_refl _) rfl rfl)
    rfl rfl

/-! ## The body of the EXTRA `if` -/

/-- The `if (copy) { ... }` statement (memcpy / crc32 / have-next-length updates). -/
def extraCopyIf : AnnStmt :=
  match extraBody with
  | .block (_ :: _ :: c :: _) => c
  | _ => .nop

theorem extraBody_eq : extraBody = .block [
    .expr (.assign .eq (.var "copy") (.arrow (.var "state") "length")),
    .ifStmt (.binary .gt (.var "copy") (.var "have")) (.expr (.assign .eq (.var "copy") (.var "have"))) none,
    extraCopyIf,
    .ifStmt (.arrow (.var "state") "length") (.gotoStmt "inf_leave") none ] :=
  rfl

theorem hdr_leave_of_state {ctx : IfCtx} {n : Nat} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (h : HdrState ctx n rv sf sv s) (h0 : rv.have_ = 0) (hTI : HdTotalsInv ctx) :
    IfLeavePostG ctx s := by
  refine ⟨rv, sf, sv, h.core, h.inv, ⟨?_, ?_⟩, h.msg, ?_, ?_, ⟨fun _ => h.lo, h.ws, hTI _ _ _ _ h.core⟩⟩
  · intro hm0 hb0 hhv
    have := h.cons hm0 hb0
    omega
  · intro hlt
    have hor := h.ghost.outReset hlt
    have l1 := h.lo; have l2 := h.hi
    have e1 : M_CHECK = 16206 := rfl; have e2 : M_LENGTH = 16207 := rfl
    have e3 : M_DONE = 16208 := rfl; have e4 : M_BAD = 16209 := rfl
    rcases hor with h1 | h1 | h1 | h1 <;> omega
  · exact ⟨0, h.ret0, fun _ => Or.inl h0, Or.inl rfl⟩
  · intro r hr h1 _ _
    rw [h.ret0] at hr; cases hr; exact absurd h1 (by decide)

theorem IfStateAt.rd_length {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 108) (.int .u32) = some (.int .u32 sf.length) :=
  h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))

theorem if_read_length {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s) (hmv : "state" ∉ mv) (hmh : mh = [])
    (hK : K (.int .u32 sf.length) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.arrow (.var "state") "length") K := by
  subst hmh
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  rw [vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = Int64.ofNat 108 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [h108, hc.state_at.rd_length]
  exact ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), hK⟩

/-- `copy = state->length;` -/
theorem vc_copy_eq_length_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 sf.length } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") (.arrow (.var "state") "length"))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine if_read_length hc (by simp) rfl ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [Zlib.Proof.Infback.vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 sf.length) (.int .u32) =
      mkIfRegs ctx { rv with copy := .int .u32 sf.length } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl

/-- `if (copy > have) copy = have;` -/
theorem vc_copy_min_have {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IfCore ctx rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32) (hx32 : rv.have_ < 2 ^ 32)
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min c rv.have_)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .gt (.var "copy") (.var "have")) (.expr (.assign .eq (.var "copy") (.var "have"))) none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  have hlu : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_cp, vcVarCont_some]
  rw [hcopy]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits c).toNat = c := by
    change (BitVec.ofNat 32 c).toNat = c; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = rv.have_; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hlt : rv.have_ < c := by
      refine Classical.byContradiction fun hcon => ?_
      have hng : ¬ ((c : Int) > (rv.have_ : Int)) := by omega
      apply hgt; simp [Sem.cmpOrd, hng]
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hlu_cp, vcDiscardAssignVarCont_some,
      vcExprR_var_mk, hlu, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    refine ⟨by simp, rfl, ?_⟩
    rw [hlu_cp, vcDiscardAssignStepCont_some]
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    erw [Zlib.Proof.Infback.vcCast_u32_id]
    refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
    subst hbv1
    have hmin : min c rv.have_ = rv.have_ := by omega
    have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_)) (.int .u32) =
        mkIfRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min c rv.have_)) } := by
      rw [hmin]; rfl
    rw [hset]
    exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
      hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl rfl
  · have hle' : c ≤ rv.have_ := by
      refine Classical.byContradiction fun hcon => ?_
      have hg : ((c : Int) > (rv.have_ : Int)) := by omega
      apply hle; simp [Sem.cmpOrd, hg, IntKind.bits]
    have hmin : min c rv.have_ = c := by omega
    have hrv : ({ rv with copy := .int .u32 (BitVec.ofNat 32 (min c rv.have_)) } : IfRegs) = rv := by
      rw [hmin, ← hcopy]
    exact hk _ (by rw [hrv]; exact hc) rfl rfl

/-- The body of the EXTRA `if`, given the `if (copy) { ... }` statement (`hG17`). -/
theorem vc_extra_body {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (h : HdrState ctx n rv sf sv s) (hK : IfCaseK ctx n k)
    (hG17 : ∀ rv1 s1, HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 (min sf.length.toNat rv1.have_)) →
      rv1.have_ = rv.have_ → rv1.next = rv.next → s1.mem = s.mem →
      ∀ k' : ContPost, (∀ s', (∃ rv' sf', HdrState ctx n rv' sf' sv s' ∧
            (sf'.length.toNat = 0 ∨ rv'.have_ = 0)) → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraCopyIf) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := fun s' => ∃ rv' sf', HdrState ctx n rv' sf' sv s' } s extraBody := by
  have hc := h.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [extraBody_eq, vcStmtGen_block_cons_mk]
  refine if_seq1 (fun s1 => IfCore ctx { rv with copy := .int .u32 sf.length } sf sv s1 ∧
      s1.mem = m ∧ s1.os = os) (fun _ => rfl) (fun _ => rfl)
    (vc_copy_eq_length_if hc (fun s' hc' hm ho => ⟨hc', hm, ho⟩)) ?_
  rintro s1 ⟨hc1, hm1, ho1⟩
  have hL : sf.length.toNat < 2 ^ 32 := sf.length.isLt
  have hcp1 : ({ rv with copy := .int .u32 sf.length } : IfRegs).copy =
      .int .u32 (BitVec.ofNat 32 sf.length.toNat) := by
    dsimp only; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhv32 : rv.have_ < 2 ^ 32 := by
    have := hc.in_buf.1; have := hc.in_lt; omega
  refine if_seq1 (fun s2 => IfCore ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (min sf.length.toNat rv.have_)) }
      sf sv s2 ∧ s2.mem = m ∧ s2.os = os) (fun _ => rfl) (fun _ => rfl)
    (vc_copy_min_have hc1 hcp1 hL hhv32 (fun s' hc' hm ho => ⟨hc', hm.trans hm1, ho.trans ho1⟩)) ?_
  rintro s2 ⟨hc2, hm2, _⟩
  have h2 : HdrState ctx n { rv with copy := .int .u32 (BitVec.ofNat 32 (min sf.length.toNat rv.have_)) } sf sv s2 :=
    hdr_step h hc2 rfl h.lo h.hi (by rw [hm2]; exact h.msg) (by rw [hm2]; exact h.headOk)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  refine if_seq1 (fun s3 => ∃ rv' sf', HdrState ctx n rv' sf' sv s3 ∧
      (sf'.length.toNat = 0 ∨ rv'.have_ = 0)) (fun _ => rfl) (fun _ => rfl)
    (hG17 _ s2 h2 rfl rfl rfl hm2 _ (fun _ hx => hx)) ?_
  rintro s3 ⟨rv3, sf3, h3, hor3⟩
  have hc3 := h3.core
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx rv3 := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  refine if_read_length hc3 (by simp) rfl ?_
  unfold vcBranch vcTruthy
  refine ⟨fun hne => ?_, fun _ => ?_⟩
  · rw [vcStmtGen_gotoStmt_mk]
    refine hK.leave _ ?_
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx rv3, ctx.stkEnv, m3, os3⟩)
      (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
    refine hdr_leave_of_state h3 ?_ hK.tot
    rcases hor3 with h0 | h0
    · exfalso; apply hne
      have : sf3.length = 0 := BitVec.eq_of_toNat_eq h0
      rw [this]; first | rfl | simp | trivial
    · exact h0
  · dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx rv3, ctx.stkEnv, m3, os3⟩)
      (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
    exact ⟨rv3, sf3, h3⟩

/-- `case EXTRA:` with the open part reduced to the `if (copy) { ... }` statement. -/
theorem vc_extra_case2 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16185) (hK : IfCaseK ctx n k)
    (hG17 : hdrFlagX sf → ∀ rv1 s1, HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 (min sf.length.toNat rv1.have_)) →
      rv1.have_ = rv.have_ → rv1.next = rv.next → s1.mem = s.mem →
      ∀ k' : ContPost, (∀ s', (∃ rv' sf', HdrState ctx n rv' sf' sv s' ∧
            (sf'.length.toNat = 0 ∨ rv'.have_ = 0)) → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraCopyIf)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16186 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (extraTail ++ rest) :=
  vc_extra_case hrest h hmode (fun hX => vc_extra_body h hK (hG17 hX)) hnext

end Zlib.Proof.InflateMain
