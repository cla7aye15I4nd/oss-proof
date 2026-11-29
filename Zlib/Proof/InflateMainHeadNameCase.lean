import Zlib.Proof.InflateMainHeadName

/-!
# `Zlib.Proof.InflateMainHeadNameCase` — `case NAME:` / `case COMMENT:` modulo the byte loop

Everything except the `do { ... } while (len && copy < have);` loop is proved; the loop is the
named hypothesis `hLoop` (its post: `copy = c` with `0 < c ≤ have`, `len` a value `lv` with
`lv ≠ 0 → c = have`, registers `have` / `next` unchanged, `HdrState` with the same mode).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

/-- `if (have == 0) goto inf_leave;` -/
theorem vc_if_have_zero {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {k : ContPost}
    (hregs : s.regs = mkIfRegs ctx rv) (hc32 : rv.have_ < 2 ^ 32)
    (hz : rv.have_ = 0 → k.onGoto "inf_leave" s) (hnz : rv.have_ ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .eq (.var "have") (.lit 0)) (.gotoStmt "inf_leave") none) := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs
  subst hregs
  have hlu : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = rv.have_; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have e0 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  erw [e1, e0]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun h => ?_, fun h => hnz ?_⟩
  · have hc0 : rv.have_ = 0 := by
      refine Classical.byContradiction fun hne => ?_
      apply h; simp [Sem.cmpOrd]; omega
    rw [vcStmtGen_gotoStmt_mk]; exact hz hc0
  · intro hc0; apply h; simp [Sem.cmpOrd, hc0, IntKind.bits]

/-- `copy = 0;` -/
theorem vc_copy_zero {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s', IfCore ctx { rv with copy := .int .u32 0 } sf sv s' → s'.mem = s.mem → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") (.lit 0))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu]
  simp only [Sem.ofIntCast, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  have h0_u32 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  have hset : (mkIfRegs ctx rv).set "copy" (.int .u32 0) (.int .u32) =
      mkIfRegs ctx { rv with copy := .int .u32 0 } := rfl
  rw [h0_u32, hset]
  have key := hk _ (hc.with_regs { rv with copy := .int .u32 0 } hc.ret_ty hc.len_ty hc.from_ty
    (Or.inl ⟨_, rfl⟩) hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf) rfl
  first | exact key | exact ⟨rfl, trivial, key⟩

/-- Post of the byte loop that `hLoop` must establish. -/
def StrLoopPost (ctx : IfCtx) (n : Nat) (sf : IfFields) (_sv : IfStkVals) (rv1 : IfRegs) (s' : SymState) :
    Prop :=
  ∃ rv' sf' sv' cp lv, HdrState ctx n rv' sf' sv' s' ∧ sf'.mode = sf.mode ∧ rv'.have_ = rv1.have_ ∧
    rv'.next = rv1.next ∧ rv'.copy = .int .u32 (BitVec.ofNat 32 cp) ∧ 0 < cp ∧ cp ≤ rv1.have_ ∧
    rv'.len = .int .u32 (BitVec.ofNat 32 lv) ∧ lv < 2 ^ 32 ∧ (lv ≠ 0 → cp = rv1.have_)

/-- The `strThen` block (the `if (flags & ...)` arm of NAME / COMMENT), given the byte loop. -/
theorem vc_str_then {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld fmax : String} {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hctr : IfHdrContracts ctx contracts) (hK : IfCaseK ctx n k)
    (h : HdrState ctx n rv sf sv s)
    (hLoop : ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost), HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 0 → 0 < rv1.have_ → rv1.have_ = rv.have_ →
      (∀ s', StrLoopPost ctx n sf sv rv1 s' → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1
        (.doWhileLoop (strBody fld fmax) strCond Inv meas)) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := fun s' => ∃ rv' sf' sv', HdrState ctx n rv' sf' sv' s' ∧ sf'.mode = sf.mode } s
      (strThen fld fmax Inv meas) := by
  have hc := h.core
  have hx32 : rv.have_ < 2 ^ 32 := hc.have_lt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold strThen
  rw [vcStmtGen_block_cons_mk]
  have hexit : ∀ (rv' : IfRegs) (m' : Mem) (os' : OSState),
      (⟨mkIfRegs ctx rv', ctx.stkEnv, m', os'⟩ : SymState).exitBlock (mkIfRegs ctx rv).length
        ctx.stkEnv.length = ⟨mkIfRegs ctx rv', ctx.stkEnv, m', os'⟩ := fun rv' m' os' =>
    Zlib.Proof.Infback.exitBlock_same_len rfl rfl
  -- `if (have == 0) goto inf_leave;`
  refine if_seq1 (fun s1 => s1 = ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ ∧ rv.have_ ≠ 0) (fun _ => rfl)
    (fun _ => rfl) (vc_if_have_zero rfl hx32 (fun h0 => ?_) (fun h0 => ⟨rfl, h0⟩)) ?_
  · refine hK.leave _ ?_
    try dsimp only
    rw [hexit]
    exact hdr_leave_of_state h h0 hK.tot
  rintro s1 ⟨rfl, hpos⟩
  -- `copy = 0;`
  refine if_seq1 (fun s2 => IfCore ctx { rv with copy := .int .u32 0 } sf sv s2 ∧ s2.mem = m)
    (fun _ => rfl) (fun _ => rfl) (vc_copy_zero hc (fun s' hc' hm => ⟨hc', hm⟩)) ?_
  rintro s2 ⟨hc2, hm2⟩
  have h2 : HdrState ctx n { rv with copy := .int .u32 0 } sf sv s2 :=
    hdr_step h hc2 rfl h.lo h.hi (by rw [hm2]; exact h.msg) (by rw [hm2]; exact h.headOk)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  -- the loop
  refine if_seq1 (fun s3 => StrLoopPost ctx n sf sv { rv with copy := .int .u32 0 } s3) (fun _ => rfl)
    (fun _ => rfl) (hLoop _ s2 _ h2 rfl (Nat.pos_of_ne_zero hpos) rfl (fun s' hs => hs)) ?_
  rintro s3 ⟨rv3, sf3, sv3, cp, lv, h3, hmo3, hhv3, hnx3, hcp3, hpos3, hle3, hlen3, hlv32, hex3⟩
  have hle3' : cp ≤ rv3.have_ := by rw [hhv3]; exact hle3
  -- the conditional `crc32`
  refine if_seq1 (fun s4 => ∃ ck, HdrState ctx n rv3 { sf3 with check := ck } sv3 s4) (fun _ => rfl)
    (fun _ => rfl) (by
      rw [← extraCrcIf_eq]
      exact extraCrc_holds hctr rv3 s3 _ cp h3 hcp3 hpos3 hle3' (fun s' ck hs => ⟨ck, hs⟩)) ?_
  rintro s4 ⟨ck, h4⟩
  have hc4 := h4.core
  -- `have -= copy; next += copy;`
  refine if_seq1 (fun s5 => s5 = { s4 with regs := mkIfRegs ctx { rv3 with have_ := rv3.have_ - cp } })
    (fun _ => rfl) (fun _ => rfl) (vc_have_sub_copy hc4.regs_eq hcp3 hle3' hc4.have_lt rfl) ?_
  intro s5 hs5
  rw [hs5]
  refine if_seq1 (fun s6 => ∃ nx', IfCore ctx { rv3 with have_ := rv3.have_ - cp, next := nx' }
      { sf3 with check := ck } sv3 s6 ∧ s6.mem = s4.mem) (fun _ => rfl) (fun _ => rfl)
    (vc_next_add_copy_if hc4 hcp3 hle3' hpos3 (fun nx' s' hc' hm _ => ⟨nx', hc', hm⟩)) ?_
  rintro s6 ⟨nx', hc6, hm6⟩
  have h6 := hdr_step h4 hc6 rfl h4.lo h4.hi (h4.msg.of_fr h4.core.frame (SetFr.of_mem_eq' hm6))
    (h4.headOk.of_fr (SetFr.of_mem_eq' hm6)) (by unfold ifProg; dsimp only; omega) (by dsimp only; omega)
    rfl rfl
  -- `if (len) goto inf_leave;`
  rcases s6 with ⟨regs6, stk6, m6, os6⟩
  have hr6 := hc6.regs_eq; have hs6 := hc6.stack_eq
  dsimp only at hr6 hs6
  subst hr6 hs6
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  have hlu_len : (mkIfRegs ctx { rv3 with have_ := rv3.have_ - cp, next := nx' }).lookup "len" =
      some (rv3.len, .int .u32) := rfl
  rw [hlu_len, vcVarCont_some, hlen3]
  rw [hlen3] at h6
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun _ => ?_⟩
  · rw [vcStmtGen_gotoStmt_mk]
    refine hK.leave _ ?_
    try dsimp only
    rw [hexit]
    refine hdr_leave_of_state h6 ?_ hK.tot
    have hl0 : lv ≠ 0 := (bv32_ofNat_ne0 hlv32).mp hne
    have := hex3 hl0
    dsimp only at this ⊢
    omega
  · try dsimp only
    rw [hexit]
    exact ⟨_, _, _, h6, hmo3⟩

abbrev StrPost (ctx : IfCtx) (n : Nat) (sf : IfFields) (_sv : IfStkVals) (s' : SymState) : Prop :=
  ∃ rv' sf' sv', HdrState ctx n rv' sf' sv' s' ∧ sf'.mode = sf.mode

abbrev StrLoopHyp (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (rv : IfRegs)
    (sf : IfFields) (sv : IfStkVals) (fld fmax : String) (Inv : SymState → Nat → SymState → Prop)
    (meas : SymState → Nat) : Prop :=
  ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost), HdrState ctx n rv1 sf sv s1 →
    rv1.copy = .int .u32 0 → 0 < rv1.have_ → rv1.have_ = rv.have_ →
    (∀ s', StrLoopPost ctx n sf sv rv1 s' → k'.normal s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1
      (.doWhileLoop (strBody fld fmax) strCond Inv meas)

set_option linter.unusedSimpArgs false in
/-- `if (state->flags & FL) { ... } else if (state->head != Z_NULL) state->head->fld = Z_NULL;` -/
theorem vc_str_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {fld fmax : String} {fo FL : Nat} {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hfd : gzHeaderSchema.field? fld = some ⟨fld, fo, bytefPtrTy, 8, 8⟩) (hfo : fo + 8 ≤ 80) (hfa : fo % 8 = 0)
    (hstep : ∀ {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}, IfHeadOk ctx m →
      ctx.head0 = .ptr hb ho → MemMutRange m m' hb lo hi → lo = ho.toInt.toNat + fo →
      hi = ho.toInt.toNat + fo + 8 →
      readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld = some .null → IfHeadOk ctx m')
    (hctr : IfHdrContracts ctx contracts) (hK : IfCaseK ctx n k)
    (h : HdrState ctx n rv sf sv s)
    (hLoop : StrLoopHyp ctx strict contracts n rv sf sv fld fmax Inv meas) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := StrPost ctx n sf sv } s
      (.ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit (FL : Int) .i32 .none .hex))
        (strThen fld fmax Inv meas) (some (strElse fld))) := by
  have hthen := vc_str_then (k := k) hctr hK h hLoop
  have helse := strElse_holds (strict := strict) (contracts := contracts) hfd hfo hfa hstep h
    { k with normal := StrPost ctx n sf sv } (fun s' hs => ⟨rv, sf, sv, hs, rfl⟩)
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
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
  rw [vcStmtGen_ifStmt_some_mk]
  simp only [vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl, vcReadHeapPlace, h28, hrd_fl, vcExprR_lit_mk,
    Sem.ofIntCast, vcBinary_bitAnd_i32_any']
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, trivial, ?_⟩
  unfold vcBranch vcTruthy
  exact ⟨fun _ => hthen, fun _ => helse⟩

theorem name_step_null {ctx : IfCtx} : ∀ {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat},
    IfHeadOk ctx m → ctx.head0 = .ptr hb ho → MemMutRange m m' hb lo hi → lo = ho.toInt.toNat + 40 →
    hi = ho.toInt.toNat + 40 + 8 →
    readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "name" = some .null → IfHeadOk ctx m' :=
  fun hho hptr hmut hlo hhi hnull => hho.step_name_null hptr hmut hlo (by omega) hnull

theorem comment_step_null {ctx : IfCtx} : ∀ {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat},
    IfHeadOk ctx m → ctx.head0 = .ptr hb ho → MemMutRange m m' hb lo hi → lo = ho.toInt.toNat + 56 →
    hi = ho.toInt.toNat + 56 + 8 →
    readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "comment" = some .null → IfHeadOk ctx m' :=
  fun hho hptr hmut hlo hhi hnull => hho.step_comment_null hptr hmut hlo (by omega) hnull

/-- `case NAME:` (falls through into COMMENT), given the byte loop `hLoop`. -/
theorem vc_name_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt} {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (_hmode : sf.mode.toNat = 16186) (hK : IfCaseK ctx n k)
    (hLoop : StrLoopHyp ctx strict contracts n rv sf sv "name" "name_max" Inv meas)
    (hnext : ∀ rv' sf' sv' s', HdrState ctx n rv' sf' sv' s' → sf'.mode.toNat = 16187 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (nameTail Inv meas ++ rest) := by
  have hfl_ln : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  refine if_seq1 (StrPost ctx n sf sv) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_str_if (FL := 2048) (by zlib_schema_field_tac) (by decide) (by decide) name_step_null hctr hK h hLoop) ?_
  rintro s1 ⟨rv1, sf1, sv1, h1, _⟩
  -- `state->length = 0;`
  refine if_seq1 (fun s2 => IfCore ctx rv1 { sf1 with length := 0 } sv1 s2 ∧ SetFr ctx s1 s2)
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
  have h2 : HdrState ctx n rv1 { sf1 with length := 0 } sv1 s2 :=
    hdr_step h1 hc2 rfl h1.lo h1.hi (h1.msg.of_fr h1.core.frame hfr2) (h1.headOk.of_fr hfr2)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
  -- `state->mode = NAME;`
  have hlu_g : ctx.baseEnv.lookup "COMMENT" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "COMMENT" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "COMMENT" = some ((16187 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_COMMENT
  rcases s2 with ⟨regs2, stk2, m2, os2⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "COMMENT") :: rest)
  refine if_seq1 (fun s3 => IfCore ctx rv1 { { sf1 with length := 0 } with mode := BitVec.ofNat 32 16187 } sv1 s3 ∧
      SetFr ctx ⟨regs2, stk2, m2, os2⟩ s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode h2.core rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s3 ⟨hc3, hfr3⟩
  exact hnext _ _ _ s3 (hdr_step h2 hc3 rfl (by dsimp only; decide) (by dsimp only; decide)
    (h2.msg.of_fr h2.core.frame hfr3) (h2.headOk.of_fr hfr3) (Nat.le_refl _) (Nat.le_refl _) rfl rfl)
    rfl rfl

/-- `case COMMENT:` (falls through into HCRC), given the byte loop `hLoop`. -/
theorem vc_comment_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt} {Inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (_hmode : sf.mode.toNat = 16187) (hK : IfCaseK ctx n k)
    (hLoop : StrLoopHyp ctx strict contracts n rv sf sv "comment" "comm_max" Inv meas)
    (hnext : ∀ rv' sf' sv' s', HdrState ctx n rv' sf' sv' s' → sf'.mode.toNat = 16188 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (commentTail Inv meas ++ rest) := by
  refine if_seq1 (StrPost ctx n sf sv) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_str_if (FL := 4096) (by zlib_schema_field_tac) (by decide) (by decide) comment_step_null hctr hK h hLoop) ?_
  rintro s2 ⟨rv1, sf1, sv1, h2, _⟩
  have hlu_g : ctx.baseEnv.lookup "HCRC" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "HCRC" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "HCRC" = some ((16188 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_HCRC
  rcases s2 with ⟨regs2, stk2, m2, os2⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "HCRC") :: rest)
  refine if_seq1 (fun s3 => IfCore ctx rv1 { sf1 with mode := BitVec.ofNat 32 16188 } sv1 s3 ∧
      SetFr ctx ⟨regs2, stk2, m2, os2⟩ s3) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode h2.core rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s3 ⟨hc3, hfr3⟩
  exact hnext _ _ _ s3 (hdr_step h2 hc3 rfl (by dsimp only; decide) (by dsimp only; decide)
    (h2.msg.of_fr h2.core.frame hfr3) (h2.headOk.of_fr hfr3) (Nat.le_refl _) (Nat.le_refl _) rfl rfl)
    rfl

end Zlib.Proof.InflateMain
