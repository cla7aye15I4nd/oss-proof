import Zlib.Proof.Inflate.Main.Head.Crc
import Zlib.Proof.Inflate.Main.Head.Inv

/-!
# `Zlib.Proof.InflateMainHeadHdr` — common machinery for the gzip header modes FLAGS … HCRC

* `HdrState`: facts at a header-mode program point relative to the case-entry measure `n`.
* `hdr_leave_of_pull`, `hdr_cons`, `hdr_step` (re-establishing `HdrState` after a header mode's
  scalar stores), `wbits_ge8_of_mode`.
* `vc_head_store_i32` / `headIfStore_holds`: `if (state->head != Z_NULL) state->head->fld = e;`
  for an `int` field outside the pointer / length fields.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy vcStmtGen_doWhileZero)

set_option maxRecDepth 200000

theorem SetFr.of_mem_eq' {ctx : IfCtx} {s s' : SymState} (h : s'.mem = s.mem) : SetFr ctx s s' :=
  ⟨fun b _ _ _ _ => by rw [h], by rw [h], fun ht => hd_tot_of_eq ht h⟩

/-- Facts at a point of a gzip header mode (FLAGS … COMMENT), measured against the entry `n`. -/
structure HdrState (ctx : IfCtx) (n : Nat) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals)
    (s : SymState) : Prop where
  core : IfCore ctx rv sf sv s
  inv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw
  ghost : IfGhost ctx rv sf
  msg : IfMsgOk ctx s.mem
  ret0 : rv.ret = .int .i32 0
  headC : sf.head = ctx.head0
  headOk : IfHeadOk ctx s.mem
  meas : ifMeas ctx s ≤ n
  lo : 16181 ≤ sf.mode.toNat
  hi : sf.mode.toNat ≤ 16190
  ws : sf.wsize.toNat = ctx.wsize0
  ou : IfOutUnch ctx rv s.mem
  mc : IfMsgC ctx s.mem

theorem HdrState.of_loop {ctx : IfCtx} {n : Nat} {s : SymState}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} (hh : IfHead ctx rv sf sv s) (hn : n = ifMeas ctx s)
    (hlo : 16181 ≤ sf.mode.toNat) (hhi : sf.mode.toNat ≤ 16190) : HdrState ctx n rv sf sv s :=
  ⟨hh.core, hh.inv, hh.ghost, hh.msg, hh.ret0 (by have e : M_BAD = 16209 := rfl; omega), hh.head_eq,
    IfHeadOk.ofHead hh.headC hh.headFix hh.lf.2.2, by omega, hlo, hhi, hh.lf.2.1, hh.lf.1.2.1, hh.lf.1.2.2.1⟩

theorem HdOutFr.of_setFrH {ctx : IfCtx} {n : Nat} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} (h : HdrState ctx n rv sf sv s) (hf : SetFr ctx s s') : HdOutFr ctx s.mem s'.mem :=
  HdOutFr.of_oth h.core hf.1 hf.2.1

theorem hd_nb_left {rv rv' : IfRegs} (h : NbAgree rv rv') : rv'.left = rv.left := h.2.2.2.2.2.2.1

/-- Default discharger for `hdr_step`'s out-block / `msg` frame. -/
macro "hd_ofr" : tactic => `(tactic| first
  | exact HdOutFr.refl _ _
  | exact HdOutFr.of_eq (by assumption)
  | exact HdOutFr.of_eq (Eq.symm (by assumption))
  | exact HdOutFr.of_setFrH (by assumption) (by assumption))

/-- In a header mode, input has been consumed whenever the call started at HEAD with `bits = 0`. -/
theorem HdrState.cons {ctx : IfCtx} {n : Nat} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (h : HdrState ctx n rv sf sv s) :
    ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ < ctx.availIn0 := by
  intro hm0 hb0
  have hle := h.core.in_buf.1
  rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
  · exact hlt
  · obtain ⟨_, _, hmo⟩ := h.ghost.noInput hm0 hb0 (by omega)
    have l1 := h.lo; have l2 := h.hi
    have e1 : M_HEAD = 16180 := rfl; have e2 : M_TYPEDO = 16192 := rfl
    rcases hmo with h1 | h1 <;> omega

theorem hdr_leave_of_pull {ctx : IfCtx} {n : Nat} {rv rv' : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} (h : HdrState ctx n rv sf sv s) (hc' : IfCore ctx rv' sf sv s')
    (h0 : rv'.have_ = 0) (hag : NbAgree rv rv') (hmem : s'.mem = s.mem) :
    IfLeavePostG ctx s' := by
  obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
  have hret : rv'.ret = .int .i32 0 := a1.trans h.ret0
  refine ⟨rv', sf, sv, hc', hmem ▸ h.inv, ⟨?_, ?_⟩, hmem ▸ h.msg, ?_, ?_,
    ⟨⟨fun _ => h.lo, (HdOutFr.of_eq hmem).ou h.ou a7, (HdOutFr.of_eq hmem).mc h.mc, h.headC⟩, h.ws,
      hd_tot_of_eq h.headOk.2 hmem⟩⟩
  · intro hm0 hb0 hhv
    have := h.cons hm0 hb0
    omega
  · intro hlt
    have hor := h.ghost.outReset (by rw [← a5]; exact hlt)
    have l1 := h.lo; have l2 := h.hi
    have e1 : M_CHECK = 16206 := rfl; have e2 : M_LENGTH = 16207 := rfl
    have e3 : M_DONE = 16208 := rfl; have e4 : M_BAD = 16209 := rfl
    rcases hor with h1 | h1 | h1 | h1 <;> omega
  · exact ⟨0, hret, fun _ => Or.inl h0, Or.inl rfl⟩
  · intro r hr h1 _ _
    rw [hret] at hr; cases hr; exact absurd h1 (by decide)

theorem wbits_ge8_of_mode {ctx : IfCtx} {m : Mem} {sf : IfFields}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) (h : IfStateAt ctx m sf)
    (hm : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208) : 8 ≤ sf.wbits.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin, _⟩ := hinv
  obtain ⟨_, wbits, _, _, _, _, _, mode, _, hwb, _, _, _, _, _, hmd, _, _, _, _, hm8, _⟩ := hwin
  have e1 : wbits = sf.wbits.toNat := by
    have := h.readNat_wbits; unfold IfCtx.st at this; rw [hwb] at this; exact Option.some.inj this
  have e2 : mode = sf.mode.toNat := by
    have := h.readNat_mode_b; rw [hmd] at this; exact Option.some.inj this
  rw [← e1]; apply hm8; rw [e2]; exact hm

/-- Re-establishing `HdrState` after the scalar stores of a header mode. -/
theorem hdr_step {ctx : IfCtx} {n : Nat} {rv rv' : IfRegs} {sf sf' : IfFields} {sv : IfStkVals}
    {s s' : SymState} (h : HdrState ctx n rv sf sv s) (hc' : IfCore ctx rv' sf' sv s')
    (hsf : sf' = { sf with mode := sf'.mode, check := sf'.check, flags := sf'.flags, length := sf'.length, was := sf'.was })
    (hlo : 16181 ≤ sf'.mode.toNat) (hhi : sf'.mode.toNat ≤ 16190)
    (hmsg : IfMsgOk ctx s'.mem) (hho : IfHeadOk ctx s'.mem)
    (hprog : ifProg rv'.left rv'.have_ rv'.bits ≤ ifProg rv.left rv.have_ rv.bits)
    (hhave : rv'.have_ ≤ rv.have_) (hout : rv'.out = rv.out) (hret : rv'.ret = rv.ret)
    (hleft : rv'.left = rv.left := by first | rfl | assumption | exact hd_nb_left (by assumption))
    (hofr : HdOutFr ctx s.mem s'.mem := by hd_ofr) :
    HdrState ctx n rv' sf' sv s' := by
  have hc := h.core
  have hw8 := wbits_ge8_of_mode h.inv hc.state_at ⟨h.lo, by have := h.hi; omega⟩
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    ifInvStep_holds ctx s.mem s'.mem s.os s'.os sf sf' h.inv hc.state_at hc'.state_at
      ⟨by rw [hsf], by omega, by omega, by omega, Or.inl (by rw [hsf]),
        fun _ => by rw [hsf]; exact hw8, by omega⟩ hc.base hc'.base hc.frame hc'.frame
  have hmeas : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
    ifMeas_eq hc hc.state_at.hd_readNat_mode
  have hmeas' : ifMeas ctx s' = ifMeasOf sf'.mode.toNat rv'.left rv'.have_ rv'.bits :=
    ifMeas_eq hc' hc'.state_at.hd_readNat_mode
  have hnt : ∀ x, 16181 ≤ x → x ≤ 16190 → ifTerminal x = false := by
    intro x h1 h2
    show (decide (16208 ≤ x) || decide (x < 16180)) = false
    simp; omega
  have hrk : ∀ x, 16181 ≤ x → x ≤ 16190 → ifRank x = 3 := by
    intro x h1 h2
    show (if x = 16206 ∨ x = 16207 then 0 else if x = 16191 ∨ x = 16192 then 1
      else if x = 16194 ∨ x = 16195 then 2 else 3) = 3
    have n1 : ¬(x = 16206 ∨ x = 16207) := by omega
    have n2 : ¬(x = 16191 ∨ x = 16192) := by omega
    have n3 : ¬(x = 16194 ∨ x = 16195) := by omega
    simp only [n1, n2, n3, ↓reduceIte]
  refine ⟨hc', hinv', ⟨?_, ?_⟩, hmsg, hret.trans h.ret0, by rw [hsf]; exact h.headC, hho, ?_, hlo, hhi,
    by rw [hsf]; exact h.ws, hofr.ou h.ou hleft, hofr.mc h.mc⟩
  · intro hm0 hb0 hhv
    have := h.cons hm0 hb0
    omega
  · intro hlt
    have hor := h.ghost.outReset (by rw [← hout]; exact hlt)
    have l1 := h.lo; have l2 := h.hi
    have e1 : M_CHECK = 16206 := rfl; have e2 : M_LENGTH = 16207 := rfl
    have e3 : M_DONE = 16208 := rfl; have e4 : M_BAD = 16209 := rfl
    rcases hor with h1 | h1 | h1 | h1 <;> omega
  · refine Nat.le_trans ?_ h.meas
    rw [hmeas, hmeas']
    simp only [ifMeasOf, hnt _ hlo hhi, hnt _ h.lo h.hi, Bool.false_eq_true, ↓reduceIte,
      hrk _ hlo hhi, hrk _ h.lo h.hi]
    omega

theorem vc_head_store_i32 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64} {fld : String} {fo : Nat} {rhs : CExpr}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .int .i32)) (hfo : fo + 4 ≤ 80) (hfa : fo % 4 = 0)
    (hrhs : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.i32.bits, K (.int .i32 bv) (.int .i32) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (htc : TypedCell ctx.prog.tags s.mem (.ptr hb ho) (.structTy "gz_header_s"))
    (hk : ∀ m', MemMutRange s.mem m' hb (ho.toInt.toNat + fo) (ho.toInt.toNat + fo + 4) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl, vcReadHeapPlace, h56, hrd, hfl_f,
    isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  refine hrhs _ (fun bv => ?_)
  obtain ⟨_, _, hblk, hpi, hbk, hperm, hin, hal⟩ := htc
  cases hpi
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  have hal8 : alignofTy ctx.prog.tags (.structTy "gz_header_s") = 8 :=
    (gzHeaderLayoutOK_of_init ctx.h).alignEq
  rw [hsz80] at hin; rw [hal8] at hal
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hszl := hblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have hoF : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt = ho.toInt + fo :=
    int64_ofInt_toInt (by omega) (by omega)
  have hinF : Mem.inBounds hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.int .i32)) = true := by
    rw [inBounds_iff, hoF, sizeofTy_int]; dsimp only [IntKind.bytes, IntKind.bits]; omega
  have halF : Mem.isAligned hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (alignofTy ctx.prog.tags (.int .i32)) = true := by
    rw [alignofTy_int]
    unfold Mem.isAligned at hal ⊢
    rw [hoF]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]
    omega
  obtain ⟨m2, hwr, _, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .int .i32 bv)
      hbk hperm hinF halF rfl ⟨_, rfl⟩
  have htn : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt.toNat = ho.toInt.toNat + fo := by
    rw [hoF]; omega
  rw [htn, sizeofTy_int] at hmut
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hbk⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (vcCast_i32_id m _ _).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut


/-- `if (state->head != Z_NULL) state->head->fld = rhs;` for an `int` field outside `[24, 68)`. -/
theorem headIfStore_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {fld : String} {fo : Nat} {rhs : CExpr}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .int .i32)) (hfo : fo + 4 ≤ 80) (hfa : fo % 4 = 0) (hr : fo + 4 ≤ 24 ∨ 68 ≤ fo)
    (hrhsAll : ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState), IfCore ctx rv sf sv s →
      ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.i32.bits, K (.int .i32 bv) (.int .i32) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    {rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals} {s2 : SymState} {k : ContPost}
    (hc : IfCore ctx rv2 sf sv s2) (hhd : sf.head = ctx.head0) (hho : IfHeadOk ctx s2.mem)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw) (hmsg : IfMsgOk ctx s2.mem)
    (hk : ∀ s3, IfCore ctx rv2 sf sv s3 → IfHeadOk ctx s3.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw → IfMsgOk ctx s3.mem →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → b ∉ ctx.stkBlks →
        IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b ∨ s3.mem.blocks b = s2.mem.blocks b) →
      HdOutFr ctx s2.mem s3.mem → k.normal s3) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
      (.ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
        (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) rhs)) none) := by
  rcases s2 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv2 := hc.regs_eq
  subst hregs0
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv2).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrd0 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some sf.head := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rcases hho with ⟨h0 | ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  · rw [hhd, h0]
    erw [vcBinary_null_zero_ne]
    split
    · unfold vcBranch vcTruthy
      exact ⟨fun h => absurd rfl h, fun _ => hk _ hc ⟨Or.inl h0, hhoT⟩ hinv hmsg (fun _ _ _ _ => Or.inr rfl) (HdOutFr.refl _ _)⟩
    · rename_i hnp; exact absurd (by decide) hnp
  have hho : IfHeadOk ctx m := ⟨Or.inr ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := hhd.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    refine vc_head_store_i32 hfl_f hfo hfa (hrhsAll _ _ _ _ hc) hc hh htc (fun m' hmut => ?_)
    have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
    refine hk _ (hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc)))
      (hho.step_cell hptr hmut (by
        rcases hr with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)))
      (InflateStateInv.step_head hinv hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
      (IfMsgOk.step_head hmsg hmut hhb)
      (fun b _ _ _ => by
        by_cases hbe : b = hb
        · exact Or.inl (hbe ▸ hhb)
        · exact Or.inr (hmut.2.1 b hbe))
      (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
  · rename_i hnp; exact absurd (by decide) hnp

/-- Loop invariant of `while (bits < (unsigned)(n)) PULLBYTE();` relative to the entry state `s0`. -/
def ifNeedbitsInvM (ctx : IfCtx) (strict : Bool) (nValFn : SymState → Nat)
    (s0 : SymState) (m_iter : Nat) (s1 : SymState) : Prop :=
  ∃ rv0 rv1 sf sv,
    nValFn s0 ≤ 32 ∧
    IfCore ctx rv0 sf sv s0 ∧ IfCore ctx rv1 sf sv s1 ∧
    (strict = true → m_iter = 32 - rv1.bits) ∧
    NbAgree rv0 rv1 ∧ rv1.have_ ≤ rv0.have_ ∧ rv1.bits ≤ max rv0.bits (nValFn s0 + 7) ∧
    s1.mem = s0.mem ∧ s1.os = s0.os

/-- `NEEDBITS(e)` (`do { while (bits < (unsigned)(e)) PULLBYTE(); } while (0);`) for any
side-effect-free integer expression `e` evaluating to `nValFn s ≤ 32`.  Out of input it reaches
`inf_leave` with `have = 0` and `bits < n`. -/
theorem vc_needbitsM {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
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
      rv'.bits ≤ max rv.bits (nValFn s + 7) → NbAgree rv rv' → rv'.have_ ≤ rv.have_ →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .whileLoop
            (.binary .lt (.var "bits") (.cast (.int .u32) (.paren e)))
            (ifPullbyteAnn sfx0 sfx1 sfx2 lb0 lb1 lb2 raw0 raw1 raw2)
            (ifNeedbitsInvM ctx strict nValFn) ifNeedbitsMeas ])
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
        NbAgree.refl rv, Nat.le_refl _, Nat.le_max_left _ _, rfl, rfl⟩
    · simp only [↓reduceIte, hmeas0]
      exact ⟨rv, rv, sf, sv, hn_le, hc, hc, (fun _ => rfl),
        NbAgree.refl rv, Nat.le_refl _, Nat.le_max_left _ _, rfl, rfl⟩
  · have hinv' : ifNeedbitsInvM ctx strict nValFn s0 m_iter s1 := by
      cases strict
      · have h' : m_iter = 0 ∧ ifNeedbitsInvM ctx false nValFn s0 0 s1 := hinv
        obtain ⟨h0, h⟩ := h'; subst h0; exact h
      · exact hinv
    rcases hinv' with ⟨rv0, rv1, sf1, sv1, _, hc0, hc1, hm_eq, hagree, hhv_le, hbits_max, hmem1, hos1⟩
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
          hagree2, by unfold pullRegs; dsimp only; omega, hbits_step, rfl, rfl⟩
      · simp only [↓reduceIte, hmeas_s2, hm_eq rfl]
        refine ⟨by unfold pullRegs; dsimp only; omega, rv, _, sf, sv, hn_le, hc, hc2, (fun _ => rfl),
          hagree2, by unfold pullRegs; dsimp only; omega, hbits_step, rfl, rfl⟩
    · have hn_le_bits : nVal ≤ rv1.bits := by
        by_cases hlt : rv1.bits < nVal
        · revert h_ge; simp [Sem.cmpOrd, hlt, IntKind.bits]
        · omega
      exact ⟨rfl, rfl, hk rv1 _ hc1' hn_le_bits hbits_max hagree hhv_le rfl rfl⟩


/-- `NEEDBITS(n)` with the monotone-`have` invariant. -/
def ifNeedAnnM (ctx : IfCtx) (strict : Bool) (n : Nat) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.lit n))))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInvM ctx strict (fun _ => n)) ifNeedbitsMeas ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ifHdrCrcCond (fl : Nat) : CExpr :=
  .logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 512 .i32 .none .hex)))
    (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit (fl : Int))))

def i32Of (v : Val) : BitVec 32 :=
  match v with
  | .int _ bv => BitVec.ofNat 32 bv.toNat
  | _ => 0

theorem IfStateAt.rd_flags {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 28) (.int .i32) = some (.int .i32 sf.flags) :=
  h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.head _)))))))

set_option linter.unusedSimpArgs false in
/-- `if ((state->flags & 0x0200) && (state->wrap & 4)) CRC2(state->check, hold);` -/
theorem vc_if_crc2 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (ifHdrCrcCond 4) ifCrc2Ann none) := by
  have hcrc := vc_crc2 (strict := strict) (k := k) hctr hc hk
  have hnorm : k.normal s := hk s sf.check hc (SetFr.refl _ _)
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hrd_fl := hc.state_at.rd_flags
  have hrd_wr := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold ifHdrCrcCond
  rw [vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
      vcExprR_var_mk, hlu_st, hlu_h, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl,
      hfl_wr, vcReadHeapPlace, h28, h16, hrd_fl, hrd_wr, vcExprR_lit_mk, vcExprR_cast_mk, Sem.ofIntCast,
      vcBranch, vcTruthy]
  repeat' (first | exact hcrc | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)

theorem vc_head_store_u64 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64} {fld : String} {fo : Nat} {rhs : CExpr}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .typedef "uLong" (.int .u64))) (hfo : fo + 8 ≤ 80) (hfa : fo % 8 = 0)
    (hrhs : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.u64.bits, K (.int .u64 bv) (.int .u64) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (htc : TypedCell ctx.prog.tags s.mem (.ptr hb ho) (.structTy "gz_header_s"))
    (hk : ∀ m', MemMutRange s.mem m' hb (ho.toInt.toNat + fo) (ho.toInt.toNat + fo + 8) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl, vcReadHeapPlace, h56, hrd, hfl_f,
    isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  refine hrhs _ (fun bv => ?_)
  obtain ⟨_, _, hblk, hpi, hbk, hperm, hin, hal⟩ := htc
  cases hpi
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  have hal8 : alignofTy ctx.prog.tags (.structTy "gz_header_s") = 8 :=
    (gzHeaderLayoutOK_of_init ctx.h).alignEq
  rw [hsz80] at hin; rw [hal8] at hal
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hszl := hblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have hoF : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt = ho.toInt + fo :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszU : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have halU : alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hinF : Mem.inBounds hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [inBounds_iff, hoF, hszU]; omega
  have halF : Mem.isAligned hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [halU]
    unfold Mem.isAligned at hal ⊢
    rw [hoF]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    omega
  obtain ⟨m2, hwr, _, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .int .u64 bv)
      hbk hperm hinF halF rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have htn : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt.toNat = ho.toInt.toNat + fo := by
    rw [hoF]; omega
  rw [htn, hszU] at hmut
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hbk⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  unfold vcCast
  rw [vcPureCast_uLong_self bv]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut


/-- `if (state->head != Z_NULL) state->head->fld = rhs;` for a `uLong` field outside `[24, 68)`. -/
theorem headIfStore_u64 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {fld : String} {fo : Nat} {rhs : CExpr}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .typedef "uLong" (.int .u64))) (hfo : fo + 8 ≤ 80) (hfa : fo % 8 = 0) (hr : fo + 8 ≤ 24 ∨ 68 ≤ fo)
    (hrhsAll : ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState), IfCore ctx rv sf sv s →
      ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ bv : BitVec IntKind.u64.bits, K (.int .u64 bv) (.int .u64) s [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    {rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals} {s2 : SymState} {k : ContPost}
    (hc : IfCore ctx rv2 sf sv s2) (hhd : sf.head = ctx.head0) (hho : IfHeadOk ctx s2.mem)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw) (hmsg : IfMsgOk ctx s2.mem)
    (hk : ∀ s3, IfCore ctx rv2 sf sv s3 → IfHeadOk ctx s3.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw → IfMsgOk ctx s3.mem →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → b ∉ ctx.stkBlks →
        IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 b ∨ s3.mem.blocks b = s2.mem.blocks b) →
      HdOutFr ctx s2.mem s3.mem → k.normal s3) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
      (.ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
        (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) rhs)) none) := by
  rcases s2 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv2 := hc.regs_eq
  subst hregs0
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv2).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrd0 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some sf.head := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rcases hho with ⟨h0 | ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  · rw [hhd, h0]
    erw [vcBinary_null_zero_ne]
    split
    · unfold vcBranch vcTruthy
      exact ⟨fun h => absurd rfl h, fun _ => hk _ hc ⟨Or.inl h0, hhoT⟩ hinv hmsg (fun _ _ _ _ => Or.inr rfl) (HdOutFr.refl _ _)⟩
    · rename_i hnp; exact absurd (by decide) hnp
  have hho : IfHeadOk ctx m := ⟨Or.inr ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := hhd.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    refine vc_head_store_u64 hfl_f hfo hfa (hrhsAll _ _ _ _ hc) hc hh htc (fun m' hmut => ?_)
    have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
    refine hk _ (hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc)))
      (hho.step_cell hptr hmut (by
        rcases hr with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)))
      (InflateStateInv.step_head hinv hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
      (IfMsgOk.step_head hmsg hmut hhb)
      (fun b _ _ _ => by
        by_cases hbe : b = hb
        · exact Or.inl (hbe ▸ hhb)
        · exact Or.inr (hmut.2.1 b hbe))
      (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
  · rename_i hnp; exact absurd (by decide) hnp

def ifCrc4Ann : AnnStmt := ifDw0 (ifCrcStores 4 ++ [crcStmt 4])

/-- `CRC4(state->check, hold);` -/
theorem vc_crc4 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ifCrc4Ann := by
  unfold ifCrc4Ann ifDw0
  refine Zlib.Proof.Infback.vcStmtGen_doWhileZero (fun _ => rfl)
    (vc_crc_list 4 (by decide) hctr hc (fun s' bv hc' hfr => ⟨?_, ?_, hk s' bv hc' hfr⟩))
  · rw [hc'.regs_eq, hc.regs_eq]
  · rw [hc'.stack_eq, hc.stack_eq]

set_option linter.unusedSimpArgs false in
/-- `if ((state->flags & 0x0200) && (state->wrap & 4)) CRC4(state->check, hold);` -/
theorem vc_if_crc4 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (ifHdrCrcCond 4) ifCrc4Ann none) := by
  have hcrc := vc_crc4 (strict := strict) (k := k) hctr hc hk
  have hnorm : k.normal s := hk s sf.check hc (SetFr.refl _ _)
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hlu_h : (mkIfRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hrd_fl := hc.state_at.rd_flags
  have hrd_wr := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold ifHdrCrcCond
  rw [vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
      vcExprR_var_mk, hlu_st, hlu_h, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl,
      hfl_wr, vcReadHeapPlace, h28, h16, hrd_fl, hrd_wr, vcExprR_lit_mk, vcExprR_cast_mk, Sem.ofIntCast,
      vcBranch, vcTruthy]
  repeat' (first | exact hcrc | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)

end Zlib.Proof.InflateMain
