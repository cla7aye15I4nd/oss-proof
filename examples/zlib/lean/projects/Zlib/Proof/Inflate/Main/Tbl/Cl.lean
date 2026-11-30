import Zlib.Proof.Inflate.Main.Tbl.Basic

/-!
# `Zlib.Proof.InflateMainTblCl` — LENLENS: the code-length-code loop (item 104)

`while (state->have < state->ncode) { NEEDBITS(3); state->lens[order[state->have++]] =
(unsigned short)BITS(3); DROPBITS(3); }` at the VC level (`tl_vc_cl_loop`), resumable: the loop
invariant `tlClInv` is the shared head predicate `IfHead` in mode LENLENS (so the mode-16197 clause
of `InflateStateInv` is re-established after every iteration, `tlModeCl_lenlens_step`), plus
`ifMeas` monotonicity relative to the loop entry.  The `NEEDBITS(3)` out-of-input exit reaches
`inf_leave` with `IfLeavePost` (`tl_leave_nb`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

/-! ## 1. Generic steps of the shared head predicate inside modes 16197..16205 -/

/-- `IfOutUnch` across a step keeping `left` and every entry block other than the stream and state. -/
theorem tl_ou_mIn {ctx : IfCtx} {rv rv' : IfRegs} {m m' : Mem} (h : IfOutUnch ctx rv m)
    (hl : rv'.left = rv.left)
    (hblk : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → (ctx.mIn.blocks b).isSome = true →
      m'.blocks b = m.blocks b) : IfOutUnch ctx rv' m' := by
  intro hl' b hpos hob
  obtain ⟨⟨b1, o1, blk1, hp1, hb1', _⟩, hd⟩ := ctx.out_writable hpos
  have hb1 : b ≠ ctx.sb := fun he => hd b hob (Or.inr he)
  have hb2 : b ≠ ctx.iw.stBid := fun he => hd b hob (Or.inl (he ▸ ctx.st_mem_owned))
  have he := h (hl.symm.trans hl') b hpos hob
  have hob' : PtrBlock ctx.nextOut0 = some b := hob
  rw [hp1] at hob'; simp only [PtrBlock, Option.some.injEq] at hob'; subst hob'
  exact (hblk b1 hb2 hb1 (by rw [hb1']; rfl)).trans he

/-- `IfHead` after a step that only writes the state block, keeps the mode (inside
`16197..16205`), `ret`, `out`, `state->head`, and does not increase `have`. -/
theorem tl_head_step {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {sv sv' : IfStkVals}
    {s s' : SymState} {lo hi : Nat}
    (hh : IfHead ctx rv sf sv s) (hc' : IfCore ctx rv' sf' sv' s')
    (hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw)
    (hmut : MemMutRange s.mem s'.mem ctx.iw.stBid lo hi)
    (hmd : sf'.mode = sf.mode)
    (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hret : rv'.ret = rv.ret) (hout : rv'.out = rv.out) (hhv : rv'.have_ ≤ rv.have_)
    (hhead : sf'.head = sf.head) (hws : sf'.wsize = sf.wsize) (hlft : rv'.left = rv.left) :
    IfHead ctx rv' sf' sv' s' := by
  have hnb : sf.mode.toNat ≠ M_BAD := by unfold M_BAD; omega
  have hle := hh.core.in_buf.1
  have hg' : IfGhost ctx rv' sf' := by
    refine ⟨fun hm0 hb0 hhv' => ?_, fun hlt => ?_⟩
    · have hmd0 := (hh.ghost.noInput hm0 hb0 (by omega)).2.2
      unfold M_HEAD M_TYPEDO at hmd0
      omega
    · rw [hmd]; exact hh.ghost.outReset (by rw [← hout]; exact hlt)
  have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg (hmut.2.1 _ ctx.sb_ne_st)
    (fun b blk hb hk => hmut.2.1 b (hh.core.glob_ne_st hb hk))
  refine IfHead.step_nonExtra (hent := by rw [hmd]; intro h; unfold IfEntryMode M_MEM M_HEAD at h; omega)
    hh hc' hinv' hg' hmsg' (fun _ => hret.trans (hh.ret0 hnb)) hhead
    ⟨by rw [hmd]; unfold M_HEAD; omega, by rw [hmd]; omega⟩
    (fun b hb => hmut.2.1 b (hh.headBlk_ok hb).2.1)
    (IfLeaveFacts.step_oth (hhd := hhead) hh.lf hh.core (Or.inl (by rw [hmd]; omega)) hws
      (IfTotals.of_sb_eq hh.lf.2.2 (hmut.2.1 _ ctx.sb_ne_st)) (fun h => hlft ▸ h)
      (fun b _ _ hb => hmut.2.1 b hb) (readField?_congr_block _ (hmut.2.1 _ ctx.sb_ne_st)))

/-- `NEEDBITS(n)` out of input inside modes 16197..16205 (memory unchanged): `IfLeavePost`. -/
theorem tl_leave_nb {ctx : IfCtx} {rv rv' : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv' sf sv s') (h0 : rv'.have_ = 0) (hag : NbAgree rv rv')
    (hm : s'.mem = s.mem) :
    IfLeavePostG ctx s' := by
  obtain ⟨a1, _, _, _, a5, a6, a7, _, _⟩ := hag
  have a7' := a7
  have hnb : sf.mode.toNat ≠ M_BAD := by unfold M_BAD; omega
  have hret := hh.ret0 hnb
  have hle := hh.core.in_buf.1
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hh.core.out_le hge
  have hnoin : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ ≠ ctx.availIn0 := by
    intro hm0' hb0' hhv
    have := (hh.ghost.noInput hm0' hb0' hhv).2.2
    unfold M_HEAD M_TYPEDO at this; omega
  refine ⟨rv', sf, sv, hc', by rw [hm]; exact hh.inv, ⟨?_, ?_⟩, by rw [hm]; exact hh.msg,
    ⟨0, a1.trans hret, fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
    by rw [hm]; exact IfLeaveFacts.step_eq hh.lf (Or.inl (by omega)) rfl (fun h => a7' ▸ h)⟩
  · intro hm0' hb0' hhv
    exact absurd (by omega) (hnoin hm0' hb0')
  · intro hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro r hr h1
    rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)

/-! ## 2. Facts from the mode-16197 clause -/

theorem tl_lenlens_facts {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16197) :
    sf.ncode.toNat ≤ 19 ∧ sf.shave.toNat ≤ sf.ncode.toNat ∧ 257 ≤ sf.nlen.toNat ∧
      sf.nlen.toNat ≤ 286 ∧ 1 ≤ sf.ndist.toNat ∧ sf.ndist.toNat ≤ 30 := by
  have hmd : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16197 := by rw [hh.core.readNat_mode, hmode]
  obtain ⟨nc, nl, nd, hv, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, _⟩ :=
    (tlModeCl_of_inv hh.inv 16197 hmd).1 rfl
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h1
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h2
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h3
  rw [IfStateAt.readNat_u32 hh.core.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at h4
  injection h1 with h1; injection h2 with h2; injection h3 with h3; injection h4 with h4
  subst h1 h2 h3 h4
  exact ⟨b1, b6, b2, b3, b4, b5⟩

theorem tl_order_inj : ∀ i < 19, ∀ j < 19,
    inflateOrder[i]?.getD 0 = inflateOrder[j]?.getD 0 → i = j := by decide

theorem tl_st_readVal_disj' {ctx : IfCtx} {m1 m2 : Mem} {lo hi : Nat}
    (hstb : ∃ blk, m1.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hmut : MemMutRange m1 m2 ctx.iw.stBid lo hi)
    (off : Nat) (ty : CTy)
    (hbound : off + sizeofTy ctx.prog.tags ty ≤ 8328)
    (hdisj : off + sizeofTy ctx.prog.tags ty ≤ lo ∨ hi ≤ off) :
    Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat off) ty =
      Sem.readVal ctx.prog.tags m1 ctx.iw.stBid (Int64.ofNat off) ty := by
  obtain ⟨stblk, hstb, hsz⟩ := hstb
  have hlim : 8328 < ptrDiffLimit := by rw [ptrDiffLimit_val]; decide
  have ho : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
    (by rw [ho]; omega) (by rw [ho]; omega)

/-- The mode-16197 clause after one `lens[order[have++]] = v` with `v ≤ 7`. -/
theorem tlModeCl_lenlens_step {ctx : IfCtx} {m m1 m2 : Mem} {h o nc nl nd : Nat} {v : BitVec 16}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hstb : ∃ blk, m.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size)
    (hmode : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16197)
    (hmode2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16197)
    (hhv : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some h)
    (hhv2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "have" = some (h + 1))
    (hnc : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" = some nc)
    (hnc2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" = some nc)
    (hnl2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl)
    (hnl : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" = some nl)
    (hnd2 : readNatField? ctx.prog.tags m2 (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd)
    (hnd : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" = some nd)
    (hlt : h < nc)
    (hmutA : MemMutRange m m1 ctx.iw.stBid 156 160)
    (hmutB : MemMutRange m1 m2 ctx.iw.stBid (168 + 2 * o) (168 + 2 * o + 2))
    (ho : o = inflateOrder[h]?.getD 0)
    (hrd : Sem.readVal ctx.prog.tags m2 ctx.iw.stBid (Int64.ofNat (168 + 2 * o)) (.int .u16) =
      some (.int .u16 v))
    (hv : v.toNat ≤ 7) :
    TlModeCl ctx.prog.tags m2 ctx.iw := by
  obtain ⟨nc0, nl0, nd0, h0, e1, e2, e3, e4, b1, b2, b3, b4, b5, b6, hlens⟩ :=
    (tlModeCl_of_inv hinv 16197 hmode).1 rfl
  rw [hnc] at e1; rw [hnl] at e2; rw [hnd] at e3; rw [hhv] at e4
  injection e1 with e1; injection e2 with e2; injection e3 with e3; injection e4 with e4
  subst e1 e2 e3 e4
  obtain ⟨stblk, hstb0, hsz⟩ := hstb
  obtain ⟨stblk1, hstb1, ⟨ms, _⟩, _⟩ := hmutA.2.2 stblk hstb0
  have hstb1' : ∃ blk, m1.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size :=
    ⟨stblk1, hstb1, by rw [ms]; exact hsz⟩
  intro mode hmd
  rw [hmode2] at hmd; injection hmd with hmd; subst hmd
  refine ⟨fun _ => ⟨nc, nl, nd, h + 1, hnc2, hnl2, hnd2, hhv2, b1, b2, b3, b4, b5, hlt,
    fun j hj => ?_⟩, fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
  by_cases hjh : j = h
  · subst hjh; rw [← ho]; exact ⟨v, hrd, hv⟩
  · have hj' : j < h := by omega
    obtain ⟨w, hw, hwb⟩ := hlens j hj'
    have hoj := inflateOrder_getD_le j
    have hoh := inflateOrder_getD_le h
    have hne : inflateOrder[j]?.getD 0 ≠ o := by
      rw [ho]; intro he; exact hjh (tl_order_inj j (by omega) h (by omega) he)
    refine ⟨w, ?_, hwb⟩
    rw [tl_st_readVal_disj' hstb1' hmutB _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      (by rw [sizeofTy_int]; change _ + 2 ≤ _ ∨ _; omega)]
    rw [tl_st_readVal_disj' ⟨stblk, hstb0, hsz⟩ hmutA _ _ (by rw [sizeofTy_int]; change _ + 2 ≤ 8328; omega)
      (Or.inr (by omega))]
    exact hw

/-! ## 3. Annotated loop -/

def tlNeed3Ann (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .doWhileLoop
    (.block [
      .whileLoop
        (.binary .lt (.var "bits") (.cast (.int .u32) (.paren (.lit 3))))
        (ifPullbyteAnn .none .none .none .dec .dec .dec none none none)
        (ifNeedbitsInv2 ctx strict (fun _ => 3)) ifNeedbitsMeas ])
    (.lit 0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def tlDrop3Ann : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .shrEq (.var "hold") (.paren (.lit 3))),
      .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren (.lit 3)))) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def tlLensOrderAnn (rhs : CExpr) : AnnStmt :=
  .expr (.assign .eq (.index (.arrow (.var "state") "lens")
    (.index (.var "order") (.incDec .postInc (.arrow (.var "state") "have")))) rhs)

def tlClBody (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .block [tlNeed3Ann ctx strict, tlLensOrderAnn (.cast (.int .u16) (ifBitsE (.lit 3))), tlDrop3Ann]

def tlClCond : CExpr := .binary .lt (.arrow (.var "state") "have") (.arrow (.var "state") "ncode")

noncomputable def tlShaveMeas (ctx : IfCtx) (s : SymState) : Nat :=
  19 - (readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "have").getD 0

/-- Loop invariant of the code-length-code loop (relative to the loop-entry state `s0`). -/
def tlClInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ rv sf sv, IfHead ctx rv sf sv s1 ∧ sf.mode.toNat = 16197 ∧ ifMeas ctx s1 ≤ ifMeas ctx s0 ∧
    (strict = true → n = 19 - sf.shave.toNat)

noncomputable def tlClLoop (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .whileLoop tlClCond (tlClBody ctx strict) (tlClInv ctx strict) (tlShaveMeas ctx)

theorem tl_erase_clLoop (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 104).take 1 = [(tlClLoop ctx strict).erase] := rfl

theorem tlShaveMeas_eq {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) : tlShaveMeas ctx s = 19 - sf.shave.toNat := by
  unfold tlShaveMeas
  rw [IfStateAt.readNat_u32 hc.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
  rfl

/-! ## 4. VCs -/

/-- `(unsigned short)BITS(3)`. -/
theorem tl_cast_bits3 {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIfRegs ctx rv) (hh64 : rv.hold < 2 ^ 64) (hmv : "hold" ∉ mv)
    (hK : K (.int .u16 (BitVec.ofInt IntKind.u16.bits ((rv.hold % 2 ^ 3 : Nat) : Int))) (.int .u16) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.cast (.int .u16) (ifBitsE (.lit 3))) K := by
  have hlu_h : s.regs.lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := by rw [hregs]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_cast_mk]
  unfold ifBitsE
  refine vc_bits_reg (ctx := ctx) (n := 3) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 3)
    hlu_h hh64 (by decide) (by decide) hmv (fun K' hK' => by rw [vcExprR_lit_mk]; exact hK') ?_
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  have hv : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits (rv.hold % 2 ^ 3)) =
      ((rv.hold % 2 ^ 3 : Nat) : Int) := by
    have h8 : rv.hold % 2 ^ 3 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    change ((BitVec.ofNat 32 (rv.hold % 2 ^ 3)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]
  erw [hv]
  exact hK

/-- Loop condition `state->have < state->ncode`. -/
theorem tl_vc_have_lt_ncode {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {Kt Kf : SymState → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hT : sf.shave.toNat < sf.ncode.toNat → Kt s) (hF : ¬ sf.shave.toNat < sf.ncode.toNat → Kf s) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] tlClCond fun vc _ s2 _ _ =>
        vcBranch vc (Kt s2) (Kf s2) := by
  have r14 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((156 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.shave) :=
    hc.state_at (156, 4, .int .u32, fun sf => .int .u32 sf.shave) (by simp [ifFieldTable])
  have r11 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((144 : Nat) : Int)))
      (.int .u32) = some (.int .u32 sf.ncode) :=
    hc.state_at (144, 4, .int .u32, fun sf => .int .u32 sf.ncode) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  unfold tlClCond
  rw [vcExprR_binary_mk]
  refine if_read_state_u32 hc (if_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 (by simp) rfl ?_
  refine if_read_state_u32 hc (if_fl_u32 ctx "ncode" 144 (by zlib_schema_field_tac)) r11 (by simp) rfl ?_
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hT ?_, fun heq => hF ?_⟩
  · refine Classical.byContradiction fun hcon => ?_
    have : ¬ ((sf.shave.toNat : Int) < sf.ncode.toNat) := by omega
    apply hne; simp [Sem.cmpOrd]; intro h; exact absurd h hcon
  · intro hlt
    apply heq; simp [Sem.cmpOrd, hlt, IntKind.bits]

theorem tl_prog_lt3 (l h b h' b' : Nat) (hb : 3 ≤ b') (he : 8 * h' + b' = 8 * h + b) :
    ifProg l h' (b' - 3) < ifProg l h b := by
  unfold ifProg; omega

theorem tl_bv_succ_toNat (x : BitVec 32) (hx : x.toNat < 19) :
    (BitVec.ofNat 32 (x.toNat + 1)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- One iteration of the code-length-code loop body. -/
theorem tl_vc_cl_body {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16197)
    (hlt : sf.shave.toNat < sf.ncode.toNat)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s')
    (hk : ∀ rv' sf' s', IfHead ctx rv' sf' sv s' → sf'.mode = sf.mode →
      sf'.shave.toNat = sf.shave.toNat + 1 → sf'.ncode = sf.ncode →
      ifMeas ctx s' < ifMeas ctx s → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlClBody ctx strict) := by
  have hc := hh.core
  obtain ⟨hnc19, _, _, _, _, _⟩ := tl_lenlens_facts hh hmode
  have hsh19 : sf.shave.toNat < 19 := by omega
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by rw [hmode]; decide
  have hmd0 : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16197 := by rw [hc.readNat_mode, hmode]
  have hinv0 := hh.inv
  have hstb0 := hc.st_blk8328
  have hnc0 := IfStateAt.readNat_u32 hc.state_at (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hnl0 := IfStateAt.readNat_u32 hc.state_at (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hnd0 := IfStateAt.readNat_u32 hc.state_at (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hhv0 := IfStateAt.readNat_u32 hc.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hm0 : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits := hc.ifMeas_eq'
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlClBody
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vc_needbits2 (nValFn := fun _ => 3) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 3)
    hc (by decide) (by decide)
    (fun rv1 s1 K _ _ _ hK => by rcases s1 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun rv' s' hc' h0 _ hag hm _ => ⟨rfl, ?_⟩)
    (fun rv2 s2 hc2 hn _ hag hhv hm2 ho2 => ?_)
  · dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length]) (by rw [hc'.stack_eq])]
    exact hg _ (tl_leave_nb hh hmr hc' h0 hag hm)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  have hr2 := hc2.regs_eq
  have hs2 := hc2.stack_eq
  simp only at hr2 hs2 hm2 ho2
  subst r2 st2 m2 os2
  try dsimp only
  change 3 ≤ rv2.bits at hn
  change rv2.have_ ≤ rv.have_ at hhv
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_lens_order_assign (ik := .u16)
    (bw := BitVec.ofInt IntKind.u16.bits ((rv2.hold % 2 ^ 3 : Nat) : Int)) hc2 hsh19
    (fun s3 K mv mh hr3 hmv hK => tl_cast_bits3 (hr3.trans hc2.regs_eq) hc2.hold64 hmv hK)
    (fun o s3 m1 ho hoeq hc3 hos3 hr3 hst3 hmutA hmutB hrd3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  simp only at hr3 hst3 hos3
  subst r3 st3 os3
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  refine vc_dropbits_expr (n := 3) (ik := .i32) (nbv := BitVec.ofInt IntKind.i32.bits 3) hc3
    hn (by decide)
    (fun s0 K _ _ _ _ hK => by rcases s0 with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s4 hc4 hm4 ho4 => ?_)
  dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc4.regs_eq, mkIfRegs_length, mkIfRegs_length]) (by rw [hc4.stack_eq])]
  -- the new memory
  have hm4' : s4.mem = m3 := hm4
  have hsucc := tl_bv_succ_toNat sf.shave hsh19
  have hhv3 := IfStateAt.readNat_u32 hc3.state_at (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hnc3 := IfStateAt.readNat_u32 hc3.state_at (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hnl3 := IfStateAt.readNat_u32 hc3.state_at (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hnd3 := IfStateAt.readNat_u32 hc3.state_at (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have hmd3 : readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16197 := by rw [hc3.readNat_mode]; exact congrArg some hmode
  dsimp only at hhv3 hnc3 hnl3 hnd3
  rw [hsucc] at hhv3
  have hm8 : rv2.hold % 2 ^ 3 < 2 ^ 15 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hv7 : (BitVec.ofInt 16 (valIntNum .u16
      (BitVec.ofInt IntKind.u16.bits ((rv2.hold % 2 ^ 3 : Nat) : Int)))).toNat ≤ 7 := by
    erw [Zlib.Proof.Infback.ib_u16_small _ hm8]
    have : rv2.hold % 2 ^ 3 < 8 := Nat.mod_lt _ (by decide)
    omega
  have hcl3 : TlModeCl ctx.prog.tags m3 ctx.iw :=
    tlModeCl_lenlens_step hinv0 hstb0 hmd0 hmd3 hhv0 hhv3 hnc0 hnc3 hnl3 hnl0 hnd3 hnd0 hlt
      hmutA hmutB (by rw [hoeq]; exact tl_ordIdx_eq _ hsh19) hrd3 hv7
  have hmut : MemMutRange m m3 ctx.iw.stBid 156 1384 :=
    (hmutA.widen (Nat.le_refl _) (by omega)).trans (hmutB.widen (by omega) (by omega))
  have hnext3 : readField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "next" := by
    rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
      readField?_state_eq (ctx := ctx) (fld := "next"), readField?_state_eq (ctx := ctx) (fld := "next")]
    exact (hc3.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])).trans
      (hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])).symm
  have hinv3 : InflateStateInv ctx.prog.tags ctx.gEnv m3 (.ptr ctx.sb ctx.soff) ctx.iw :=
    tlInv_of_mid hinv0 hmut (Nat.le_refl _) (Nat.le_refl _) ⟨_, hhv3⟩ hnext3 hcl3
  have hh4 := tl_head_step hh hc4 (by rw [hm4']; exact hinv3) (by rw [hm4']; exact hmut) rfl hmr
    hag.1 hag.2.2.2.2.1 hhv rfl rfl hag.2.2.2.2.2.2.1
  refine hk _ _ _ hh4 rfl hsucc rfl ?_
  rw [hc4.ifMeas_eq', hm0]
  refine ifMeasOf_lt_of_prog (by rw [hmode]; decide) ?_
  have a7 : rv2.left = rv.left := hag.2.2.2.2.2.2.1
  dsimp only
  rw [a7]
  exact tl_prog_lt3 _ _ _ _ _ hn hag.2.2.2.2.2.2.2.2

/-- The code-length-code loop (item 104) from LENLENS. -/
theorem tl_vc_cl_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16197)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s')
    (hk : ∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → sf'.mode.toNat = 16197 →
      ¬ sf'.shave.toNat < sf'.ncode.toNat → ifMeas ctx s' ≤ ifMeas ctx s → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlClLoop ctx strict) := by
  have hc := hh.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlClLoop
  rw [vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · cases strict
    · exact ⟨rv, sf, sv, hh, hmode, Nat.le_refl _, fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, hh, hmode, Nat.le_refl _, fun _ => tlShaveMeas_eq hc⟩
  · have hinv' : tlClInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n s1 := by
      cases strict
      · obtain ⟨rfl, h⟩ := hinv; exact h
      · exact hinv
    obtain ⟨rv1, sf1, sv1, hh1, hmode1, hme1, hn1⟩ := hinv'
    refine tl_vc_have_lt_ncode hh1.core (fun hlt => ?_) (fun hge => hk rv1 sf1 sv1 s1 hh1 hmode1 hge hme1)
    obtain ⟨hnc19, _, _, _, _, _⟩ := tl_lenlens_facts hh1 hmode1
    refine tl_vc_cl_body hh1 hmode1 hlt (fun s' hp => ⟨rfl, hg s' hp⟩)
      (fun rv' sf' s' hh' hmd' hsh' _ hme' => ?_)
    have hmode' : sf'.mode.toNat = 16197 := by rw [hmd']; exact hmode1
    have hme'' : ifMeas ctx s' ≤ ifMeas ctx ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ := Nat.le_trans (Nat.le_of_lt hme') hme1
    have hmeas' := tlShaveMeas_eq hh'.core
    cases strict
    · exact ⟨rv', sf', sv1, hh', hmode', hme'', fun h => Bool.noConfusion h⟩
    · refine ⟨?_, rv', sf', sv1, hh', hmode', hme'', fun _ => hmeas'⟩
      rw [hmeas', hn1 rfl, hsh']; omega

end Zlib.Proof.InflateMain.Tbl
