import Zlib.Proof.Inflate.Main.Dx.DistFr
import Zlib.Proof.Inflate.Main.Dx.Chain

/-!
# `Zlib.Proof.InflateMainDxMatch` — `case MATCH:` (`DxMatchBody`)

`if (left == 0) goto inf_leave;` (`ln_vc_left0`, leave post), the middle items 161..166
(open, narrowed: `DxMatchMidVC` — `copy = out - left`, the window / output source, `copy` clamps,
`left -= copy; state->length -= copy;` and the byte loop), then
`if (state->length == 0) state->mode = LEN; break;` re-establishing `IfHead` (`dxInvStep`,
`IfHead.step_nonExtra`) with the outer measure decrease (`left` drops by `copy ≥ 1`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Len
open Zlib.Proof.Infback (infStatePtrTy)

set_option maxRecDepth 200000

def dxLeft0 : AnnStmt := .ifStmt (.binary .eq (.var "left") (.lit 0)) (.gotoStmt "inf_leave") none
def dxLenIf : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "length") (.lit 0))
    (.expr (.assign .eq (.arrow (.var "state") "mode") (.var "LEN"))) none

def dxMatchMidItems : List CStmt := (ifSwitchList.drop 161).take 6

/-- **Open** (narrowed): MATCH items 161..166, from the head in MATCH with `left ≠ 0`, to a state
with `left` and `length` lowered by the same `copy ≥ 1` (the "too far back" arm breaks into `kp`). -/
def DxMatchMidVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ M : List AnnStmt, AnnStmt.eraseList M = dxMatchMidItems ∧ (∀ lbl, AnnStmt.annHasLabelList lbl M = false) ∧
  M ≠ [] ∧
  ∀ (n : Nat) (kp : ContPost) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState)
    (T : List AnnStmt),
    IfStepK ctx strict n kp → IfRetKG ctx kp → IfHead ctx rv sf sv s → sf.mode.toNat = 16204 →
    rv.left ≠ 0 → (strict = true → ifMeas ctx s ≤ n) → (∀ lbl, AnnStmt.annHasLabelList lbl T = false) →
    (∀ (rv' : IfRegs) (L' : BitVec 32) (c : Nat) (s' : SymState),
      IfCore ctx rv' { sf with length := L' } sv s' → 1 ≤ c → c ≤ rv.left →
      L'.toNat + c = sf.length.toNat → rv'.left + c = rv.left → rv'.ret = rv.ret → rv'.out = rv.out →
      rv'.have_ = rv.have_ → rv'.bits = rv.bits →
      (∀ b, IfHeadBlk ctx.prog.tags s.mem ctx.head0 b → s'.mem.blocks b = s.mem.blocks b) →
      s'.mem.blocks ctx.sb = s.mem.blocks ctx.sb → IfMsgOk ctx s'.mem → IfMsgC ctx s'.mem →
      DxFrT ctx s.mem s'.mem → s'.os = s.os →
      vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s' T) →
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s (M ++ T)

theorem dx_findGotoAnn_none (lbl : String) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => AnnStmt.annHasLabel lbl s = false → AnnStmt.findGotoAnn lbl s = none
      | .inr ss => AnnStmt.annHasLabelList lbl ss = false → AnnStmt.findGotoAnnList lbl ss = none
  | .inl s => by
    intro h
    cases s with
    | labelStmt l body =>
      simp only [AnnStmt.annHasLabel, Bool.or_eq_false_iff] at h
      rw [findGotoAnn_labelStmt_mk, h.1]
      exact dx_findGotoAnn_none lbl (.inl body) h.2
    | block ss =>
      simp only [AnnStmt.annHasLabel] at h
      rw [findGotoAnn_block_mk, dx_findGotoAnn_none lbl (.inr ss) h]; rfl
    | ifStmt c t f? =>
      cases f? with
      | none =>
        simp only [AnnStmt.annHasLabel, Bool.or_false] at h
        rw [findGotoAnn_ifStmt_none_mk, dx_findGotoAnn_none lbl (.inl t) h, h]; rfl
      | some f =>
        simp only [AnnStmt.annHasLabel, Bool.or_eq_false_iff] at h
        rw [findGotoAnn_ifStmt_some_mk, dx_findGotoAnn_none lbl (.inl t) h.1, h.1]
        exact dx_findGotoAnn_none lbl (.inl f) h.2
    | ifJoin c t f? J =>
      cases f? with
      | none =>
        simp only [AnnStmt.annHasLabel, Bool.or_false] at h
        rw [findGotoAnn_ifJoin_none_mk, dx_findGotoAnn_none lbl (.inl t) h, h]; rfl
      | some f =>
        simp only [AnnStmt.annHasLabel, Bool.or_eq_false_iff] at h
        rw [findGotoAnn_ifJoin_some_mk, dx_findGotoAnn_none lbl (.inl t) h.1, h.1]
        exact dx_findGotoAnn_none lbl (.inl f) h.2
    | switchStmt scrut body =>
      simp only [AnnStmt.annHasLabel] at h
      rw [findGotoAnn_switchStmt_mk, dx_findGotoAnn_none lbl (.inl body) h]; rfl
    | caseStmt v body =>
      simp only [AnnStmt.annHasLabel] at h
      exact dx_findGotoAnn_none lbl (.inl body) h
    | defaultStmt body =>
      simp only [AnnStmt.annHasLabel] at h
      exact dx_findGotoAnn_none lbl (.inl body) h
    | nop | expr _ | decl _ | decls _ | stackDecl _ | stackDecls _ | mixedDecls _
    | whileLoop _ _ _ _ | doWhileLoop _ _ _ _ | doWhileGotos _ _ _ _ _
    | forLoop _ _ _ _ _ _ | gotoStmt _ | breakStmt | continueStmt | returnStmt _ | fallthrough | asmStmt _ => rfl
  | .inr ss => by
    intro h
    cases ss with
    | nil => rfl
    | cons hd tl =>
      simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h
      rw [findGotoAnnList_cons_mk, dx_findGotoAnn_none lbl (.inl hd) h.1, h.1]
      exact dx_findGotoAnn_none lbl (.inr tl) h.2
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss


theorem dx_findGotoList_none {lbl : String} {ss : List AnnStmt} (h : AnnStmt.annHasLabelList lbl ss = false) :
    AnnStmt.findGotoAnnList lbl ss = none := dx_findGotoAnn_none lbl (.inr ss) h

/-- `if (state->length == 0) state->mode = LEN;` -/
theorem dx_vc_lenIf {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s)
    (hz : sf.length.toNat = 0 → ∀ s', IfCore ctx rv { sf with mode := BitVec.ofNat 32 16200 } sv s' →
      s'.os = s.os → s'.regs = s.regs → s'.stack = s.stack →
      MemMutRange s.mem s'.mem ctx.iw.stBid 8 (8 + 4) → k.normal s')
    (hnz : sf.length.toNat ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s dxLenIf := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold dxLenIf
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine if_read_state_u32 hc0 (dx_fl_length ctx) (dx_rd_length hc0.state_at) (by simp) rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_u32_i32]
  refine ⟨trivial, ?_⟩
  have e0 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  erw [e0]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun h => ?_, fun h => hnz ?_⟩
  · have hl0 : sf.length.toNat = 0 := by
      refine Classical.byContradiction fun hne => ?_
      apply h; simp [Sem.cmpOrd, IntKind.bits]; omega
    exact vc_set_mode_mut hc rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LEN) (by decide) (hz hl0)
  · intro hl0; apply h; simp [Sem.cmpOrd, hl0, IntKind.bits]

theorem dx_back_bounds {ctx : IfCtx} {m : Mem} {sf : IfFields}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw) (h : IfStateAt ctx m sf) :
    -1 ≤ sf.back.toInt ∧ sf.back.toInt ≤ 256 := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsc, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, bk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h13, h13b, h13c, _⟩ := hsc
  rw [dx_rd_back h] at h13
  cases h13
  exact ⟨h13b, h13c⟩

/-- The `break` at the end of MATCH: the shared head at the new state, smaller measure. -/
theorem dx_match_fin {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost}
    (hg50 : DxG50 ctx) (hK : IfStepK ctx strict n kp)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16204) (hn : strict = true → ifMeas ctx s ≤ n)
    (hL2 : sf.length.toNat ≤ 258) (hO1 : 1 ≤ sf.offset.toNat) (hO2 : sf.offset.toNat ≤ 32768)
    (hW1 : sf.length.toNat ≤ sf.was.toNat) (hW2 : sf.was.toNat ≤ 258)
    {rv' : IfRegs} {L' md : BitVec 32} {c : Nat} {s'' : SymState}
    (hc'' : IfCore ctx rv' { sf with length := L', mode := md } sv s'')
    (hmd : (md.toNat = 16204 ∧ 1 ≤ L'.toNat) ∨ md.toNat = 16200)
    (hc1 : 1 ≤ c) (hL : L'.toNat + c = sf.length.toNat) (hleft : rv'.left + c = rv.left)
    (hret' : rv'.ret = rv.ret) (hout' : rv'.out = rv.out) (hhv' : rv'.have_ = rv.have_) (hbits' : rv'.bits = rv.bits)
    (hhb : ∀ b, IfHeadBlk ctx.prog.tags s.mem ctx.head0 b → s''.mem.blocks b = s.mem.blocks b)
    (hsb : s''.mem.blocks ctx.sb = s.mem.blocks ctx.sb) (hmsg : IfMsgOk ctx s''.mem)
    (hmc : IfMsgC ctx s''.mem)
    (hfrT : DxFrT ctx s.mem s''.mem) :
    kp.onBreak s'' := by
  have hc := hh.core
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmd' : md.toNat = 16204 ∨ md.toNat = 16200 := by rcases hmd with ⟨h, _⟩ | h <;> simp [h]
  have hnb : sf.mode.toNat ≠ M_BAD := by rw [hm]; decide
  have hret : rv.ret = .int .i32 0 := hh.ret0 hnb
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      rw [hm] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hc.out_le hge
  have tabs := dx_tabsT hg50 hc hh.inv hfrT
  have hbk := dx_back_bounds hh.inv hc.state_at
  have hinv'' : InflateStateInv ctx.prog.tags ctx.gEnv s''.mem ctx.strm ctx.iw :=
    dxInvStep hh.inv hc.state_at hc''.state_at rfl hmo
      (Or.inl (by show 16199 ≤ md.toNat ∧ md.toNat ≤ 16205; omega)) hc.base hc''.base hc.frame hc''.frame
      tabs.1 tabs.2 hbk
      ⟨fun h => absurd h (by show ¬ md.toNat = 16201; omega), fun h => absurd h (by show ¬ md.toNat = 16202; omega),
        fun h => absurd h (by show ¬ md.toNat = 16203; omega),
        fun h => by
          have h' : md.toNat = 16204 := h
          rcases hmd with ⟨_, hl1⟩ | h2
          · exact ⟨hl1, by show L'.toNat ≤ 258; omega, hO1, hO2, by show L'.toNat ≤ sf.was.toNat; omega, hW2⟩
          · omega⟩
  have hg'' : IfGhost ctx rv' { sf with length := L', mode := md } := by
    refine ⟨fun hm0' hb0' hhv'' => ?_, fun hlt => ?_⟩
    · have := (hh.ghost.noInput hm0' hb0' (by rw [← hhv']; exact hhv'')).2.2
      rw [hm] at this; unfold M_HEAD M_TYPEDO at this; omega
    · rw [hout'] at hlt; omega
  have hh'' := IfHead.step_nonExtra (hent := by
      show ¬ IfEntryMode md.toNat
      unfold IfEntryMode M_MEM M_HEAD; omega) hh hc'' hinv'' hg'' hmsg
    (fun _ => hret'.trans hret) rfl ⟨by show md.toNat ≠ M_HEAD; unfold M_HEAD; omega,
      by show md.toNat ≠ 16185; omega⟩
    hhb (IfLeaveFacts.step hh.lf (Or.inl (by show 16181 ≤ md.toNat; omega)) rfl (hh.lf.2.2.of_sb_eq hsb)
      (IfOutUnch.of_ne (by have := hc.left_le; have := hc.out_le; omega)) hmc)
  refine hK.1 _ _ _ _ hh'' (fun hs => ?_)
  have := hn hs
  rw [hc.ifMeas_eq', hm] at this
  rw [hc''.ifMeas_eq']
  refine Nat.lt_of_lt_of_le (ifMeasOf_lt_of_prog (mo := 16204) (by decide) ?_) this
  unfold ifProg; rw [hhv', hbits']; omega

theorem dx_match_mode {sf : IfFields} (hm : sf.mode.toNat = 16204) : sf.mode = BitVec.ofNat 32 16204 :=
  BitVec.eq_of_toNat_eq (by rw [hm]; rfl)

/-- `case MATCH:` as a body ending in `break`, modulo gap G50 and the middle (`DxMatchMidVC`). -/
theorem dx_match_body {ctx : IfCtx} {strict : Bool} (hg50 : DxG50 ctx) (hmid : DxMatchMidVC ctx strict) :
    DxMatchBody ctx strict dxMatchItems := by
  obtain ⟨M, hMe, hMl, hMne, hMv⟩ := hmid
  refine ⟨dxLeft0 :: (M ++ [dxLenIf, .breakStmt]), ?_, ?_, by simp, ?_⟩
  · rw [AnnStmt.eraseList_cons, dx_eraseList_append, hMe]; rfl
  · exact dx_nolabel_case (v := 0) (B := M ++ [dxLenIf, .breakStmt]) (dx_nolabel_append hMl (fun _ => rfl)) |>
      fun h lbl => by
        have := h lbl
        simp only [AnnStmt.annHasLabelList, AnnStmt.annHasLabel, Bool.false_or] at this ⊢
        exact this
  intro n kp R hK hR hRl rv sf sv s hh hm hn
  have hc := hh.core
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  obtain ⟨lcode, dcode, lb, db, len, off, ex, was, back, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    _, _, _, _, _, m4⟩ := (tlModeCl_of_inv hh.inv) sf.mode.toNat hc.state_at.readNat_mode |>.2.2 hmo
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := m4 hm
  have eL : len = sf.length.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "length") (off := 108) (get := fun sf => sf.length)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g5
    exact (Option.some.inj g5).symm
  have eO : off = sf.offset.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "offset") (off := 112) (get := fun sf => sf.offset)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g6
    exact (Option.some.inj g6).symm
  have eW : was = sf.was.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "was") (off := 8320) (get := fun sf => sf.was)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g8
    exact (Option.some.inj g8).symm
  subst eL eO eW
  have hnb : sf.mode.toNat ≠ M_BAD := by rw [hm]; decide
  have hret : rv.ret = .int .i32 0 := hh.ret0 hnb
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      rw [hm] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hc.out_le hge
  have hl32 : rv.left < 2 ^ 32 := hc.left_lt
  obtain ⟨a, M', rfl⟩ : ∃ a M', M = a :: M' := by
    cases M with
    | nil => exact absurd rfl hMne
    | cons a M' => exact ⟨a, M', rfl⟩
  have hlist : (dxLeft0 :: (a :: M' ++ [dxLenIf, AnnStmt.breakStmt]) ++ R) =
      dxLeft0 :: a :: (M' ++ (dxLenIf :: .breakStmt :: R)) := by simp
  rw [hlist]
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk]
  have hT : ∀ lbl, AnnStmt.annHasLabelList lbl (dxLenIf :: .breakStmt :: R) = false := fun lbl => by
    show (AnnStmt.annHasLabel lbl dxLenIf || (AnnStmt.annHasLabel lbl .breakStmt ||
      AnnStmt.annHasLabelList lbl R)) = false
    rw [hRl lbl]; rfl
  have hTa : ∀ lbl, AnnStmt.annHasLabelList lbl (a :: (M' ++ (dxLenIf :: .breakStmt :: R))) = false := by
    have := dx_nolabel_append hMl hT
    simpa using this
  refine ln_vc_left0 rfl hl32 (fun h0 => ?_) (fun hnz => ?_)
  · dsimp only
    split
    · rename_i heq
      rw [dx_findGotoList_none (hTa _)] at heq
      cases heq
    · exact ⟨hTa _, hK.2 _ ⟨rv, sf, sv, hc, hh.inv, hh.ghost, hh.msg,
        ⟨0, hret, fun _ => Or.inr (Or.inl ⟨h0, hout_eq⟩), Or.inl rfl⟩,
        fun r hr h1 _ _ => by rw [hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide),
        hh.lf⟩⟩
  dsimp only
  refine hMv n kp rv sf sv _ (dxLenIf :: .breakStmt :: R) hK hR hh hm hnz hn hT
    (fun rv' L' c s' hc' hc1 hcl hL hleft hret' hout' hhv' hbits' hhb hsb hmsg' hmc' hfrT hos' => ?_)
  rcases s' with ⟨r', st', m', os'⟩
  have hr' : r' = mkIfRegs ctx rv' := hc'.regs_eq
  have hs' : st' = ctx.stkEnv := hc'.stack_eq
  subst hr' hs'
  rw [vcStmtListGen_cons_mk]
  refine dx_vc_lenIf hc' (fun hl0 s'' hc'' _ hr'' hs'' hmut => ?_) (fun hl0 => ?_)
  · rcases s'' with ⟨r'', st'', m'', os''⟩
    simp only at hr'' hs''
    subst hr'' hs''
    refine vcStmtListGen_break_cons ?_
    have hsbst : ctx.sb ≠ ctx.iw.stBid := ctx.sb_ne_st
    exact dx_match_fin hg50 hK hh hm hn c2 c3 c4 c5 c6 (md := BitVec.ofNat 32 16200) hc'' (Or.inr rfl) hc1 hL hleft
      hret' hout' hhv' hbits'
      (fun b hb => (hmut.2.1 b (hh.headBlk_ok hb).2.1).trans (hhb b hb))
      ((hmut.2.1 _ hsbst).trans hsb)
      (IfMsgOk.of_pres hmsg' (hmut.2.1 _ hsbst) (fun b blk hb hk => hmut.2.1 b (hc'.glob_ne_st hb hk)))
      (hmc'.of_oth hc' (readField?_congr_block _ (hmut.2.1 _ hsbst)) (fun b _ _ h => hmut.2.1 b h))
      (hfrT.trans (DxFrT.of_mut_st hmut (Or.inl (by decide))))
  · refine vcStmtListGen_break_cons ?_
    have hc'' : IfCore ctx rv' { sf with length := L', mode := sf.mode } sv
        { regs := mkIfRegs ctx rv', stack := ctx.stkEnv, mem := m', os := os' } := hc'
    exact dx_match_fin hg50 hK hh hm hn c2 c3 c4 c5 c6 hc'' (Or.inl ⟨hm, by have : L'.toNat ≠ 0 := hl0; omega⟩) hc1 hL hleft
      hret' hout' hhv' hbits' hhb hsb hmsg' hmc' hfrT

end Zlib.Proof.InflateMain.Dx
