import Zlib.Proof.Inflate.Main.Tbl.Here

/-!
# `Zlib.Proof.InflateMainTblRoot` — the root decode loop
`for (;;) { here = state->lcf[BITS(state->lbf)]; if ((unsigned)(here.bits) <= bits) break; PULLBYTE(); }`

`tl_vc_root_loop`: from the shared head (modes 16197..16205), for any table `.ptr tb toff` valid with
root `R ≥ lb` (`tb ≠ here`).  Invariant `tlRootInv`: same flat state, `NbAgree` with the entry,
`have` non-increasing, only the `here` cell written; measure `have`.  Out of input it reaches
`IfLeavePostG` (`tl_leave_here`).  No prefix fact is needed: a byte is pulled only while
`bits < here.bits ≤ R ≤ 15`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

/-- `NEEDBITS`/`PULLBYTE` out of input after a run that only wrote the `here` cell. -/
theorem tl_leave_here {ctx : IfCtx} {rv rv' : IfRegs} {sf : IfFields} {sv sv' : IfStkVals}
    {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv' sf sv' s') (h0 : rv'.have_ = 0) (hag : NbAgree rv rv')
    (hblk : ∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b) :
    IfLeavePostG ctx s' := by
  obtain ⟨a1, _, _, _, a5, a6, a7, _, _⟩ := hag
  have hnb : sf.mode.toNat ≠ M_BAD := by unfold M_BAD; omega
  have hret := hh.ret0 hnb
  have hle := hh.core.in_buf.1
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hsb_ne : ctx.sb ≠ ctx.hereBid := hne_mIn _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hsbeq := hblk _ hsb_ne
  have hown : ∀ b, b ∈ ctx.iw.ownedList → s'.mem.blocks b = s.mem.blocks b := fun b hb =>
    hblk b (fun he => by
      subst he
      simp only [InflateWitness.ownedList, List.mem_cons] at hb
      rcases hb with h | h
      · exact hne_mIn _ (by rw [hstb0]; rfl) h.symm
      · cases hw : ctx.iw.win? with
        | none => rw [hw] at h; cases h
        | some wb =>
          rw [hw] at h; simp at h; subst h
          exact hne_mIn _ (hh.core.base.win_blk _ hw).1 rfl)
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    InflateStateInv.congr_blocks rfl hown
      ⟨readField?_congr_block _ hsbeq, readField?_congr_block _ hsbeq, readField?_congr_block _ hsbeq,
        readField?_congr_block _ hsbeq⟩
      (fun b blk hb hk _ => hblk b (fun he => by
        subst he
        obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hh.core.stk_at
        rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)) hh.inv
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hh.core.out_le hge
  have hnoin : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ ≠ ctx.availIn0 := by
    intro hm0' hb0' hhv
    have := (hh.ghost.noInput hm0' hb0' hhv).2.2
    unfold M_HEAD M_TYPEDO at this; omega
  have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg hsbeq
    (fun b blk hb hk => hblk b (fun he => by
      subst he
      obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hh.core.stk_at
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk))
  refine ⟨rv', sf, sv', hc', hinv', ⟨?_, ?_⟩, hmsg',
    ⟨0, a1.trans hret, fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
    IfLeaveFacts.step hh.lf (Or.inl (by omega)) rfl (IfTotals.of_sb_eq hh.lf.2.2 hsbeq)
      (tl_ou_mIn hh.lf.1.2.1 a7 (fun b _ _ hs => hblk b (hne_mIn b hs)))
      (hh.lf.1.2.2.1.congr (readField?_congr_block _ hsbeq) (fun b blk hb hk _ => hblk b (fun he => by
        subst he
        obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hh.core.stk_at
        rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)))⟩
  · intro hm0' hb0' hhv
    exact absurd (by omega) (hnoin hm0' hb0')
  · intro hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro r hr h1
    rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)

def tlRegHave (s : SymState) : Nat :=
  match s.regs.lookup "have" with
  | some (.int .u32 bv, _) => bv.toNat
  | _ => 0

theorem tlRegHave_eq {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) : tlRegHave s = rv.have_ := by
  unfold tlRegHave; rw [hc.regs_eq]
  have hlu : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat 32 rv.have_), .int .u32) := rfl
  rw [hlu]; dsimp only
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hc.have_lt)

def tlRootInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ rv0 sf sv0 rv1 sv1, IfCore ctx rv0 sf sv0 s0 ∧ IfCore ctx rv1 sf sv1 s1 ∧ NbAgree rv0 rv1 ∧
    rv1.have_ ≤ rv0.have_ ∧ (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s0.mem.blocks b) ∧
    s1.os = s0.os ∧ (strict = true → n = rv1.have_)

def tlRootBody (lcf lbf : String) : AnnStmt :=
  .block [tlHereAssign lcf lbf, tlHereBreak, ifPullbyteAnn .none .none .none .dec .dec .dec none none none]

def tlRootLoop (ctx : IfCtx) (strict : Bool) (lcf lbf : String) : AnnStmt :=
  .forLoop none none none (tlRootBody lcf lbf) (tlRootInv ctx strict) tlRegHave

theorem tl_nb_trans {a b c : IfRegs} (h1 : NbAgree a b) (h2 : NbAgree b c) : NbAgree a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9⟩

theorem tl_vc_root_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {lcf lbf : String} {lcoff lboff : Nat} {tb : BlockId} {toff : Int64} {lb R cnt : Nat}
    {isDist : Bool}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lcf = some (lcoff, .ptr codeConstTy))
    (hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lcoff : Nat))) (.ptr codeConstTy) = some (.ptr tb toff))
    (hfl_lb : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lbf = some (lboff, .int .u32))
    (hrd_lb : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lboff : Nat))) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 lb)))
    (hR : lb ≤ R) (htb : tb ≠ ctx.hereBid)
    (hct : CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt isDist)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s')
    (hk : ∀ rv' sv' (cv : CodeVal) s', IfCore ctx rv' sf sv' s' → sv'.here = some cv →
      NbAgree rv rv' → rv'.have_ ≤ rv.have_ →
      (∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b) → s'.os = s.os →
      cv.bits.toNat ≤ rv'.bits →
      CodeSlotEntryValid true isDist cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlRootLoop ctx strict lcf lbf) := by
  have hc := hh.core
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_ne : ctx.iw.stBid ≠ ctx.hereBid := hne_mIn _ (by rw [hstb0]; rfl)
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlRootLoop
  rw [vcStmtGen_forLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · dsimp only
    cases strict
    · exact ⟨rv, sf, sv, rv, sv, hc, hc, NbAgree.refl rv, Nat.le_refl _, fun _ _ => rfl, rfl,
        fun h => Bool.noConfusion h⟩
    · exact ⟨rv, sf, sv, rv, sv, hc, hc, NbAgree.refl rv, Nat.le_refl _, fun _ _ => rfl, rfl,
        fun _ => tlRegHave_eq hc⟩
  · have hinv' : tlRootInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n s1 := by
      cases strict
      · obtain ⟨rfl, h⟩ := hinv; exact h
      · exact hinv
    obtain ⟨rv0, sf0, sv0, rv1, sv1, hc0, hc1, hag1, hhv1, hblk1, hos1, hn1⟩ := hinv'
    have hrv0 : rv = rv0 := IfCore.regs_unique hc hc0
    subst hrv0
    have hsf0 : sf = sf0 := tl_stateAt_unique hc.state_at hc0.state_at
    subst hsf0
    dsimp only
    -- facts at `s1`
    have hst1 : s1.mem.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid := hblk1 _ hst_ne
    have hrd_lc1 := (readVal_eq_of_blocks_eq ctx.prog.tags hst1 _ _).trans hrd_lc
    have hrd_lb1 := (readVal_eq_of_blocks_eq ctx.prog.tags hst1 _ _).trans hrd_lb
    have hct1 : CodeTableValid ctx.prog.tags s1.mem (.ptr tb toff) R cnt isDist :=
      CodeTableValid.congr_block rfl (hblk1 _ htb) hct
    have hR15 : R ≤ 15 := hct.2.1
    rcases s1 with ⟨r1, st1, m1, os1⟩
    have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
    have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
    subst hr1 hs1
    unfold tlRootBody
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine tl_vc_here_assign hc1 hfl_lc hrd_lc1 hfl_lb hrd_lb1 hR hct1
      (fun cv s2 hc2 hos2 hmut2 hslot => ?_)
    have hbits15 : cv.bits.toNat ≤ 15 := by obtain ⟨_, h, _⟩ := hslot; exact h
    have hbitsR : cv.bits.toNat ≤ R := by obtain ⟨_, _, h, _⟩ := hslot; simpa using h
    have hblk2 : ∀ b, b ≠ ctx.hereBid → s2.mem.blocks b = m.blocks b := fun b hb =>
      (hmut2.2.1 b hb).trans (hblk1 b hb)
    rcases s2 with ⟨r2, st2, m2, os2⟩
    have hr2 := hc2.regs_eq
    have hs2 := hc2.stack_eq
    simp only at hr2 hs2 hos2
    subst hr2 hs2 hos2
    dsimp only
    rw [vcStmtListGen_cons_mk]
    refine tl_vc_here_break hc2 rfl (fun hle => ?_) (fun hlt => ?_)
    · -- `break`: leave the loop
      dsimp only
      rw [Zlib.Proof.Infback.exitBlock_same_len rfl rfl]
      exact hk rv1 _ cv _ hc2 rfl hag1 hhv1 hblk2 hos1 hle hslot
    · -- `PULLBYTE();`
      dsimp only
      rw [vcStmtListGen_singleton_mk]
      refine vc_pullbyte hc2 (by omega) (fun h0 => ?_) (fun byte nx' s3 hpos _ hc3 hm3 hos3 => ?_)
      · show AnnStmt.annHasLabel "inf_leave" _ = false ∧ k.onGoto "inf_leave" _
        refine ⟨rfl, ?_⟩
        rw [Zlib.Proof.Infback.exitBlock_same_len rfl rfl]
        exact hg _ (tl_leave_here hh hmr hc2 h0 hag1 hblk2)
      · dsimp only
        rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc3.regs_eq, mkIfRegs_length, mkIfRegs_length])
          (by rw [hc3.stack_eq])]
        have hag3 : NbAgree rv (pullRegs rv1 byte nx') := by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hag1
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by unfold pullRegs; dsimp only; omega⟩
        have hhv3 : (pullRegs rv1 byte nx').have_ ≤ rv.have_ := by unfold pullRegs; dsimp only; omega
        have hblk3 : ∀ b, b ≠ ctx.hereBid → s3.mem.blocks b = m.blocks b := fun b hb => by
          rw [hm3]; exact hblk2 b hb
        have hmeas3 := tlRegHave_eq hc3
        have hInv3 : ∀ n', (strict = true → n' = (pullRegs rv1 byte nx').have_) →
            tlRootInv ctx strict ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩ n' s3 := fun n' hn' =>
          ⟨rv, sf, sv0, _, _, hc0, hc3, hag3, hhv3, hblk3, hos3.trans hos1, hn'⟩
        cases strict
        · exact hInv3 0 (fun h => Bool.noConfusion h)
        · refine ⟨?_, hInv3 _ (fun _ => hmeas3)⟩
          rw [hmeas3, hn1 rfl]; unfold pullRegs; dsimp only; omega

end Zlib.Proof.InflateMain.Tbl
