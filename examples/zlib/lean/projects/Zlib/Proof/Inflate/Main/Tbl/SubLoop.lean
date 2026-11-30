import Zlib.Proof.Inflate.Main.Tbl.Sub3
import Zlib.Proof.Inflate.Main.Tbl.Root
import Zlib.Proof.Inflate.Main.Head.Base

/-!
# `Zlib.Proof.InflateMainTblSubLoop` — the second-level decode loop (generic over the table)

`for (;;) { here = state->lcf[last.val + (BITS(last.bits + last.op) >> last.bits)];
  if ((unsigned)(last.bits + here.bits) <= bits) break; PULLBYTE(); }`

`tl_vc_sub_loop`: for any table `.ptr tb toff` valid with root `R` (`lencode` / `lenbits` or
`distcode` / `distbits`) and a link entry `last` (`last.bits = R`, `last.op + R ≤ 15`,
`2^R ≤ last.val`, `last.val + 2^last.op ≤ count`).  No prefix fact is needed: a byte is pulled only
while `bits < last.bits + here.bits ≤ 15`.  Out of input it reaches `IfLeavePostG` (`tl_leave_hl`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

/-- `PULLBYTE` out of input after a run that only wrote the `here` and `last` cells. -/
theorem tl_leave_hl {ctx : IfCtx} {rv rv' : IfRegs} {sf : IfFields} {sv sv' : IfStkVals}
    {s s' : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv' sf sv' s') (h0 : rv'.have_ = 0) (hag : NbAgree rv rv')
    (hblk : ∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → s'.mem.blocks b = s.mem.blocks b) :
    IfLeavePostG ctx s' := by
  obtain ⟨a1, _, _, _, a5, a6, a7, _, _⟩ := hag
  have hnb : sf.mode.toNat ≠ M_BAD := by unfold M_BAD; omega
  have hret := hh.ret0 hnb
  have hle := hh.core.in_buf.1
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  have hne_mInL : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.lastBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hsb_ne : ctx.sb ≠ ctx.hereBid := hne_mIn _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hsb_neL : ctx.sb ≠ ctx.lastBid := hne_mInL _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hsbeq := hblk _ hsb_ne hsb_neL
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
      (fun he => by
      subst he
      simp only [InflateWitness.ownedList, List.mem_cons] at hb
      rcases hb with h | h
      · exact hne_mInL _ (by rw [hstb0]; rfl) h.symm
      · cases hw : ctx.iw.win? with
        | none => rw [hw] at h; cases h
        | some wb =>
          rw [hw] at h; simp at h; subst h
          exact hne_mInL _ (hh.core.base.win_blk _ hw).1 rfl)
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    InflateStateInv.congr_blocks rfl hown
      ⟨readField?_congr_block _ hsbeq, readField?_congr_block _ hsbeq, readField?_congr_block _ hsbeq,
        readField?_congr_block _ hsbeq⟩
      (fun b blk hb hk _ => hblk b (fun he => by
        subst he
        obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hh.core.stk_at
        rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk) (fun he => by
        subst he
        obtain ⟨_, _, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hh.core.stk_at
        rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk)) hh.inv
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
      rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk) (fun he => by
      subst he
      obtain ⟨_, _, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hh.core.stk_at
      rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk))
  refine ⟨rv', sf, sv', hc', hinv', ⟨?_, ?_⟩, hmsg',
    ⟨0, a1.trans hret, fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
    IfLeaveFacts.step hh.lf (Or.inl (by omega)) rfl (IfTotals.of_sb_eq hh.lf.2.2 hsbeq)
      (tl_ou_mIn hh.lf.1.2.1 a7 (fun b _ _ hs => hblk b (hne_mIn b hs) (hne_mInL b hs)))
      (hh.lf.1.2.2.1.congr (readField?_congr_block _ hsbeq) (fun b blk hb hk _ => hblk b (fun he => by
        subst he
        obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hh.core.stk_at
        rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk) (fun he => by
        subst he
        obtain ⟨_, _, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hh.core.stk_at
        rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk)))⟩
  · intro hm0' hb0' hhv
    exact absurd (by omega) (hnoin hm0' hb0')
  · intro hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro r hr h1
    rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)

theorem tl_last_unique {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {sv sv' : IfStkVals}
    {s : SymState} {a b : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hc' : IfCore ctx rv' sf' sv' s)
    (ha : sv.last = some a) (hb : sv'.last = some b) : a = b := by
  obtain ⟨_, _, ⟨_, hl⟩⟩ := hc.stk_at
  obtain ⟨_, _, ⟨_, hl'⟩⟩ := hc'.stk_at
  obtain ⟨a0, a1, a2⟩ := hl a ha
  obtain ⟨b0, b1, b2⟩ := hl' b hb
  rw [a0] at b0; rw [a1] at b1; rw [a2] at b2
  injection b0 with b0; injection b0 with _ b0
  injection b1 with b1; injection b1 with _ b1
  injection b2 with b2; injection b2 with _ b2
  cases a; cases b
  simp only at b0 b1 b2
  subst b0 b1 b2; rfl

def tlSubInv (ctx : IfCtx) (strict : Bool) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ rv0 sf sv0 rv1 sv1 lv, IfCore ctx rv0 sf sv0 s0 ∧ IfCore ctx rv1 sf sv1 s1 ∧ sv0.last = some lv ∧
    sv1.last = some lv ∧
    NbAgree rv0 rv1 ∧ rv1.have_ ≤ rv0.have_ ∧ (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s0.mem.blocks b) ∧
    s1.os = s0.os ∧ lv.bits.toNat ≤ rv1.bits ∧ (strict = true → n = rv1.have_)

def tlSubBody (lcf : String) : AnnStmt :=
  .block [tlSubHereAssign lcf, tlSubBreak, ifPullbyteAnn .none .none .none .dec .dec .dec none none none]

def tlSubLoop (ctx : IfCtx) (strict : Bool) (lcf : String) : AnnStmt :=
  .forLoop none none none (tlSubBody lcf) (tlSubInv ctx strict) tlRegHave

theorem tl_vc_sub_loop {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv rvL : IfRegs} {sf : IfFields} {sv svL : IfStkVals} {s sL : SymState} {k : ContPost}
    {lcf : String} {lcoff : Nat} {tb : BlockId} {toff : Int64} {R cnt : Nat}
    {isDist : Bool} {lv : CodeVal}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hcL : IfCore ctx rvL sf svL sL) (hlast : svL.last = some lv) (hagL : NbAgree rv rvL)
    (hblkL : ∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → sL.mem.blocks b = s.mem.blocks b)
    (hbL : lv.bits.toNat ≤ rvL.bits)
    (hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lcf = some (lcoff, .ptr codeConstTy))
    (hrd_lc : Sem.readVal ctx.prog.tags sL.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lcoff : Nat))) (.ptr codeConstTy) = some (.ptr tb toff))
    (htb : tb ≠ ctx.hereBid)
    (hct : CodeTableValid ctx.prog.tags sL.mem (.ptr tb toff) R cnt isDist)
    (hLb : lv.bits.toNat = R) (hLop : lv.bits.toNat + lv.op.toNat ≤ 15)
    (hpowv : 2 ^ R ≤ lv.val.toNat) (hcntv : lv.val.toNat + 2 ^ lv.op.toNat ≤ cnt)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s')
    (hk : ∀ rv' sv' (cv : CodeVal) s', IfCore ctx rv' sf sv' s' → sv'.here = some cv →
      sv'.last = some lv → NbAgree rvL rv' → rv'.have_ ≤ rvL.have_ →
      (∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = sL.mem.blocks b) → s'.os = sL.os →
      lv.bits.toNat + cv.bits.toNat ≤ rv'.bits →
      CodeSlotEntryValid false isDist cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k sL
      (tlSubLoop ctx strict lcf) := by
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_ne : ctx.iw.stBid ≠ ctx.hereBid := hne_mIn _ (by rw [hstb0]; rfl)
  rcases sL with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rvL := hcL.regs_eq
  have hstk0 : stk = ctx.stkEnv := hcL.stack_eq
  subst hregs0 hstk0
  unfold tlSubLoop
  rw [vcStmtGen_forLoop_mk]
  refine ⟨?_, fun n s1 hinv => ?_⟩
  · dsimp only
    cases strict
    · exact ⟨rvL, sf, svL, rvL, svL, lv, hcL, hcL, hlast, hlast, NbAgree.refl rvL, Nat.le_refl _,
        fun _ _ => rfl, rfl, hbL, fun h => Bool.noConfusion h⟩
    · exact ⟨rvL, sf, svL, rvL, svL, lv, hcL, hcL, hlast, hlast, NbAgree.refl rvL, Nat.le_refl _,
        fun _ _ => rfl, rfl, hbL, fun _ => tlRegHave_eq hcL⟩
  · have hinv' : tlSubInv ctx strict ⟨mkIfRegs ctx rvL, ctx.stkEnv, m, os⟩ n s1 := by
      cases strict
      · obtain ⟨rfl, h⟩ := hinv; exact h
      · exact hinv
    obtain ⟨rv0, sf0, sv0, rv1, sv1, lv1, hc0, hc1, hlast0, hlast1, hag1, hhv1, hblk1, hos1, hb1, hn1⟩ := hinv'
    have hlv : lv = lv1 := tl_last_unique hcL hc0 hlast hlast0
    subst hlv
    have hrv0 : rvL = rv0 := IfCore.regs_unique hcL hc0
    subst hrv0
    have hsf0 : sf = sf0 := tl_stateAt_unique hcL.state_at hc0.state_at
    subst hsf0
    dsimp only
    have hst1 : s1.mem.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid := hblk1 _ hst_ne
    have hrd_lc1 := (readVal_eq_of_blocks_eq ctx.prog.tags hst1 _ _).trans hrd_lc
    have hct1 : CodeTableValid ctx.prog.tags s1.mem (.ptr tb toff) R cnt isDist :=
      CodeTableValid.congr_block rfl (hblk1 _ htb) hct
    rcases s1 with ⟨r1, st1, m1, os1⟩
    have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
    have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
    subst hr1 hs1
    unfold tlSubBody
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine tl_vc_sub_here_assign hc1 hfl_lc hrd_lc1 hct1 hlast1 hLop hpowv hcntv
      (fun cv s2 hc2 hos2 hmut2 hslot => ?_)
    have hbits15 : R + cv.bits.toNat ≤ 15 := by obtain ⟨_, _, h, _⟩ := hslot; simpa using h
    have hblk2 : ∀ b, b ≠ ctx.hereBid → s2.mem.blocks b = m.blocks b := fun b hb =>
      (hmut2.2.1 b hb).trans (hblk1 b hb)
    rcases s2 with ⟨r2, st2, m2, os2⟩
    have hr2 := hc2.regs_eq
    have hs2 := hc2.stack_eq
    simp only at hr2 hs2 hos2
    subst hr2 hs2 hos2
    dsimp only
    rw [vcStmtListGen_cons_mk]
    refine tl_vc_sub_break hc2 rfl hlast1 (fun hle => ?_) (fun hlt => ?_)
    · dsimp only
      rw [Zlib.Proof.Infback.exitBlock_same_len rfl rfl]
      exact hk rv1 _ cv _ hc2 rfl hlast1 hag1 hhv1 hblk2 hos1 hle hslot
    · dsimp only
      rw [vcStmtListGen_singleton_mk]
      refine vc_pullbyte hc2 (by omega) (fun h0 => ?_) (fun byte nx' s3 hpos _ hc3 hm3 hos3 => ?_)
      · show AnnStmt.annHasLabel "inf_leave" _ = false ∧ k.onGoto "inf_leave" _
        refine ⟨rfl, ?_⟩
        rw [Zlib.Proof.Infback.exitBlock_same_len rfl rfl]
        exact hg _ (tl_leave_hl hh hmr hc2 h0 (tl_nb_trans hagL hag1)
          (fun b hb hbl => (hblk2 b hb).trans (hblkL b hb hbl)))
      · dsimp only
        rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc3.regs_eq, mkIfRegs_length, mkIfRegs_length])
          (by rw [hc3.stack_eq])]
        have hag3 : NbAgree rvL (pullRegs rv1 byte nx') := by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hag1
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by unfold pullRegs; dsimp only; omega⟩
        have hhv3 : (pullRegs rv1 byte nx').have_ ≤ rvL.have_ := by unfold pullRegs; dsimp only; omega
        have hblk3 : ∀ b, b ≠ ctx.hereBid → s3.mem.blocks b = m.blocks b := fun b hb => by
          rw [hm3]; exact hblk2 b hb
        have hmeas3 := tlRegHave_eq hc3
        have hInv3 : ∀ n', (strict = true → n' = (pullRegs rv1 byte nx').have_) →
            tlSubInv ctx strict ⟨mkIfRegs ctx rvL, ctx.stkEnv, m, os⟩ n' s3 := fun n' hn' =>
          ⟨rvL, sf, sv0, _, _, lv, hc0, hc3, hlast0, hlast1, hag3, hhv3, hblk3, hos3.trans hos1,
            by unfold pullRegs; dsimp only; omega, hn'⟩
        cases strict
        · exact hInv3 0 (fun h => Bool.noConfusion h)
        · refine ⟨?_, hInv3 _ (fun _ => hmeas3)⟩
          rw [hmeas3, hn1 rfl]; unfold pullRegs; dsimp only; omega

end Zlib.Proof.InflateMain.Tbl

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

def tlLastAssign : AnnStmt := .expr (.assign .eq (.var "last") (.var "here"))
def tlBackLast : AnnStmt :=
  .expr (.assign .addEq (.arrow (.var "state") "back") (.member (.var "last") "bits"))

/-- The taken block of the second-level `if`:
`{ last = here; for (;;) { … } DROPBITS(last.bits); state->back += last.bits; }`. -/
def tlLinkBlock (ctx : IfCtx) (strict : Bool) (lcf : String) : AnnStmt :=
  .block [tlLastAssign, tlSubLoop ctx strict lcf, tlDropLast, tlBackLast]

/-- **Generic second-level lookup** (LEN on `lencode`, DIST on `distcode`): from the shared head
with a link root entry `cv` in `here`. -/
theorem tl_vc_link_block {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {lcf : String} {lcoff : Nat} {tb : BlockId} {toff : Int64} {R cnt : Nat}
    {isDist : Bool} {cv : CodeVal}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hhere : sv.here = some cv) (hbits : cv.bits.toNat ≤ rv.bits)
    (hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lcf = some (lcoff, .ptr codeConstTy))
    (hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lcoff : Nat))) (.ptr codeConstTy) = some (.ptr tb toff))
    (htb : tb ≠ ctx.hereBid) (htbL : tb ≠ ctx.lastBid)
    (hct : CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt isDist)
    (hLb : cv.bits.toNat = R) (hLop : cv.bits.toNat + cv.op.toNat ≤ 15)
    (hpowv : 2 ^ R ≤ cv.val.toNat) (hcntv : cv.val.toNat + 2 ^ cv.op.toNat ≤ cnt)
    (hB0 : 0 ≤ sf.back.toInt) (hB : sf.back.toInt + cv.bits.toNat < 2 ^ 31)
    (hg : ∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s')
    (hk : ∀ (rv' : IfRegs) (sv' : IfStkVals) (cv' : CodeVal) (s' : SymState),
      IfCore ctx rv' { sf with back := tlBackAddU8 sf.back cv.bits } sv' s' → sv'.here = some cv' →
      cv'.bits.toNat ≤ rv'.bits →
      CodeSlotEntryValid false isDist cnt R cv'.op.toNat cv'.bits.toNat cv'.val.toNat →
      rv'.ret = rv.ret → rv'.out = rv.out → rv'.left = rv.left → rv'.have_ ≤ rv.have_ →
      8 * rv'.have_ + rv'.bits + cv.bits.toNat = 8 * rv.have_ + rv.bits →
      (∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b) →
      (∃ m', (∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → m'.blocks b = s.mem.blocks b) ∧
        MemMutRange m' s'.mem ctx.iw.stBid 8316 (8316 + 4)) →
      s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlLinkBlock ctx strict lcf) := by
  have hc := hh.core
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.lastBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_neL : ctx.iw.stBid ≠ ctx.lastBid := hne_mIn _ (by rw [hstb0]; rfl)
  have hexit : ∀ (s' : SymState) rv' sf' sv', IfCore ctx rv' sf' sv' s' →
      s'.exitBlock (mkIfRegs ctx rv).length ctx.stkEnv.length = s' := fun s' _ _ _ hc' =>
    Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
      (by rw [hc'.stack_eq])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlLinkBlock
  rw [vcStmtGen_block_cons_mk]
  -- `last = here;`
  refine if_seq1 (fun sL => IfCore ctx rv sf { sv with last := some cv } sL ∧ sL.os = os ∧
      MemMutRange m sL.mem ctx.lastBid 0 4)
    (fun _ => rfl) (fun _ => rfl) (tl_vc_last_assign hc hhere (fun s' h1 h2 h3 => ⟨h1, h2, h3⟩)) ?_
  rintro sL ⟨hcL, hosL, hmutL⟩
  have hblkL : ∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → sL.mem.blocks b = m.blocks b :=
    fun b _ hb => hmutL.2.1 b hb
  have hstL : sL.mem.blocks ctx.iw.stBid = m.blocks ctx.iw.stBid := hmutL.2.1 _ hst_neL
  -- the loop
  refine if_seq1 (fun s3 => ∃ (rv3 : IfRegs) (sv3 : IfStkVals) (cv' : CodeVal), IfCore ctx rv3 sf sv3 s3 ∧ sv3.here = some cv' ∧
      sv3.last = some cv ∧ NbAgree rv rv3 ∧ rv3.have_ ≤ rv.have_ ∧
      (∀ b, b ≠ ctx.hereBid → s3.mem.blocks b = sL.mem.blocks b) ∧ s3.os = sL.os ∧
      cv.bits.toNat + cv'.bits.toNat ≤ rv3.bits ∧
      CodeSlotEntryValid false isDist cnt R cv'.op.toNat cv'.bits.toNat cv'.val.toNat)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact tl_vc_sub_loop hh hmr hcL rfl (NbAgree.refl rv) hblkL hbits hfl_lc
      ((readVal_eq_of_blocks_eq ctx.prog.tags hstL _ _).trans hrd_lc) htb
      (CodeTableValid.congr_block rfl (hmutL.2.1 _ htbL) hct) hLb hLop hpowv hcntv
      (fun s' hp => by
        obtain ⟨_, _, _, hc', _⟩ := id hp
        show k.onGoto "inf_leave" (s'.exitBlock _ _)
        rw [hexit s' _ _ _ hc']
        exact hg _ hp)
      (fun rv3 sv3 cv' s3 h1 h2 h3 h4 h5 h6 h7 h8 h9 => ⟨rv3, sv3, cv', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
  rintro s3 ⟨rv3, sv3, cv', hc3, hhere3, hlast3, hag3, hhv3, hblk3, hos3, hb3, hent⟩
  -- `DROPBITS(last.bits);`
  refine if_seq1 (fun s4 => IfCore ctx { rv3 with hold := rv3.hold / 2 ^ cv.bits.toNat, bits := rv3.bits - cv.bits.toNat } sf sv3 s4 ∧
      s4.mem = s3.mem ∧ s4.os = s3.os)
    (fun _ => rfl) (fun _ => rfl) (tl_vc_drop_last hc3 hlast3 (by omega) (fun s' h1 h2 h3 => ⟨h1, h2, h3⟩)) ?_
  rintro s4 ⟨hc4, hm4, hos4⟩
  -- `state->back += last.bits;`
  rcases s4 with ⟨r4, st4, m4, os4⟩
  rw [vcStmtListGen_singleton_mk]
  refine tl_vc_back_add_last hc4 hlast3 hB0 hB (fun s5 hc5 _ _ hos5 hmut5 => ?_)
  show k.normal (s5.exitBlock _ _)
  rw [hexit s5 _ _ _ hc5]
  obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag3
  have hmS : ∀ b, b ≠ ctx.hereBid → b ≠ ctx.lastBid → m4.blocks b = m.blocks b := fun b hb hbl => by
    simp only at hm4; rw [hm4, hblk3 b hb]; exact hblkL b hb hbl
  refine hk _ _ cv' s5 hc5 hhere3 (by dsimp only; omega) hent a1 a5 a7 (by dsimp only; omega)
    (by dsimp only; omega)
    (fun b hb hbl hbs => by rw [hmut5.2.1 b hbs]; exact hmS b hb hbl)
    ⟨m4, hmS, hmut5⟩ ?_
  rw [hos5]; simp only at hos4; rw [hos4, hos3, hosL]

end Zlib.Proof.InflateMain.Tbl
