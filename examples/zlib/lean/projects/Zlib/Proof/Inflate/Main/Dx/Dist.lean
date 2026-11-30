import Zlib.Proof.Inflate.Main.Dx.DistFr

/-!
# `Zlib.Proof.InflateMainDxDist` — `case DIST:` (`DxBody 16202 16203`)

Root decode loop (`tl_vc_root_loop` on `distcode` / `distbits`), the second-level `if` (open:
`DxDistSubVC`), `DROPBITS(here.bits)` (`tl_vc_drop_here`), `state->back += here.bits`
(`dx_vc_back_add_u8`), the "invalid distance code" arm (`dx_vc_if_bad`; `dxInvStep` to BAD),
`state->offset = here.val; state->extra = here.op & 15; state->mode = DISTEXT;` (DISTEXT clause
from the distance entry's `CodeSlotEntryValid`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

/-- A final distance entry: a valid distance code, or an invalid one (`op & 64`). -/
def DxDistFinal (cv : CodeVal) : Prop :=
  (cv.op.toNat &&& 16 ≠ 0 ∧ (cv.op.toNat &&& 15) ≤ 13 ∧ 1 ≤ cv.val.toNat ∧
    cv.val.toNat + ((1 <<< (cv.op.toNat &&& 15)) - 1) ≤ 32768) ∨ cv.op.toNat &&& 64 ≠ 0

/-- The second item of DIST: `if ((here.op & 0xf0) == 0) { last = here; for (;;) { … }
DROPBITS(last.bits); state->back += last.bits; }`. -/
def dxDistItem149 : CStmt := (dxDistItems.drop 1).headD .nop

/-- **Open** (narrowed): the second-level `if` of DIST, from the shared head in DIST with the
root entry `cv` in `here`, to a final entry `cv2` in `here` with `back` raised by `last.bits`. -/
def DxDistSubVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ A : AnnStmt, A.erase = dxDistItem149 ∧ (∀ lbl, AnnStmt.annHasLabel lbl A = false) ∧
  ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) (k : ContPost) (cv : CodeVal)
    (R cnt : Nat) (tb : BlockId) (toff : Int64),
    IfHead ctx rv sf sv s → sf.mode.toNat = 16202 → sv.here = some cv → cv.bits.toNat ≤ rv.bits →
    sf.distcode = .ptr tb toff → sf.distbits.toNat = R →
    CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt true →
    CodeSlotEntryValid true true cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    (∀ (rv2 : IfRegs) (B2 : BitVec 32) (sv2 : IfStkVals) (cv2 : CodeVal) (s2 : SymState),
      IfCore ctx rv2 { sf with back := B2 } sv2 s2 → sv2.here = some cv2 → cv2.bits.toNat ≤ rv2.bits →
      DxDistFinal cv2 → sf.back.toInt ≤ B2.toInt → B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15 →
      rv2.ret = rv.ret → rv2.out = rv.out → rv2.left = rv.left → rv2.have_ ≤ rv.have_ →
      8 * rv2.have_ + rv2.bits ≤ 8 * rv.have_ + rv.bits →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s.mem.blocks b) →
      DxFrT ctx s.mem s2.mem → s2.os = s.os → k.normal s2) →
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s A

def dxBackHere : AnnStmt :=
  .expr (.assign .addEq (.arrow (.var "state") "back") (.member (.var "here") "bits"))
def dxDistBad : AnnStmt :=
  .ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit 64)) (ifBadBlock "invalid distance code") none
def dxOffsetSet : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "offset") (.cast (.int .u32) (.member (.var "here") "val")))
def dxExtraSet : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "extra")
    (.binary .bitAnd (.cast (.int .u32) (.paren (.member (.var "here") "op"))) (.lit 15)))
def dxModeDistext : AnnStmt := .expr (.assign .eq (.arrow (.var "state") "mode") (.var "DISTEXT"))

def dxDiB (ctx : IfCtx) (strict : Bool) (A : AnnStmt) : List AnnStmt :=
  [tlRootLoop ctx strict "distcode" "distbits", A, tlDropHere, dxBackHere, dxDistBad, dxOffsetSet,
   dxExtraSet, dxModeDistext]

theorem dx_diB_erase (ctx : IfCtx) (strict : Bool) {A : AnnStmt} (hA : A.erase = dxDistItem149) :
    AnnStmt.eraseList (dxDiB ctx strict A) = dxDistItems := by
  unfold dxDiB
  rw [AnnStmt.eraseList_cons, AnnStmt.eraseList_cons, hA]
  rfl

theorem dx_diB_nolabel (ctx : IfCtx) (strict : Bool) {A : AnnStmt}
    (hA : ∀ lbl, AnnStmt.annHasLabel lbl A = false) (lbl : String) :
    AnnStmt.annHasLabelList lbl (dxDiB ctx strict A) = false := by
  unfold dxDiB
  simp only [AnnStmt.annHasLabelList, hA, Bool.or_false, Bool.false_or]
  rfl

def dxExV (op : BitVec 8) : BitVec IntKind.u32.bits :=
  BitVec.ofNat IntKind.u32.bits op.toNat &&& BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt

theorem dxExV_toNat (op : BitVec 8) : (dxExV op).toNat = op.toNat &&& 15 := by
  have h15 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt = 15#32 := rfl
  unfold dxExV
  rw [h15]
  show (BitVec.ofNat 32 op.toNat &&& 15#32).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have := op.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem dx_cond_op64 {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv) :
    CondEval ctx contracts s (.binary .bitAnd (.member (.var "here") "op") (.lit 64))
      (cv.op.toNat &&& 64 = 0) := by
  intro K hK
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  rw [vcExprR_binary_mk]
  refine tl_read_here hc (tl_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  try dsimp only
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  refine Zlib.Proof.Infback.vcBinary_and_u8_lit _ 64 (by omega) ?_
  refine hK _ _ _ _ _ (fun h0 => ?_)
  have hop : cv.op.toNat < 256 := cv.op.isLt
  have hlt : cv.op.toNat &&& 64 < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  have h1 := congrArg BitVec.toNat h0
  exact (Nat.mod_eq_of_lt hlt).symm.trans h1

theorem dx_meas_bad (a b c d e f g : Nat) (h : 16199 ≤ d ∧ d ≤ 16205) :
    ifMeasOf 16209 a b c = 0 ∧ 0 < ifMeasOf d e f g := by
  have ht : ifTerminal d = false := by
    show (decide (16208 ≤ d) || decide (d < 16180)) = false; simp; omega
  have ht' : ifTerminal 16209 = true := by decide
  unfold ifMeasOf
  rw [ht, ht']
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> first | trivial | omega

/-- The DIST statements after the second-level `if`. -/
theorem dx_dist_tail {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost} {R : List AnnStmt}
    (hg50 : DxG50 ctx) (hK : IfStepK ctx strict n kp)
    (hRl : ∀ lbl, AnnStmt.annHasLabelList lbl R = false)
    (hnext : DxModeStep ctx strict (ctx.contracts strict) n kp 16203 R)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16202) (hn : strict = true → ifMeas ctx s ≤ n)
    (hB0 : 0 ≤ sf.back.toInt) (hB30 : sf.back.toInt ≤ 30)
    (hL1 : 1 ≤ sf.length.toNat) (hL2 : sf.length.toNat ≤ 258) (hW : sf.was.toNat = sf.length.toNat)
    {rv2 : IfRegs} {B2 : BitVec 32} {sv2 : IfStkVals} {cv2 : CodeVal} {s2 : SymState}
    (hc2 : IfCore ctx rv2 { sf with back := B2 } sv2 s2) (hhere : sv2.here = some cv2)
    (hbits : cv2.bits.toNat ≤ rv2.bits) (hfin : DxDistFinal cv2)
    (hb1 : sf.back.toInt ≤ B2.toInt) (hb2 : B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15)
    (hret : rv2.ret = rv.ret) (hout : rv2.out = rv.out) (hleft : rv2.left = rv.left)
    (hhv : rv2.have_ ≤ rv.have_) (hprog : 8 * rv2.have_ + rv2.bits ≤ 8 * rv.have_ + rv.bits)
    (hfrB : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s.mem.blocks b)
    (hfrT : DxFrT ctx s.mem s2.mem) (_hos : s2.os = s.os) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s2
      (tlDropHere :: dxBackHere :: dxDistBad :: dxOffsetSet :: dxExtraSet :: dxModeDistext :: R) := by
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hnl : ∀ (a : AnnStmt) (L : List AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      (∀ lbl, AnnStmt.annHasLabelList lbl L = false) → ∀ lbl, AnnStmt.annHasLabelList lbl (a :: L) = false :=
    fun a L ha hL lbl => by simp only [AnnStmt.annHasLabelList, ha, Bool.false_or]; exact hL lbl
  have nM : ∀ lbl, AnnStmt.annHasLabelList lbl (dxModeDistext :: R) = false := hnl _ _ (fun _ => rfl) hRl
  have nE : ∀ lbl, AnnStmt.annHasLabelList lbl (dxExtraSet :: dxModeDistext :: R) = false := hnl _ _ (fun _ => rfl) nM
  have nO : ∀ lbl, AnnStmt.annHasLabelList lbl (dxOffsetSet :: dxExtraSet :: dxModeDistext :: R) = false :=
    hnl _ _ (fun _ => rfl) nE
  have nB : ∀ lbl, AnnStmt.annHasLabelList lbl (dxDistBad :: dxOffsetSet :: dxExtraSet :: dxModeDistext :: R) = false :=
    hnl _ _ (fun _ => rfl) nO
  have nH : ∀ lbl, AnnStmt.annHasLabelList lbl (dxBackHere :: dxDistBad :: dxOffsetSet :: dxExtraSet :: dxModeDistext :: R) = false :=
    hnl _ _ (fun _ => rfl) nB
  have hsbne : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid := fun b hb =>
    ⟨fun he => (by subst he; rw [ctx.hstk_abs.1] at hb; cases hb),
     fun he => (by subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb)⟩
  have hsb_in : (ctx.mIn.blocks ctx.sb).isSome = true := by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl
  -- `DROPBITS(here.bits);`
  refine if_seq1 (fun s3 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := B2 } sv2 s3 ∧ s3.mem = s2.mem ∧ s3.os = s2.os)
    (fun _ => rfl) nH (tl_vc_drop_here hc2 hhere hbits (fun s' hc' hm' ho => ⟨hc', hm', ho⟩)) ?_
  rintro s3 ⟨hc3, hm3, ho3⟩
  have hbl := cv2.bits.isLt
  -- `state->back += here.bits;`
  refine if_seq1 (fun s4 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits } sv2 s4 ∧ s4.os = s3.os ∧ MemMutRange s3.mem s4.mem ctx.iw.stBid 8316 (8316 + 4))
    (fun _ => rfl) nB (dx_vc_back_add_u8 hc3 hhere (by show 0 ≤ B2.toInt; omega) (by show B2.toInt + cv2.bits.toNat < 2 ^ 31; omega) (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)) ?_
  rintro s4 ⟨hc4, ho4, hmut4⟩
  have hBv := dxBackAddU8_toInt (w := cv2.bits) (show 0 ≤ B2.toInt by omega) (by omega)
  have hfrT4 : DxFrT ctx s.mem s4.mem :=
    (hfrT.trans (DxFrT.of_eq hm3)).trans (DxFrT.of_mut_st hmut4 (Or.inr (by decide)))
  have hfrB4 : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s4.mem.blocks b = s.mem.blocks b :=
    fun b h1 h2 h3 => by rw [hmut4.2.1 b h1, hm3]; exact hfrB b h1 h2 h3
  have hsb4 : s4.mem.blocks ctx.sb = s.mem.blocks ctx.sb :=
    hfrB4 _ (fun e => ctx.sb_ne_st e) (hsbne _ hsb_in).1 (hsbne _ hsb_in).2
  have ht4 : IfTotals ctx s4.mem := hh.lf.2.2.of_sb_eq hsb4
  -- `if (here.op & 64) { "invalid distance code"; BAD; break; }`
  refine if_seq1 (fun s5 => s5 = s4 ∧ cv2.op.toNat &&& 64 = 0) (fun _ => rfl) nO
    (dx_vc_if_badS (by decide) hc4 (dx_cond_op64 hc4 hhere)
      (fun s' bid hc' hin hrd hblk _ hfr2 htf htb hcs => ?_) (fun hP => ⟨rfl, hP⟩)) ?_
  · have hfrT' : DxFrT ctx s.mem s'.mem := hfrT4.trans (DxFrT.of_bad htb)
    have tabs := dx_tabsT hg50 hc hh.inv hfrT'
    have hmd' : ({ sf with back := dxBackAddU8 B2 cv2.bits, mode := BitVec.ofNat 32 M_BAD } : IfFields).mode.toNat
        = 16209 := rfl
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      dxInvStep hh.inv hc.state_at hc'.state_at rfl hmo (Or.inr hmd') hc.base hc'.base hc.frame hc'.frame
        tabs.1 tabs.2 ⟨by show -1 ≤ (dxBackAddU8 B2 cv2.bits).toInt; omega,
          by show (dxBackAddU8 B2 cv2.bits).toInt ≤ 256; omega⟩
        ⟨fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide),
          fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide)⟩
    have hh' := tl_head_mk2 hh hmr hc' hinv' (IfMsgOk.of_fresh hrd hin hblk) (by rw [hmd']; decide)
      (fun h => absurd hmd' h) (by rw [← hout]) (by dsimp only; omega) rfl rfl
      (fun b h1 h2 h3 => by
        have hbid : b ≠ bid := fun e => by subst e; rw [hin] at h3; cases h3
        rw [hfr2 b h1 h2 hbid]
        exact hfrB4 b h1 (hsbne b h3).1 (hsbne b h3).2) (htf ht4) (by first | rfl | assumption | exact (by assumption : NbAgree _ _).2.2.2.2.2.2.1)
      (by obtain ⟨blk, hb, hk, hp⟩ := hblk; exact IfMsgC.of_lit hrd hin hb hk hp hcs)
    refine hK.1 s' _ _ _ hh' (fun hs => ?_)
    have := hn hs
    rw [hc.ifMeas_eq', hm] at this
    rw [hc'.ifMeas_eq', hmd']
    have hmb := fun a b c => dx_meas_bad a b c 16202 rv.left rv.have_ rv.bits ⟨by decide, by decide⟩
    rw [(hmb _ _ _).1]
    have := (hmb 0 0 0).2
    omega
  rintro s5 ⟨rfl, hop⟩
  have hfinv : cv2.op.toNat &&& 16 ≠ 0 ∧ (cv2.op.toNat &&& 15) ≤ 13 ∧ 1 ≤ cv2.val.toNat ∧
      cv2.val.toNat + ((1 <<< (cv2.op.toNat &&& 15)) - 1) ≤ 32768 := by
    rcases hfin with h | h
    · exact h
    · exact absurd hop h
  obtain ⟨_, hx13, hv1, hv2⟩ := hfinv
  have hvl := cv2.val.isLt
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc4.stk_at
  obtain ⟨hr0, _, hr2⟩ := hcv cv2 hhere
  -- `state->offset = (unsigned)here.val;`
  refine if_seq1 (fun s6 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits, offset := BitVec.ofNat 32 cv2.val.toNat } sv2 s6 ∧ s6.os = s5.os ∧ MemMutRange s5.mem s6.mem ctx.iw.stBid 112 (112 + 4))
    (fun _ => rfl) nE ?_ ?_
  · refine vc_st_set_e (sf' := { sf with back := dxBackAddU8 B2 cv2.bits, offset := BitVec.ofNat 32 cv2.val.toNat })
      (v := .int .u32 (BitVec.ofNat 32 cv2.val.toNat)) (vty := .int .u32) (cv := .int .u32 (BitVec.ofNat 32 cv2.val.toNat))
      hc4 (dx_fl_offset ctx) rfl (fun K hK => ?_)
      (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
      (by decide) (by decide) (by decide)
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)
    rw [vcExprR_cast_mk]
    refine tl_read_here hc4 (tl_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
    try dsimp only
    erw [Zlib.Proof.Infback.ib_cast_u16_u32]
    exact hK
  rintro s6 ⟨hc6, ho6, hmut6⟩
  -- `state->extra = (unsigned)(here.op) & 15;`
  refine if_seq1 (fun s7 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits, offset := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op } sv2 s7 ∧ s7.os = s6.os ∧ MemMutRange s6.mem s7.mem ctx.iw.stBid 116 (116 + 4))
    (fun _ => rfl) nM ?_ ?_
  · obtain ⟨_, ⟨_, hcv6⟩, _⟩ := hc6.stk_at
    obtain ⟨hr06, _, _⟩ := hcv6 cv2 hhere
    refine vc_st_set_e (sf' := { sf with back := dxBackAddU8 B2 cv2.bits, offset := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op })
      (v := .int .u32 (dxExV cv2.op)) (vty := .int .u32) (cv := .int .u32 (dxExV cv2.op))
      hc6 (dx_fl_extra ctx) rfl (fun K hK => ?_)
      (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
      (by decide) (by decide) (by decide)
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)
    rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
    refine tl_read_here hc6 (tl_fl_code ctx).1 hr06 (fun _ hp => by cases hp) ?_
    try dsimp only
    erw [Zlib.Proof.Infback.ib_cast_u8_u32]
    rcases s6 with ⟨r6, st6, m6, o6⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.vcBinary_bitAnd_u32_i32]
    exact ⟨trivial, hK⟩
  rintro s7 ⟨hc7, ho7, hmut7⟩
  -- `state->mode = DISTEXT;`
  refine if_seq1 (fun s8 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits, offset := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op, mode := BitVec.ofNat 32 16203 } sv2 s8 ∧ s8.os = s7.os ∧ MemMutRange s7.mem s8.mem ctx.iw.stBid 8 (8 + 4))
    (fun _ => rfl) hRl ?_ ?_
  · exact vc_set_mode_mut hc7 rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_DISTEXT) (by decide)
      (fun s' hc' ho _ _ hmut => ⟨hc', ho, hmut⟩)
  rintro s8 ⟨hc8, ho8, hmut8⟩
  have hfrT8 : DxFrT ctx s.mem s8.mem :=
    ((hfrT4.trans (DxFrT.of_mut_st hmut6 (Or.inl (by decide)))).trans
      (DxFrT.of_mut_st hmut7 (Or.inl (by decide)))).trans (DxFrT.of_mut_st hmut8 (Or.inl (by decide)))
  have hfrB8 : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s8.mem.blocks b = s.mem.blocks b :=
    fun b h1 h2 h3 => by rw [hmut8.2.1 b h1, hmut7.2.1 b h1, hmut6.2.1 b h1]; exact hfrB4 b h1 h2 h3
  have hmd8 : ({ sf with back := dxBackAddU8 B2 cv2.bits, offset := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op, mode := BitVec.ofNat 32 16203 } : IfFields).mode.toNat = 16203 := rfl
  have hO : (BitVec.ofNat 32 cv2.val.toNat).toNat = cv2.val.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have tabs := dx_tabsT hg50 hc hh.inv hfrT8
  have hinv8 : InflateStateInv ctx.prog.tags ctx.gEnv s8.mem ctx.strm ctx.iw :=
    dxInvStep hh.inv hc.state_at hc8.state_at rfl hmo (Or.inl (by rw [hmd8]; decide)) hc.base hc8.base
      hc.frame hc8.frame tabs.1 tabs.2
      ⟨by show -1 ≤ (dxBackAddU8 B2 cv2.bits).toInt; omega, by show (dxBackAddU8 B2 cv2.bits).toInt ≤ 256; omega⟩
      ⟨fun h => absurd h (by rw [hmd8]; decide), fun h => absurd h (by rw [hmd8]; decide),
        fun _ => ⟨hL1, hL2, by show (dxExV cv2.op).toNat ≤ 15; rw [dxExV_toNat]; omega,
          by show 1 ≤ (BitVec.ofNat 32 cv2.val.toNat).toNat; rw [hO]; exact hv1,
          by show (BitVec.ofNat 32 cv2.val.toNat).toNat + (1 <<< (dxExV cv2.op).toNat) - 1 ≤ 32768
             rw [hO, dxExV_toNat]; omega,
          by show sf.length.toNat ≤ sf.was.toNat; omega, by show sf.was.toNat ≤ 258; omega,
          by show 0 ≤ (dxBackAddU8 B2 cv2.bits).toInt; omega,
          by show (dxBackAddU8 B2 cv2.bits).toInt ≤ 45; omega⟩,
        fun h => absurd h (by rw [hmd8]; decide)⟩
  have hsb8 : s8.mem.blocks ctx.sb = s.mem.blocks ctx.sb :=
    hfrB8 _ (fun e => ctx.sb_ne_st e) (hsbne _ hsb_in).1 (hsbne _ hsb_in).2
  have hmsg8 : IfMsgOk ctx s8.mem := IfMsgOk.of_pres hh.msg hsb8
    (fun b blk hb hk => by
      by_cases hp : blk.perm = .ro
      · have hs := dx_glob_safe hc hb hk hp
        exact hfrB8 b (hc.glob_ne_st hb hk) hs.1 hs.2.1
      · exact hfrB8 b (hc.glob_ne_st hb hk) (fun e => by
            subst e
            obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
            rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk)
          (fun e => by
            subst e
            obtain ⟨_, _, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hc.stk_at
            rw [hlb] at hb; cases hb; rw [lkind] at hk; cases hk))
  have hh8 := tl_head_mk2 hh hmr hc8 hinv8 hmsg8 (by rw [hmd8]; decide)
    (fun _ => hret.trans (hh.ret0 (by rw [hm]; decide))) (by rw [← hout]) (by dsimp only; omega) rfl rfl
    (fun b h1 _ h3 => hfrB8 b h1 (hsbne b h3).1 (hsbne b h3).2) (hh.lf.2.2.of_sb_eq hsb8) (by first | rfl | assumption | exact (by assumption : NbAgree _ _).2.2.2.2.2.2.1)
    (hh.lf.1.2.2.1.congr (readField?_congr_block _ hsb8) (fun b blk hb hk hp =>
      hfrB8 b (hc.glob_ne_st hb hk) (dx_glob_safe hc hb hk hp).1 (dx_glob_safe hc hb hk hp).2.1))
  refine hnext _ _ sv2 s8 hh8 hmd8 (fun hs => ?_)
  rw [hc8.ifMeas_eq']
  have := hn hs
  rw [hc.ifMeas_eq'] at this
  refine Nat.le_trans (dx_meas_le hmo (by rw [hmd8]; decide) ?_) this
  unfold ifProg; dsimp only; rw [hleft]; omega

/-- `case DIST:` as a falling-through body, modulo gap G50 and the second-level `if` (`DxDistSubVC`). -/
theorem dx_dist_body {ctx : IfCtx} {strict : Bool} (hg50 : DxG50 ctx) (hsub : DxDistSubVC ctx strict) :
    DxBody ctx strict 16202 16203 dxDistItems := by
  obtain ⟨A, hAe, hAl, hAv⟩ := hsub
  refine ⟨dxDiB ctx strict A, dx_diB_erase ctx strict hAe, dx_diB_nolabel ctx strict hAl,
    by simp [dxDiB], ?_⟩
  intro n kp R hK _ hRl hnext rv sf sv s hh hm hn
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hinv0 := hh.inv
  obtain ⟨lcode, dcode, lb, db, len, off, ex, was, back, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    _, ⟨dcnt, hdct, _⟩, _, m2, _, _⟩ := (tlModeCl_of_inv hh.inv) sf.mode.toNat hc.state_at.readNat_mode |>.2.2 hmo
  obtain ⟨c1, c2, c3, c4, c5⟩ := m2 hm
  have eL : len = sf.length.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "length") (off := 108) (get := fun sf => sf.length)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g5
    exact (Option.some.inj g5).symm
  have eW : was = sf.was.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "was") (off := 8320) (get := fun sf => sf.was)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g8
    exact (Option.some.inj g8).symm
  have eDB : db = sf.distbits.toNat := by
    rw [IfStateAt.readNat_u32 hc.state_at (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)] at g4
    exact (Option.some.inj g4).symm
  have eB : back = sf.back.toInt := by
    rw [dx_rd_back hc.state_at] at g9; exact (Option.some.inj g9).symm
  have eDC : dcode = sf.distcode := by
    rw [IfStateAt.readField_of hc.state_at (e := (128, 8, .ptr codeConstTy, fun sf => sf.distcode))
      (by simp [ifFieldTable]) (fd := ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩) (by zlib_schema_field_tac)
      rfl (fun _ => rfl)] at g2
    exact (Option.some.inj g2).symm
  subst eL eW eDB eB eDC
  -- the table pointer
  obtain ⟨tb, toff, htbp, htb⟩ : ∃ tb toff, sf.distcode = .ptr tb toff ∧ tb ≠ ctx.hereBid := by
    rcases hinv0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩
    rcases hcodes with ⟨lc, dc, _, hdc, hcds⟩
    rw [hdc] at g2; cases g2
    rcases hcds with ⟨_, doff, hdo, _⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hm_df, hk_df, hp_df, hdo⟩
    · exact ⟨_, _, hdo, dx_st_ne_here ctx⟩
    · exact ⟨_, _, hdo, (dx_glob_safe hc hm_df hk_df hp_df).1⟩
  rw [htbp] at hdct
  have hfl_dc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "distcode" = some (128, .ptr codeConstTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "distcode" = some _)
  have hfl_db : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "distbits" = some (140, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "distbits" = some _)
  have hrd_dc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((128 : Nat) : Int)))
      (.ptr codeConstTy) = some (.ptr tb toff) := by
    rw [← htbp]; exact hc.state_at (128, 8, .ptr codeConstTy, fun sf => sf.distcode) (by simp [ifFieldTable])
  have hrd_db : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((140 : Nat) : Int)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sf.distbits.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hc.state_at (140, 4, .int .u32, fun sf => .int .u32 sf.distbits) (by simp [ifFieldTable])
  have hnl : ∀ (a : AnnStmt) (L : List AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      (∀ lbl, AnnStmt.annHasLabelList lbl L = false) → ∀ lbl, AnnStmt.annHasLabelList lbl (a :: L) = false :=
    fun a L ha hL lbl => by simp only [AnnStmt.annHasLabelList, ha, Bool.false_or]; exact hL lbl
  have nT : ∀ lbl, AnnStmt.annHasLabelList lbl
      (tlDropHere :: dxBackHere :: dxDistBad :: dxOffsetSet :: dxExtraSet :: dxModeDistext :: R) = false :=
    hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl)
      (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) hRl)))))
  show vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s
    (tlRootLoop ctx strict "distcode" "distbits" :: A :: tlDropHere :: dxBackHere :: dxDistBad :: dxOffsetSet ::
      dxExtraSet :: dxModeDistext :: R)
  -- root decode loop
  refine if_seq1 (fun s1 => ∃ (rv1 : IfRegs) (sv1 : IfStkVals) (cv : CodeVal), IfCore ctx rv1 sf sv1 s1 ∧
      sv1.here = some cv ∧ NbAgree rv rv1 ∧ rv1.have_ ≤ rv.have_ ∧
      (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s.mem.blocks b) ∧ s1.os = s.os ∧
      cv.bits.toNat ≤ rv1.bits ∧
      CodeSlotEntryValid true true dcnt sf.distbits.toNat cv.op.toNat cv.bits.toNat cv.val.toNat)
    (fun _ => rfl) (hnl _ _ hAl nT)
    (tl_vc_root_loop hh hmr hfl_dc hrd_dc hfl_db hrd_db (Nat.le_refl _) htb hdct (fun s' h => hK.2 s' h)
      (fun rv1 sv1 cv s1 hc1 hhere hag hhv hblk hos hbits hent =>
        ⟨rv1, sv1, cv, hc1, hhere, hag, hhv, hblk, hos, hbits, hent⟩)) ?_
  rintro s1 ⟨rv1, sv1, cv, hc1, hhere, hag, hhv, hblk1, hos1, hbits, hent⟩
  have hsbne : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid := fun b hb =>
    ⟨fun he => (by subst he; rw [ctx.hstk_abs.1] at hb; cases hb),
     fun he => (by subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb)⟩
  have hsb_in : (ctx.mIn.blocks ctx.sb).isSome = true := by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl
  have hsb1 : s1.mem.blocks ctx.sb = s.mem.blocks ctx.sb := hblk1 _ (hsbne _ hsb_in).1
  have hinv1 := tl_inv_here hc hh.inv hblk1
  have hmsg1 : IfMsgOk ctx s1.mem := IfMsgOk.of_pres hh.msg hsb1 (fun b blk hb hk => hblk1 b (fun e => by
    subst e
    obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
    rw [hhb] at hb; cases hb; rw [hkind] at hk; cases hk))
  obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
  have hh1 := tl_head_mk2 hh hmr hc1 hinv1 hmsg1 (by rw [hm]; decide)
    (fun _ => a1.trans (hh.ret0 (by rw [hm]; decide))) a5 hhv rfl rfl
    (fun b _ _ h3 => hblk1 b (hsbne b h3).1) (hh.lf.2.2.of_sb_eq hsb1) (by first | rfl | assumption | exact (by assumption : NbAgree _ _).2.2.2.2.2.2.1)
    (hh.lf.1.2.2.1.congr (readField?_congr_block _ hsb1) (fun b blk hb hk hp => hblk1 b (dx_glob_safe hc hb hk hp).1))
  have hct1 : CodeTableValid ctx.prog.tags s1.mem (.ptr tb toff) sf.distbits.toNat dcnt true := by
    rcases hdct with ⟨h1, h2, h3, h4, b, off, blk, hp, hb, hin, hal, hsl⟩
    obtain ⟨rfl, rfl⟩ := Val.ptr.inj hp
    exact CodeTableValid.congr_block rfl (hblk1 _ htb) ⟨h1, h2, h3, h4, _, _, blk, rfl, hb, hin, hal, hsl⟩
  -- second-level `if`
  refine if_seq1 (fun s2 => ∃ (rv2 : IfRegs) (B2 : BitVec 32) (sv2 : IfStkVals) (cv2 : CodeVal),
      IfCore ctx rv2 { sf with back := B2 } sv2 s2 ∧ sv2.here = some cv2 ∧ cv2.bits.toNat ≤ rv2.bits ∧
      DxDistFinal cv2 ∧ sf.back.toInt ≤ B2.toInt ∧ B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15 ∧
      rv2.ret = rv1.ret ∧ rv2.out = rv1.out ∧ rv2.left = rv1.left ∧ rv2.have_ ≤ rv1.have_ ∧
      8 * rv2.have_ + rv2.bits ≤ 8 * rv1.have_ + rv1.bits ∧
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s1.mem.blocks b) ∧
      DxFrT ctx s1.mem s2.mem ∧ s2.os = s1.os)
    hAl nT
    (hAv rv1 sf sv1 s1 _ cv sf.distbits.toNat dcnt tb toff hh1 hm hhere hbits htbp rfl hct1 hent
      (fun s' h => hK.2 s' h)
      (fun rv2 B2 sv2 cv2 s2 hc2 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
        ⟨rv2, B2, sv2, cv2, hc2, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩)) ?_
  rintro s2 ⟨rv2, B2, sv2, cv2, hc2, hhere2, hbits2, hfin, hb1, hb2, hret2, hout2, hleft2, hhv2, hprog2,
    hfrB2, hfrT2, hos2⟩
  have hfrT : DxFrT ctx s.mem s2.mem :=
    (DxFrT.of_blocks (fun b h1 _ _ => hblk1 b h1)).trans hfrT2
  exact dx_dist_tail hg50 hK hRl hnext hh hm hn (by omega) (by omega) c1 c2 c3 hc2 hhere2 hbits2 hfin
    hb1 hb2 (hret2.trans a1) (hout2.trans a5) (hleft2.trans a7) (Nat.le_trans hhv2 hhv) (by omega)
    (fun b h1 h2 h3 => (hfrB2 b h1 h2 h3).trans (hblk1 b h2)) hfrT (hos2.trans hos1)

end Zlib.Proof.InflateMain.Dx
