import Zlib.Proof.Deflate.Blocks.Slow.Body
import Zlib.Proof.Deflate.Blocks.FieldOps

/-!
# `deflate_slow`: the else arm `match_available = 1; strstart++; lookahead--;`
(`Zlib.Proof.DeflateBlocksSlowElse`)

The arm emits nothing. Its VC (the three field writes) is proved here (`slow_else_vc`); the
obligation `SlowElseArmVCS` (the arm from an explicit post-`longest_match` state to the loop
continuation) is reduced to the invariant re-establishment `SlowElseGlue` (`slowElseArmVCS_of_glue`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The else arm `{ s->match_available = 1; s->strstart++; s->lookahead--; }`. -/
def slowElseBlk : AnnStmt :=
  .block [.expr (.assign .eq ((CExpr.var "s").arrow "match_available") (.lit 1)),
    .expr (.incDec .postInc ((CExpr.var "s").arrow "strstart")),
    .expr (.incDec .postDec ((CExpr.var "s").arrow "lookahead"))]

def slowArmPrevC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : CExpr :=
  match slowBodyAt 6 prog gEnv m0 os0 insInv insMeas with
  | .ifStmt c _ _ => c
  | _ => .lit 0

def slowArmPrevT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match slowBodyAt 6 prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

def slowArmMaT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match slowBodyAt 6 prog gEnv m0 os0 insInv insMeas with
  | .ifStmt _ _ (some (.ifStmt _ t _)) => t
  | _ => .nop

/-- The three arms: previous match better / pending literal (`match_available`) / else. -/
theorem slowArms_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowBodyAt 6 prog gEnv m0 os0 insInv insMeas =
      .ifStmt (slowArmPrevC prog gEnv m0 os0 insInv insMeas) (slowArmPrevT prog gEnv m0 os0 insInv insMeas)
        (some (.ifStmt ((CExpr.var "s").arrow "match_available") (slowArmMaT prog gEnv m0 os0 insInv insMeas)
          (some slowElseBlk))) := rfl

/-- `s->match_available = 1` (an `int` field). -/
theorem vc_stField_assign_i32_one
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .int .i32))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .i32) = some (.int .i32 1) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) (.lit 1)) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_lit_mk]
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := sizeofTy_int _ .i32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .int .i32)
      (k := .i32) (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))
      rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  rw [hwr]; exact hk m' hbm (by rw [hrd1]; rfl)

/-- VC of the else arm: the three state-field writes. -/
theorem slow_else_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {sblk : Block} {ss look : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hsb : m.blocks stBid = some sblk) (hrw : sblk.perm = .rw) (hsz : 5968 ≤ sblk.size)
    (hba : sblk.baseAddr.toNat % 8 = 0)
    (hss : Sem.readVal prog.tags m stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ss)))
    (hlk : Sem.readVal prog.tags m stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 look)))
    (hlk1 : 1 ≤ look) (hlk32 : look < 2 ^ 32)
    (hk : ∀ m3, BlkMut m m3 stBid (fun i => (168 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 1) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
      Sem.readVal prog.tags m3 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
      K.normal { regs := r, stack := [], mem := m3, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } slowElseBlk := by
  unfold slowElseBlk
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_assign_i32_one hs_r
    (fl_state_bl h (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hba (fun m1 hbm1 hrd1 => ?_)
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  obtain ⟨s1, hs1, hm1, _⟩ := hbm1.blkRel sblk hsb
  have hss1 : Sem.readVal prog.tags m1 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    rw [hbm1.readVal_nat_unchanged hsb (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega)]
    exact hss
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 ss) hs_r
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs1 (hm1.2.2.1.trans hrw) (by rw [hm1.1]; exact hsz) (by rw [hm1.2.2.2.2]; exact hba) hss1
    (fun m2 hbm2 hrd2 => ?_)
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  obtain ⟨s2, hs2, hm2, _⟩ := hbm2.blkRel s1 hs1
  have hlk2 : Sem.readVal prog.tags m2 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    rw [hbm2.readVal_nat_unchanged hs1 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega),
      hbm1.readVal_nat_unchanged hsb (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega)]
    exact hlk
  have hlk_tn : (BitVec.ofNat IntKind.u32.bits look).toNat = look := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlk32
  refine vc_stField_postDec_u32 (fld := "lookahead") (off := 180) (oldV := BitVec.ofNat IntKind.u32.bits look) hs_r
    (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs2 (hm2.2.2.1.trans (hm1.2.2.1.trans hrw)) (by rw [hm2.1, hm1.1]; exact hsz)
    (by rw [hm2.2.2.2.2, hm1.2.2.2.2]; exact hba) hlk2 (by rw [hlk_tn]; omega) (fun m3 hbm3 hrd3 => ?_)
  dsimp only
  show K.normal (SymState.exitBlock (SymState.mk r [] m3 os) r.length 0)
  rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
  refine hk m3 (((hbm1.trans hbm2).trans hbm3).mono (fun i hi => by
      rcases hi with (hi | hi) | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi))) ?_ ?_ ?_
  · rw [hbm3.readVal_nat_unchanged hs2 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega),
      hbm2.readVal_nat_unchanged hs1 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega)]
    exact hrd1
  · rw [hbm3.readVal_nat_unchanged hs2 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj hP; omega), hrd2]
    exact congrArg (fun x => some (Val.int IntKind.u32 x)) (BitVec.ofNat_add_ofNat (n := 32) ss 1)
  · rw [hrd3, hlk_tn]; rfl

/-- The explicit pre-state of the else arm (after `longest_match` and the TOO_FAR adjustment),
with the state-block facts the arm needs at the current memory `m6`. -/
def SlowElsePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat) : Prop :=
  SlowMidS prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
  r'.length = r.length ∧ (∀ x, x ≠ "hash_head" → r'.lookup x = r.lookup x) ∧
  -- memory chain m → m6: the optional `INSERT_STRING` (`SlowInsRel`), the `prev_*`/`match_length` writes,
  -- and the `longest_match` effect; recorded abstractly, the glue may need its details
  (∃ hv m3, SlowInsRel prog m stBid look ss hv m3) ∧
  (∃ sblk, m6.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0) ∧
  Sem.readVal prog.tags m6 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
  Sem.readVal prog.tags m6 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 look)) ∧
  1 ≤ look ∧ look < 2 ^ 32

/-- The else-arm obligation: from `SlowElsePre` the arm reaches the loop continuation. -/
def SlowElseArmVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState)
    (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    SlowElsePre prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    (∀ s2, blockLoopMeas prog.tags s2 < n →
      slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r', stack := [], mem := m6, os := os } slowElseBlk

/-- Narrowed: invariant re-establishment after the else arm (no symbol emitted; one insert at the old
`strstart` already done; `match_available := 1`, `strstart += 1`, `lookahead -= 1`). Needed facts:
`block_start ≤ old strstart < new strstart`; `3 ≤ match_length → match_length ≤ old lookahead =
new lookahead + 1`; strict head with `insert = 0` (`3 ≤ lookahead`) or the `lookahead < 3` / no-insert
case; `SlowLazyExtra` for the new `match_start`; `FastHeadBound` (M11) with horizon
`strstart + lookahead` unchanged; measure `lookahead + avail_in` drops by one. -/
def SlowElseGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 m7 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    SlowElsePre prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    BlkMut m6 m7 stBid (fun i => (168 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 1) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
    blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os } < n ∧
    slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os })
      { regs := r', stack := [], mem := m7, os := os }

theorem slowElseArmVCS_of_glue {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : SlowElseGlue prog gEnv m0 os0) :
    SlowElseArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 n r r' m m6 os stBid look ss hl1 hpre hN
  have hpre0 := hpre
  obtain ⟨hmid, _, _, _, hr', _, ⟨sblk, hsb, hrw, hsz, hba⟩, hss, hlk, hlk1, hlk32⟩ := hpre
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  refine slow_else_vc h hs_r' hsb hrw hsz hba hss hlk hlk1 hlk32 (fun m7 hbm hrd1 hrd2 hrd3 => ?_)
  obtain ⟨hlt, hinv⟩ := hG s0 n r r' m m6 m7 os stBid look ss hl1 hpre0 hbm hrd1 hrd2 hrd3
  exact hN _ hlt hinv

end Zlib.Proof
