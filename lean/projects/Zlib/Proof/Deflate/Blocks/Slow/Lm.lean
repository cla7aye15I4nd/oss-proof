import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Slow.ElseGlue
import Zlib.Proof.Deflate.Blocks.Slow.Top
import Zlib.Proof.Deflate.Blocks.Slow.Pending
import Zlib.Proof.Deflate.Blocks.Fast.Lm

/-!
# `deflate_slow`: the `longest_match` block and the arm split (`Zlib.Proof.DeflateBlocksSlowLm`)

`SlowArmsVCS` (F4) is reduced to
* `dbP6_SlowLmBlockVCS` (narrowed): the guard `hash_head != NIL && prev_length < max_lazy_match &&
  strstart - hash_head <= MAX_DIST(s)`, the `longest_match` call and the `match_length <= 5 && …`
  adjustment, delivering the post-block facts `dbP6_SlowPostLm`;
* the arm split (proved here): `prev_length >= MIN_MATCH && match_length <= prev_length` → previous-match
  arm (`dbP6_SlowPrevArmVCS`, narrowed); else `match_available` → pending-literal arm (`dbP6_SlowMaArmVCS`,
  narrowed; M7 site); else the else arm, proved from Y3's `SlowElseMemObl` when `lookahead ≥ 2`, and
  narrowed as `dbP6_SlowElseShortVCS` when `lookahead = 1`.

M17: Y3's `SlowElseChain` demands `match_length ≤ lookahead` after the `longest_match` block, but with
`lookahead = 1` the block is skipped (no insert, `hash_head = NIL`) and `match_length = MIN_MATCH - 1 = 2
> lookahead`; the true fact is `3 ≤ match_length → match_length ≤ lookahead` (`DeflateBaseRestExtra` only
needs `match_length ≤ lookahead + 1`). The `lookahead = 1` else arm is therefore split off.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The block-exit continuation used by `SlowArmsVCS`. -/
def dbP6_KB (K : ContPost) (L : Nat) : ContPost :=
  { normal := fun s' => K.normal (s'.exitBlock L 0),
    onBreak := fun s' => K.onBreak (s'.exitBlock L 0),
    onContinue := fun s' => K.onContinue (s'.exitBlock L 0), onReturn := K.onReturn,
    onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock L 0) }

/-- All premises of `SlowArmsVCS`, bundled. -/
def dbP6_ArmsCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (K : ContPost) (L : Nat) (s0 : SymState)
    (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (look ss ml ms hv : Nat) : Prop :=
  s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
  s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
  s0.regs = slowRegs0S stBid flush ∧ s0.stack = [] ∧ r.length = L ∧
  SlowMidS prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "match_length" = some ml ∧
  readNatField? prog.tags m (.ptr stBid 0) "internal_state" "match_start" = some ms ∧
  SlowInsRel prog m stBid look ss hv m3 ∧
  r'.length = L ∧ r'.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 hv), ipTy) ∧
  (∀ x, x ≠ "hash_head" → r'.lookup x = r.lookup x) ∧
  BlkMut m3 m5 stBid (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164)) ∧
  Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
  Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms)) ∧
  Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 2) ∧
  (∀ s2, blockLoopMeas prog.tags s2 < n →
    slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.normal s2) ∧
  (∀ s2, blockLoopMeas prog.tags s2 < n →
    slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags s2) s2 → K.onContinue s2) ∧
  (∀ s2, SlowBreakStateS prog gEnv m0 os0 s0 s2 → K.onBreak s2) ∧
  (∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os
    [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os')

/-- Facts after the `longest_match` block (memory `m6`; `match_length = ml6`, `match_available = ma6`). -/
def dbP6_SlowPostLm (prog : Prog) (m5 m6 : Mem) (stBid : BlockId) (look ss ml ml6 : Nat)
    (ma6 : BitVec IntKind.i32.bits) : Prop :=
  BlkMut m5 m6 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) ∧
  Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) ∧
  (∃ ms6, Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6))) ∧
  (3 ≤ ml6 → ml6 ≤ look) ∧ ml6 ≤ 258 ∧ ml ≤ 258 ∧
  readField? prog.tags m6 (.ptr stBid 0) "internal_state" "match_length" = some (.int .u32 (BitVec.ofNat 32 ml6)) ∧
  readField? prog.tags m6 (.ptr stBid 0) "internal_state" "prev_length" = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
  readField? prog.tags m6 (.ptr stBid 0) "internal_state" "match_available" = some (.int .i32 ma6) ∧
  (∃ sblk, m6.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0) ∧
  Sem.readVal prog.tags m6 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
  Sem.readVal prog.tags m6 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 look)) ∧
  1 ≤ look ∧ look < 2 ^ 32

/-- Narrowed: guard, `longest_match` call (contract `flm`, establishing `LongestMatchPre2`) and the
`match_length <= 5 && (strategy == Z_FILTERED || (match_length == MIN_MATCH && strstart - match_start > TOO_FAR))`
adjustment. -/
def dbP6_SlowLmBlockVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    (∀ m6 ml6 ma6, dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 →
      vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
        (dbP6_KB K L) (SymState.mk r' [] m6 os) [slowBodyAt 6 prog gEnv m0 os0 insInv insMeas]) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbP6_KB K L) (SymState.mk r' [] m5 os)
      [slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas]

/-- Narrowed: the "previous match was better" arm. -/
def dbP6_SlowPrevArmVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbP6_KB K L) (SymState.mk r' [] m6 os) (slowArmPrevT prog gEnv m0 os0 insInv insMeas)

def dbG7_LmDist (prog : Prog) (m m6 : Mem) (stBid : BlockId) (ss ml ml6 : Nat) : Prop :=
  ∀ ms6, Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) →
    3 ≤ ml6 → ml < ml6 →
    ∀ ws, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ≤ ws - 262

/-- The `longest_match` distance in every arms context (what the chain supplies to the lazy-literal arm). -/
def dbP6_ArmsDist (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → dbG7_LmDist prog m m6 stBid ss ml ml6

/-- Narrowed: the pending-literal (`match_available`) arm (the M7 site). -/
def dbP6_SlowMaArmVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
    dbG7_LmDist prog m m6 stBid ss ml ml6 →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbP6_KB K L) (SymState.mk r' [] m6 os) (slowArmMaT prog gEnv m0 os0 insInv insMeas)

/-- Narrowed: the else arm when `lookahead = 1` (M17). -/
def dbP6_SlowElseShortVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 0 → look < 2 →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbP6_KB K L) (SymState.mk r' [] m6 os) slowElseBlk

theorem dbP6_slowArms_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hLm : dbP6_SlowLmBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm)
    (hM : SlowElseMemObl prog gEnv m0 os0) (hD : dbP6_ArmsDist prog gEnv m0 os0) :
    SlowArmsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hl1 hl2 hr0 hs0 hL hmid hlk hss hml hms hins
    hL' hhh hr' hbm35 hpl5 hpm5 hml5 hN hC hB hR
  have hctx : dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv :=
    ⟨hl1, hl2, hr0, hs0, hL, hmid, hlk, hss, hml, hms, hins, hL', hhh, hr', hbm35, hpl5, hpm5, hml5, hN, hC, hB, hR⟩
  have hok := internalStateLayoutOK_of_init h
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  refine hLm K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx (fun m6 ml6 ma6 hpost => ?_)
  have hpost0 := hpost
  obtain ⟨hbm56, hml6, ⟨ms6, hms6⟩, hml6b, hml6258, hml258, hml6f, hplf, hmaf, ⟨sblk, hsb, hrw, hsz, hba⟩,
    hss6, hlk6, hlk1, hlk32⟩ := hpost
  -- the else-of-else: `match_available` test, then pending-literal arm or else arm
  have helse : ¬ (3 ≤ ml ∧ ml6 ≤ ml) →
      vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
        (dbP6_KB K L) (SymState.mk r' [] m6 os)
        (.ifStmt ((CExpr.var "s").arrow "match_available") (slowArmMaT prog gEnv m0 os0 insInv insMeas)
          (some slowElseBlk)) := by
    intro hnp
    rw [vcStmtGen_ifStmt_some_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hmaf ?_
    unfold vcBranch vcTruthy
    refine ⟨fun hne => hMa K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost0 hnp hne
      (hD K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost0),
      fun hz => ?_⟩
    have hz' : ma6 = 0 := Decidable.of_not_not hz
    subst hz'
    rcases Nat.lt_or_ge look 2 with hl2' | hl2'
    · exact hShort K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 hctx hpost0 hl2'
    · -- the else arm through Y3's glue
      have hchain : SlowElseChain prog m m6 stBid look ss :=
        ⟨hv, m3, m5, ml, ms, ml6, ms6, hins,
          hbm35.mono (fun i hi => by rcases hi with h1 | h1 | h1 <;> omega), hpl5, hpm5, hbm56, hml6, hms6,
          by rcases Nat.lt_or_ge ml6 3 with h3 | h3
             · omega
             · exact hml6b h3⟩
      have hh0 : ∃ v0, s0.regs.lookup "hash_head" = some (v0, ipTy) := ⟨.undef, by rw [hr0]; rfl⟩
      have hpre2 : SlowElsePre2 prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss :=
        ⟨⟨hmid, hlk, hss, by rw [hL, hL'], hr', ⟨hv, m3, hins⟩, ⟨sblk, hsb, hrw, hsz, hba⟩, hss6, hlk6, hlk1, hlk32⟩,
          ⟨_, hhh⟩, hh0, hchain⟩
      refine slow_else_vc h hs_r' hsb hrw hsz hba hss6 hlk6 hlk1 hlk32 (fun m7 hbm hrd1 hrd2 hrd3 => ?_)
      obtain ⟨hlt, hinv⟩ := slowElseGlue2_of hM s0 n r r' m m6 m7 os stBid look ss hl1 hpre2 hbm hrd1 hrd2 hrd3
      show K.normal (SymState.exitBlock (SymState.mk r' [] m7 os) L 0)
      rw [SymState.exitBlock_self_bl _ hL' (show List.length ([] : Env) = 0 from rfl)]
      exact hN _ hlt hinv
  -- the arm split
  rw [vcStmtListGen_singleton_mk, slowArms_shape, vcStmtGen_ifStmt_some_mk]
  show vcExprR _ _ _ _ _ _ _ (.logAnd (.binary .ge ((CExpr.var "s").arrow "prev_length") (.lit 3))
    (.binary .le ((CExpr.var "s").arrow "match_length") ((CExpr.var "s").arrow "prev_length"))) _
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hplf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  erw [u32_rt_bl ml (by omega)]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ ml := by unfold Sem.cmpOrd at hc; simp at hc; omega
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hml6f ?_
    refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hplf ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    erw [u32_rt_bl ml6 (by omega), u32_rt_bl ml (by omega)]
    refine vcBranch_ite_fb (fun hc2 => vcBranch_one_fb ?_) (fun hc2 => vcBranch_zero_fb ?_)
    · have h4 : ml6 ≤ ml := by unfold Sem.cmpOrd at hc2; simp at hc2; omega
      exact hPrev K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost0 h3 h4
    · have h4 : ¬ ml6 ≤ ml := by unfold Sem.cmpOrd at hc2; simp at hc2; omega
      exact helse (fun ⟨_, h⟩ => h4 h)
  · have h3 : ¬ 3 ≤ ml := by unfold Sem.cmpOrd at hc; simp at hc; omega
    exact vcBranch_zero_fb (helse (fun ⟨h, _⟩ => h3 h))

/-- `deflate_slow`: the arms split into the `longest_match` block, two narrowed arms and the else arm. -/
noncomputable def dbP6_deflateSlowSpec_closedS8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLm : dbP6_SlowLmBlockVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hM : SlowElseMemObl prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0)
    (hFull : SlowPendingFullVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0) (hD : dbP6_ArmsDist prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateSlowSpec_closedS7 h userExt insInv insMeas hH hfw
    (dbP6_slowArms_of h userExt _ _ _ _ hLm hPrev hMa hShort hM hD) hB hFull hA2

end Zlib.Proof
