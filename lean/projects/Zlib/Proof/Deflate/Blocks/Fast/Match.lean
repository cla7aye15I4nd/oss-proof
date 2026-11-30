import Zlib.Proof.Deflate.Blocks.Fast.TallyDist
import Zlib.Proof.Deflate.Blocks.Fast.Lm
import Zlib.Proof.Deflate.Blocks.EmitIns
import Zlib.Proof.Deflate.Blocks.EmitD
import Zlib.Proof.Deflate.Blocks.EmitStepI
import Zlib.Proof.Deflate.Blocks.FieldCompound

/-!
# `deflate_fast`: the match arm (`Zlib.Proof.DeflateBlocksFastMatch`)

The `match_length >= MIN_MATCH` arm, as a standalone segment from an explicit post-`longest_match`
state (`FastAfterLm`), so that it plugs in once M13 (no `longest_match` contract in
`deflateBlocksSpecEnv`) is fixed:
`_tr_tally_dist(s, strstart - match_start, match_length - MIN_MATCH, bflush);`
`lookahead -= match_length;`
`if (match_length <= max_insert_length && lookahead >= MIN_MATCH) { insert loop } else`
`{ strstart += match_length; match_length = 0; ins_h = window[strstart]; UPDATE_HASH(…) }`.

Proved here (`fastMatchArm_of`): the tally block (`fast_tally_dist_vc`), `bflush`, `lookahead -= match_length`,
the `&&` guard (both operands), and in the else path `strstart += match_length; match_length = 0`.
Narrowed: the insert loop (`FastInsLoopVCS`) and the else tail `ins_h = window[strstart]; UPDATE_HASH`
together with the emission-invariant glue (`FastNoInsTailVCS`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def fastMLoop (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastECT prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: .ifStmt _ t _ :: _) => t
  | _ => .nop

def fastME3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastECT prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: .ifStmt _ _ (some (.block (_ :: _ :: a :: _))) :: _) => a
  | _ => .nop

def fastME4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match fastECT prog gEnv m0 os0 insInv insMeas with
  | .block (_ :: _ :: _ :: .ifStmt _ _ (some (.block (_ :: _ :: _ :: b :: _))) :: _) => b
  | _ => .nop

theorem fastECT_shapeM (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastECT prog gEnv m0 os0 insInv insMeas =
      .block [.nop, fastTallyDistBlk prog gEnv m0 os0 insInv insMeas,
        .expr (.assign .subEq ((CExpr.var "s").arrow "lookahead") ((CExpr.var "s").arrow "match_length")),
        .ifStmt ((CExpr.binary .le ((CExpr.var "s").arrow "match_length") ((CExpr.var "s").arrow "max_lazy_match")).logAnd
            (.binary .ge ((CExpr.var "s").arrow "lookahead") (.lit 3)))
          (fastMLoop prog gEnv m0 os0 insInv insMeas)
          (some (.block [.expr (.assign .addEq ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "match_length")),
            .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.lit 0)),
            fastME3 prog gEnv m0 os0 insInv insMeas, fastME4 prog gEnv m0 os0 insInv insMeas]))] := rfl

/-- Block-exit wrapper of a continuation. -/
def bxK (K : ContPost) (L : Nat) : ContPost :=
  { normal := fun s' => K.normal (s'.exitBlock L 0),
    onBreak := fun s' => K.onBreak (s'.exitBlock L 0),
    onContinue := fun s' => K.onContinue (s'.exitBlock L 0), onReturn := K.onReturn,
    onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock L 0) }

/-- Explicit facts at the post-`longest_match` memory `m4` used by the arm's VC. -/
def FastArmCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (r : RegEnv) (m4 : Mem) (os : OSState)
    (stBid pbufBid : BlockId) (ml ss ms look mlz sn se litBuf oldL oldD : Nat) : Prop :=
  r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧ r.lookup "_dist_code" = none ∧
  r.lookup "_length_code" = none ∧ (∃ v, r.lookup "bflush" = some (v, .int .i32)) ∧
  LibGlobalsOk prog gEnv m0 os0 m4 os ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "match_length" = some ml ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "match_start" = some ms ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "lookahead" = some look ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "max_lazy_match" = some mlz ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧
  readNatField? prog.tags m4 (.ptr stBid 0) "internal_state" "sym_end" = some se ∧
  sn + 3 ≤ se ∧ 3 ≤ ml ∧ ml ≤ 258 ∧ ml ≤ look ∧ ms + 1 ≤ ss ∧ ss - ms ≤ 32768 ∧ ss + ml < 2 ^ 32 ∧
  stBid ≠ pbufBid ∧
  (∃ sblk : Machine.Block, m4.blocks stBid = some sblk ∧ sblk.kind = .heap ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧
    sblk.baseAddr.toNat % 8 = 0) ∧
  (∃ pblk : Machine.Block, m4.blocks pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
    litBuf + sn + 3 ≤ pblk.size ∧ litBuf + sn + 3 < 2 ^ 63) ∧
  Sem.readVal prog.tags m4 stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
    some (.ptr pbufBid (Int64.ofNat litBuf)) ∧
  Sem.readVal prog.tags m4 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 oldL)) ∧ oldL + 1 < 65536 ∧
  Sem.readVal prog.tags m4 stBid (Int64.ofNat (2504 + 4 * fdDCode (ss - ms) + 0)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 oldD)) ∧ oldD + 1 < 65536

/-- The post-`longest_match` state: the post-insert context (`FastInsCtx`, pre-insert memory `m`,
post-insert memory `m3`), the call's effect `m3 → m4` (only `match_start` / `match_length` change),
and the explicit arm facts at `m4`. -/
def FastAfterLm (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (r : RegEnv) (m4 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) : Prop :=
  (∃ (rI : RegEnv) (m : Mem) (flush : BitVec IntKind.i32.bits) (look0 : Nat) (oldHv : BitVec 16) (m3 : Mem),
    FastInsCtx prog gEnv m0 os0 s0 n rI m os stBid flush look0 ss oldHv m3 ∧
    r = RegEnv.set rI "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy ∧ look0 = look ∧
    BlkMut m3 m4 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180))) ∧
  FastArmCtx prog gEnv m0 os0 r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD

/-- The arm from the post-`longest_match` state. -/
def FastMatchArmVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (n : Nat) (r : RegEnv) (m4 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat),
    FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m4, os := os } (fastECT prog gEnv m0 os0 insInv insMeas)

/-- The memory effect of the arm up to the `if`: tally (`m4 → m5`, st + pending buffer) and
`lookahead -= match_length` (`m5 → m6`). -/
def FastArmMid (prog : Prog) (m4 m6 : Mem) (stBid pbufBid : BlockId)
    (ml ss ms look sn litBuf oldL oldD : Nat) : Prop :=
  ∃ m5 : Mem,
    TwoBlkMut m4 m5 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (ss - ms) ≤ i ∧ i < 2504 + 4 * fdDCode (ss - ms) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) ∧
    Sem.readVal prog.tags m5 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) ∧
    Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) ∧
    Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * fdDCode (ss - ms) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) ∧
    (∀ pblk5, m5.blocks pbufBid = some pblk5 →
      pblk5.bytes (litBuf + sn) = .byte (UInt8.ofNat ((ss - ms) % 256)) ∧
      pblk5.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((ss - ms) / 256)) ∧
      pblk5.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) ∧
    BlkMut m5 m6 stBid (fun i => 180 ≤ i ∧ i < 184) ∧
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - ml)))

/-- Narrowed: the `max_insert_length` insert loop
`match_length--; do { strstart++; INSERT_STRING } while (--match_length != 0); strstart++;`
plus the emission glue. Proposed loop annotation: `insInv s0 j s` := the state is `FastArmMid`-reachable,
`j = match_length` with `strstart + j = ss + ml - 1` (`ss` the strstart before the arm), every inserted
position `p` with `ss < p ≤ strstart` hashed (`head`/`prev` updated as in `fwHashState_insert_step` with
`ins := j + 1` pending), and `M11HeadClause` with horizon `ss + look` (each `p + 3 ≤ ss + look` since
`look - ml ≥ 3`); `insMeas s := match_length`. -/
def FastInsLoopVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits),
    FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD →
    FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) → ml ≤ mlz → 3 ≤ look - ml →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (bxK K r.length) { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m6, os := os }
      (fastMLoop prog gEnv m0 os0 insInv insMeas)

/-- Narrowed: `ins_h = window[strstart]; UPDATE_HASH(s, ins_h, window[strstart + 1])` after
`strstart += match_length; match_length = 0`, plus the emission-invariant glue to `HuffEmittedS`
(one insert, the `dyn_dtree` bump, advance by `k = ml`, `match_length := 0`, `ins_h` recomputed). -/
def FastNoInsTailVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 m8 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits),
    FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD →
    FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) → ¬ (ml ≤ mlz ∧ 3 ≤ look - ml) →
    BlkMut m6 m8 stBid (fun i => (172 ≤ i ∧ i < 176) ∨ (160 ≤ i ∧ i < 164)) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + ml))) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0) →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (bxK (bxK K r.length) (r.set "bflush" (.int .i32 bfv) (.int .i32)).length)
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m8, os := os }
      [fastME3 prog gEnv m0 os0 insInv insMeas, fastME4 prog gEnv m0 os0 insInv insMeas]

theorem fm_rf {tags : TypeEnv} {m m' : Mem} {stBid : BlockId} {fld : String} {off v : Nat}
    (hok : StructLayoutOK tags internalStateSchema)
    (hf : internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩)
    (hoff : Int64.ofInt ((0 : Int64).toInt + (off : Int)) = Int64.ofNat off)
    (hn : readNatField? tags m (.ptr stBid 0) "internal_state" fld = some v)
    (heq : Sem.readVal tags m' stBid (Int64.ofNat off) (.int .u32) = Sem.readVal tags m stBid (Int64.ofNat off) (.int .u32)) :
    v < 2 ^ 32 ∧ Sem.readVal tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v)) ∧
    Sem.readVal tags m' stBid (Int64.ofNat off) (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 v)) ∧
    readNatField? tags m' (.ptr stBid 0) "internal_state" fld = some v ∧
    readField? tags m' (.ptr stBid 0) "internal_state" fld = some (.int .u32 (BitVec.ofNat 32 v)) := by
  obtain ⟨hv, hrd⟩ := readVal_u32_of_readNatField?_schema hok rfl hf rfl hn
  rw [hoff] at hrd
  have hrd' : Sem.readVal tags m stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v)) := by
    simpa [Sem.readVal, CTy.unqual] using hrd
  have h1 := heq.trans hrd'
  have hn' := readNatField?_of_readVal_u32_bl hok hf rfl h1 hv
  exact ⟨hv, h1, by simpa [Sem.readVal, CTy.unqual] using h1, hn', (readField?_u32_of_readNatField?_bl hok rfl hf rfl hn').2⟩

theorem fastMatchArm_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hLoop : FastInsLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hTail : FastNoInsTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    FastMatchArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD hA hN
  have hok := internalStateLayoutOK_of_init h
  have hA' := hA
  obtain ⟨_, hs_r, hdc, hlc, ⟨vbf, hbf⟩, hlib, rml, rss, rms, rlk, rmlz, rsn, rse, hroom, h3, h258, hmlk, hms1, hd,
    hssml, hne, ⟨sblk, hsb, hk0, hrw, hsz, hba⟩, ⟨pblk, hpb, hpk, hprw, hpsz, hplim⟩, hsymBuf, hrdL, hL, hrdD, hD⟩ := hA
  have hdc_lt : fdDCode (ss - ms) < 30 := fdDCode_lt h (by omega) hd
  have hlidx : rlLIdx ml < 286 := by
    obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
    obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
    unfold rlLIdx; rw [← hbv_lc_eq]; omega
  have fd_ml : internalStateSchema.field? "match_length" = some ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  have fd_ss : internalStateSchema.field? "strstart" = some ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  have fd_ms : internalStateSchema.field? "match_start" = some ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  have fd_lk : internalStateSchema.field? "lookahead" = some ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  have fd_mlz : internalStateSchema.field? "max_lazy_match" = some ⟨"max_lazy_match", 192, .typedef "uInt" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  obtain ⟨hml32, _, _, _, r_ml⟩ := fm_rf hok fd_ml rfl rml rfl
  obtain ⟨hss32, _, _, _, r_ss⟩ := fm_rf hok fd_ss rfl rss rfl
  obtain ⟨_, _, _, _, r_ms⟩ := fm_rf hok fd_ms rfl rms rfl
  obtain ⟨hse32, hse_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_end rfl rse
  obtain ⟨_, hsn_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl rsn
  have hsn_rd : Sem.readVal prog.tags m4 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd_t
  -- the tally block
  rw [fastECT_shapeM, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  refine fast_tally_dist_vc h hlib hs_r hdc hlc r_ml h3 h258 r_ss r_ms hss32 hms1 hd hne hsb hk0 hrw hsz hba
    hpb hpk hprw hpsz hplim (by omega) hsymBuf hsn_rd hrdL hL hrdD hD
    (fun m5 pblk5 htbm hsn5 hrdL5 hrdD5 hp5 hb0 hb1 hb2 => ?_)
  have hfr5 : ∀ off, off + 4 ≤ 212 ∨ (1356 ≤ off ∧ off + 4 ≤ 2504) ∨ (2626 ≤ off ∧ off + 4 ≤ 5900) ∨ 5904 ≤ off →
      off < 2 ^ 63 →
      Sem.readVal prog.tags m5 stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m4 stBid (Int64.ofNat off) (.int .u32) := fun off h1 h2 =>
    htbm.readVal1_nat_unchanged hsb h2 (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)
  obtain ⟨sblk5, hsb5, hms5, _⟩ := htbm.blk1Rel sblk hsb
  -- `bflush = (s->sym_next == s->sym_end)`
  have hse_rd : Sem.readVal prog.tags m5 stBid (Int64.ofNat 5904) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 se)) := by
    rw [hfr5 5904 (by omega) (by omega)]; simpa [Sem.readVal, CTy.unqual] using hse_rd_t
  have hse5 := readNatField?_of_readVal_u32_bl hok fd_sym_end rfl hse_rd hse32
  have hsn5n := readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn5 (by omega)
  obtain ⟨_, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl hse5
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn5n
  let rD : RegEnv := ("dist", .int .u16 (BitVec.ofNat 16 (ss - ms - 1)), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
    ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r
  have hs_r' : RegEnv.lookup rD "s" = some (.ptr stBid 0, huffSPtrTy) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_r
  have hbf' : RegEnv.lookup rD "bflush" = some (vbf, .int .i32) := by
    simp only [rD, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy _ { regs := rD, stack := [], mem := m5, os := os } _
  rw [vcStmtListGen_singleton_mk]; unfold rlBflushStmt
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hse_rf ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((sn + 3 : Nat) : Int) (se : Int) = true then 1 else 0)) = bfv
  have hbfv_prop : bfv.toInt ≠ 0 ↔ sn + 3 = se := by
    subst hbfv
    by_cases hq : sn + 3 = se
    · rw [cmpOrd_eq_true (by omega)]; simp only [↓reduceIte, hq, iff_true]; decide
    · rw [cmpOrd_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hq, iff_false]; decide
  have hex : SymState.exitBlock
      { regs := RegEnv.set rD "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os } r.length 0 =
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m5, os := os } := by
    simp [rD, SymState.exitBlock, RegEnv.set_cons, Nat.add_assoc, Nat.add_sub_cancel_left]
  first | rw [hex] | (dsimp only; rw [hex])
  let rB : RegEnv := r.set "bflush" (.int .i32 bfv) (.int .i32)
  have hs_rB : rB.lookup "s" = some (.ptr stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  -- `lookahead -= match_length`
  obtain ⟨hlk32, _, hlk5t, _, _⟩ := fm_rf hok fd_lk rfl rlk (hfr5 180 (by omega) (by omega))
  obtain ⟨_, _, _, _, hml_rf5⟩ := fm_rf hok fd_ml rfl rml (hfr5 160 (by omega) (by omega))
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_subEq_u32 (fld := "lookahead") (off := 180) (w := BitVec.ofNat 32 ml) (old := BitVec.ofNat 32 look)
    hs_rB (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb5 (hms5.2.2.1.trans hrw) (by rw [hms5.1]; exact hsz) (by rw [hms5.2.2.2.2]; exact hba) hlk5t
    (fun Kr hKr => vcExprR_arrow_readField?_schema (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      hok hs_rB (by decide) (by decide) rfl rfl rfl rfl (by decide) hml_rf5 hKr) (fun m6 hbm6 hrd6 => ?_)
  try dsimp only
  obtain ⟨sblk6, hsb6, hms6, _⟩ := hbm6.blkRel sblk5 hsb5
  have hrd6' : Sem.readVal prog.tags m6 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (look - ml))) := by
    rw [hrd6]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hfr6 : ∀ off, off + 4 ≤ 180 ∨ 184 ≤ off → off < 2 ^ 63 →
      Sem.readVal prog.tags m6 stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m5 stBid (Int64.ofNat off) (.int .u32) := fun off h1 h2 =>
    hbm6.readVal_nat_unchanged hsb5 h2 (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)
  have hMid : FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD :=
    ⟨m5, htbm, hsn5, hrdL5, hrdD5, fun p hp => by
      rw [hp5, Option.some.injEq] at hp; subst hp; exact ⟨hb0, hb1, hb2⟩, hbm6, hrd6'⟩
  obtain ⟨_, _, _, _, hml_rf6⟩ := fm_rf hok fd_ml rfl rml
    ((hfr6 160 (by omega) (by omega)).trans (hfr5 160 (by omega) (by omega)))
  obtain ⟨hmlz32, _, _, _, hmlz_rf6⟩ := fm_rf hok fd_mlz rfl rmlz
    ((hfr6 192 (by omega) (by omega)).trans (hfr5 192 (by omega) (by omega)))
  have hlk6N := readNatField?_of_readVal_u32_bl hok fd_lk rfl hrd6' (by omega)
  obtain ⟨_, hlk_rf6⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_lk rfl hlk6N
  -- the else path
  have hElse : ¬ (ml ≤ mlz ∧ 3 ≤ look - ml) →
      vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
        (bxK K r.length) { regs := rB, stack := [], mem := m6, os := os }
        (.block [.expr (.assign .addEq ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "match_length")),
          .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.lit 0)),
          fastME3 prog gEnv m0 os0 insInv insMeas, fastME4 prog gEnv m0 os0 insInv insMeas]) := by
    intro hng
    obtain ⟨_, _, hss6t, _, _⟩ := fm_rf hok fd_ss rfl rss
      ((hfr6 172 (by omega) (by omega)).trans (hfr5 172 (by omega) (by omega)))
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vc_stField_addEq_u32 (fld := "strstart") (off := 172) (w := BitVec.ofNat 32 ml) (old := BitVec.ofNat 32 ss)
      hs_rB (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
      hsb6 (hms6.2.2.1.trans (hms5.2.2.1.trans hrw)) (by rw [hms6.1, hms5.1]; exact hsz)
      (by rw [hms6.2.2.2.2, hms5.2.2.2.2]; exact hba) hss6t
      (fun Kr hKr => vcExprR_arrow_readField?_schema (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
        hok hs_rB (by decide) (by decide) rfl rfl rfl rfl (by decide) hml_rf6 hKr) (fun m7 hbm7 hrd7 => ?_)
    try dsimp only
    obtain ⟨sblk7, hsb7, hms7, _⟩ := hbm7.blkRel sblk6 hsb6
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vc_stField_assign0_u32 (fld := "match_length") (off := 160) hs_rB
      (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
      hsb7 (hms7.2.2.1.trans (hms6.2.2.1.trans (hms5.2.2.1.trans hrw))) (by rw [hms7.1, hms6.1, hms5.1]; exact hsz)
      (by rw [hms7.2.2.2.2, hms6.2.2.2.2, hms5.2.2.2.2]; exact hba) (fun m8 hbm8 hrd8 => ?_)
    try dsimp only
    have hss8 : Sem.readVal prog.tags m8 stBid (Int64.ofNat 172) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 (ss + ml))) := by
      rw [hbm8.readVal_nat_unchanged hsb7 (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd7,
        BitVec.ofNat_add_ofNat]
    exact hTail K s0 n r m4 m6 m8 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv hA' hMid hbfv_prop hng
      ((hbm7.trans hbm8).mono (fun j hj => by rcases hj with h1 | h1; exact Or.inl h1; exact Or.inr h1))
      hss8 hrd8 hN
  -- the `&&` guard
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_rB (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hml_rf6 ?_
  refine vcExprR_arrow_readField?_schema hok hs_rB (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hmlz_rf6 ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  erw [u32_rt_bl ml hml32, u32_rt_bl mlz hmlz32]
  refine vcBranch_ite_fb (fun hc1 => ?_) (fun hc1 => vcBranch_zero_fb (hElse (fun hh => by
    have := hh.1; unfold Sem.cmpOrd at hc1; simp at hc1; omega)))
  have hmlz : ml ≤ mlz := by unfold Sem.cmpOrd at hc1; simp at hc1; omega
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_rB (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf6 ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  first | rw [u32_rt_bl (look - ml) (by omega)] | erw [u32_rt_bl (look - ml) (by omega)]
  refine vcBranch_ite_fb (fun hc2 => vcBranch_one_fb ?_) (fun hc2 => vcBranch_zero_fb (hElse (fun hh => by
    have := hh.2; unfold Sem.cmpOrd at hc2; simp at hc2; omega)))
  have h3' : 3 ≤ look - ml := by unfold Sem.cmpOrd at hc2; simp at hc2; omega
  exact hLoop K s0 n r m4 m6 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv hA' hMid hbfv_prop hmlz h3' hN

/-- `((ins_h << hash_shift) ^ window[strstart + 1]) & hash_mask`. -/
def fastUH1Rhs : CExpr :=
  .binary .bitAnd
    (.paren (.binary .bitXor
      (.paren (.binary .shl (.paren ((CExpr.var "s").arrow "ins_h")) ((CExpr.var "s").arrow "hash_shift")))
      (.paren (((CExpr.var "s").arrow "window").index (.binary .add ((CExpr.var "s").arrow "strstart") (.lit 1))))))
    ((CExpr.var "s").arrow "hash_mask")

theorem fastME34_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastME3 prog gEnv m0 os0 insInv insMeas =
      .expr (.assign .eq ((CExpr.var "s").arrow "ins_h") (((CExpr.var "s").arrow "window").index ((CExpr.var "s").arrow "strstart"))) ∧
    fastME4 prog gEnv m0 os0 insInv insMeas =
      .expr (.paren (.assign .eq ((CExpr.var "s").arrow "ins_h") fastUH1Rhs)) := ⟨rfl, rfl⟩

theorem fm_uh1_rhs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {stBid wb : BlockId} {wblk : Block}
    {ih hsh ss hm : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)))
    (r_sh : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hsh))) (hsh16 : hsh ≤ 16)
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_hm : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 hm))) (hm32 : hm < 2 ^ 32)
    (hss : ss + 2 < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : ss + 2 ≤ wblk.size) (hu : ∃ u : UInt8, wblk.bytes (ss + 1) = .byte u)
    (hk : ∀ (W : BitVec 32) t, W.toNat ≤ hm → K (.int .u32 W) t { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := stk, mem := m, os := os } [] [] fastUH1Rhs K := by
  have hok := internalStateLayoutOK_of_init h
  unfold fastUH1Rhs
  rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ih ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_sh ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.promote = .u32 from rfl]
  simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [fi_val32 (by omega : hsh < 2 ^ 32)]
  refine ⟨⟨by omega, by simp [IntKind.bits]; omega⟩, ?_⟩
  generalize hX : (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ih)) <<<
    ((hsh : Nat) : Int).toNat) = X
  rw [vcExprR_paren_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_win ?_
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  rw [fi_val32 (by omega : ss < 2 ^ 32)]
  have e1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 := by decide
  rw [e1]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  have hS : (BitVec.ofInt IntKind.u32.bits (ss : Int) + BitVec.ofInt IntKind.u32.bits 1).toNat = ss + 1 := by
    rw [BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      show (BitVec.ofInt IntKind.u32.bits 1).toNat = 1 from rfl]
    simp only [IntKind.bits]; omega
  simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, hS]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ss + 1) (by omega) hu
  rw [show (((0 : Nat) : Int) + ((ss + 1 : Nat) : Int)).toNat = ss + 1 by omega, hrv]
  dsimp only
  refine ⟨trivial, ?_⟩
  rw [show IntKind.u32.usualArith IntKind.u8 = .u32 from rfl]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_hm ?_
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨trivial, hk _ _ ?_⟩
  exact fi_and_le _ hm32


theorem fm_winss_rhs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {stBid wb : BlockId} {wblk : Block} {ss : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (hss : ss < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : ss + 1 ≤ wblk.size) (hu : ∃ u : UInt8, wblk.bytes ss = .byte u)
    (hk : ∀ (v : BitVec 8) t, K (.int .u8 v) t { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (((CExpr.var "s").arrow "window").index ((CExpr.var "s").arrow "strstart")) K := by
  have hok := internalStateLayoutOK_of_init h
  rw [vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_win ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  have hss_tn : (BitVec.ofNat 32 ss).toNat = ss := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss]
  simp only [CTy.decay, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  erw [hss_tn]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ss) (by omega) hu
  rw [show (((0 : Nat) : Int) + (ss : Int)).toNat = ss by omega, hrv]
  exact hk v _

/-- Assignment of a `u8` value to a `uInt` state field. -/
theorem vc_stField_assign_u8
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {rhs : CExpr}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hR : ∀ Kr : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ (v : BitVec 8) t, Kr (.int .u8 v) t s [] []) → vcExprR prog cfg contracts baseEnv s [] [] rhs Kr)
    (hk : ∀ (v : BitVec 8) m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v.toNat)) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hR _ (fun v t => ?_)
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, ?_⟩
  have e : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u8 v) = BitVec.ofNat 32 v.toNat :=
    BitVec.ofInt_natCast _ _
  rw [e]
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) (BitVec.ofNat 32 v.toNat) rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk v m' hbm hrd1

/-- Window / hash facts at `m8` needed by `ins_h = window[strstart]; UPDATE_HASH`. -/
def FastNoInsWin (prog : Prog) (m8 : Mem) (stBid : BlockId) (ss ml : Nat) : Prop :=
  ∃ (wb : BlockId) (wblk : Machine.Block) (hsh hm : Nat),
    readField? prog.tags m8 (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0) ∧
    m8.blocks wb = some wblk ∧ ss + ml + 2 ≤ wblk.size ∧
    (∃ u : UInt8, wblk.bytes (ss + ml) = .byte u) ∧ (∃ u : UInt8, wblk.bytes (ss + ml + 1) = .byte u) ∧
    readNatField? prog.tags m8 (.ptr stBid 0) "internal_state" "hash_shift" = some hsh ∧ hsh ≤ 16 ∧
    readNatField? prog.tags m8 (.ptr stBid 0) "internal_state" "hash_mask" = some hm ∧
    ss + ml + 2 < 2 ^ 32 ∧ wb ≠ stBid

/-- Common premises of the else-path obligations. -/
def FastNoInsPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (r : RegEnv) (m4 m6 m8 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits) : Prop :=
  FastAfterLm prog gEnv m0 os0 s0 n r m4 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD ∧
  FastArmMid prog m4 m6 stBid pbufBid ml ss ms look sn litBuf oldL oldD ∧
  (bfv.toInt ≠ 0 ↔ sn + 3 = se) ∧ ¬ (ml ≤ mlz ∧ 3 ≤ look - ml) ∧
  BlkMut m6 m8 stBid (fun i => (172 ≤ i ∧ i < 176) ∨ (160 ≤ i ∧ i < 164)) ∧
  Sem.readVal prog.tags m8 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + ml))) ∧
  Sem.readVal prog.tags m8 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 0)

/-- Narrowed: the window / hash facts at `m8` (from the pre-insert invariant through the frames: only the
state, pending, `head` and `prev` blocks change, and `window`/`hash_shift`/`hash_mask` are untouched).
Note: the byte `window[strstart + 1]` read by `UPDATE_HASH` after `strstart += match_length` lies at
`ss + ml + 1 ≤ ss + 259`; the local `HWOk` (`strstart + 259 ≤ high_water`) only gives `< high_water` when
`ml ≤ 257`. For `ml = 258` one more byte is needed: `strstart + 260 ≤ high_water` (zlib's `fill_window`
actually keeps `high_water ≥ min(window_size, strstart + lookahead + WIN_INIT)`, which suffices since
`ml ≤ lookahead`). -/
def FastNoInsWinObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 m8 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits),
    FastNoInsPre prog gEnv m0 os0 s0 n r m4 m6 m8 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv →
    FastNoInsWin prog m8 stBid ss ml

/-- Narrowed: the emission-invariant glue of the else path (memory level). -/
def FastNoInsGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m4 m6 m8 m10 : Mem) (os : OSState) (stBid pbufBid : BlockId)
    (ml ss ms look mlz sn se litBuf oldL oldD : Nat) (bfv : BitVec IntKind.i32.bits) (H : BitVec 32) (hm : Nat),
    FastNoInsPre prog gEnv m0 os0 s0 n r m4 m6 m8 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv →
    readNatField? prog.tags m8 (.ptr stBid 0) "internal_state" "hash_mask" = some hm →
    BlkMut m8 m10 stBid (fun i => 128 ≤ i ∧ i < 132) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 H) → H.toNat ≤ hm →
    HuffEmittedS fastScratch prog gEnv m0 os0 s0 n
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m10, os := os }

theorem fastNoInsTail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hW : FastNoInsWinObl prog gEnv m0 os0) (hG : FastNoInsGlue prog gEnv m0 os0) :
    FastNoInsTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 n r m4 m6 m8 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv hA hMid hbfv hng hbm68 hss8 hml8 hN
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hpre : FastNoInsPre prog gEnv m0 os0 s0 n r m4 m6 m8 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv :=
    ⟨hA, hMid, hbfv, hng, hbm68, hss8, hml8⟩
  obtain ⟨wb, wblk, hsh, hm, r_win, hwb, hwsz, hu0, hu1, rsh, hsh16, rhm, hss2, hwbne⟩ := hW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpre
  obtain ⟨hs_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨sblk, hsb, _, hrw, hsz, hba⟩, _⟩ := hA.2
  obtain ⟨m5, htbm, _, _, _, _, hbm56, _⟩ := hMid
  obtain ⟨sblk5, hsb5, hms5, _⟩ := htbm.blk1Rel sblk hsb
  obtain ⟨sblk6, hsb6, hms6, _⟩ := hbm56.blkRel sblk5 hsb5
  obtain ⟨sblk8, hsb8, hms8, _⟩ := hbm68.blkRel sblk6 hsb6
  let rB : RegEnv := r.set "bflush" (.int .i32 bfv) (.int .i32)
  have hs_rB : rB.lookup "s" = some (.ptr stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  have hssN := readNatField?_of_readVal_u32_bl hok (fld := "strstart")
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss8 (by omega)
  obtain ⟨_, r_ss8⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hssN
  have hrw8 : sblk8.perm = .rw := hms8.2.2.1.trans (hms6.2.2.1.trans (hms5.2.2.1.trans hrw))
  have hsz8 : 5968 ≤ sblk8.size := by rw [hms8.1, hms6.1, hms5.1]; exact hsz
  have hba8 : sblk8.baseAddr.toNat % 8 = 0 := by rw [hms8.2.2.2.2, hms6.2.2.2.2, hms5.2.2.2.2]; exact hba
  obtain ⟨e3, e4⟩ := fastME34_shape prog gEnv m0 os0 insInv insMeas
  -- `ins_h = window[strstart]`
  rw [vcStmtListGen_cons_mk, e3, vcStmtGen_expr_mk]
  refine vc_stField_assign_u8 (fld := "ins_h") (off := 128) hs_rB
    (fl_state_bl h (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb8 hrw8 hsz8 hba8
    (fun Kr hKr => fm_winss_rhs h hs_rB r_win r_ss8 (by omega) hwb (by omega) hu0 hKr)
    (fun v m9 hbm9 hrd9 => ?_)
  try dsimp only
  obtain ⟨sblk9, hsb9, hms9, _⟩ := hbm9.blkRel sblk8 hsb8
  have hun9 : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m9 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m8 (.ptr stBid 0) "internal_state" fld := fun fld hf =>
    hbm9.readField?_unchanged hok hcs hsb8 (insh_field_untouched hf)
  have hih9 := readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
    (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd9 (by have := v.isLt; omega)
  obtain ⟨_, r_ih9⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hih9
  obtain ⟨_, r_sh8⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl rsh
  obtain ⟨hm32, r_hm8⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl rhm
  have hwb9 : m9.blocks wb = some wblk := (hbm9.otherEq _ hwbne).trans hwb
  -- `UPDATE_HASH(s, s->ins_h, s->window[s->strstart + 1])`
  rw [vcStmtListGen_singleton_mk, e4, vcStmtGen_expr_mk, vcExprDiscard_paren_mk]
  refine vc_stField_assign_u32_P (P := fun W => W.toNat ≤ hm) hs_rB
    (fl_state_bl h (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl)
    (by decide) (by decide) hsb9 (hms9.2.2.1.trans hrw8) (by rw [hms9.1]; exact hsz8) (by rw [hms9.2.2.2.2]; exact hba8)
    (fun Kr hKr => fm_uh1_rhs h hs_rB r_ih9 ((hun9 _ (by decide)).trans r_sh8) hsh16
      ((hun9 _ (by decide)).trans r_win) ((hun9 _ (by decide)).trans r_ss8)
      ((hun9 _ (by decide)).trans r_hm8) hm32 (by omega) hwb9 (by omega) (by simpa [Nat.add_assoc] using hu1)
      (fun W t hW => hKr W t hW))
    (fun H m10 hH hbm10 hrd10 => ?_)
  show K.normal (SymState.exitBlock (SymState.exitBlock _ rB.length 0) r.length 0)
  rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl),
    SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  exact hN _ (by simp) rfl (hG s0 n r m4 m6 m8 m10 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD bfv H hm
    hpre rhm ((hbm9.trans hbm10).mono (fun j hj => by rcases hj with h1 | h1 <;> exact h1)) hrd10 hH)

/-- The match arm from the post-`longest_match` state, given the insert loop and the two narrowed
else-path obligations. -/
theorem fastMatchArm_of2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hLoop : FastInsLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hW : FastNoInsWinObl prog gEnv m0 os0) (hG : FastNoInsGlue prog gEnv m0 os0) :
    FastMatchArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas :=
  fastMatchArm_of h userExt ffw ftfb ffp flm hLoop (fastNoInsTail_of h userExt ffw ftfb ffp flm hW hG)

end Zlib.Proof
