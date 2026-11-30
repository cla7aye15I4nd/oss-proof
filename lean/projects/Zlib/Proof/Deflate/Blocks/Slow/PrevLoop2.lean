import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Slow.PrevLoop
import Zlib.Proof.Deflate.Blocks.Fast.InsGlue

/-!
# `deflate_slow` prev-match arm: the insert loop vs. the tail (`Zlib.Proof.DeflateBlocksSlowPrevLoop2`)

Concrete annotation of the slow `max_insert` loop
`do { if (++s->strstart <= max_insert) INSERT_STRING(…); } while (--s->prev_length != 0);`:
measure `prev_length` (`dbH2_insMeas`), invariant `dbH2_insInv` (registers / stack / os as at loop entry
up to `hash_head`, `strstart + prev_length` constant, the loop frame `dbH2_Frame` from the loop-entry
memory, and D4's hash state `dbD4_P` at bound `strstart + 1`). `dbH2_PrevLoop2VCS` is reduced to
the loop VC `dbH2_PrevLoopVCS` (to the exit predicate `dbH2_LoopExit`) and the tail
`dbH2_PrevTailVCS` (`match_available = 0; match_length = MIN_MATCH-1; strstart++; if (bflush) FLUSH_BLOCK`
plus the emission / invariant glue).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

/-- Bytes of the state block the slow insert loop may change: `ins_h`, `strstart`, `prev_length`. -/
def dbH2_LoopMod (i : Nat) : Prop := (128 ≤ i ∧ i < 132) ∨ (172 ≤ i ∧ i < 176) ∨ (184 ≤ i ∧ i < 188)

/-- Frame of the slow insert loop: only the state block (at `dbH2_LoopMod` bytes) and `head` / `prev`. -/
def dbH2_Frame (stBid hb pb : BlockId) (mB m : Mem) : Prop :=
  mB.nextBlock ≤ m.nextBlock ∧
  (∀ b, b ≠ stBid → b ≠ hb → b ≠ pb → m.blocks b = mB.blocks b) ∧
  (∀ s0, mB.blocks stBid = some s0 → ∃ s1, m.blocks stBid = some s1 ∧ BlockMetaEq s0 s1 ∧
    ∀ i, ¬ dbH2_LoopMod i → s1.bytes i = s0.bytes i)

/-- Loop measure: the current `prev_length`. -/
def dbH2_insMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "s" with
  | some (.ptr b _, _) => (readNatField? tags s.mem (.ptr b 0) "internal_state" "prev_length").getD 0
  | _ => 0

/-- The concrete loop invariant (`s0` the loop-entry state, `n` the current `prev_length`). -/
def dbH2_insInv (prog : Prog) : SymState → Nat → SymState → Prop := fun s0 n s1 =>
  s1.stack = s0.stack ∧ s1.os = s0.os ∧ s1.regs.length = s0.regs.length ∧
  (∀ x, x ≠ "hash_head" → s1.regs.lookup x = s0.regs.lookup x) ∧
  ∃ (stBid hb pb : BlockId) (hs ws c0 j0 c : Nat) (hblk0 pblk0 : Block),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strstart" = some c0 ∧
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev_length" = some j0 ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "strstart" = some c ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "prev_length" = some n ∧
    1 ≤ n ∧ c + n = c0 + j0 ∧
    dbH2_Frame stBid hb pb s0.mem s1.mem ∧
    dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 s1.mem c

/-- Head bounds at bound `b` (strict clause with `insert = ins`) and horizon `H` (M11). -/
def dbH2_HeadB (tags : TypeEnv) (m : Mem) (hb : BlockId) (hs ins b H : Nat) : Prop :=
  ∀ i < hs, ∃ hv : BitVec 16,
    Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    (hv.toNat = 0 ∨ (hv.toNat + ins < b ∧ hv.toNat + 3 ≤ H))

/-- The hash parameters pinned to the loop-entry memory `m0`. -/
def dbH2_HashPin (tags : TypeEnv) (m0 : Mem) (stBid hb pb : BlockId) (hs ws : Nat) (hblk0 pblk0 : Block) : Prop :=
  readField? tags m0 (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) ∧
  readField? tags m0 (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) ∧
  readNatField? tags m0 (.ptr stBid 0) "internal_state" "hash_size" = some hs ∧
  readNatField? tags m0 (.ptr stBid 0) "internal_state" "w_size" = some ws ∧
  (∃ hblk, m0.blocks hb = some hblk ∧ BlockMetaEq hblk0 hblk) ∧
  (∃ pblk, m0.blocks pb = some pblk ∧ BlockMetaEq pblk0 pblk)

/-- `insert` / horizon facts at the loop entry: an insert (`c0 + 1 ≤ max_insert`) needs `insert = 0`;
`max_insert + 3` is within the horizon `c0 + j0 + 1 + lookahead`. -/
def dbH2_InsPin (tags : TypeEnv) (m0 : Mem) (stBid : BlockId) (c0 j0 MI : Nat) : Prop :=
  ∃ ins la, readNatField? tags m0 (.ptr stBid 0) "internal_state" "insert" = some ins ∧
    readNatField? tags m0 (.ptr stBid 0) "internal_state" "lookahead" = some la ∧
    (c0 + 1 ≤ MI → ins = 0) ∧ MI + 3 ≤ c0 + j0 + 1 + la

/-- The head bounds at `m1` relative to the loop-entry `insert` / `lookahead`. -/
def dbH2_HeadAt (tags : TypeEnv) (m0 m1 : Mem) (stBid hb : BlockId) (hs b H0 : Nat) : Prop :=
  ∀ ins la, readNatField? tags m0 (.ptr stBid 0) "internal_state" "insert" = some ins →
    readNatField? tags m0 (.ptr stBid 0) "internal_state" "lookahead" = some la →
    dbH2_HeadB tags m1 hb hs ins b (H0 + la)

/-- The loop exit: `prev_length = 0`, `strstart` advanced by the entry `prev_length`. -/
def dbH2_LoopExit (prog : Prog) (s0 s1 : SymState) : Prop :=
  s1.stack = s0.stack ∧ s1.os = s0.os ∧ s1.regs.length = s0.regs.length ∧
  (∀ x, x ≠ "hash_head" → s1.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s1.regs = s0.regs.set "hash_head" v ipTy) ∧
  ∃ (stBid hb pb : BlockId) (hs ws c0 j0 : Nat) (hblk0 pblk0 : Block),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) ∧
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strstart" = some c0 ∧
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev_length" = some j0 ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "strstart" = some (c0 + j0) ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "prev_length" = some 0 ∧
    dbH2_Frame stBid hb pb s0.mem s1.mem ∧
    dbD4_P prog.tags stBid hb pb hs ws hblk0 pblk0 s1.mem (c0 + j0) ∧
    dbH2_HashPin prog.tags s0.mem stBid hb pb hs ws hblk0 pblk0 ∧
    dbH2_HeadAt prog.tags s0.mem s1.mem stBid hb hs (c0 + j0 + 1) (c0 + j0 + 1)

/-- The register clause of the loop exit: the loop only assigns `hash_head`. -/
theorem dbH2_LoopExit_regs {prog : Prog} {s0 s1 : SymState} (h : dbH2_LoopExit prog s0 s1) :
    ∃ v, s1.regs = s0.regs.set "hash_head" v ipTy :=
  h.2.2.2.2.1

def dbH2_rest5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : List AnnStmt :=
  match dbG4_armRest4 prog gEnv m0 os0 insInv insMeas with
  | _ :: t => t
  | [] => []

def dbH2_rest4hd (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : AnnStmt :=
  match dbG4_armRest4 prog gEnv m0 os0 insInv insMeas with
  | a :: _ => a
  | [] => .nop

theorem dbH2_armRest4_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbG4_armRest4 prog gEnv m0 os0 insInv insMeas =
      dbH2_rest4hd prog gEnv m0 os0 insInv insMeas :: dbH2_rest5 prog gEnv m0 os0 insInv insMeas := rfl

/-- The register file at the loop entry of the prev-match arm. -/
def dbH2_rM (MI : BitVec 32) (r' : RegEnv) (bfv : BitVec IntKind.i32.bits) : RegEnv :=
  RegEnv.set (("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) :: r')
    "bflush" (.int .i32 bfv) (.int .i32)

/-- Narrowed: the insert loop VC (concrete annotation) from the loop-entry state of the prev-match arm
(G4's arm facts plus the `prev_length -= 2` write) to `dbH2_LoopExit`. -/
def dbH2_PrevLoopVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (K' : ContPost),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    (∀ s1, dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 → K'.normal s1) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K'
      (SymState.mk (dbH2_rM MI r' bfv) [] m9 os)
      (dbG4_loopStmt prog gEnv m0 os0 (dbH2_insInv prog) (dbH2_insMeas prog.tags))

/-- Narrowed: the arm's tail after the loop (`match_available = 0`, `match_length = 2`, `strstart++`,
`if (bflush) FLUSH_BLOCK(s, 0)`) and the emission / invariant glue back to the loop head. -/
def dbH2_PrevTailVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → 3 ≤ ml → ml6 ≤ ml →
    dbG4_PrevFacts prog gEnv m0 os0 r' m6 os stBid pbufBid ss look ml pm sn se litBuf oldL oldD →
    TwoBlkMut m6 m7 stBid pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 + 4 * fdDCode (dbM2_ud ss pm) ≤ i ∧ i < 2504 + 4 * fdDCode (dbM2_ud ss pm) + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m7 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm) + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
    (∀ pblk7, m7.blocks pbufBid = some pblk7 →
      pblk7.bytes (litBuf + sn) = .byte (UInt8.ofNat ((dbM2_ud ss pm) % 256)) ∧
      pblk7.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat ((dbM2_ud ss pm) / 256)) ∧
      pblk7.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) →
    (bfv.toInt ≠ 0 ↔ sn + 3 = se) →
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbG4_KB K L) s1
      (dbH2_rest4hd prog gEnv m0 os0 (dbH2_insInv prog) (dbH2_insMeas prog.tags) ::
        dbH2_rest5 prog gEnv m0 os0 (dbH2_insInv prog) (dbH2_insMeas prog.tags))

theorem dbH2_prevLoop2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hLoop : dbH2_PrevLoopVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm)
    (hTail : dbH2_PrevTailVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    dbH2_PrevLoop2VCS prog gEnv m0 os0 userExt ffw ftfb ffp flm (dbH2_insInv prog) (dbH2_insMeas prog.tags) := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9
  show vcStmtListGen true prog zlibPointerConfig _ gEnv huffRetTy _ (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) _
  rw [dbG4_armRest3_shape, dbH2_armRest4_shape, vcStmtListGen_cons_mk]
  exact hLoop K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv _ hctx hpost h3 hle hFa htbm hbm8 hbm9 hrd9
    (fun s1 hex => hTail K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf
      oldL oldD MI m7 m8 m9 bfv s1 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9 hex)

/-- `deflate_slow` with the concrete insert-loop annotation `dbH2_insInv` / `dbH2_insMeas`, the
prev-match arm reduced to its loop VC and its tail. -/
noncomputable def dbH2_deflateSlowSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hLoop : dbH2_PrevLoopVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hTail : dbH2_PrevTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbH2_deflateSlowSpec h userExt (dbH2_insInv prog) (dbH2_insMeas prog.tags) hH hfw hLmEff hDist
    (dbH2_prevLoop2_of userExt _ _ _ _ hLoop hTail) hMa hLv hI2 hA2

end Zlib.Proof
