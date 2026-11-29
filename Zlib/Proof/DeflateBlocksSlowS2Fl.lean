import Zlib.Proof.DeflateBlocksSlowQ1Fl
import Zlib.Proof.DeflateBlocksSlowS1
import Zlib.Proof.DeflateBlocksSlowEntry
import Zlib.Proof.DeflateBlocksFlushGlue

/-!
# `deflate_slow` prev-match arm: the corrected flush obligation (`Zlib.Proof.DeflateBlocksSlowS2Fl`)

`dbQ1_PrevFlushObl2` is not provable as stated: its loop-exit premise `dbH2_LoopExit` records only register
*lookups*, while the arm's block exit (`dbG4_KB`) drops the first register entry (`max_insert`), so the
register file seen by the loop continuation is unconstrained. `dbS2_LoopExit` adds the register clause
`∃ v, s1.regs = s0.regs.set "hash_head" v ipTy` (what the insert loop really does: it only assigns
`hash_head`).

`dbS2_PrevFlushObl` is `dbQ1_PrevFlushObl2` over `dbS2_LoopExit`. It is proved here
(`dbS2_prevFlushObl_of`) from the memory-level obligation `dbS2_PrevMemObl` (the state at the arm's exit
memory `m12`: `dbA1_FastPreO`, the `DeflateBlockStep` from the loop-head memory, M22, strictly smaller
`lookahead`, and the room / flush facts). `dbS2_prevFlushObl2_of` gives `dbQ1_PrevFlushObl2` once
`dbH2_LoopExit` carries the register clause.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

/-- `dbH2_LoopExit` with the register clause. -/
def dbS2_LoopExit (prog : Prog) (s0 s1 : SymState) : Prop :=
  dbH2_LoopExit prog s0 s1 ∧ ∃ v, s1.regs = s0.regs.set "hash_head" v ipTy

/-- The memory-level facts at the prev-match arm's exit memory `m12` (relative to the loop-head memory `m`). -/
def dbS2_PrevEmit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m12 : Mem) (os : OSState)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look sn se : Nat) : Prop :=
  dbA1_FastPreO prog gEnv m0 os0 m12 os [.ptr stBid 0, .int .i32 flush] ∧
  DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m12 ∧
  dbTF_M22 prog.tags m12 stBid ∧
  (∃ l12, readNatField? prog.tags m12 (.ptr stBid 0) "internal_state" "lookahead" = some l12 ∧ l12 < look) ∧
  (sn + 3 ≠ se → DeflateBlockLoopExtra prog.tags m12 stBid) ∧
  (sn + 3 = se →
    (∃ sn', readNatField? prog.tags m12 (.ptr stBid 0) "internal_state" "sym_next" = some sn' ∧ 0 < sn') ∧
    dbA2_LF prog.tags m12 stBid)

/-- The memory-level obligation of the prev-match arm (premises of `dbQ1_PrevFlushObl2`). -/
def dbS2_PrevMemObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState) (c1 : Nat) (m10 m11 m12 : Mem),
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
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    dbS2_PrevEmit prog gEnv m0 os0 m m12 os stBid flush look sn se

/-- The hash state the insert loop must hand to its exit (to be carried by its invariant), pinned to the
loop-entry state `s0` (`strstart = c0`, `prev_length = j0`, `lookahead = la`, `insert = ins`, the `head` /
`prev` blocks and the `hash_size` / `w_size` values read there): `dbD4_P`'s content at bound
`c0 + j0 + 1` (block metadata, `prev`'s non-pointer bytes, `dbD4_HG`, `ins_h < hash_size`) with its
parameters pinned (in `dbH2_LoopExit` they are existential, so the metadata and `hash_size` are unrelated
to the state), plus the head bounds: every entry is `0`, or below the final `strstart` by `insert` (strict
head clause) and inside the horizon `strstart + lookahead` (M11); `dbD4_HG` alone gives neither when
`insert ≠ 0` resp. the final `lookahead < 2`. -/
def dbS2_LoopHead (prog : Prog) (s0 s1 : SymState) : Prop :=
  ∀ (stBid hb pb : BlockId) (hblk pblk : Block) (c0 j0 la ins hs ws : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "strstart" = some c0 →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev_length" = some j0 →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "lookahead" = some la →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "insert" = some ins →
    readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0) →
    readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0) →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "hash_size" = some hs →
    readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "w_size" = some ws →
    s0.mem.blocks hb = some hblk → s0.mem.blocks pb = some pblk →
    (∃ hblk', s1.mem.blocks hb = some hblk' ∧ BlockMetaEq hblk hblk') ∧
    (∃ pblk', s1.mem.blocks pb = some pblk' ∧ BlockMetaEq pblk pblk') ∧
    NonPtrBytes s1.mem pb (2 * ws) ∧
    dbD4_HG prog.tags s1.mem hb pb hs ws (c0 + j0 + 1) ∧
    (∃ ih, readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "ins_h" = some ih ∧ ih < hs) ∧
    ∀ i < hs, ∃ hv : BitVec 16,
      Sem.readVal prog.tags s1.mem hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ (hv.toNat + ins < c0 + j0 + 1 ∧ hv.toNat + 3 ≤ c0 + j0 + 1 + la))

/-- `dbS2_PrevMemObl` with the head bounds of the insert loop's exit (`dbS2_LoopHead`) as an extra premise. -/
def dbS2_PrevMemObl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState) (c1 : Nat) (m10 m11 m12 : Mem),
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
    BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4) →
    Sem.readVal prog.tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)) →
    BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4) →
    Sem.readVal prog.tags m9 stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml - dbH2_w2)) →
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    dbS2_LoopHead prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    dbS2_PrevEmit prog gEnv m0 os0 m m12 os stBid flush look sn se

/-- `dbS2_PrevMemObl` once the loop exit carries the head bounds. -/
theorem dbS2_prevMemObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hX : ∀ s0 s1, dbH2_LoopExit prog s0 s1 → dbS2_LoopHead prog s0 s1)
    (hM : dbS2_PrevMemObl2 prog gEnv m0 os0) : dbS2_PrevMemObl prog gEnv m0 os0 :=
  fun K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hex a16 a17 a18 a19 a20 a21
    a22 =>
  hM K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hex (hX _ _ hex) a16 a17 a18
    a19 a20 a21 a22

/-- `dbQ1_PrevFlushObl2` over the corrected loop exit `dbS2_LoopExit`. -/
def dbS2_PrevFlushObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits)
    (pbufBid : BlockId) (pm sn se litBuf oldL oldD : Nat) (MI : BitVec 32) (m7 m8 m9 : Mem)
    (bfv : BitVec IntKind.i32.bits) (s1 : SymState) (c1 : Nat) (m10 m11 m12 : Mem),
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
    dbS2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    (bfv ≠ 0 →
      dbA1_FastPreO prog gEnv m0 os0 m12 s1.os [.ptr stBid 0, .int .i32 flush] ∧
      (∃ sn', readNatField? prog.tags m12 (.ptr stBid 0) "internal_state" "sym_next" = some sn' ∧ 0 < sn') ∧
      dbA2_LF prog.tags m12 stBid ∧
      (∀ m3, DeflateBlockStep prog gEnv m0 os0 m12 s1.os [.ptr stBid 0, .int .i32 flush] m3 →
        DeflateFastPre2 prog gEnv m0 os0 m3 s1.os [.ptr stBid 0, .int .i32 flush] →
        readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" =
          readNatField? prog.tags m12 (.ptr stBid 0) "internal_state" "lookahead" →
        dbP1x_SnBs prog.tags m3 stBid →
        (dbG4_KB K L).normal { regs := s1.regs, stack := [], mem := m3, os := s1.os }) ∧
      (∀ m3, DeflateBlockStep prog gEnv m0 os0 m12 s1.os [.ptr stBid 0, .int .i32 flush] m3 →
        dbP1x_Ao prog.tags m3 stBid →
        (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) →
        (dbG4_KB K L).onReturn (.int .u32 0) m3 s1.os)) ∧
    (bfv = 0 → (dbG4_KB K L).normal { regs := s1.regs, stack := [], mem := m12, os := s1.os })

/-- Once `dbH2_LoopExit` carries the register clause, `dbS2_PrevFlushObl` is `dbQ1_PrevFlushObl2`. -/
theorem dbS2_prevFlushObl2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hX : ∀ s0 s1, dbH2_LoopExit prog s0 s1 → ∃ v, s1.regs = s0.regs.set "hash_head" v ipTy)
    (hO : dbS2_PrevFlushObl prog gEnv m0 os0) : dbQ1_PrevFlushObl2 prog gEnv m0 os0 :=
  fun K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 hex a17 a18 a19 a20 a21 a22
    a23 =>
  hO K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ⟨hex, hX _ _ hex⟩ a17 a18
    a19 a20 a21 a22 a23

/-! ## Plumbing helpers -/

/-- The arm's double block exit on the corrected loop-exit register file. -/
theorem dbS2_kb_normal (K : ContPost) {L : Nat} {r' : RegEnv} (hL : r'.length = L) (MI : BitVec 32)
    (bfv : BitVec IntKind.i32.bits) (v : Val) (mm : Mem) (oo : OSState) :
    (dbG4_KB K L).normal
        { regs := (dbH2_rM MI r' bfv).set "hash_head" v ipTy, stack := [], mem := mm, os := oo } =
      K.normal { regs := (r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy,
        stack := [], mem := mm, os := oo } := by
  have e : (dbH2_rM MI r' bfv).set "hash_head" v ipTy =
      ("max_insert", .int .u32 MI, CTy.typedef "uInt" (CTy.int IntKind.u32)) ::
        (r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy := by
    simp [dbH2_rM, RegEnv.set_cons]
  rw [e]
  subst hL
  simp [dbG4_KB, dbP6_KB, SymState.exitBlock, freeStack_nil]

/-- The fields a `DeflateBlockStep` keeps. -/
theorem dbS2_step_fields {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hst : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m') :
    ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld := by
  rcases hst with ⟨_, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfld, -⟩
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e1; exact e1.symm
  subst e
  exact hfld

theorem dbS2_m22_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hst : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m')
    (hx : dbTF_M22 prog.tags m stBid) : dbTF_M22 prog.tags m' stBid :=
  dbTF_M22.of_fields (by unfold readIntField?; rw [dbS2_step_fields hst _ (by decide)])
    (by unfold readIntField?; rw [dbS2_step_fields hst _ (by decide)]) hx

/-- A step with strictly smaller `lookahead` strictly decreases the loop measure. -/
theorem dbS2_meas_lt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {r r2 : RegEnv} {stk stk2 : Env} {m m3 : Mem} {os os2 os' : OSState} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits} {ty ty2 : CTy} {l l3 : Nat}
    (hs : r.lookup "s" = some (.ptr stBid 0, ty)) (hs2 : r2.lookup "s" = some (.ptr stBid 0, ty2))
    (hstep : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hl : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some l)
    (hl3 : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" = some l3) (hlt : l3 < l) :
    blockLoopMeas prog.tags { regs := r2, stack := stk2, mem := m3, os := os2 } <
      blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os' } := by
  rcases hstep with ⟨_, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, s_ai, _, _, _, s_ai1, _, _, haI, -⟩
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e1; exact e1.symm
  subst e
  rw [blockLoopMeas_eq (s := { regs := r2, stack := stk2, mem := m3, os := os2 }) hs2 hl3
      hinv1.1.2.2.2.2.2.2.2.1 s_ai1,
    blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m, os := os' }) hs hl hinv0.1.2.2.2.2.2.2.2.1 s_ai]
  omega

/-- `DeflateSlowPre2` from the fast-form precondition, the loop extra and M22. -/
theorem dbS2_spre2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hx : DeflateBlockLoopExtra prog.tags m stBid) (hm : dbTF_M22 prog.tags m stBid) :
    DeflateSlowPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] := by
  obtain ⟨hB, sP, fl, lv, ha, hlv, hlv0, _⟩ := hp
  exact ⟨⟨hB, sP, fl, lv, ha, hlv, hlv0⟩, stBid, flush, rfl, hx, hm⟩

/-- The loop extra of a `DeflateFastPre2` (for the call's own arguments). -/
theorem dbS2_extra_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    DeflateBlockLoopExtra prog.tags m stBid := by
  obtain ⟨_, st', fl', ha, hx⟩ := hp
  have e := (List.cons.inj ha).1
  injection e with e1
  subst e1
  exact hx

/-- The lazy-state extras from the invariant at a positive level. -/
theorem dbS2_lazy_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      SlowLazyExtra prog.tags m dw ∧ FastHeadBound prog.tags m dw := by
  intro sb soff dw hst hinv
  obtain ⟨_, sP, fl, lv, ha, hlv, hlv0, _⟩ := hp
  obtain ⟨rfl, -⟩ := List.cons.inj ha
  subst hst
  exact ⟨slowLazyExtra_of_inv hinv, dbA2_fhb_of_inv hinv hlv (by omega)⟩

/-! ## The corrected obligation from the memory-level one -/

set_option maxHeartbeats 1600000 in
theorem dbS2_prevFlushObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hM : dbS2_PrevMemObl prog gEnv m0 os0) : dbS2_PrevFlushObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9 hex
    hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  obtain ⟨hFP, hstep, hM22, ⟨l12, hl12, hl12lt⟩, hRoom, hFull⟩ := hM K L s0 r r' m m3 m5 m6 os n stBid flush
    look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle
    hFa htbm hsn7 hL7 hD7 hby hbm8 hrd8 hbm9 hrd9 hex.1 hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  obtain ⟨hl1, hl2, hr0, hs0, _, hmid, hlk, _, _, _, _, hL', hhh, hr', _, _, _, _, hKN, _, _, hKR⟩ := hctx
  obtain ⟨⟨_, hos1, _, _⟩, v, hreg1⟩ := hex
  obtain ⟨hos, _, hregs, _, stB, flB, hl1', hl2', hpreM, hcomp, _, hmeas, _, _, _⟩ := hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpreM hcomp hmeas hos1 hreg1
  subst hos
  rw [hos1, hreg1]
  -- registers after the arm
  have hs_r : r.lookup "s" = some (.ptr stB 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stB 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  have hbf_r' : ∃ vb, r'.lookup "bflush" = some (vb, .int .i32) := by
    rw [hr' _ (by decide), hregs _ (by decide), hr0]; exact ⟨_, rfl⟩
  obtain ⟨vb, hbf_r'⟩ := hbf_r'
  have hXs : ((r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy).lookup "s" =
      some (.ptr stB 0, huffSPtrTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hs_r'
  have hXbf : ((r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy).lookup "bflush" =
      some (.int .i32 bfv, .int .i32) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact RegEnv.lookup_set_eq _ hbf_r'
  have hXhh : ((r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy).lookup "hash_head" =
      some (v, ipTy) := by
    refine RegEnv.lookup_set_eq _ (ov := .int .u32 (BitVec.ofNat 32 hv)) ?_
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhh
  have hXo : ∀ x, x ∉ fastScratch →
      ((r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy).lookup x = s0.regs.lookup x := by
    intro x hx
    have h1 : x ≠ "hash_head" := fun e => hx (by rw [e]; decide)
    have h2 : x ≠ "bflush" := fun e => hx (by rw [e]; decide)
    rw [RegEnv.lookup_set_ne _ _ _ (Ne.symm h1), RegEnv.lookup_set_ne _ _ _ (Ne.symm h2), hr' x h1, hregs x hx]
  have hXty : ∀ (mm : Mem) (oo : OSState), ScratchTyped fastScratch s0
      { regs := (r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy, stack := [], mem := mm,
        os := oo } := by
    intro mm oo x hx
    simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, _, .undef, hXbf, by rw [hr0]; rfl⟩
    · exact ⟨_, _, .undef, hXhh, by rw [hr0]; rfl⟩
  have hcomp12 := slowBlockPostComposes_step hcomp hpreM hstep
  have hmeas12 : blockLoopMeas prog.tags
      { regs := (r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy, stack := [], mem := m12,
        os := s0.os } < n := by
    rw [← hmeas]; exact dbS2_meas_lt hs_r hXs hstep hlk hl12 hl12lt
  -- the loop re-entry at a memory `mm` with the slow precondition
  have hEnter : ∀ mm, DeflateSlowPre2 prog gEnv m0 os0 mm s0.os [.ptr stB 0, .int .i32 flB] →
      BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stB 0, .int .i32 flB] mm →
      blockLoopMeas prog.tags
        { regs := (r'.set "bflush" (.int .i32 bfv) (.int .i32)).set "hash_head" v ipTy, stack := [], mem := mm,
          os := s0.os } < n →
      (dbG4_KB K L).normal
        { regs := (dbH2_rM MI r' bfv).set "hash_head" v ipTy, stack := [], mem := mm, os := s0.os } := by
    intro mm hpre hc hlt
    rw [dbS2_kb_normal K hL' MI bfv v mm s0.os]
    refine hKN _ hlt ⟨rfl, hs0.symm, hXo, ⟨_, hXbf⟩, stB, flB, hl1, hl2, hpre, hc, rfl, hXty mm s0.os, ?_⟩
    intro sb soff dw hst hinv
    obtain ⟨⟨_, sP, fl, lv, ha, hlv, hlv0⟩, _⟩ := hpre
    obtain ⟨rfl, -⟩ := List.cons.inj ha
    subst hst
    exact ⟨slowLazyExtra_of_inv hinv, dbA2_fhb_of_inv hinv hlv (by omega)⟩
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have hfull : sn + 3 = se := hbfv.mp (fun h0 => hz (BitVec.eq_of_toInt_eq (by rw [h0]; rfl)))
    obtain ⟨hsnp, hlf⟩ := hFull hfull
    refine ⟨hFP, hsnp, hlf, fun mm hst2 hpre2 hlk2 _ => ?_, fun mm hst2 hao hsl => ?_⟩
    · refine hEnter mm (dbS2_spre2_of hpre2.1 (dbS2_extra_of_pre2 hpre2) (dbS2_m22_step hst2 hM22))
        (fun _ _ _ hh => hcomp12 _ _ _ (deflateBlockPost_of_step hFP hst2 hh)) ?_
      have := blockLoopMeas_step_le (stk := []) (stk' := []) (os3 := s0.os) (os' := s0.os) hXs hst2 hlk2
      omega
    · exact hKR _ _ _ (hcomp12 _ _ _ (deflateBlockPost_of_step hFP hst2
        (blockPost_refl_of_step (hslkX := hsl) hst2 hao (Or.inl (by decide)) (fun h => absurd h (by decide)))))
  · have hroom : sn + 3 ≠ se := fun h => (hbfv.mpr h) (by rw [hz]; rfl)
    exact hEnter m12 (dbS2_spre2_of hFP (hRoom hroom) hM22) hcomp12 hmeas12

end Zlib.Proof
