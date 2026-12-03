import SepLogic.PCM

/-!
# End-to-End C11 Data-Race Freedom (DRF) Self-Test Suite (`SepLogic.PCM.DRFTests`)

Zero-`sorry`, `leanchecker --fresh`-verified demonstrations of our C11 DRF model
and fractional PCM soundness bridge:

1. **Positive 2-Thread DRF Test (`test_two_thread_shared_read_private_write_drf`)**:
   Two concurrent C threads execute `priv = shared;`, concurrently reading the same
   shared byte by splitting `PointsToRaw` with `Frac.half + Frac.half = Frac.full`
   while each mutates its own private byte cell (`Frac.full`) → machine-checked
   `ThreadPool.DRFSafe` across all interleavings via `ThreadPool.pcm_cohort_drf_safe`.
2. **Positive N-Thread Shared Immutable Table DRF + Post-Join `free` (`test_n_thread_shared_table_drf_and_reclaim`)**:
   Arbitrary `n > 0` concurrent C threads share a read-only heap table via `scaleDiv n`,
   each mutating its own private cell → machine-checked `ThreadPool.DRFSafe` plus full
   post-join ownership reclamation enabling `m.free bShared = some m'`.
3. **Negative Same-Value Write Race (`test_same_value_write_race`)**:
   Thread 0 executes `*p = *p` (writing back the exact existing value so `m' = m`
   identically!) while Thread 1 reads `*p` → proves BOTH `m' = m` (byte-diff models
   miss it) AND `ThreadPool.HasDataRace` / `¬ ThreadPool.DRFSafe`!
4. **Negative Write-Write Race (`test_write_write_race`)**:
   Two concurrent writes to the same address → `ThreadPool.HasDataRace` & `¬ DRFSafe`.
5. **Negative Free-Read Races (`test_free_read_race`, `test_freeStack_read_race`)**:
   Both `free(p)` vs `*p` and `freeStack` scope exit vs `*p` → `ThreadPool.HasDataRace` & `¬ DRFSafe`.
6. **Negative Bit-Field RMW Race (`test_bitfield_rmw_race`)**:
   Writing one bit-field while another thread reads an adjacent bit-field sharing the
   same storage byte → `ThreadPool.HasDataRace` & `¬ DRFSafe`.
-/

namespace SepLogic.PCM.DRFTests

open Machine C99 C99.Sem C99.Proof SepLogic.PCM

/-! ## Shared Helpers for Concrete C99 Small-Step Tests -/

/-- Minimal empty C99 program (no global declarations or internal functions). -/
def emptyProg : Prog where
  tags := []
  globals := []
  globalEnv := []
  fns := fun _ => none
  fnProtos := fun _ => none
  fnStatics := fun _ => []

/-- Default pointer configuration for tests. -/
def testCfg : PointerConfig := {}

private theorem step_det_eq {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s1 s2 out : RunState}
    (hd : stepDet p cfg s1 = some (.next s2))
    (hs : Sem.Step p cfg ext s1 out) : out = s2 := by
  cases hs with
  | det h => rw [hd] at h; cases h; rfl
  | det_ub h | readUndefInt h | strLit h | localDecl h | localDecl_ub h
  | call_internal h | call_internal_ub h | call_ext h | call_ext_ub h =>
    rw [hd] at h; cases h

private theorem freeStack_nil (m : Mem) : m.freeStack [] = m := by
  cases m
  simp [Mem.freeStack]

private theorem readAt_zero (b n : Nat) : readAt b 0 n = .readRange b 0 n := by
  simp [readAt, show (0 : Int64).toInt = 0 by decide]

private theorem writeAt_zero (b n : Nat) : writeAt b 0 n = .writeRange b 0 n := by
  simp [writeAt, show (0 : Int64).toInt = 0 by decide]

private theorem mem_ext {m1 m2 : Mem} (hb : m1.blocks = m2.blocks) (hn : m1.nextBlock = m2.nextBlock) :
    m1 = m2 := by
  cases m1; cases m2; cases hb; cases hn; rfl

private theorem block_bytes_ext (blk : Block) (f : Nat → MemByte) (hf : f = blk.bytes) :
    { blk with bytes := f } = blk := by
  cases blk; cases hf; rfl

/-! ## 1 & 2. Positive C11 DRF Tests: Concurrent Shared Read + Private Write -/

/-- Real C statement `priv = shared;` executed concurrently by each worker thread. -/
def copyStmt : CStmt :=
  .expr (.assign .eq (.var "priv") (.var "shared"))

/-- Per-thread environment binding `"shared"` to shared block `bS` and `"priv"` to private block `bP`. -/
def copyEnv (bS bP : BlockId) : Env :=
  [("shared", bS, .int .u8), ("priv", bP, .int .u8)]

/-- Exact small-step control states of `priv = shared;` from entry to `.returned .void`. -/
inductive CopyCtrl (bS bP : BlockId) (os : OSState) : ThreadControl → Prop where
  | s0 : CopyCtrl bS bP os (.running (.stmt copyStmt) (copyEnv bS bP) [] os (.stop .void))
  | s1 : CopyCtrl bS bP os
      (.running (.expr (.eval .rval (.assign .eq (.var "priv") (.var "shared")) []) .discard [])
        (copyEnv bS bP) [] os (.stop .void))
  | s2 : CopyCtrl bS bP os
      (.running (.expr (.eval .lval (.var "priv") [.assignLhsF .eq (.var "shared")]) .discard [])
        (copyEnv bS bP) [] os (.stop .void))
  | s3 : CopyCtrl bS bP os
      (.running (.expr (.ret (.lval bP 0 (.int .u8)) [.assignLhsF .eq (.var "shared")]) .discard [])
        (copyEnv bS bP) [] os (.stop .void))
  | s4 : CopyCtrl bS bP os
      (.running (.expr (.eval .rval (.var "shared") [.assignRhsF .eq bP 0 (.int .u8)]) .discard [])
        (copyEnv bS bP) [] os (.stop .void))
  | s5 : CopyCtrl bS bP os
      (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8))
          [.assignRhsF .eq bP 0 (.int .u8)]) .discard [])
        (copyEnv bS bP) [] os (.stop .void))
  | s6 : CopyCtrl bS bP os
      (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8)) [])
          .discard [⟨bP, 0, 1⟩])
        (copyEnv bS bP) [] os (.stop .void))
  | s7 : CopyCtrl bS bP os (.running (.stmt .nop) (copyEnv bS bP) [] os (.stop .void))
  | done : CopyCtrl bS bP os (.returned .void os)

/-- Heaplet owning a single byte cell `(b, 0)` with metadata `bm` and fraction `q`. -/
def byteCellHeaplet (b : BlockId) (bm : BlockMeta) (q : Frac) (v : MemByte) : Heaplet :=
  Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 q [v])

private theorem compat_metaOnly_bytesSlice (b : BlockId) (bm : BlockMeta) (q : Frac) (bs : List MemByte) :
    Heaplet.Compat (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 q bs) :=
  ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ => .inl rfl⟩

private theorem byteCellHeaplet_satisfies (b : BlockId) (bm : BlockMeta) (q : Frac) (v : MemByte) :
    (BlockInfo b bm ∗ PointsToRaw b 0 q [v]) (byteCellHeaplet b bm q v) :=
  ⟨Heaplet.metaOnly b bm, Heaplet.bytesSlice b 0 q [v],
    compat_metaOnly_bytesSlice b bm q [v], rfl, rfl, rfl⟩

private theorem byteCellHeaplet_disjoint_compat {b1 b2 : BlockId} (hne : b1 ≠ b2)
    (bm1 bm2 : BlockMeta) (q1 q2 : Frac) (v1 v2 : MemByte) :
    Heaplet.Compat (byteCellHeaplet b1 bm1 q1 v1) (byteCellHeaplet b2 bm2 q2 v2) := by
  refine ⟨?_, ?_, fun _ => .inl rfl⟩
  · intro ⟨x, i⟩ qa va qb vb e1 e2
    dsimp only [byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
    split at e1
    · next h1 =>
      split at e2
      · next h2 => exact False.elim (hne (h1.1.symm.trans h2.1))
      · cases e2
    · cases e1
  · intro x m1 m2 e1 e2
    dsimp only [byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
    by_cases hx1 : x = b1
    · subst hx1
      simp only [hne, ↓reduceIte] at e2
      cases e2
    · simp only [hx1, ↓reduceIte] at e1
      cases e1

/-- Local single-thread PCM soundness for `priv = shared;` against an arbitrary opaque frame `Fr`:
the thread holds fraction `q` of `bS` (shared byte `42`) and exclusive `Frac.full` of `bP`
(private writable byte), never hits `.ub`, covers every step's `AccessFootprint`, and preserves
`Holds` across every C small step! -/
private theorem copy_thread_local_safe {ext : ExtHandler}
    {bS bP : BlockId} {bmS bmP : BlockMeta} {q : Frac} {os : OSState}
    (hSsz : 1 ≤ bmS.size) (hPsz : 1 ≤ bmP.size) (hPrw : bmP.perm = .rw)
    (hSh : Heaplet)
    (hShByte : hSh.bytes (bS, 0) = some (q, .byte 42))
    (hShMeta : hSh.blockMeta bS = some bmS)
    (t : ThreadControl) (vP : MemByte) (Fr : Heaplet) (m : Mem)
    (hCtrl : CopyCtrl bS bP os t)
    (hcSP : Heaplet.Compat hSh (byteCellHeaplet bP bmP Frac.full vP))
    (hHolds : Heaplet.Holds m (Heaplet.op hSh (byteCellHeaplet bP bmP Frac.full vP)) Fr) :
    t ≠ .ub ∧
    (Heaplet.op hSh (byteCellHeaplet bP bmP Frac.full vP)).coversFootprint
      (stepFootprint emptyProg testCfg (t.resume m)) ∧
    ∀ out, Sem.Step emptyProg testCfg ext (t.resume m) out →
      ∃ vP', CopyCtrl bS bP os (.suspend out) ∧
        Heaplet.Compat hSh (byteCellHeaplet bP bmP Frac.full vP') ∧
        Heaplet.Holds (threadMemory out m)
          (Heaplet.op hSh (byteCellHeaplet bP bmP Frac.full vP')) Fr := by
  have hcCovSh : hSh.coversFootprint (.readRange bS 0 1) := by
    refine ⟨?_, fun _ _ h => False.elim h, fun _ h => False.elim h⟩
    rintro x i ⟨rfl, hlo, hhi⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨⟨q, .byte 42, hShByte⟩, ⟨bmS, hShMeta, by omega⟩⟩
  have hcCovPr : (byteCellHeaplet bP bmP Frac.full vP).coversFootprint (.writeRange bP 0 1) :=
    Heaplet.coversFootprint_writeRange_of_blockInfo_pointsToRaw
      (byteCellHeaplet_satisfies bP bmP Frac.full vP) (by simpa using hPsz)
  cases hCtrl with
  | s0 =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    have heq := step_det_eq (s2 := _) rfl hs
    subst heq; exact ⟨vP, .s1, hcSP, hHolds⟩
  | s1 =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    have heq := step_det_eq (s2 := _) rfl hs
    subst heq; exact ⟨vP, .s2, hcSP, hHolds⟩
  | s2 =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    have heq := step_det_eq (s2 := _) rfl hs
    subst heq; exact ⟨vP, .s3, hcSP, hHolds⟩
  | s3 =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    have heq := step_det_eq (s2 := _) rfl hs
    subst heq; exact ⟨vP, .s4, hcSP, hHolds⟩
  | s4 =>
    have hfp : stepFootprint emptyProg testCfg
        ((ThreadControl.running (.expr (.eval .rval (.var "shared") [.assignRhsF .eq bP 0 (.int .u8)])
          .discard []) (copyEnv bS bP) [] os (.stop .void)).resume m) =
        .readRange bS 0 1 := by
      simp [ThreadControl.resume, stepFootprint, stepExprFootprint, copyEnv, readPlaceFp,
        CTy.isArray, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt_zero]
    refine ⟨(fun h => nomatch h), by rw [hfp]; exact Heaplet.coversFootprint_op_left hcSP hcCovSh, ?_⟩
    intro out hs
    have hHSh : Heaplet.Holds m hSh (Heaplet.op (byteCellHeaplet bP bmP Frac.full vP) Fr) :=
      hHolds.assoc_in hcSP
    obtain ⟨blkS, hblkS, _, _⟩ := hHSh.byte hShByte
    have hreadB : m.readBytes bS 0 1 = some [.byte 42] := by
      refine hHSh.readBytes (off := 0) (bs := [.byte 42]) (by decide) (by decide) ?_
      intro i hi
      have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0
      exact ⟨q, by simpa using hShByte⟩
    have halS : Mem.isAligned blkS 0 1 = true := by
      simp [Mem.isAligned, Nat.mod_one]
    have hreadV : readVal emptyProg.tags m bS 0 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 42)) := by
      unfold readVal
      simp [CTy.unqual, CTy.intKind?, hblkS, halS, IntKind.align, IntKind.bytes, IntKind.bits,
        hreadB, Mem.decodeInt, Mem.decodeInt.go]
    have hd : stepDet emptyProg testCfg
        ((ThreadControl.running (.expr (.eval .rval (.var "shared") [.assignRhsF .eq bP 0 (.int .u8)])
          .discard []) (copyEnv bS bP) [] os (.stop .void)).resume m) =
        some (.next (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8))
          [.assignRhsF .eq bP 0 (.int .u8)]) .discard []) (copyEnv bS bP) [] m os (.stop .void))) := by
      dsimp [ThreadControl.resume, stepDet, stepExprPure, copyEnv, readPlace]
      simp [CTy.unqual, ModSet.conflicts, hreadV, CTy.decay]
    have heq := step_det_eq hd hs
    subst heq
    exact ⟨vP, .s5, hcSP, hHolds⟩
  | s5 =>
    have hfp : stepFootprint emptyProg testCfg
        ((ThreadControl.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8))
          [.assignRhsF .eq bP 0 (.int .u8)]) .discard []) (copyEnv bS bP) [] os (.stop .void)).resume m) =
        .writeRange bP 0 1 := by
      simp [ThreadControl.resume, stepFootprint, stepExprFootprint, CTy.unqual,
        sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, writeAt_zero]
    refine ⟨(fun h => nomatch h), by rw [hfp]; exact Heaplet.coversFootprint_op_right hcSP hcCovPr, ?_⟩
    intro out hs
    have hHoldsRev : Heaplet.Holds m (Heaplet.op (byteCellHeaplet bP bmP Frac.full vP) hSh) Fr := by
      rw [Heaplet.op_comm hcSP.symm]; exact hHolds
    have hHP : Heaplet.Holds m (byteCellHeaplet bP bmP Frac.full vP) (Heaplet.op hSh Fr) :=
      hHoldsRev.assoc_in hcSP.symm
    have hPmeta : (byteCellHeaplet bP bmP Frac.full vP).blockMeta bP = some bmP := by
      simp [byteCellHeaplet, Heaplet.op, Heaplet.metaOnly]
    have hPfull : ∀ i < 1, ∃ old,
        (byteCellHeaplet bP bmP Frac.full vP).bytes (bP, (0 : Int64).toInt.toNat + i) =
          some (Frac.full, old) := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨vP, ?_⟩
      simp [byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
    obtain ⟨m', hwb, hHP'⟩ := hHP.writeBytes (bs := [.byte 42]) hPmeta hPrw (by decide) (by decide) hPfull
    have hUpdEq : Heaplet.updateBytes (byteCellHeaplet bP bmP Frac.full vP) bP 0 [.byte 42] =
        byteCellHeaplet bP bmP Frac.full (.byte 42) := by
      apply Heaplet.ext
      · funext ⟨x, i⟩
        dsimp only [Heaplet.updateBytes, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
        by_cases hcond : x = bP ∧ i = 0
        · simp [hcond]
        · simp [hcond]
      · rfl
      · rfl
    change Heaplet.Holds m' (Heaplet.updateBytes (byteCellHeaplet bP bmP Frac.full vP) bP 0 [.byte 42])
      (Heaplet.op hSh Fr) at hHP'
    rw [hUpdEq] at hHP'
    have hShFr_c : Heaplet.Compat hSh Fr := (Heaplet.compat_op_left hcSP.symm hHoldsRev.1).1
    obtain ⟨hHoldsOutRev, hcP'Sh⟩ := hHP'.assoc_out hShFr_c
    have hHoldsOut : Heaplet.Holds m' (Heaplet.op hSh (byteCellHeaplet bP bmP Frac.full (.byte 42))) Fr := by
      rw [Heaplet.op_comm hcP'Sh] at hHoldsOutRev
      exact hHoldsOutRev
    have hPbyte0 : (byteCellHeaplet bP bmP Frac.full vP).bytes (bP, 0) = some (Frac.full, vP) := by
      simp [byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
    obtain ⟨blkP, hblkP, _, _⟩ := hHP.byte hPbyte0
    have halP : Mem.isAligned blkP 0 1 = true := by simp [Mem.isAligned, Nat.mod_one]
    have hwrV : writeVal m bP 0 (.int .u8) (.int .u8 (BitVec.ofNat 8 42)) = some m' := by
      unfold writeVal
      simp [CTy.isConst, CTy.unqual, CTy.intKind?, hblkP, halP, IntKind.align,
        valAsInt?, IntKind.signed, Mem.encodeInt, IntKind.bytes, IntKind.bits, hwb]
    have hwrP : writePlace emptyProg.tags m bP 0 (.int .u8)
        (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8)) =
        some (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8), m') := by
      have hcast : castVal m (.int .u8) (.int .u8 (BitVec.ofNat 8 42)) =
          some (.int .u8 (BitVec.ofNat 8 42)) := rfl
      unfold writePlace
      simp only [CTy.unqual, bind, pure, Pure.pure]
      rw [hcast]
      simp [hwrV]
    have hd : stepDet emptyProg testCfg
        ((ThreadControl.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8))
          [.assignRhsF .eq bP 0 (.int .u8)]) .discard []) (copyEnv bS bP) [] os (.stop .void)).resume m) =
        some (.next (.running (.expr (.ret (.rval (.int .u8 (BitVec.ofNat 8 42)) (.int .u8)) [])
          .discard [⟨bP, 0, 1⟩]) (copyEnv bS bP) [] m' os (.stop .void))) := by
      dsimp [ThreadControl.resume, stepDet, stepExprPure]
      simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, ModSet.conflicts, assignOpToBin?, hwrP]
    have heq := step_det_eq hd hs
    subst heq
    exact ⟨.byte 42, .s6, hcP'Sh.symm, hHoldsOut⟩
  | s6 =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    have heq := step_det_eq (s2 := _) rfl hs
    subst heq; exact ⟨vP, .s7, hcSP, hHolds⟩
  | s7 =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    have heq := step_det_eq (s2 := _) rfl hs
    subst heq
    rw [freeStack_nil]
    exact ⟨vP, .done, hcSP, hHolds⟩
  | done =>
    refine ⟨(fun h => nomatch h), Heaplet.coversFootprint_empty _, fun out hs => ?_⟩
    exact False.elim (C99.Proof.step_not_returned hs)

/-- **Test 1 (Positive 2-Thread C11 DRF Test)**:
Thread 0 and Thread 1 concurrently execute `priv = shared;`, splitting the shared
byte `(bS, 0)` with `Frac.half + Frac.half = Frac.full` while each thread exclusively
mutates its own private byte `(bP0, 0)` / `(bP1, 0)` with `Frac.full`.
Machine-checked `ThreadPool.DRFSafe` across all interleavings via `ThreadPool.pcm_cohort_drf_safe`! -/
theorem test_two_thread_shared_read_private_write_drf
    (ext : ExtHandler) (m0 : Mem) (bS bP0 bP1 : BlockId)
    (bmS bmP0 bmP1 : BlockMeta) (vP0 vP1 : MemByte) (os0 os1 : OSState) (F : Heaplet)
    (hneS0 : bS ≠ bP0) (hneS1 : bS ≠ bP1) (hne01 : bP0 ≠ bP1)
    (hSsz : 1 ≤ bmS.size) (hP0sz : 1 ≤ bmP0.size) (hP1sz : 1 ≤ bmP1.size)
    (hP0rw : bmP0.perm = .rw) (hP1rw : bmP1.perm = .rw)
    (hInit : PCMSt m0
      ((BlockInfo bS bmS ∗ PointsToRaw bS 0 Frac.full [.byte 42]) ∗
       (BlockInfo bP0 bmP0 ∗ PointsToRaw bP0 0 Frac.full [vP0]) ∗
       (BlockInfo bP1 bmP1 ∗ PointsToRaw bP1 0 Frac.full [vP1])) F) :
    let bPriv : Fin 2 → BlockId := fun i => if i.val = 0 then bP0 else bP1
    let os : Fin 2 → OSState := fun i => if i.val = 0 then os0 else os1
    let start : ThreadPool (Fin 2) :=
      ⟨m0, fun i => .running (.stmt copyStmt) (copyEnv bS (bPriv i)) [] (os i) (.stop .void)⟩
    ThreadPool.DRFSafe emptyProg testCfg ext start := by
  intro bPriv os start
  let hShHalf := byteCellHeaplet bS bmS Frac.half (.byte 42)
  let hPriv0 := byteCellHeaplet bP0 bmP0 Frac.full vP0
  let hPriv1 := byteCellHeaplet bP1 bmP1 Frac.full vP1
  have hcHalfHalf : Heaplet.Compat hShHalf hShHalf := by
    refine ⟨?_, ?_, fun _ => .inl rfl⟩
    · intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
      dsimp only [hShHalf, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
      split at e1
      · next h1 =>
        split at e2
        · simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
          obtain ⟨rfl, rfl⟩ := e1
          obtain ⟨rfl, rfl⟩ := e2
          exact ⟨Frac.half_compat, rfl⟩
        · next h2 => exact absurd h1 h2
      · cases e1
    · intro x m1 m2 e1 e2
      dsimp only [hShHalf, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
      rw [e1, Option.some.injEq] at e2; exact e2
  have hopHalfHalf : Heaplet.op hShHalf hShHalf = byteCellHeaplet bS bmS Frac.full (.byte 42) := by
    apply Heaplet.ext
    · funext ⟨x, i⟩
      dsimp only [hShHalf, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
      by_cases hc : x = bS ∧ i = 0
      · simp [hc, Frac.half_add_half]
      · simp [hc]
    · funext x
      dsimp only [hShHalf, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
      by_cases hx : x = bS <;> simp [hx]
    · rfl
  obtain ⟨_, ⟨hSfull, hP01, hcFull_01, rfl, hSsat, hP0, hP1, _, rfl, hP0sat, hP1sat⟩, hHolds0⟩ := hInit
  have hS_eq : hSfull = byteCellHeaplet bS bmS Frac.full (.byte 42) := by
    obtain ⟨_, _, _, rfl, rfl, rfl⟩ := hSsat; rfl
  have hP0_eq : hP0 = hPriv0 := by
    obtain ⟨_, _, _, rfl, rfl, rfl⟩ := hP0sat; rfl
  have hP1_eq : hP1 = hPriv1 := by
    obtain ⟨_, _, _, rfl, rfl, rfl⟩ := hP1sat; rfl
  subst hS_eq; subst hP0_eq; subst hP1_eq
  let H0 : Fin 2 → Heaplet := fun i =>
    if i.val = 0 then Heaplet.op hShHalf hPriv0 else Heaplet.op hShHalf hPriv1
  have hcSh0 : Heaplet.Compat hShHalf hPriv0 :=
    byteCellHeaplet_disjoint_compat hneS0 bmS bmP0 Frac.half Frac.full (.byte 42) vP0
  have hcSh1 : Heaplet.Compat hShHalf hPriv1 :=
    byteCellHeaplet_disjoint_compat hneS1 bmS bmP1 Frac.half Frac.full (.byte 42) vP1
  have hc01 : Heaplet.Compat hPriv0 hPriv1 :=
    byteCellHeaplet_disjoint_compat hne01 bmP0 bmP1 Frac.full Frac.full vP0 vP1
  have hOfFn : List.ofFn H0 = [Heaplet.op hShHalf hPriv0, Heaplet.op hShHalf hPriv1] := by
    simp [List.ofFn_succ, H0]
  have hZip : Heaplet.BigCompat (List.ofFn H0) ∧
      Heaplet.bigOp (List.ofFn H0) =
        Heaplet.op (byteCellHeaplet bS bmS Frac.full (.byte 42)) (Heaplet.op hPriv0 hPriv1) := by
    rw [hOfFn]
    have hbcSh : Heaplet.BigCompat [hShHalf, hShHalf] :=
      ⟨by simpa [Heaplet.bigOp] using hcHalfHalf, Heaplet.compat_empty_right _, trivial⟩
    have hbcPr : Heaplet.BigCompat [hPriv0, hPriv1] :=
      ⟨by simpa [Heaplet.bigOp] using hc01, Heaplet.compat_empty_right _, trivial⟩
    have hOpSh : Heaplet.bigOp [hShHalf, hShHalf] = byteCellHeaplet bS bmS Frac.full (.byte 42) := by
      simp [Heaplet.bigOp, hopHalfHalf]
    have hOpPr : Heaplet.bigOp [hPriv0, hPriv1] = Heaplet.op hPriv0 hPriv1 := by
      simp [Heaplet.bigOp]
    have hz := Heaplet.BigCompat.zipWith_op (as := [hShHalf, hShHalf]) (bs := [hPriv0, hPriv1])
      rfl hbcSh hbcPr (by rw [hOpSh, hOpPr]; exact hcFull_01)
    simpa [List.zipWith, hOpSh, hOpPr] using hz
  let bmPriv : Fin 2 → BlockMeta := fun i => if i.val = 0 then bmP0 else bmP1
  let TInv : Fin 2 → ThreadControl → Heaplet → Prop := fun i t h =>
    ∃ vP, h = Heaplet.op hShHalf (byteCellHeaplet (bPriv i) (bmPriv i) Frac.full vP) ∧
      Heaplet.Compat hShHalf (byteCellHeaplet (bPriv i) (bmPriv i) Frac.full vP) ∧
      CopyCtrl bS (bPriv i) (os i) t
  have hShHalfByte : hShHalf.bytes (bS, 0) = some (Frac.half, .byte 42) := by
    simp [hShHalf, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
  have hShHalfMeta : hShHalf.blockMeta bS = some bmS := by
    simp [hShHalf, byteCellHeaplet, Heaplet.op, Heaplet.metaOnly]
  refine ThreadPool.pcm_cohort_drf_safe (H0 := H0) (F := F) TInv hZip.1
    (by rw [hZip.2]; exact hHolds0) ?_ ?_
  · intro i
    match i with
    | ⟨0, _⟩ => exact ⟨vP0, rfl, hcSh0, .s0⟩
    | ⟨1, _⟩ => exact ⟨vP1, rfl, hcSh1, .s0⟩
  · rintro i t h Fr m ⟨vP, rfl, hcSP, hCtrl⟩ hHolds
    have hPsz : 1 ≤ (bmPriv i).size := match i with | ⟨0, _⟩ => hP0sz | ⟨1, _⟩ => hP1sz
    have hPrw : (bmPriv i).perm = .rw := match i with | ⟨0, _⟩ => hP0rw | ⟨1, _⟩ => hP1rw
    obtain ⟨hnub, hcov, hstep⟩ :=
      copy_thread_local_safe hSsz hPsz hPrw hShHalf hShHalfByte hShHalfMeta t vP Fr m hCtrl hcSP hHolds
    refine ⟨hnub, hcov, fun out hs => ?_⟩
    obtain ⟨vP', hCtrl', hcSP', hHolds'⟩ := hstep out hs
    exact ⟨Heaplet.op hShHalf (byteCellHeaplet (bPriv i) (bmPriv i) Frac.full vP'),
      ⟨vP', rfl, hcSP', hCtrl'⟩, hHolds'⟩

/-- Heap-allocated single-byte read-only table owning `Dealloc + BlockInfo + PointsToRaw`. -/
def heapTableCell (bS : BlockId) (bmS : BlockMeta) : Heaplet :=
  Heaplet.op (Heaplet.deallocOnly bS 1 .heap) (byteCellHeaplet bS bmS Frac.full (.byte 42))

/-- **Test 2 (Positive N-Thread Shared Immutable Table DRF + Post-Join `free`)**:
For ANY `n > 0` concurrent threads sharing a heap-allocated read-only table `(bS, 0)`
with exclusive private cells `bPriv i`, proves BOTH:
1. `ThreadPool.DRFSafe` across all interleavings of all `n` threads, AND
2. Full post-join ownership reclamation enabling `finish.memory.free bS = some mFreed`! -/
theorem test_n_thread_shared_table_drf_and_reclaim
    {n : Nat} (hn : 0 < n) (ext : ExtHandler) (m0 : Mem)
    (bS : BlockId) (bmS : BlockMeta)
    (bPriv : Fin n → BlockId) (bmPriv : Fin n → BlockMeta)
    (vPriv0 : Fin n → MemByte) (os : Fin n → OSState) (F : Heaplet)
    (hSsz : bmS.size = 1)
    (hPsz : ∀ i, 1 ≤ (bmPriv i).size)
    (hPrw : ∀ i, (bmPriv i).perm = .rw)
    (hBigPriv0 : Heaplet.BigCompat (List.ofFn fun i => byteCellHeaplet (bPriv i) (bmPriv i) Frac.full (vPriv0 i)))
    (hCompatTablePriv0 : Heaplet.Compat (heapTableCell bS bmS)
      (Heaplet.bigOp (List.ofFn fun i => byteCellHeaplet (bPriv i) (bmPriv i) Frac.full (vPriv0 i))))
    (hHolds0 : Heaplet.Holds m0
      (Heaplet.op (heapTableCell bS bmS)
        (Heaplet.bigOp (List.ofFn fun i => byteCellHeaplet (bPriv i) (bmPriv i) Frac.full (vPriv0 i)))) F) :
    let start : ThreadPool (Fin n) :=
      ⟨m0, fun i => .running (.stmt copyStmt) (copyEnv bS (bPriv i)) [] (os i) (.stop .void)⟩
    ThreadPool.DRFSafe emptyProg testCfg ext start ∧
    ∀ finish, Star (ThreadPool.Step emptyProg testCfg ext) start finish →
      ∃ mFreed, finish.memory.free bS = some mFreed := by
  intro start
  have hShByte : ((heapTableCell bS bmS).scaleDiv n hn).bytes (bS, 0) =
      some (Frac.divNat Frac.full n hn, .byte 42) := by
    simp [heapTableCell, Heaplet.scaleDiv, Heaplet.op, Heaplet.deallocOnly, byteCellHeaplet,
      Heaplet.metaOnly, Heaplet.bytesSlice]
  have hShMeta : ((heapTableCell bS bmS).scaleDiv n hn).blockMeta bS = some bmS := by
    simp [heapTableCell, Heaplet.scaleDiv, Heaplet.op, Heaplet.deallocOnly, byteCellHeaplet,
      Heaplet.metaOnly]
  let RInv : Fin n → ThreadControl → Heaplet → Prop := fun i t hPriv =>
    ∃ vP, hPriv = byteCellHeaplet (bPriv i) (bmPriv i) Frac.full vP ∧ CopyCtrl bS (bPriv i) (os i) t
  have hLocalR : ∀ (i : Fin n) (t : ThreadControl) (hPriv Fr : Heaplet) (m : Mem),
      RInv i t hPriv →
      Heaplet.Compat ((heapTableCell bS bmS).scaleDiv n hn) hPriv →
      Heaplet.Holds m (Heaplet.op ((heapTableCell bS bmS).scaleDiv n hn) hPriv) Fr →
      t ≠ .ub ∧
      (Heaplet.op ((heapTableCell bS bmS).scaleDiv n hn) hPriv).coversFootprint
        (stepFootprint emptyProg testCfg (t.resume m)) ∧
      ∀ out, Sem.Step emptyProg testCfg ext (t.resume m) out →
        ∃ hPriv',
          RInv i (.suspend out) hPriv' ∧
          Heaplet.Compat ((heapTableCell bS bmS).scaleDiv n hn) hPriv' ∧
          Heaplet.Holds (threadMemory out m)
            (Heaplet.op ((heapTableCell bS bmS).scaleDiv n hn) hPriv') Fr := by
    rintro i t hPriv Fr m ⟨vP, rfl, hCtrl⟩ hcSP hHolds
    have hSszGe : 1 ≤ bmS.size := by omega
    obtain ⟨hnub, hcov, hstep⟩ :=
      copy_thread_local_safe hSszGe (hPsz i) (hPrw i)
        ((heapTableCell bS bmS).scaleDiv n hn) hShByte hShMeta t vP Fr m hCtrl hcSP hHolds
    refine ⟨hnub, hcov, fun out hs => ?_⟩
    obtain ⟨vP', hCtrl', hcSP', hHolds'⟩ := hstep out hs
    exact ⟨byteCellHeaplet (bPriv i) (bmPriv i) Frac.full vP', ⟨vP', rfl, hCtrl'⟩, hcSP', hHolds'⟩
  obtain ⟨hdrf, hReclaim⟩ := ThreadPool.pcm_shared_readonly_table_drf_safe hn
      (start := start) (hTable := heapTableCell bS bmS)
      (hPriv0 := fun i => byteCellHeaplet (bPriv i) (bmPriv i) Frac.full (vPriv0 i))
      (F := F) RInv hBigPriv0 hCompatTablePriv0 hHolds0
      (fun i => ⟨vPriv0 i, rfl, .s0⟩) hLocalR
  refine ⟨hdrf, fun finish run => ?_⟩
  obtain ⟨hPrivF, _, hcTablePrivF, hHoldsF, _⟩ := hReclaim finish run
  have hdealloc : (heapTableCell bS bmS).dealloc bS = some (1, .heap) := by
    simp [heapTableCell, Heaplet.op, Heaplet.deallocOnly]
  have hfull : ∀ o < 1, ∃ v, (heapTableCell bS bmS).bytes (bS, o) = some (Frac.full, v) := by
    intro o ho
    have ho0 : o = 0 := by omega
    subst ho0
    exact ⟨.byte 42, by simp [heapTableCell, Heaplet.op, Heaplet.deallocOnly, byteCellHeaplet,
      Heaplet.metaOnly, Heaplet.bytesSlice]⟩
  obtain ⟨mFreed, hfree, _⟩ := hHoldsF.free hcTablePrivF hdealloc hfull
  exact ⟨mFreed, hfree⟩

/-! ## 3. Negative Test: Same-Value Write Race (`*p = *p` vs `*p`) -/

/-- Concrete 4-byte writable block holding `int32` value `7`. -/
def blkWith7 : Block where
  size := 4
  align := 4
  perm := .rw
  kind := .global
  baseAddr := 0
  bytes := fun i => (Mem.encodeInt .i32 (7#32))[i]?.getD .undef
  sizeLt := by decide
  alignPos := by decide
  baseAligned := by decide

/-- Concrete single-block memory containing `int32` value `7` at `(0, 0)`. -/
def memWith7 : Mem where
  blocks := fun b => if b == 0 then some blkWith7 else none
  nextBlock := 1
  fresh := fun b hb => by
    have hne : (b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hb)
    simp [hne]

/-- **Test 3 (Negative Same-Value Write Race)**:
Thread 0 executes `*p = *p` (writing `7` back to a cell that already holds `7`),
while Thread 1 concurrently reads `*p`.
Proves BOTH:
1. Thread 0's step produces a memory `m' = memWith7` (**literally unchanged** — proving any
   byte-equality / `m' ≠ m` race detector misses this bug!), AND
2. Our footprint model catches **`ThreadPool.HasDataRace`** (and hence **`¬ ThreadPool.DRFSafe`**)! -/
theorem test_same_value_write_race (ext : ExtHandler) (os0 os1 : OSState) :
    let t0 : ThreadControl :=
      .running (.expr (.ret (.rval (.int .i32 (7#32)) (.int .i32))
        [.assignRhsF .eq 0 0 (.int .i32)]) .discard []) [] [] os0 (.stop .void)
    let t1 : ThreadControl :=
      .running (.expr (.ret (.rval (.ptr 0 0) (.ptr (.int .i32)))
        [.derefF .rval]) .discard []) [] [] os1 (.stop .void)
    let pool : ThreadPool (Fin 2) := ⟨memWith7, fun i => if i.val = 0 then t0 else t1⟩
    (∃ out, Sem.Step emptyProg testCfg ext ((pool.threads ⟨0, by decide⟩).resume pool.memory) out ∧
      threadMemory out pool.memory = pool.memory) ∧
    ThreadPool.HasDataRace emptyProg testCfg pool ∧
    ¬ ThreadPool.DRFSafe emptyProg testCfg ext pool := by
  intro t0 t1 pool
  -- Part 1: Thread 0's concrete C step writes `7` over `7`, leaving `m' = memWith7` literally unchanged!
  have hwbEq : memWith7.writeBytes 0 0 (Mem.encodeInt .i32 (7#32)) = some memWith7 := by
    unfold Mem.writeBytes
    have hblk : memWith7.blocks 0 = some blkWith7 := rfl
    have hcond : (blkWith7.perm == .rw &&
        Mem.inBounds blkWith7 0 (Mem.encodeInt .i32 (7#32)).length) = true := by
      decide
    split
    · next hnone => rw [hblk] at hnone; cases hnone
    · next blk hsome =>
      rw [hblk, Option.some.injEq] at hsome
      subst hsome
      simp only [hcond, ↓reduceIte, Option.some.injEq]
      apply mem_ext
      · funext x
        by_cases hx : x = 0
        · subst hx
          change some _ = some blkWith7
          apply congrArg some
          apply block_bytes_ext
          funext i
          have h0 : (0 : Int64).toInt.toNat = 0 := by decide
          have hlen : (Mem.encodeInt .i32 (7#32)).length = 4 := by decide
          rw [h0, hlen]
          by_cases hi : i < 4
          · simp [hi, blkWith7]
          · simp [hi]
        · have hne : (x == 0) = false := beq_false_of_ne hx
          simp [hne]
      · rfl
  have hStepSameMem : ∃ out,
      Sem.Step emptyProg testCfg ext ((pool.threads ⟨0, by decide⟩).resume pool.memory) out ∧
      threadMemory out pool.memory = pool.memory := by
    refine ⟨.running (.expr (.ret (.rval (.int .i32 (7#32)) (.int .i32)) [])
        .discard [⟨0, 0, 4⟩]) [] [] memWith7 os0 (.stop .void), .det ?_, rfl⟩
    have hwrV : writeVal memWith7 0 0 (.int .i32) (.int .i32 (7#32)) = some memWith7 := by
      unfold writeVal
      have hblk : memWith7.blocks 0 = some blkWith7 := rfl
      have hal : Mem.isAligned blkWith7 0 4 = true := by decide
      dsimp only [CTy.isConst, CTy.unqual, CTy.intKind?, IntKind.align, IntKind.bytes, IntKind.bits,
        valAsInt?, IntKind.signed]
      rw [hblk]
      simp [hal]
      exact hwbEq
    have hwrP : writePlace emptyProg.tags memWith7 0 0 (.int .i32)
        (.rval (.int .i32 (7#32)) (.int .i32)) =
        some (.rval (.int .i32 (7#32)) (.int .i32), memWith7) := by
      have hcast : castVal memWith7 (.int .i32) (.int .i32 (7#32)) = some (.int .i32 (7#32)) := rfl
      unfold writePlace
      simp only [CTy.unqual, bind, pure, Pure.pure]
      rw [hcast]
      simp [hwrV]
    have hsz : sizeofTy emptyProg.tags (.int .i32) = 4 := by
      simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    have hconf : ModSet.conflicts [] 0 0 4 = false := rfl
    dsimp [pool, t0, ThreadControl.resume, stepDet, stepExprPure]
    simp only [hsz, hconf, assignOpToBin?, Bool.not_false, guard, ite_true,
      pure, Pure.pure, Option.bind_some]
    rw [hwrP]
    rfl
  -- Part 2: `HasDataRace` fires at `(0, 0)`!
  have hRace : ThreadPool.HasDataRace emptyProg testCfg pool := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    have hf0 : stepFootprint emptyProg testCfg ((pool.threads ⟨0, by decide⟩).resume pool.memory) =
        AccessFootprint.writeRange 0 0 4 := by
      simp [pool, t0, ThreadControl.resume, stepFootprint, stepExprFootprint, CTy.unqual,
        sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, writeAt_zero]
    have hf1 : stepFootprint emptyProg testCfg ((pool.threads ⟨1, by decide⟩).resume pool.memory) =
        AccessFootprint.readRange 0 0 4 := by
      simp [pool, t1, ThreadControl.resume, stepFootprint, stepExprFootprint, readPlaceFp,
        CTy.isArray, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt_zero]
    rw [hf0, hf1]
    exact AccessFootprint.racesWith_writeRange_readRange (off := 0) (by decide) (by decide)
  exact ⟨hStepSameMem, hRace, ThreadPool.not_drf_of_hasDataRace hRace⟩

/-! ## 4. Negative Test: Write-Write Race -/

/-- **Test 4 (Negative Write-Write Race)**:
Thread 0 writes `1` to `(0, 0)` while Thread 1 concurrently writes `2` to `(0, 0)`. -/
theorem test_write_write_race (ext : ExtHandler) (m : Mem) (os0 os1 : OSState) :
    let t0 : ThreadControl :=
      .running (.expr (.ret (.rval (.int .i32 1) (.int .i32))
        [.assignRhsF .eq 0 0 (.int .i32)]) .discard []) [] [] os0 (.stop .void)
    let t1 : ThreadControl :=
      .running (.expr (.ret (.rval (.int .i32 2) (.int .i32))
        [.assignRhsF .eq 0 0 (.int .i32)]) .discard []) [] [] os1 (.stop .void)
    let pool : ThreadPool (Fin 2) := ⟨m, fun i => if i.val = 0 then t0 else t1⟩
    ThreadPool.HasDataRace emptyProg testCfg pool ∧
    ¬ ThreadPool.DRFSafe emptyProg testCfg ext pool := by
  intro t0 t1 pool
  have hRace : ThreadPool.HasDataRace emptyProg testCfg pool := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    have hf0 : stepFootprint emptyProg testCfg ((pool.threads ⟨0, by decide⟩).resume pool.memory) =
        AccessFootprint.writeRange 0 0 4 := by
      simp [pool, t0, ThreadControl.resume, stepFootprint, stepExprFootprint, CTy.unqual,
        sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, writeAt_zero]
    have hf1 : stepFootprint emptyProg testCfg ((pool.threads ⟨1, by decide⟩).resume pool.memory) =
        AccessFootprint.writeRange 0 0 4 := by
      simp [pool, t1, ThreadControl.resume, stepFootprint, stepExprFootprint, CTy.unqual,
        sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, writeAt_zero]
    rw [hf0, hf1]
    exact AccessFootprint.racesWith_writeRange_writeRange (off := 0) (by decide) (by decide)
  exact ⟨hRace, ThreadPool.not_drf_of_hasDataRace hRace⟩

/-! ## 5. Negative Tests: Concurrent `free` vs `read` & `freeStack` vs `read` -/

/-- **Test 5a (Negative Heap `free` vs `read` Race)**:
Thread 0 calls external `free((void*)ptr(0, 0))` while Thread 1 reads `*(int*)ptr(0, 0)`. -/
theorem test_free_read_race (ext : ExtHandler) (m : Mem) (os0 os1 : OSState) :
    let t0 : ThreadControl :=
      .running (.expr (.ret (.rval (.ptr 0 0) (.ptr .void))
        [.callArgF "free" (.fnPtr .void [.ptr .void] false) [] []]) .discard [])
        [] [] os0 (.stop .void)
    let t1 : ThreadControl :=
      .running (.expr (.ret (.rval (.ptr 0 0) (.ptr (.int .i32)))
        [.derefF .rval]) .discard []) [] [] os1 (.stop .void)
    let pool : ThreadPool (Fin 2) := ⟨m, fun i => if i.val = 0 then t0 else t1⟩
    ThreadPool.HasDataRace emptyProg testCfg pool ∧
    ¬ ThreadPool.DRFSafe emptyProg testCfg ext pool := by
  intro t0 t1 pool
  have hRace : ThreadPool.HasDataRace emptyProg testCfg pool := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    have hf0 : stepFootprint emptyProg testCfg ((pool.threads ⟨0, by decide⟩).resume pool.memory) =
        AccessFootprint.all := rfl
    have hf1 : stepFootprint emptyProg testCfg ((pool.threads ⟨1, by decide⟩).resume pool.memory) =
        AccessFootprint.readRange 0 0 4 := by
      simp [pool, t1, ThreadControl.resume, stepFootprint, stepExprFootprint, readPlaceFp,
        CTy.isArray, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt_zero]
    rw [hf0, hf1]
    exact .inr ⟨0, .inl ⟨trivial, .inl ⟨0, rfl, by decide, by decide⟩⟩⟩
  exact ⟨hRace, ThreadPool.not_drf_of_hasDataRace hRace⟩

/-- **Test 5b (Negative Stack `freeStack` vs `read` Race)**:
Thread 0 exits a lexical block freeing stack block `0` while Thread 1 reads block `0`. -/
theorem test_freeStack_read_race (ext : ExtHandler) (m : Mem) (os0 os1 : OSState) :
    let t0 : ThreadControl :=
      .running (.stmt .nop) [] [0] os0 (.blockEnd [] [] (.stop .void))
    let t1 : ThreadControl :=
      .running (.expr (.ret (.rval (.ptr 0 0) (.ptr (.int .i32)))
        [.derefF .rval]) .discard []) [] [] os1 (.stop .void)
    let pool : ThreadPool (Fin 2) := ⟨m, fun i => if i.val = 0 then t0 else t1⟩
    ThreadPool.HasDataRace emptyProg testCfg pool ∧
    ¬ ThreadPool.DRFSafe emptyProg testCfg ext pool := by
  intro t0 t1 pool
  have hRace : ThreadPool.HasDataRace emptyProg testCfg pool := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    have hf0 : stepFootprint emptyProg testCfg ((pool.threads ⟨0, by decide⟩).resume pool.memory) =
        (AccessFootprint.freeBlock 0).union AccessFootprint.empty := rfl
    have hf1 : stepFootprint emptyProg testCfg ((pool.threads ⟨1, by decide⟩).resume pool.memory) =
        AccessFootprint.readRange 0 0 4 := by
      simp [pool, t1, ThreadControl.resume, stepFootprint, stepExprFootprint, readPlaceFp,
        CTy.isArray, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt_zero]
    rw [hf0, hf1, AccessFootprint.racesWith_union_left]
    exact .inl (AccessFootprint.racesWith_freeBlock_readRange (by decide))
  exact ⟨hRace, ThreadPool.not_drf_of_hasDataRace hRace⟩

/-! ## 6. Negative Test: Bit-Field RMW Race on Shared Byte -/

/-- **Test 6 (Negative Bit-Field RMW Race)**:
Thread 0 writes bit-field `a : 3` at `(0, 0)` shift 0 (an RMW of byte 0), while Thread 1
reads adjacent bit-field `b : 3` at `(0, 0)` shift 3 in the same byte 0. -/
theorem test_bitfield_rmw_race (ext : ExtHandler) (m : Mem) (os0 os1 : OSState) :
    let t0 : ThreadControl :=
      .running (.expr (.ret (.rval (.int .u32 1) (.int .u32))
        [.assignRhsF .eq 0 0 (.bitField (.int .u32) 3 0)]) .discard []) [] [] os0 (.stop .void)
    let t1 : ThreadControl :=
      .running (.expr (.ret (.rval (.ptr 0 0) (.ptr (.bitField (.int .u32) 3 3)))
        [.derefF .rval]) .discard []) [] [] os1 (.stop .void)
    let pool : ThreadPool (Fin 2) := ⟨m, fun i => if i.val = 0 then t0 else t1⟩
    ThreadPool.HasDataRace emptyProg testCfg pool ∧
    ¬ ThreadPool.DRFSafe emptyProg testCfg ext pool := by
  intro t0 t1 pool
  have hRace : ThreadPool.HasDataRace emptyProg testCfg pool := by
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    have hf0 : stepFootprint emptyProg testCfg ((pool.threads ⟨0, by decide⟩).resume pool.memory) =
        (AccessFootprint.readRange 0 0 1).union (AccessFootprint.writeRange 0 0 1) := by
      simp [pool, t0, ThreadControl.resume, stepFootprint, stepExprFootprint, rwAt,
        CTy.unqual, sizeofTy, sizeofAux, readAt_zero, writeAt_zero]
    have hf1 : stepFootprint emptyProg testCfg ((pool.threads ⟨1, by decide⟩).resume pool.memory) =
        AccessFootprint.readRange 0 0 1 := by
      simp [pool, t1, ThreadControl.resume, stepFootprint, stepExprFootprint, readPlaceFp,
        CTy.isArray, CTy.unqual, sizeofTy, sizeofAux, readAt_zero]
    rw [hf0, hf1, AccessFootprint.racesWith_union_left]
    exact .inr (AccessFootprint.racesWith_writeRange_readRange (off := 0) (by decide) (by decide))
  exact ⟨hRace, ThreadPool.not_drf_of_hasDataRace hRace⟩

/-! ## 7. External Handler Footprints -/

/-- A failing external allocator may write to its caller's errno block. Another
thread reading that block conflicts even though the allocator received only a size. -/
theorem test_malloc_errno_read_race (m : Mem) (caller reader : OSState) :
    let alloc : ThreadControl :=
      .running (.expr (.ret (.rval (.int .u64 16) (.int .u64))
        [.callArgF "malloc" (.fnPtr (.ptr .void) [.int .u64] false) [] []]) .discard [])
        [] [] caller (.stop .void)
    let readErrno : ThreadControl :=
      .running (.expr (.ret (.rval (.ptr caller.errnoBlk 0) (.ptr (.int .i32)))
        [.derefF .rval]) .discard []) [] [] reader (.stop .void)
    let pool : ThreadPool Bool := ⟨m, fun i => if i then readErrno else alloc⟩
    ThreadPool.HasDataRace emptyProg testCfg pool := by
  intro alloc readErrno pool
  refine ⟨false, true, by decide, .inl ⟨caller.errnoBlk, 0, .inl ⟨trivial, .inl ?_⟩⟩⟩
  simp [pool, readErrno, ThreadControl.resume, stepFootprint, stepExprFootprint, readPlaceFp,
    CTy.isArray, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt_zero,
    AccessFootprint.readRange]

/-- A custom zero-argument handler can access storage absent from its argument list. -/
theorem test_external_no_args (m : Mem) (os : OSState) (sym : String) (b : BlockId) (i : Nat) :
    let fp := stepFootprint emptyProg testCfg (.running
      (.expr (.ret (.rval (.fnPtr sym) (.fnPtr .void [] false)) [.callFnF []])
        .discard []) [] [] m os (.stop .void))
    fp.reads b i ∧ fp.writes b i ∧ fp.frees b := ⟨trivial, trivial, trivial⟩

end SepLogic.PCM.DRFTests
