import Zlib.Proof.Deflate.Blocks.Slow.PrevLoop3

/-!
# `deflate_slow`: the prev-match arm's final `if (bflush) FLUSH_BLOCK(s, 0)` narrowed
(`Zlib.Proof.DeflateBlocksSlowQ1Fl`)

`dbH2_PrevFlushVCS` (hFl) from `dbQ1_PrevFlushObl`: the statement-level VC of
`if (bflush) FLUSH_BLOCK(s, 0)` is discharged (`flushBlock_vc`), leaving at the arm's exit memory `m12`
the `FLUSH_BLOCK` obligations (`FlushBlockObl`, when `bflush ≠ 0`) and the fall-through continuation
(when `bflush = 0`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

theorem dbQ1_flushIf_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    dbH2_flushIf prog gEnv m0 os0 insInv insMeas = .ifStmt (.var "bflush") (flushBlockAnn 0) none := rfl

/-- Narrowed hFl: at the arm exit (`m12`, registers `s1.regs`), the `FLUSH_BLOCK(s, 0)` obligations when
`bflush ≠ 0`, and the fall-through when `bflush = 0`. -/
def dbQ1_PrevFlushObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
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
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
    Sem.readVal prog.tags s1.mem stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 c1)) →
    BlkMut s1.mem m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4) →
    Sem.readVal prog.tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) →
    BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) →
    BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4) →
    Sem.readVal prog.tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)) →
    (bfv ≠ 0 → FlushBlockObl prog gEnv m0 os0 (dbG4_KB K L) s1.regs m12 s1.os stBid 0) ∧
    (bfv = 0 → (dbG4_KB K L).normal { regs := s1.regs, stack := [], mem := m12, os := s1.os })

theorem dbQ1_prevFlush_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hO : dbQ1_PrevFlushObl prog gEnv m0 os0) :
    dbH2_PrevFlushVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9 hex
    hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  obtain ⟨hO1, hO0⟩ := hO K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf
    oldL oldD MI m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9
    hrd9 hex hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  obtain ⟨_, _, _, _, ⟨vbf, hbf⟩, _⟩ := hFa
  obtain ⟨hstk1, _, _, hreg1, _⟩ := hex
  have hbfM : (dbH2_rM MI r' bfv).lookup "bflush" = some (.int .i32 bfv, .int .i32) := by
    unfold dbH2_rM
    refine RegEnv.lookup_set_eq _ (ov := vbf) (oty := .int .i32) ?_
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbf
  have hbf1 : s1.regs.lookup "bflush" = some (.int .i32 bfv, .int .i32) := (hreg1 "bflush" (by decide)).trans hbfM
  obtain ⟨r1, stk1, mm1, os1⟩ := s1
  dsimp only at hstk1 hbf1 hO1 hO0 ⊢
  subst hstk1
  rw [vcStmtListGen_singleton_mk, dbQ1_flushIf_shape, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk, hbf1, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  refine ⟨fun hz => flushBlock_vc h (hO1 hz), fun hz => ?_⟩
  exact hO0 (Classical.not_not.mp hz)


/-- Narrowed hFl, state level: the `FLUSH_BLOCK(s, 0)` callee obligations are discharged by
`flushBlockObl_of_fastPre`; what remains is the fast-form block precondition at `m12` (the arm has just
set `match_available = 0`), `sym_next > 0`, the loop-extra `dbA2_LF`, and the continuations. -/
def dbQ1_PrevFlushObl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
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
    dbH2_LoopExit prog (SymState.mk (dbH2_rM MI r' bfv) [] m9 os) s1 →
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

theorem dbQ1_prevFlushObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hO : dbQ1_PrevFlushObl2 prog gEnv m0 os0) :
    dbQ1_PrevFlushObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9 hrd9 hex
    hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  obtain ⟨hO1, hO0⟩ := hO K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf
    oldL oldD MI m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbfv hbm8 hrd8 hbm9
    hrd9 hex hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  refine ⟨fun hz => ?_, hO0⟩
  obtain ⟨hp, ⟨sn', hsn', hsn0⟩, hlf, hN, hR⟩ := hO1 hz
  obtain ⟨hl1, _, hr0, _, _, hmid, _, _, _, _, _, _, _, hr', _⟩ := hctx
  obtain ⟨_, _, _, hreg1, _⟩ := hex
  have hs1 : s1.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := by
    rw [hreg1 _ (by decide)]; unfold dbH2_rM; rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact (hr' _ (by decide)).trans ((hmid.2.2.1 _ (by decide)).trans hl1)
  have hnone : ∀ x, x ∈ (["_tr_flush_block", "flush_pending", "need_more", "finish_started"] : List String) →
      s1.regs.lookup x = none := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
    · rw [hreg1 _ (by decide)]; unfold dbH2_rM; rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
      simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [hr' _ (by decide), hmid.2.2.1 _ (by decide), hr0]; rfl
  exact flushBlockObl_of_fastPre h hs1 (hnone _ (by simp)) (hnone _ (by simp)) (hnone _ (by simp))
    (hnone _ (by simp)) (Or.inl rfl) hp hsn' hsn0 hlf hN (fun m3 a b _ e => hR m3 a b e)
    (fun _ _ _ hl => absurd hl (by decide)) (fun _ _ _ hl => absurd hl (by decide))

end Zlib.Proof
