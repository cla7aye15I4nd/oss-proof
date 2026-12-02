import SepLogic.PCM

/-!
# Phase 2 Comprehensive Automated Verifier Self-Tests (`SepLogic.PCM.Phase2Tests`)

End-to-end zero-`sorry` test suite exercising all Phase 2 deliverables and verified by both
`lake build --wfail` and `lake env leanchecker --fresh`:

1. **`WP` + `WPTermSep` + Direct Adequacy** (`Safe`, `TerminatesSafely`, concrete postcondition,
   and `C99.Spec.FramePreserved` without `withObserver`).
2. **First-Class `FnPtr` Indirect Call** through a runtime callback variable (`WP.deref_fnPtr`,
   `WP.call_indirect`, `WP.call_indirect_zero`, persistent `Duplicable` sharing, and Löb induction
   via `pcm_table_valid`).
3. **`goto cleanup;` Error Ladder** via `WP.goto_stmt` / `WP.goto_stmt_pcm` + `WP.with_label_spec`,
   automatically unwinding block-scoped stack locals (`StackOwned`) and preserving caller resources.
4. **Auto-Framed Loops (`WP.while_framed`, `WPTermSep.while_framed`)** keeping an untouched sibling
   field of the SAME struct block completely outside the loop invariant, plus structured branch-join
   (`WP.if_join`, `WP.if_branch_join`).
5. **Multi-Byte Bit-Fields (`BitFieldAt`) & `derive_c_layout`** on a concrete `TypeEnv` struct
   containing a nested struct with embedded array (`s->sub.arr[2]`), multi-byte bit-fields
   spanning 2–3 bytes (both `sh = 0` read/write and `sh = 4` shifted read/write preserving both
   lower and upper sibling bit-fields), and a union (`s->u.freq` ↔ `s->u.code`), exercising
   `pcm_unfold_struct` and `pcm_focus_field`.
6. **Inductive Representation Predicates (`Predicates.lean`)**:
   - `BigSep` permutation (`qsort`-style swap via `bigSep_perm`, `bigSep_focus_pair_wand`, `bigSep_swap`),
   - `LSeg` / `LList` transitivity (`lseg_append`), `llist_push`, `llist_pop`, `llist_focus_head_wand`,
   - `DynVec` push (`PCMSt.dynVec_push_in_cap`), focus (`dynVec_focus_elem_wand`), `realloc` growth
     (`PCMSt.dynVec_realloc_grow`), pop (`dynVec_pop`), and free (`PCMSt.dynVec_free`),
   - `RingBuf` contiguous → wrapped wrap-around push (`PCMSt.ringBuf_push`), modulo-indexed
     element borrow (`ringBuf_focus_wand`), and wrapped → contiguous unwrap pop (`PCMSt.ringBuf_pop`).
-/

namespace SepLogic.PCM.Phase2Tests

open Machine C99 C99.Sem C99.Proof C99.Logic SepLogic.PCM

private def emptyExt : ExtHandler := fun _ _ _ _ _ => False

private theorem emptyExt_oob : ExtOOBPreserved emptyExt :=
  fun _ _ _ _ _ _ _ h => False.elim h

private def testCfg : PointerConfig := {}

private def emptyProg : Prog where
  tags := []
  globals := []
  globalEnv := []
  fns := fun _ => none
  fnProtos := fun _ => none
  fnStatics := fun _ => []

/-! ### Small Reusable Pure-Step Helpers for Concrete `u32` Variables -/

private theorem castVal_u32 (m : Mem) (v : BitVec 32) :
    castVal m (.int .u32) (.int .u32 v) = some (.int .u32 v) := by
  unfold castVal
  simp only [CTy.unqual, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, CTy.intKind?,
    IntKind.signed, IntKind.bits, ofIntCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

private theorem castVal_i32 (m : Mem) (v : BitVec 32) :
    castVal m (.int .i32) (.int .i32 v) = some (.int .i32 v) := by
  unfold castVal
  simp only [CTy.unqual, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, CTy.intKind?,
    IntKind.signed, IntKind.bits, ofIntCast, BitVec.ofInt_toInt]

private theorem stepExprPure_write_u32 {m m' : Mem} {b : BlockId} {v : BitVec 32}
    {env : Env} {fs : List ExprFrame}
    (hwr : Sem.writeVal m b 0 (.int .u32) (.int .u32 v) = some m') :
    stepExprPure emptyProg testCfg env m []
        (.ret (.rval (.int .u32 v) (.int .u32)) (.assignRhsF .eq b 0 (.int .u32) :: fs)) =
      some (.ret (.rval (.int .u32 v) (.int .u32)) fs, m', [⟨b, 0, sizeofTy [] (.int .u32)⟩]) := by
  unfold stepExprPure
  simp only [emptyProg, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true,
    assignOpToBin?, writePlace, CTy.unqual, castVal_u32, hwr, bind, Option.bind, pure]

private theorem stepExprPure_read_var_u32 {m : Mem} {b : BlockId} {v : BitVec 32}
    {fs : List ExprFrame}
    (hrd : Sem.readVal [] m b 0 (.int .u32) = some (.int .u32 v)) :
    stepExprPure emptyProg testCfg [("x", (b, .int .u32))] m []
        (.eval .rval (.var "x") fs) =
      some (.ret (.rval (.int .u32 v) (.int .u32)) fs, m, []) := by
  unfold stepExprPure
  simp only [List.lookup, BEq.beq, decide_true, emptyProg, readPlace,
    ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, CTy.unqual, CTy.decay,
    hrd, Option.map_some, bind, Option.bind]

private theorem stepDet_return_u32_blockEnd {m : Mem} {os : OSState} {b : BlockId} {v : BitVec 32} :
    stepDet emptyProg testCfg
      (.running (.expr (.ret (.rval (.int .u32 v) (.int .u32)) []) .returnVal [])
        [("x", (b, .int .u32))] [] m os
        (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32)))) =
      some (.next (.returned (.int .u32 v) m os)) := by
  unfold stepDet
  simp only [Cont.topRetTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
    Option.bind_some, castVal_u32, unwindReturn, freeStack_nil, Option.map_some]

/-! ## Test 1: `WP` + `WPTermSep` + Direct Adequacy (`Safe`, `TerminatesSafely`, `FramePreserved`) -/

/-- Direct adequacy without `withObserver`: executes `x = 42u; return x;` mutating field `0` of
block `b` while sibling field `4` of the SAME block stays untouched, proving `TerminatesSafely`,
`Safe`, concrete return value `42`, PCM postcondition, AND `C99.Spec.FramePreserved m0 m' (· = b)`! -/
theorem test_wp_term_and_adequacy_frame
    {m0 : Mem} {os0 : OSState} {b : BlockId} {bm : BlockMeta} {v0 vSib : BitVec 32}
    (hrw : bm.perm = .rw)
    (hpre : PCMSt m0
      (BlockInfo b bm ∗
        PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 v0) ∗
        PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib))
      (frameOutsidePCM m0 (· = b))) :
    let s0 : RunState :=
      .running (.stmt (.block [
        .expr (.assign .eq (.var "x") (.lit 42 .u32)),
        .returnStmt (some (.var "x"))
      ])) [("x", (b, .int .u32))] [] m0 os0 (.stop (.int .u32))
    let postP : Val → PProp := fun rv =>
      ⌜rv = .int .u32 (BitVec.ofNat 32 42)⌝ ∗
      BlockInfo b bm ∗
      PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 42)) ∗
      PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib)
    C99.Sem.TerminatesSafely emptyProg testCfg emptyExt s0 ∧
    C99.Sem.Safe emptyProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step emptyProg testCfg emptyExt) s0 (.returned rv m' os') →
      rv = .int .u32 (BitVec.ofNat 32 42) ∧
      PCMSt m' (postP rv) (frameOutsidePCM m0 (· = b)) ∧
      C99.Spec.FramePreserved m0 m' (· = b) := by
  intro s0 postP
  have h42 : encodeTyped? (.int .u32) (.int .u32 (BitVec.ofNat 32 42)) =
      some (Mem.encodeInt .u32 (BitVec.ofNat 32 42)) := encodeTyped?_int .u32 _
  obtain ⟨m1, hwr, hs1⟩ := PCMSt.writeVal hpre hrw rfl h42
  have hm1Out : ∀ x, x ≠ b → m1.blocks x = m0.blocks x := by
    obtain ⟨bs, hwb⟩ := writeVal_writeBytes hwr
    exact fun x hne => writeBytes_blocks_ne hwb hne
  have hw : WPTermSep emptyProg testCfg emptyExt s0
      (fun rv m' os' =>
        PCMSt m' (postP rv) (frameOutsidePCM m0 (· = b)) ∧
        rv = .int .u32 (BitVec.ofNat 32 42) ∧ m' = m1) := by
    refine WPTermSep.of_det rfl ?_
    refine WPTermSep.of_det rfl ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine WPTermSep.of_exprPure (stepExprPure_write_u32 hwr) ?_
    refine WPTermSep.of_det rfl ?_
    refine WPTermSep.of_det rfl ?_
    refine WPTermSep.of_det rfl ?_
    have hs1R : PCMSt m1
        (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 42)) ∗
          (BlockInfo b bm ∗ PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib)))
        (frameOutsidePCM m0 (· = b)) := hs1.conseq (by pcm_cancel)
    have hrd : Sem.readVal [] m1 b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 42)) :=
      PCMSt.readVal hs1R
    refine WPTermSep.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
    refine WPTermSep.of_det (stepDet_return_u32_blockEnd (b := b)) ?_
    exact WPTermSep.ret ⟨hs1.conseq (psep_pure_intro_left rfl (Entails.refl _)), rfl, rfl⟩
  have hnew : ∀ rv m' os', Star (Step emptyProg testCfg emptyExt) s0 (.returned rv m' os') →
      ∀ x blk, m0.blocks x = none → m'.blocks x = some blk → ¬ (x = b) →
        blk.kind = .global ∧ blk.perm = .ro := by
    intro rv m' os' hstar x blk hnone hsome hne
    have hmEq : m' = m1 := ((WPTermSep.adequacy hw).2 rv m' os' hstar).2.2
    subst hmEq
    rw [hm1Out x hne, hnone] at hsome
    cases hsome
  obtain ⟨hterm, hframeAll⟩ :=
    WPTermSep.adequacy_frame (s0 := s0) (m0 := m0) (allowed := (· = b))
      rfl emptyExt_oob hnew hw
  have hsafe : C99.Sem.Safe emptyProg testCfg emptyExt s0 :=
    (WP.adequacy (fun n => hw.to_WP n)).1
  refine ⟨hterm, hsafe, fun rv m' os' hstar => ?_⟩
  obtain ⟨hPCM, ⟨hrv, _⟩, hfp⟩ := hframeAll rv m' os' hstar
  exact ⟨hrv, hPCM, hfp⟩

/-! ## Test 2: First-Class `FnPtr` Indirect Call through a Callback Variable -/

private def cbRetVal : BitVec 32 := BitVec.ofNat 32 7

private def cbFnDef : FnDef where
  retTy := .int .u32
  name := "get_seven"
  params := []
  body := .returnStmt (some (.lit 7 .u32))

private def cbProg : Prog where
  tags := []
  globals := []
  globalEnv := []
  fns := fun name => if name == "get_seven" then some cbFnDef else none
  fnProtos := fun _ => none
  fnStatics := fun _ => []

private def cbSpec : PCMFnSpec where
  paramTys := []
  retTy := .int .u32
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜rv = .int .u32 cbRetVal⌝

private def cbTable : PCMSpecTable :=
  PCMSpecTable.ofList [("get_seven", cbSpec)]

/-- Prove `cbTable` valid at ALL step indices via Löb induction `pcm_table_valid`. -/
private theorem cbTable_valid : ∀ n, PCMTableValid cbProg testCfg emptyExt cbTable n := by
  refine pcm_table_valid ?_
  intro f S hf
  unfold cbTable PCMSpecTable.ofList at hf
  simp only [List.lookup] at hf
  by_cases hnm : f == "get_seven"
  · have hfeq : f = "get_seven" := by simpa using hnm
    subst hfeq
    simp only [BEq.beq, decide_true, Option.some.injEq] at hf
    subst hf
    right
    refine ⟨cbFnDef, rfl, ⟨rfl, rfl, rfl⟩, fun n _ => ?_⟩
    intro args argVals g F m os env blks fs ctx k Φ _ hpre _ hk
    refine ⟨⟨[], [], m, rfl⟩, fun base callEnv callBlks m1 hpush => ?_⟩
    simp only [cbFnDef, List.length_nil, List.take_zero, List.zip_nil_left,
      pushCallParams, cbProg, List.append_nil, Option.some.injEq, Prod.mk.injEq] at hpush
    obtain ⟨rfl, rfl, rfl⟩ := hpush
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    have hdetRet : stepDet cbProg testCfg
        (.running (.expr (.ret (.rval (.int .u32 cbRetVal) (.int .u32)) []) .returnVal [])
          [] [] m os (.callFrame env blks (.int .u32) cbFnDef.body fs ctx k)) =
        some (.next (.running (.expr (.ret (.rval (.int .u32 cbRetVal) (.int .u32)) fs)
          ctx []) env blks m os k)) := by
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some, castVal_u32, unwindReturn, freeStack_nil, Option.map_some]
    refine WP.of_det hdetRet ?_
    exact hk (.int .u32 cbRetVal) m os (hpre.conseq (ppure_intro rfl)) trivial
  · simp [hnm] at hf

/-- First-class `FnPtr` indirect call test: a runtime callback pointer stored in local variable
`fp` (holding `.fnPtr "get_seven"` witnessed by persistent `FnPtr`) is dereferenced and invoked
via `(*fp)()`, exercising `duplicable_dup`, `WP.deref_fnPtr`, `WP.call_indirect_zero`, and direct
`WP.adequacy` while framing an untouched caller resource `R`! -/
theorem test_fnPtr_indirect_call
    {m0 : Mem} {os0 : OSState} {bFp : BlockId} {vFp : Val} {R : PProp} {F : Heaplet}
    (hpre : ∀ n, PCMSt m0
      (FnPtr cbProg testCfg emptyExt n vFp cbSpec ∗
        PointsTo [] bFp 0 Frac.full (.fnPtr (.int .u32) [] false) vFp ∗ R) F) :
    let fnTy : CTy := .fnPtr (.int .u32) [] false
    let s0 : RunState :=
      .running (.stmt (.returnStmt (some (.call (.deref (.var "fp")) []))))
        [("fp", (bFp, fnTy))] [] m0 os0 (.stop (.int .u32))
    C99.Sem.Safe cbProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step cbProg testCfg emptyExt) s0 (.returned rv m' os') →
      rv = .int .u32 cbRetVal ∧
      PCMSt m' (PointsTo [] bFp 0 Frac.full fnTy vFp ∗ R) F := by
  intro fnTy s0
  refine WP.adequacy (Φ := fun rv m' os' =>
    rv = .int .u32 cbRetVal ∧ PCMSt m' (PointsTo [] bFp 0 Frac.full fnTy vFp ∗ R) F) ?_
  intro n
  have hs0 := hpre n
  have hs0R : PCMSt m0
      (PointsTo [] bFp 0 Frac.full fnTy vFp ∗ (FnPtr cbProg testCfg emptyExt n vFp cbSpec ∗ R)) F :=
    hs0.conseq (by pcm_cancel)
  have hreadFp : Sem.readVal [] m0 bFp 0 fnTy = some vFp := PCMSt.readVal hs0R
  refine WP.of_det rfl ?_
  refine WP.of_exprPure rfl ?_
  refine WP.of_exprPure rfl ?_
  have hpureVar : stepExprPure cbProg testCfg [("fp", (bFp, fnTy))] m0 []
      (.eval .rval (.var "fp") [.derefF .rval, .callFnF []]) =
      some (.ret (.rval vFp fnTy) [.derefF .rval, .callFnF []], m0, []) := by
    unfold stepExprPure
    simp only [List.lookup, BEq.beq, decide_true, cbProg, readPlace,
      ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, CTy.unqual, CTy.decay, fnTy,
      hreadFp, Option.map_some, bind, Option.bind]
  refine WP.of_exprPure hpureVar ?_
  -- Dereference function pointer via `WP.deref_fnPtr`!
  refine WP.deref_fnPtr hs0 rfl ?_
  intro sym hsym
  subst hsym
  -- Demonstrate persistent `Duplicable` sharing of `FnPtr` before indirect call
  have hsDup : PCMSt m0
      (FnPtr cbProg testCfg emptyExt n (.fnPtr sym) cbSpec ∗ pemp ∗
        (FnPtr cbProg testCfg emptyExt n (.fnPtr sym) cbSpec ∗
          PointsTo [] bFp 0 Frac.full fnTy (.fnPtr sym) ∗ R)) F :=
    hs0.conseq (by pcm_cancel)
  -- Indirect call `(*fp)()` via `WP.call_indirect_zero`!
  refine WP.call_indirect_zero () rfl rfl hsDup trivial ?_
  intro rv m' os' hsPost _
  have hsEq : PCMSt m' (⌜rv = .int .u32 cbRetVal⌝ ∗
      (PointsTo [] bFp 0 Frac.full fnTy (.fnPtr sym) ∗ R)) F := by
    refine hsPost.conseq ?_
    have hdrop1 : FnPtr cbProg testCfg emptyExt n (.fnPtr sym) cbSpec ⊢ pemp :=
      fun _ h => h.2
    calc FnPtr cbProg testCfg emptyExt n (.fnPtr sym) cbSpec ∗
          ⌜rv = .int .u32 cbRetVal⌝ ∗
          FnPtr cbProg testCfg emptyExt n (.fnPtr sym) cbSpec ∗
          PointsTo [] bFp 0 Frac.full fnTy (.fnPtr sym) ∗ R
        ⊢ pemp ∗ ⌜rv = .int .u32 cbRetVal⌝ ∗ pemp ∗
          PointsTo [] bFp 0 Frac.full fnTy (.fnPtr sym) ∗ R :=
          psep_mono hdrop1 (psep_mono_right (psep_mono_left hdrop1))
      _ ⊢ ⌜rv = .int .u32 cbRetVal⌝ ∗ (PointsTo [] bFp 0 Frac.full fnTy (.fnPtr sym) ∗ R) := by
          pcm_cancel
  obtain ⟨_, ⟨_, hRest, _, rfl, ⟨hrv, rfl⟩, hRestVal⟩, hH⟩ := hsEq
  rw [Heaplet.op_empty_left] at hH
  subst hrv
  have hdetStop : stepDet cbProg testCfg
      (.running (.expr (.ret (.rval (.int .u32 cbRetVal) (.int .u32)) []) .returnVal [])
        [("fp", (bFp, fnTy))] [] m' os' (.stop (.int .u32))) =
      some (.next (.returned (.int .u32 cbRetVal) m' os')) := by
    unfold stepDet
    simp only [Cont.topRetTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
      Option.bind_some, castVal_u32, unwindReturn, freeStack_nil, Option.map_some]
  exact WP.of_det hdetStop (WP.ret ⟨rfl, hRest, hRestVal, hH⟩)

/-- Instantiate `test_fnPtr_indirect_call` with concrete `cbTable_valid` and `FnPtr.of_table`! -/
theorem test_fnPtr_from_table_adequacy
    {m0 : Mem} {os0 : OSState} {bFp : BlockId} {R : PProp} {F : Heaplet}
    (hpre : PCMSt m0
      (PointsTo [] bFp 0 Frac.full (.fnPtr (.int .u32) [] false) (.fnPtr "get_seven") ∗ R) F) :
    let fnTy : CTy := .fnPtr (.int .u32) [] false
    let s0 : RunState :=
      .running (.stmt (.returnStmt (some (.call (.deref (.var "fp")) []))))
        [("fp", (bFp, fnTy))] [] m0 os0 (.stop (.int .u32))
    C99.Sem.Safe cbProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step cbProg testCfg emptyExt) s0 (.returned rv m' os') →
      rv = .int .u32 cbRetVal ∧
      PCMSt m' (PointsTo [] bFp 0 Frac.full fnTy (.fnPtr "get_seven") ∗ R) F := by
  refine test_fnPtr_indirect_call fun n => hpre.conseq ?_
  have hfp : pemp ⊢ FnPtr cbProg testCfg emptyExt n (.fnPtr "get_seven") cbSpec :=
    FnPtr.of_table (cbTable_valid n) rfl
  exact (psep_emp_left _).mpr.trans (psep_mono_left hfp)

/-! ## Test 3: `goto cleanup;` Error Ladder (`WP.goto_stmt_pcm` + `WP.with_label_spec`) -/

/-- `goto cleanup;` ladder unwinding an inner block-scoped stack allocation `bTmp` (`StackOwned [bTmp]`)
and jumping straight to `cleanup: return -1;` while preserving outer caller resource `R`! -/
theorem test_goto_cleanup_ladder
    {m0 : Mem} {os0 : OSState} {bTmp : BlockId} {szTmp : Nat} {R : PProp} {F : Heaplet}
    (hpre : PCMSt m0 (Dealloc bTmp szTmp .stack ∗ Uninit bTmp 0 szTmp ∗ R) F) :
    let cleanupStmt : CStmt := .labelStmt "cleanup" (.returnStmt (some (.lit (-1) .i32)))
    let k0 : Cont := .blockEnd [] [] (.stmts [cleanupStmt] (.stop (.int .i32)))
    let s0 : RunState := .running (.stmt (.gotoStmt "cleanup")) [] [bTmp] m0 os0 k0
    C99.Sem.Safe emptyProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step emptyProg testCfg emptyExt) s0 (.returned rv m' os') →
      rv = .int .i32 (BitVec.ofInt 32 (-1)) ∧ PCMSt m' R F := by
  intro cleanupStmt k0 s0
  refine WP.adequacy (Φ := fun rv m' os' =>
    rv = .int .i32 (BitVec.ofInt 32 (-1)) ∧ PCMSt m' R F) ?_
  intro n
  refine WP.with_label_spec (fun _ : Unit => R)
    (s_lbl := .returnStmt (some (.lit (-1) .i32)))
    (e_lbl := []) (b_lbl := []) (k_lbl := .stop (.int .i32)) (F := F) ?_ ?_
  · intro _ m1 os1 hsR
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    have hdetRet : stepDet emptyProg testCfg
        (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) [])
          .returnVal []) [] [] m1 os1 (.stop (.int .i32))) =
        some (.next (.returned (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1)) := by
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some, castVal_i32, unwindReturn, freeStack_nil, Option.map_some]
    exact WP.of_det hdetRet (WP.ret ⟨rfl, hsR⟩)
  · intro hCleanup
    have hsStack : PCMSt m0 (StackOwned [bTmp] ∗ R) F := by
      refine hpre.conseq ?_
      simp only [StackOwned_cons, StackOwned_nil]
      have h1 : Dealloc bTmp szTmp .stack ∗ Uninit bTmp 0 szTmp ⊢
          pexists fun sz => Dealloc bTmp sz .stack ∗ Uninit bTmp 0 sz :=
        pexists_intro szTmp (Entails.refl _)
      calc Dealloc bTmp szTmp .stack ∗ Uninit bTmp 0 szTmp ∗ R
          ⊢ (Dealloc bTmp szTmp .stack ∗ Uninit bTmp 0 szTmp) ∗ R := (psep_assoc _ _ _).mpr
        _ ⊢ (pexists fun sz => Dealloc bTmp sz .stack ∗ Uninit bTmp 0 sz) ∗ R := psep_mono_left h1
        _ ⊢ ((pexists fun sz => Dealloc bTmp sz .stack ∗ Uninit bTmp 0 sz) ∗ pemp) ∗ R :=
            psep_mono_left (psep_emp_right _).mpr
    refine WP.goto_stmt_pcm (lbl := "cleanup") (hinfo := rfl) hsStack ?_
    intro m1 hsR1
    exact hCleanup () m1 os0 hsR1

/-! ## Test 4: Auto-Framed `while` Loop (`WPTermSep.while_framed`) & `WP.if_join` -/

private theorem applyBinary_sub_u32 (m : Mem) {k : Nat} (hk : k + 1 < 2 ^ 32) :
    applyBinary testCfg [] m .sub
      (.int .u32 (BitVec.ofNat 32 (k + 1))) (.int .u32)
      (.int .u32 (BitVec.ofNat 32 1)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 k), .int .u32) := by
  have hua : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl
  unfold applyBinary evalIntBinary
  simp only [CTy.unqual, CTy.isPtr, Bool.false_eq_true, ↓reduceIte, valAsInt?,
    hua, IntKind.signed, IntKind.bits, ofIntExact, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, show (1 : Nat) % 2 ^ 32 = 1 by decide,
    Bool.false_or, bind, Option.bind, pure]
  have hsub : ((k + 1 : Nat) : Int) - ((1 : Nat) : Int) = (k : Int) := by omega
  rw [show (IntKind.u32.usualArith IntKind.u32) = .u32 from rfl]
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, show (1 : Nat) % 2 ^ 32 = 1 by decide]
  rw [hsub, BitVec.ofInt_natCast]

/-- Helper executing one step of `x = x - 1u;` when `x` holds `k + 1` (`k + 1 < 2 ^ 32`). -/
private theorem dec_step_term {b : BlockId} {bm : BlockMeta} {k : Nat}
    {m : Mem} {os : OSState} {kCont : Cont} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hrw : bm.perm = .rw) (hk : k + 1 < 2 ^ 32)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 (k + 1)))) F)
    (hnext : ∀ m', PCMSt m' (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 k))) F →
      WPTermSep emptyProg testCfg emptyExt
        (.running (.stmt .nop) [("x", (b, .int .u32))] [] m' os kCont) Φ) :
    WPTermSep emptyProg testCfg emptyExt
      (.running (.stmt (.expr (.assign .eq (.var "x") (.binary .sub (.var "x") (.lit 1 .u32)))))
        [("x", (b, .int .u32))] [] m os kCont) Φ := by
  have hsR : PCMSt m
      (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 (k + 1))) ∗ BlockInfo b bm) F :=
    hs.conseq (by pcm_cancel)
  have hrd : Sem.readVal [] m b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (k + 1))) :=
    PCMSt.readVal hsR
  have hsW : PCMSt m
      (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 (k + 1))) ∗ pemp) F :=
    hs.conseq (psep_mono_right (psep_emp_right _).mpr)
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal hsW hrw rfl (encodeTyped?_int .u32 (BitVec.ofNat 32 k))
  refine WPTermSep.of_det rfl ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine WPTermSep.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine WPTermSep.of_exprPure rfl ?_
  have hpureBin : stepExprPure emptyProg testCfg [("x", (b, .int .u32))] m []
      (.ret (.rval (.int .u32 (BitVec.ofNat 32 1)) (.int .u32))
        [.binRhsF .sub (.int .u32 (BitVec.ofNat 32 (k + 1))) (.int .u32),
         .assignRhsF .eq b 0 (.int .u32)]) =
      some (.ret (.rval (.int .u32 (BitVec.ofNat 32 k)) (.int .u32))
        [.assignRhsF .eq b 0 (.int .u32)], m, []) := by
    unfold stepExprPure
    simp only [emptyProg, applyBinary_sub_u32 m hk, Option.map_some]
  refine WPTermSep.of_exprPure hpureBin ?_
  refine WPTermSep.of_exprPure (stepExprPure_write_u32 hwr) ?_
  refine WPTermSep.of_det rfl ?_
  exact hnext m' (hs'.conseq (psep_mono_right (psep_emp_right _).mp))

/-- **Auto-Framed Terminating `while` Loop Test (`WPTermSep.while_framed`)**:
executes `while (x) { x = x - 1u; } return x;` on field `0` of block `b` while sibling field `4`
of the **EXACT SAME BLOCK `b`** stays COMPLETELY OUTSIDE the loop invariant `I` in frame `R`! -/
theorem test_while_framed_preserves_sibling_field
    {m0 : Mem} {os0 : OSState} {b : BlockId} {bm : BlockMeta} {n0 : Nat} {vSib : BitVec 32}
    (hrw : bm.perm = .rw) (hn0 : n0 < 2 ^ 32)
    (hpre : PCMSt m0
      ((BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 n0))) ∗
        PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib))
      Heaplet.empty) :
    let body : CStmt := .expr (.assign .eq (.var "x") (.binary .sub (.var "x") (.lit 1 .u32)))
    let progStmt : CStmt := .block [.whileStmt (.var "x") body, .returnStmt (some (.var "x"))]
    let s0 : RunState :=
      .running (.stmt progStmt) [("x", (b, .int .u32))] [] m0 os0 (.stop (.int .u32))
    C99.Sem.TerminatesSafely emptyProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step emptyProg testCfg emptyExt) s0 (.returned rv m' os') →
      rv = .int .u32 (BitVec.ofNat 32 0) ∧
      PCMSt m'
        (BlockInfo b bm ∗
          PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 0)) ∗
          PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib))
        Heaplet.empty := by
  intro body progStmt s0
  let R : PProp := PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib)
  -- `I` NEVER MENTIONS sibling field `4` (`R`)!
  let I : Nat → PProp := fun k =>
    ⌜k < 2 ^ 32⌝ ∗ BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 k))
  let Q : Unit → PProp := fun _ =>
    BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 0))
  refine WPTermSep.adequacy ?_
  refine WPTermSep.of_det rfl ?_
  refine WPTermSep.while_framed I Q (fun k => k) (a0 := n0) (R := R)
    (hpre.conseq (psep_mono_left (psep_pure_intro_left hn0 (Entails.refl _)))) ?_ ?_
  · intro F' a m os hsI hrec hexit
    obtain ⟨_, ⟨_, hCore, _, rfl, ⟨haLt, rfl⟩, hCoreVal⟩, hH⟩ := hsI
    rw [Heaplet.op_empty_left] at hH
    have hsCore : PCMSt m (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 a))) F' :=
      ⟨hCore, hCoreVal, hH⟩
    have hsCoreR : PCMSt m (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 a)) ∗ BlockInfo b bm) F' :=
      hsCore.conseq (by pcm_cancel)
    have hrd : Sem.readVal [] m b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 a)) :=
      PCMSt.readVal hsCoreR
    refine WPTermSep.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
    cases a with
    | zero =>
      have htr : isTruthy (.int .u32 (BitVec.ofNat 32 0)) = some false := rfl
      have hdetExit : stepDet emptyProg testCfg
          (.running (.expr (.ret (.rval (.int .u32 (BitVec.ofNat 32 0)) (.int .u32)) [])
            (.forCond (.var "x") none body) [])
            [("x", (b, .int .u32))] [] m os
            (.stmts [.returnStmt (some (.var "x"))]
              (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32))))) =
          some (.next (.running (.stmt .nop) [("x", (b, .int .u32))] [] m os
            (.stmts [.returnStmt (some (.var "x"))]
              (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32)))))) := by
        unfold stepDet; simp [htr]
      exact WPTermSep.of_det hdetExit (hexit () m os hsCore)
    | succ k =>
      have htr : isTruthy (.int .u32 (BitVec.ofNat 32 (k + 1))) = some true := by
        unfold isTruthy
        simp only [Option.some.injEq, bne_iff_ne, ne_eq]
        change ¬ (BitVec.ofNat 32 (k + 1)).toNat = 0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt]
        omega
      have hdetGo : stepDet emptyProg testCfg
          (.running (.expr (.ret (.rval (.int .u32 (BitVec.ofNat 32 (k + 1))) (.int .u32)) [])
            (.forCond (.var "x") none body) [])
            [("x", (b, .int .u32))] [] m os
            (.stmts [.returnStmt (some (.var "x"))]
              (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32))))) =
          some (.next (.running (.stmt body) [("x", (b, .int .u32))] [] m os
            (.loop (some (.var "x")) none body false
              (.stmts [.returnStmt (some (.var "x"))]
                (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32))))))) := by
        unfold stepDet; simp [htr]
      refine WPTermSep.of_det hdetGo ?_
      refine dec_step_term hrw haLt hsCore fun m' hs' => ?_
      refine WPTermSep.of_det rfl ?_
      exact hrec k m' os (Nat.lt_succ_self k)
        (hs'.conseq (psep_pure_intro_left (by omega) (Entails.refl _)))
  · intro _ m1 os1 hsAfter
    refine WPTermSep.of_det rfl ?_
    refine WPTermSep.of_det rfl ?_
    have hsAfterR : PCMSt m1
        (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 0)) ∗
          (BlockInfo b bm ∗ PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib)))
        Heaplet.empty := hsAfter.conseq (by dsimp only [Q, R]; pcm_cancel)
    have hrd : Sem.readVal [] m1 b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 0)) :=
      PCMSt.readVal hsAfterR
    refine WPTermSep.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
    exact WPTermSep.of_det (stepDet_return_u32_blockEnd (b := b))
      (WPTermSep.ret ⟨rfl, hsAfter.conseq (by dsimp only [Q, R]; pcm_cancel)⟩)

/-- **Auto-Framed Partial `while` Loop Test (`WP.while_framed` + `WP.while_cond_branch`)**:
exercises the step-indexed `WP.while_framed` rule directly while keeping sibling field `4` (`R`)
completely outside the loop invariant `I`! -/
theorem test_wp_while_framed_partial
    {m0 : Mem} {os0 : OSState} {b : BlockId} {bm : BlockMeta} {n0 : Nat} {vSib : BitVec 32}
    (hrw : bm.perm = .rw) (hn0 : n0 < 2 ^ 32)
    (hpre : PCMSt m0
      ((BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 n0))) ∗
        PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib))
      Heaplet.empty) :
    let body : CStmt := .expr (.assign .eq (.var "x") (.binary .sub (.var "x") (.lit 1 .u32)))
    let progStmt : CStmt := .block [.whileStmt (.var "x") body, .returnStmt (some (.var "x"))]
    let s0 : RunState :=
      .running (.stmt progStmt) [("x", (b, .int .u32))] [] m0 os0 (.stop (.int .u32))
    C99.Sem.Safe emptyProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step emptyProg testCfg emptyExt) s0 (.returned rv m' os') →
      rv = .int .u32 (BitVec.ofNat 32 0) ∧
      PCMSt m'
        (BlockInfo b bm ∗
          PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 0)) ∗
          PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib))
        Heaplet.empty := by
  intro body progStmt s0
  let R : PProp := PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib)
  let I : Nat → PProp := fun k =>
    ⌜k < 2 ^ 32⌝ ∗ BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 k))
  let Q : Unit → PProp := fun _ =>
    BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 0))
  refine WP.adequacy ?_
  intro N
  refine WP.of_det rfl ?_
  simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
  refine WP.while_framed I Q (a0 := n0) (R := R)
    (hpre.conseq (psep_mono_left (psep_pure_intro_left hn0 (Entails.refl _)))) ?_ ?_ ?_
  · intro F' ctx a m os _ hsI
    obtain ⟨_, ⟨_, hCore, _, rfl, ⟨_, rfl⟩, hCoreVal⟩, hH⟩ := hsI
    rw [Heaplet.op_empty_left] at hH
    have hsCore : PCMSt m (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 a))) F' :=
      ⟨hCore, hCoreVal, hH⟩
    have hsCoreR : PCMSt m (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 a)) ∗ BlockInfo b bm) F' :=
      hsCore.conseq (by pcm_cancel)
    have hrd : Sem.readVal [] m b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 a)) :=
      PCMSt.readVal hsCoreR
    refine ⟨.running (.expr (.ret (.rval (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)) []) ctx [])
        [("x", (b, .int .u32))] [] m os
        (.stmts [.returnStmt (some (.var "x"))]
          (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32)))), ?_⟩
    unfold stepDet
    simp only [stepExprPure_read_var_u32 hrd, Option.map_some]
  · intro F' j _ hrec hexit ctx hctx a m os hsI s' hd
    obtain ⟨_, ⟨_, hCore, _, rfl, ⟨haLt, rfl⟩, hCoreVal⟩, hH⟩ := hsI
    rw [Heaplet.op_empty_left] at hH
    have hsCore : PCMSt m (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 a))) F' :=
      ⟨hCore, hCoreVal, hH⟩
    have hsCoreR : PCMSt m (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 a)) ∗ BlockInfo b bm) F' :=
      hsCore.conseq (by pcm_cancel)
    have hrd : Sem.readVal [] m b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 a)) :=
      PCMSt.readVal hsCoreR
    have hd0 : stepDet emptyProg testCfg
        (.running (.expr (.eval .rval (.var "x") []) ctx [])
          [("x", (b, .int .u32))] [] m os
          (.stmts [.returnStmt (some (.var "x"))]
            (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32))))) =
        some (.next (.running (.expr (.ret (.rval (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)) []) ctx [])
          [("x", (b, .int .u32))] [] m os
          (.stmts [.returnStmt (some (.var "x"))]
            (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32)))))) := by
      unfold stepDet
      simp only [stepExprPure_read_var_u32 hrd, Option.map_some]
    have hs'Eq : s' = .running (.expr (.ret (.rval (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)) []) ctx [])
        [("x", (b, .int .u32))] [] m os
        (.stmts [.returnStmt (some (.var "x"))]
          (.blockEnd [("x", (b, .int .u32))] [] (.stop (.int .u32)))) := by
      rw [hd0] at hd; injection hd with h1; injection h1 with h2; exact h2.symm
    subst hs'Eq
    cases a with
    | zero =>
      refine WP.while_cond_branch hctx (b := false) rfl (fun h => by cases h) (fun _ => hexit () m os hsCore)
    | succ k =>
      have htr : isTruthy (.int .u32 (BitVec.ofNat 32 (k + 1))) = some true := by
        unfold isTruthy
        simp only [Option.some.injEq, bne_iff_ne, ne_eq]
        change ¬ (BitVec.ofNat 32 (k + 1)).toNat = 0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt]; omega
      refine WP.while_cond_branch hctx (b := true) htr (fun _ => ?_) (fun h => by cases h)
      have hsW : PCMSt m
          (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 (k + 1))) ∗ pemp) F' :=
        hsCore.conseq (psep_mono_right (psep_emp_right _).mpr)
      obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal hsW hrw rfl (encodeTyped?_int .u32 (BitVec.ofNat 32 k))
      refine WP.of_det rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      have hpureBin : stepExprPure emptyProg testCfg [("x", (b, .int .u32))] m []
          (.ret (.rval (.int .u32 (BitVec.ofNat 32 1)) (.int .u32))
            [.binRhsF .sub (.int .u32 (BitVec.ofNat 32 (k + 1))) (.int .u32),
             .assignRhsF .eq b 0 (.int .u32)]) =
          some (.ret (.rval (.int .u32 (BitVec.ofNat 32 k)) (.int .u32))
            [.assignRhsF .eq b 0 (.int .u32)], m, []) := by
        unfold stepExprPure
        simp only [emptyProg, applyBinary_sub_u32 m haLt, Option.map_some]
      refine WP.of_exprPure hpureBin ?_
      refine WP.of_exprPure (stepExprPure_write_u32 hwr) ?_
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      exact hrec k m' os
        (hs'.conseq ((psep_mono_right (psep_emp_right _).mp).trans
          (psep_pure_intro_left (by omega) (Entails.refl _))))
  · intro _ m1 os1 hsAfter
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    have hsAfterR : PCMSt m1
        (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 (BitVec.ofNat 32 0)) ∗
          (BlockInfo b bm ∗ PointsTo [] b 4 Frac.full (.int .u32) (.int .u32 vSib)))
        Heaplet.empty := hsAfter.conseq (by dsimp only [Q, R]; pcm_cancel)
    have hrd : Sem.readVal [] m1 b 0 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 0)) :=
      PCMSt.readVal hsAfterR
    refine WP.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
    exact WP.of_det (stepDet_return_u32_blockEnd (b := b))
      (WP.ret ⟨rfl, hsAfter.conseq (by dsimp only [Q, R]; pcm_cancel)⟩)

/-- Structured branch-join test (`WP.if_join` + `WP.if_branch_join`):
verifies `if (cond) x = 1u; else x = 2u; return x;` while framing untouched sibling `R` outside
BOTH branches and verifying the post-`if` `return x;` continuation ONCE! -/
theorem test_if_join_framed
    {m0 : Mem} {os0 : OSState} {b : BlockId} {bm : BlockMeta} {v0 : BitVec 32} {cond : Bool}
    {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hpre : PCMSt m0
      ((BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 v0)) ∗ R) F) :
    let cExpr : CExpr := .lit (if cond then 1 else 0) .i32
    let ifSt : CStmt := .ifStmt cExpr
      (.expr (.assign .eq (.var "x") (.lit 1 .u32)))
      (some (.expr (.assign .eq (.var "x") (.lit 2 .u32))))
    let s0 : RunState :=
      .running (.stmt (.block [ifSt, .returnStmt (some (.var "x"))]))
        [("x", (b, .int .u32))] [] m0 os0 (.stop (.int .u32))
    C99.Sem.Safe emptyProg testCfg emptyExt s0 ∧
    ∀ rv m' os', Star (Step emptyProg testCfg emptyExt) s0 (.returned rv m' os') →
      ∃ res : BitVec 32,
        (res = BitVec.ofNat 32 1 ∨ res = BitVec.ofNat 32 2) ∧
        rv = .int .u32 res ∧
        PCMSt m' (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 res) ∗ R) F := by
  intro cExpr ifSt s0
  refine WP.adequacy ?_
  intro n
  refine WP.of_det rfl ?_
  let Q : BitVec 32 → PProp := fun res =>
    ⌜res = BitVec.ofNat 32 1 ∨ res = BitVec.ofNat 32 2⌝ ∗
    BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 res)
  refine WP.if_join Q hpre ?_ ?_
  · intro F' hsP kJoin
    refine WP.of_det rfl ?_
    refine WP.of_exprPure rfl ?_
    have htr : isTruthy (.int .i32 (BitVec.ofInt 32 (if cond then 1 else 0))) = some cond := by
      cases cond <;> rfl
    refine WP.if_branch_join Q (R := pemp) htr (hsP.conseq (psep_emp_right _).mpr) ?_ ?_
      (fun a m' os' hsQ => kJoin a m' os' (hsQ.conseq (psep_emp_right _).mp))
    · intro _ F'' hsP' kJ
      refine WP.of_det rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      have hsW : PCMSt m0
          (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 v0) ∗ pemp) F'' :=
        hsP'.conseq (psep_mono_right (psep_emp_right _).mpr)
      obtain ⟨m1, hwr, hs1⟩ := PCMSt.writeVal hsW hrw rfl (encodeTyped?_int .u32 (BitVec.ofNat 32 1))
      refine WP.of_exprPure (stepExprPure_write_u32 hwr) ?_
      refine WP.of_det rfl ?_
      exact kJ (BitVec.ofNat 32 1) m1 os0
        (hs1.conseq ((psep_mono_right (psep_emp_right _).mp).trans
          (psep_pure_intro_left (.inl rfl) (Entails.refl _))))
    · intro _ F'' hsP' kJ
      refine WP.of_det rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      refine WP.of_exprPure rfl ?_
      have hsW : PCMSt m0
          (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 v0) ∗ pemp) F'' :=
        hsP'.conseq (psep_mono_right (psep_emp_right _).mpr)
      obtain ⟨m1, hwr, hs1⟩ := PCMSt.writeVal hsW hrw rfl (encodeTyped?_int .u32 (BitVec.ofNat 32 2))
      refine WP.of_exprPure (stepExprPure_write_u32 hwr) ?_
      refine WP.of_det rfl ?_
      exact kJ (BitVec.ofNat 32 2) m1 os0
        (hs1.conseq ((psep_mono_right (psep_emp_right _).mp).trans
          (psep_pure_intro_left (.inr rfl) (Entails.refl _))))
  · intro res m1 os1 hsAfter
    have hsSplit : PCMSt m1
        (⌜res = BitVec.ofNat 32 1 ∨ res = BitVec.ofNat 32 2⌝ ∗
          (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 res) ∗ R)) F :=
      hsAfter.conseq (by dsimp only [Q]; pcm_cancel)
    obtain ⟨_, ⟨_, hBody, _, rfl, ⟨hres, rfl⟩, hBodyVal⟩, hH⟩ := hsSplit
    rw [Heaplet.op_empty_left] at hH
    have hsBody : PCMSt m1 (BlockInfo b bm ∗ PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 res) ∗ R) F :=
      ⟨hBody, hBodyVal, hH⟩
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    have hsBodyR : PCMSt m1
        (PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 res) ∗ (BlockInfo b bm ∗ R)) F :=
      hsBody.conseq (by pcm_cancel)
    have hrd : Sem.readVal [] m1 b 0 (.int .u32) = some (.int .u32 res) := PCMSt.readVal hsBodyR
    refine WP.of_exprPure (stepExprPure_read_var_u32 hrd) ?_
    exact WP.of_det (stepDet_return_u32_blockEnd (b := b)) (WP.ret ⟨res, hres, rfl, hsBody⟩)

/-! ## Test 5: Multi-Byte Bit-Fields & `derive_c_layout` (Nested Struct + Array + Union) -/

/-- Test 5a: 12-bit multi-byte bit-field spanning 2 bytes (`uint16_t` promotes to C99 `int` / `i32`):
- concrete read at `(w = 12, sh = 0)` → `0x234`,
- concrete shifted multi-byte read at `(w = 12, sh = 4)` spanning bits `[4..15]` → `0xA23`,
- concrete write of `0x567` at `(w = 12, sh = 0)` via `PCMSt.writeVal_bitField_sh0`,
- read back `0x567` AND prove untouched upper bits `[12..15]` remain `0xA` via
  `fieldBits_replaceFieldBits_zero_disj_hi`! -/
theorem test_multibyte_bitfield_12bit_read_write
    {m : Mem} {b o : Nat} {bm : BlockMeta} {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hs : PCMSt m (BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte 0x34, .byte 0xA2] ∗ R) F) :
    Sem.readVal [] m b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 0) =
      some (.int .i32 (BitVec.ofInt 32 0x234)) ∧
    Sem.readVal [] m b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 4) =
      some (.int .i32 (BitVec.ofInt 32 0xA23)) ∧
    ∃ bs' m',
      Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 0)
        (.int .u16 (BitVec.ofNat 16 0x567)) = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ BitFieldAt b o Frac.full (.int .u16) 12 0 bs'
        (.int .i32 (BitVec.ofInt 32 0x567)) ∗ R) F ∧
      Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 0) =
        some (.int .i32 (BitVec.ofInt 32 0x567)) ∧
      fieldBits (replaceFieldBits 0xA234 12 0 0x567) 4 12 = 0xA := by
  have hdec : decodeLEBytes? [.byte 0x34, .byte 0xA2] = some 0xA234 := by decide
  have hsRaw : PCMSt m (PointsToRaw b o Frac.full [.byte 0x34, .byte 0xA2] ∗ (BlockInfo b bm ∗ R)) F :=
    hs.conseq (by pcm_cancel)
  have hrd0 : Sem.readVal [] m b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 0) =
      some (.int .i32 (BitVec.ofInt 32 0x234)) := by
    have h := PCMSt.readVal_bitField_raw (tags := []) (base := .int .u16) (w := 12) (sh := 0)
      (k := .u16) hsRaw rfl (by decide) (by decide) rfl (by decide) hdec
    exact h.trans (by decide)
  have hrd4 : Sem.readVal [] m b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 4) =
      some (.int .i32 (BitVec.ofInt 32 0xA23)) := by
    have h := PCMSt.readVal_bitField_raw (tags := []) (base := .int .u16) (w := 12) (sh := 4)
      (k := .u16) hsRaw rfl (by decide) (by decide) rfl (by decide) hdec
    exact h.trans (by decide)
  have hBF : PCMSt m (BlockInfo b bm ∗
      BitFieldAt b o Frac.full (.int .u16) 12 0 [.byte 0x34, .byte 0xA2]
        (.int .i32 (BitVec.ofInt 32 0x234)) ∗ R) F :=
    hs.conseq (psep_mono_right (psep_mono_left
      (BitFieldAt_iff_raw (k := .u16) rfl (by decide) (by decide) rfl (by decide) hdec (by decide)).mpr))
  obtain ⟨bs', m', hwr, hs'⟩ := PCMSt.writeVal_bitField_sh0 hBF hrw rfl
    (vNew := .int .u16 (BitVec.ofNat 16 0x567)) (kk := .u16) (iv := 0x567)
    (cv := .int .i32 (BitVec.ofInt 32 0x567)) rfl (by decide)
  have hs'R : PCMSt m'
      (BitFieldAt b o Frac.full (.int .u16) 12 0 bs' (.int .i32 (BitVec.ofInt 32 0x567)) ∗
        (BlockInfo b bm ∗ R)) F := hs'.conseq (by pcm_cancel)
  have hrdAfter : Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u16) 12 0) =
      some (.int .i32 (BitVec.ofInt 32 0x567)) := PCMSt.readVal_bitField hs'R
  have hUpperPres : fieldBits (replaceFieldBits 0xA234 12 0 0x567) 4 12 = 0xA := by
    rw [fieldBits_replaceFieldBits_zero_disj_hi (by decide)]
    decide
  exact ⟨hrd0, hrd4, bs', m', hwr, hs', hrdAfter, hUpperPres⟩

/-- Test 5a': Shifted multi-byte bit-field write (`sh = 4 > 0`) inside 3 bytes `[o, o + 3)`:
starting from `[0x3A, 0xBC, 0xDE]` (raw `0xDEBC3A`), writes `0x567` to a 12-bit field at
`shift = 4` (bits `[4..15]`) via generalized `PCMSt.writeVal_bitField` and proves:
- the written 12-bit field reads back accurately as `0x567` via `PCMSt.readVal_bitField`,
- the low 4 bits `[0..3]` at `(o, w = 4, sh = 0)` are preserved as `0xA`,
- the high 8 bits `[16..23]` at `(o + 2, w = 8, sh = 0)` are preserved as `0xDE`,
- and both general disjointness lemmas (`fieldBits_replaceFieldBits_disj_lo` and
  `fieldBits_replaceFieldBits_disj_hi`) hold on the full 24-bit storage word. -/
theorem test_multibyte_bitfield_shifted_12bit_in_3bytes
    {m : Mem} {b o : Nat} {bm : BlockMeta} {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hs : PCMSt m (BlockInfo b bm ∗
      PointsToRaw b o Frac.full [.byte 0x3A, .byte 0xBC, .byte 0xDE] ∗ R) F) :
    ∃ bs' m',
      Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 12 4)
        (.int .u32 (BitVec.ofNat 32 0x567)) = some m' ∧
      PCMSt m' (BlockInfo b bm ∗
        BitFieldAt b o Frac.full (.int .u32) 12 4 bs' (.int .i32 (BitVec.ofInt 32 0x567)) ∗
        PointsToRaw b (o + 2) Frac.full [.byte 0xDE] ∗ R) F ∧
      Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 12 4) =
        some (.int .i32 (BitVec.ofInt 32 0x567)) ∧
      Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 4 0) =
        some (.int .i32 (BitVec.ofInt 32 0xA)) ∧
      Sem.readVal [] m' b (Int64.ofInt ((o + 2 : Nat) : Int)) (.bitField (.int .u32) 8 0) =
        some (.int .i32 (BitVec.ofInt 32 0xDE)) ∧
      fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 4 0 = 0xA ∧
      fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 8 16 = 0xDE := by
  have hdec2 : decodeLEBytes? [.byte 0x3A, .byte 0xBC] = some 0xBC3A := by decide
  have hsSplit : PCMSt m (BlockInfo b bm ∗
      PointsToRaw b o Frac.full [.byte 0x3A, .byte 0xBC] ∗
      (PointsToRaw b (o + 2) Frac.full [.byte 0xDE] ∗ R)) F := by
    refine hs.conseq ?_
    have hsp := (PointsToRaw_append b o Frac.full [.byte 0x3A, .byte 0xBC] [.byte 0xDE]).mp
    exact (psep_mono_right (psep_mono_left hsp)).trans (psep_mono_right (psep_assoc _ _ _).mp)
  have hBF : PCMSt m (BlockInfo b bm ∗
      BitFieldAt b o Frac.full (.int .u32) 12 4 [.byte 0x3A, .byte 0xBC]
        (.int .i32 (BitVec.ofInt 32 0xBC3)) ∗
      (PointsToRaw b (o + 2) Frac.full [.byte 0xDE] ∗ R)) F :=
    hsSplit.conseq (psep_mono_right (psep_mono_left
      (BitFieldAt_iff_raw (k := .u32) rfl (by decide) (by decide) rfl (by decide) hdec2 (by decide)).mpr))
  -- Generalized arbitrary-shift `BitFieldAt` write at `sh = 4`:
  obtain ⟨bs', m', hwr, hsBF'⟩ := PCMSt.writeVal_bitField hBF hrw rfl
    (vNew := .int .u32 (BitVec.ofNat 32 0x567)) (kk := .u32) (iv := 0x567)
    (cv := .int .i32 (BitVec.ofInt 32 0x567)) rfl (by decide)
  -- Read back the written 12-bit field at `shift = 4` via `PCMSt.readVal_bitField`:
  have hsBF'R : PCMSt m'
      (BitFieldAt b o Frac.full (.int .u32) 12 4 bs' (.int .i32 (BitVec.ofInt 32 0x567)) ∗
        (BlockInfo b bm ∗ PointsToRaw b (o + 2) Frac.full [.byte 0xDE] ∗ R)) F :=
    hsBF'.conseq (by pcm_cancel)
  have hrdMid : Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 12 4) =
      some (.int .i32 (BitVec.ofInt 32 0x567)) :=
    PCMSt.readVal_bitField hsBF'R
  -- Read back the untouched high 8 bits at `o + 2` directly from the framed byte:
  have hsHiByte : PCMSt m'
      (PointsToRaw b (o + 2) Frac.full [.byte 0xDE] ∗
        (BlockInfo b bm ∗
          BitFieldAt b o Frac.full (.int .u32) 12 4 bs' (.int .i32 (BitVec.ofInt 32 0x567)) ∗ R)) F :=
    hsBF'.conseq (by pcm_cancel)
  have hrdHi : Sem.readVal [] m' b (Int64.ofInt ((o + 2 : Nat) : Int)) (.bitField (.int .u32) 8 0) =
      some (.int .i32 (BitVec.ofInt 32 0xDE)) := by
    have h := PCMSt.readVal_bitField_raw (tags := []) (base := .int .u32) (w := 8) (sh := 0)
      (k := .u32) hsHiByte rfl (by decide) (by decide) rfl (by decide)
      (by decide : decodeLEBytes? [.byte 0xDE] = some 0xDE)
    exact h.trans (by decide)
  -- Track concrete bytes of the SAME write via `PCMSt.writeVal_bitField_raw` to read low 4 bits:
  obtain ⟨mRaw, hwrRaw, _, hsRaw'⟩ := PCMSt.writeVal_bitField_raw (base := .int .u32)
    (w := 12) (sh := 4) (k := .u32) hsSplit hrw rfl (by decide) (by decide) rfl rfl (by decide)
    hdec2 (v := .int .u32 (BitVec.ofNat 32 0x567)) (kk := .u32) (iv := 0x567) rfl
  have hmEq : mRaw = m' := Option.some.inj (hwrRaw.symm.trans hwr)
  subst hmEq
  have hbsEq : encodeLEBytes (bfSpanBytes 12 4)
      (replaceFieldBits 0xBC3A 12 4 (bitFieldBits (.int .u32) 12 0x567)) = [.byte 0x7A, .byte 0x56] := by
    decide
  rw [hbsEq] at hsRaw'
  have hsLoByte : PCMSt mRaw (PointsToRaw b o Frac.full [.byte 0x7A] ∗
      (BlockInfo b bm ∗ PointsToRaw b (o + 1) Frac.full [.byte 0x56] ∗
        PointsToRaw b (o + 2) Frac.full [.byte 0xDE] ∗ R)) F := by
    refine hsRaw'.conseq ?_
    have hsp := (PointsToRaw_append b o Frac.full [.byte 0x7A] [.byte 0x56]).mp
    exact (psep_mono_right (psep_mono_left hsp)).trans (by pcm_cancel)
  have hrdLo : Sem.readVal [] mRaw b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 4 0) =
      some (.int .i32 (BitVec.ofInt 32 0xA)) := by
    have h := PCMSt.readVal_bitField_raw (tags := []) (base := .int .u32) (w := 4) (sh := 0)
      (k := .u32) hsLoByte rfl (by decide) (by decide) rfl (by decide)
      (by decide : decodeLEBytes? [.byte 0x7A] = some 0x7A)
    exact h.trans (by decide)
  have hLoRaw : fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 4 0 = 0xA := by
    rw [fieldBits_replaceFieldBits_disj_lo (by decide)]
    decide
  have hHiRaw : fieldBits (replaceFieldBits 0xDEBC3A 12 4 0x567) 8 16 = 0xDE := by
    rw [fieldBits_replaceFieldBits_disj_hi (by decide)]
    decide
  exact ⟨bs', mRaw, hwr, hsBF', hrdMid, hrdLo, hrdHi, hLoRaw, hHiRaw⟩

/-- Test 5a'': Shifted 14-bit bit-field at `shift = 4` (`bfSpanBytes 14 4 = 3`) genuinely
spanning ALL 3 bytes `[o, o + 3)` simultaneously! Writing `0x1567` modifies bytes `o`, `o + 1`,
AND `o + 2` (`[0x3A, 0xBC, 0xDE]` → `[0x7A, 0x56, 0xDD]`), while:
- the written 14-bit field at `(o, w = 14, sh = 4)` reads back as `0x1567`,
- the lower sibling `(o, w = 4, sh = 0)` sharing byte `o` stays `0xA`,
- the upper sibling `(o + 2, w = 6, sh = 2)` sharing byte `o + 2` stays `0x37`! -/
theorem test_multibyte_bitfield_shifted_14bit_3byte_span
    {m : Mem} {b o : Nat} {bm : BlockMeta} {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hs : PCMSt m (BlockInfo b bm ∗
      PointsToRaw b o Frac.full [.byte 0x3A, .byte 0xBC, .byte 0xDE] ∗ R) F) :
    ∃ bs' m',
      Sem.writeVal m b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 14 4)
        (.int .u32 (BitVec.ofNat 32 0x1567)) = some m' ∧
      PCMSt m' (BlockInfo b bm ∗
        BitFieldAt b o Frac.full (.int .u32) 14 4 bs' (.int .i32 (BitVec.ofInt 32 0x1567)) ∗ R) F ∧
      Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 14 4) =
        some (.int .i32 (BitVec.ofInt 32 0x1567)) ∧
      Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 4 0) =
        some (.int .i32 (BitVec.ofInt 32 0xA)) ∧
      Sem.readVal [] m' b (Int64.ofInt ((o + 2 : Nat) : Int)) (.bitField (.int .u32) 6 2) =
        some (.int .i32 (BitVec.ofInt 32 0x37)) := by
  have hdec3 : decodeLEBytes? [.byte 0x3A, .byte 0xBC, .byte 0xDE] = some 0xDEBC3A := by decide
  have hBF : PCMSt m (BlockInfo b bm ∗
      BitFieldAt b o Frac.full (.int .u32) 14 4 [.byte 0x3A, .byte 0xBC, .byte 0xDE]
        (.int .i32 (BitVec.ofInt 32 0x2BC3)) ∗ R) F :=
    hs.conseq (psep_mono_right (psep_mono_left
      (BitFieldAt_iff_raw (k := .u32) rfl (by decide) (by decide) rfl (by decide) hdec3 (by decide)).mpr))
  obtain ⟨bs', m', hwr, hsBF'⟩ := PCMSt.writeVal_bitField hBF hrw rfl
    (vNew := .int .u32 (BitVec.ofNat 32 0x1567)) (kk := .u32) (iv := 0x1567)
    (cv := .int .i32 (BitVec.ofInt 32 0x1567)) rfl (by decide)
  have hsBF'R : PCMSt m'
      (BitFieldAt b o Frac.full (.int .u32) 14 4 bs' (.int .i32 (BitVec.ofInt 32 0x1567)) ∗
        (BlockInfo b bm ∗ R)) F :=
    hsBF'.conseq (by pcm_cancel)
  have hrdMid : Sem.readVal [] m' b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 14 4) =
      some (.int .i32 (BitVec.ofInt 32 0x1567)) :=
    PCMSt.readVal_bitField hsBF'R
  obtain ⟨mRaw, hwrRaw, _, hsRaw'⟩ := PCMSt.writeVal_bitField_raw (base := .int .u32)
    (w := 14) (sh := 4) (k := .u32) hs hrw rfl (by decide) (by decide) rfl rfl (by decide) hdec3
    (v := .int .u32 (BitVec.ofNat 32 0x1567)) (kk := .u32) (iv := 0x1567) rfl
  have hmEq : mRaw = m' := Option.some.inj (hwrRaw.symm.trans hwr)
  subst hmEq
  have hbsEq : encodeLEBytes (bfSpanBytes 14 4)
      (replaceFieldBits 0xDEBC3A 14 4 (bitFieldBits (.int .u32) 14 0x1567)) =
        [.byte 0x7A, .byte 0x56, .byte 0xDD] := by
    decide
  rw [hbsEq] at hsRaw'
  have hsLoByte : PCMSt mRaw (PointsToRaw b o Frac.full [.byte 0x7A] ∗
      (BlockInfo b bm ∗ PointsToRaw b (o + 1) Frac.full [.byte 0x56, .byte 0xDD] ∗ R)) F := by
    refine hsRaw'.conseq ?_
    have hsp := (PointsToRaw_append b o Frac.full [.byte 0x7A] [.byte 0x56, .byte 0xDD]).mp
    exact (psep_mono_right (psep_mono_left hsp)).trans (by pcm_cancel)
  have hrdLo : Sem.readVal [] mRaw b (Int64.ofInt (o : Int)) (.bitField (.int .u32) 4 0) =
      some (.int .i32 (BitVec.ofInt 32 0xA)) := by
    have h := PCMSt.readVal_bitField_raw (tags := []) (base := .int .u32) (w := 4) (sh := 0)
      (k := .u32) hsLoByte rfl (by decide) (by decide) rfl (by decide)
      (by decide : decodeLEBytes? [.byte 0x7A] = some 0x7A)
    exact h.trans (by decide)
  have hsHiByte : PCMSt mRaw (PointsToRaw b (o + 2) Frac.full [.byte 0xDD] ∗
      (BlockInfo b bm ∗ PointsToRaw b o Frac.full [.byte 0x7A, .byte 0x56] ∗ R)) F := by
    refine hsRaw'.conseq ?_
    have hsp := (PointsToRaw_append b o Frac.full [.byte 0x7A, .byte 0x56] [.byte 0xDD]).mp
    exact (psep_mono_right (psep_mono_left hsp)).trans (by pcm_cancel)
  have hrdHi : Sem.readVal [] mRaw b (Int64.ofInt ((o + 2 : Nat) : Int)) (.bitField (.int .u32) 6 2) =
      some (.int .i32 (BitVec.ofInt 32 0x37)) := by
    have h := PCMSt.readVal_bitField_raw (tags := []) (base := .int .u32) (w := 6) (sh := 2)
      (k := .u32) hsHiByte rfl (by decide) (by decide) rfl (by decide)
      (by decide : decodeLEBytes? [.byte 0xDD] = some 0xDD)
    exact h.trans (by decide)
  exact ⟨bs', mRaw, hwr, hsBF', hrdMid, hrdLo, hrdHi⟩

/-- Concrete `TypeEnv` containing a nested struct (`Sub`) with embedded `u16 arr[4]` + 12-bit
multi-byte bit-field `flag`, a union (`Dual`: `freq` / `code`), and an enclosing `Packet` struct. -/
def packetEnv : TypeEnv := [
  ("Sub",    .structDef [("arr", .array (.int .u16) (some 4)), ("flag", .bitField (.int .u16) 12 0)]),
  ("Dual",   .unionDef  [("freq", .int .u16), ("code", .int .u16)]),
  ("Packet", .structDef [("sub", .structTy "Sub"), ("u", .unionTy "Dual"), ("tag", .int .u32)])
]

-- Automatically derive kernel-verified layout, `sizeofTy`, `alignofTy`, per-field `fieldLayout?`,
-- and per-field magic-wand focus lemmas for `struct Packet` in ONE command!
derive_c_layout packetLayout in packetEnv type (.structTy "Packet")

example : sizeofTy packetEnv (.structTy "Packet") = 16 := packetLayout_sizeof
example : alignofTy packetEnv (.structTy "Packet") = 4 := packetLayout_alignof
example : fieldLayout? packetEnv (.structTy "Packet") "sub" = some (0, .structTy "Sub") :=
  packetLayout_field_sub
example : fieldLayout? packetEnv (.structTy "Packet") "u" = some (10, .unionTy "Dual") :=
  packetLayout_field_u
example : fieldLayout? packetEnv (.structTy "Packet") "tag" = some (12, .int .u32) :=
  packetLayout_field_tag

/-- Test 5b: Nested 3-level path borrow `s->sub.arr[2]` via `pcm_focus_field` + concrete in-place
mutation via `PCMSt.writeVal`, closing the magic wand to restore the full `Packet` automatically! -/
theorem test_layout_derive_nested_array_borrow_mutate
    {m : Mem} {b o : Nat} {bm : BlockMeta} {R : PProp} {F : Heaplet}
    {a0 a1 a2 a3 freqVal a2New : BitVec 16} {bfBs : List MemByte} {bfVal : Val} {tagV : BitVec 32}
    (hrw : bm.perm = .rw)
    (hs : PCMSt m (BlockInfo b bm ∗
      packetLayout.toPProp packetEnv b o Frac.full
        (.struct [
          ("sub", .struct [
            ("arr", .array [.scalar (.int .u16 a0), .scalar (.int .u16 a1),
                            .scalar (.int .u16 a2), .scalar (.int .u16 a3)]),
            ("flag", .bitField bfBs bfVal)]),
          ("u", .unionActive "freq" (.scalar (.int .u16 freqVal)) []),
          ("tag", .scalar (.int .u32 tagV))]) ∗ R) F) :
    ∃ m', Sem.writeVal m b (Int64.ofInt ((o + 4) : Int)) (.int .u16) (.int .u16 a2New) = some m' ∧
      PCMSt m' (BlockInfo b bm ∗
        packetLayout.toPProp packetEnv b o Frac.full
          (.struct [
            ("sub", .struct [
              ("arr", .array [.scalar (.int .u16 a0), .scalar (.int .u16 a1),
                              .scalar (.int .u16 a2New), .scalar (.int .u16 a3)]),
              ("flag", .bitField bfBs bfVal)]),
            ("u", .unionActive "freq" (.scalar (.int .u16 freqVal)) []),
            ("tag", .scalar (.int .u32 tagV))]) ∗ R) F := by
  let pktVal : CVal :=
    .struct [
      ("sub", .struct [
        ("arr", .array [.scalar (.int .u16 a0), .scalar (.int .u16 a1),
                        .scalar (.int .u16 a2), .scalar (.int .u16 a3)]),
        ("flag", .bitField bfBs bfVal)]),
      ("u", .unionActive "freq" (.scalar (.int .u16 freqVal)) []),
      ("tag", .scalar (.int .u32 tagV))]
  -- Focus `s->sub.arr[2]` in ONE tactic step using `pcm_focus_field`!
  have hFoc : packetLayout.toPProp packetEnv b o Frac.full pktVal ⊢
      (CLayout.scalar (.int .u16) 2 2).toPProp packetEnv b (o + 4) Frac.full (.scalar (.int .u16 a2)) ∗
      pforall fun v' =>
        (CLayout.scalar (.int .u16) 2 2).toPProp packetEnv b (o + 4) Frac.full v' -∗
        packetLayout.toPProp packetEnv b o Frac.full
          (updatePath packetLayout pktVal [.field "sub", .field "arr", .index 2] v') := by
    pcm_focus_field
  have hBorrow : packetLayout.toPProp packetEnv b o Frac.full pktVal ⊢
      PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2) ∗
      (PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2New) -∗
        packetLayout.toPProp packetEnv b o Frac.full
          (updatePath packetLayout pktVal [.field "sub", .field "arr", .index 2]
            (CVal.scalar (.int .u16 a2New)))) :=
    hFoc.trans (psep_mono_right (pforall_elim (CVal.scalar (.int .u16 a2New))))
  have hs1 : PCMSt m (BlockInfo b bm ∗
      PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2) ∗
      ((PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2New) -∗
          packetLayout.toPProp packetEnv b o Frac.full
            (updatePath packetLayout pktVal [.field "sub", .field "arr", .index 2]
              (CVal.scalar (.int .u16 a2New)))) ∗ R)) F := by
    refine hs.conseq ?_
    refine (psep_mono_right (psep_mono_left hBorrow)).trans ?_
    pcm_cancel
  obtain ⟨m', hwr, hs2⟩ := PCMSt.writeVal hs1 hrw rfl (encodeTyped?_int .u16 a2New)
  refine ⟨m', hwr, hs2.conseq ?_⟩
  calc BlockInfo b bm ∗ PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2New) ∗
        ((PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2New) -∗
            packetLayout.toPProp packetEnv b o Frac.full
              (updatePath packetLayout pktVal [.field "sub", .field "arr", .index 2]
                (CVal.scalar (.int .u16 a2New)))) ∗ R)
      ⊢ BlockInfo b bm ∗
          (((PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2New) -∗
              packetLayout.toPProp packetEnv b o Frac.full
                (updatePath packetLayout pktVal [.field "sub", .field "arr", .index 2]
                  (CVal.scalar (.int .u16 a2New)))) ∗
            PointsTo packetEnv b (o + 4) Frac.full (.int .u16) (.int .u16 a2New)) ∗ R) := by pcm_cancel
    _ ⊢ BlockInfo b bm ∗
          packetLayout.toPProp packetEnv b o Frac.full
            (updatePath packetLayout pktVal [.field "sub", .field "arr", .index 2]
              (CVal.scalar (.int .u16 a2New))) ∗ R :=
          psep_mono_right (psep_mono_left (pwand_mp _ _))

/-- Test 5c: Union view switch `s->u.freq` ↔ `s->u.code` via `CLayout.union_switch_scalar`! -/
theorem test_layout_union_switch
    {b o : Nat} {bm : BlockMeta} {q : Frac} {v : BitVec 16}
    (hal : (bm.baseAddr.toNat + o) % 2 = 0) (hbound : o + 2 ≤ bm.size) :
    let dualL : CLayout := .union 2 2 1
      [("freq", .int .u16, .scalar (.int .u16) 2 2),
       ("code", .int .u16, .scalar (.int .u16) 2 2)]
    BlockInfo b bm ∗ dualL.toPProp packetEnv b o q (.unionActive "freq" (.scalar (.int .u16 v)) []) ⊣⊢
    BlockInfo b bm ∗ dualL.toPProp packetEnv b o q (.unionActive "code" (.scalar (.int .u16 v)) []) := by
  intro dualL
  have henc := encodeTyped?_int .u16 v
  have hlen : (Mem.encodeInt .u16 v).length = 2 := encodeInt_length .u16 v
  have halU16 : (bm.baseAddr.toNat + o) % alignofTy packetEnv (.int .u16) = 0 := by
    simpa [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits] using hal
  exact CLayout.union_switch_scalar rfl rfl rfl henc henc halU16 halU16 (by rw [hlen]; exact hbound)

/-- Test 5d: `pcm_unfold_struct` unfolds `packetLayout` cleanly into all 7 leaf assertions! -/
example {b o : Nat} {q : Frac} {a0 a1 a2 a3 uV : BitVec 16} {bfBs : List MemByte} {bfVal : Val}
    {tagV : BitVec 32} :
    packetLayout.toPProp packetEnv b o q
      (.struct [
        ("sub", .struct [
          ("arr", .array [.scalar (.int .u16 a0), .scalar (.int .u16 a1),
                          .scalar (.int .u16 a2), .scalar (.int .u16 a3)]),
          ("flag", .bitField bfBs bfVal)]),
        ("u", .unionActive "freq" (.scalar (.int .u16 uV)) []),
        ("tag", .scalar (.int .u32 tagV))])
    ⊢
    PointsTo packetEnv b o q (.int .u16) (.int .u16 a0) ∗
    PointsTo packetEnv b (o + 2) q (.int .u16) (.int .u16 a1) ∗
    PointsTo packetEnv b (o + 4) q (.int .u16) (.int .u16 a2) ∗
    PointsTo packetEnv b (o + 6) q (.int .u16) (.int .u16 a3) ∗
    BitFieldAt b (o + 8) q (.int .u16) 12 0 bfBs bfVal ∗
    PointsTo packetEnv b (o + 10) q (.int .u16) (.int .u16 uV) ∗
    PointsTo packetEnv b (o + 12) q (.int .u32) (.int .u32 tagV) := by
  unfold packetLayout
  pcm_unfold_struct
  have hnil : PointsToRaw b (o + 10 + 2) q [] ⊢ pemp := (PointsToRaw_nil _ _ _).mp
  refine (psep_mono_right (psep_mono_left (psep_mono_right hnil))).trans ?_
  pcm_cancel

/-! ## Test 6: Inductive Representation Predicates (`BigSep`, `LSeg`/`LList`, `DynVec`, `RingBuf`) -/

/-- Test 6a (`BigSep`): `qsort`-style array swap & permutation equivalence via `bigSep_perm`,
`bigSep_swap`, and `bigSep_focus_pair_wand`! -/
theorem test_bigSep_qsort_swap
    {P : Nat → PProp} {a b c d : Nat} :
    (bigSep P [a, b, c, d] ⊣⊢ bigSep P [a, d, c, b]) ∧
    (bigSep P [a, b, c, d] ⊣⊢ bigSep P [d, b, a, c]) ∧
    (bigSep P [a, b, c, d] ⊢
      P a ∗ P c ∗ pforall fun a' => pforall fun c' =>
        P a' ∗ P c' -∗ bigSep P [a', b, c', d]) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using bigSep_swap P (xs := [a, b, c, d]) (i := 1) (j := 3) (by simp) (by simp)
  · refine bigSep_perm P ?_
    have h1 : [a, b, c, d].Perm [b, a, c, d] := List.Perm.swap b a [c, d]
    have h2 : [b, a, c, d].Perm [b, a, d, c] := List.Perm.cons b (List.Perm.cons a (List.Perm.swap d c []))
    have h3 : [b, a, d, c].Perm [b, d, a, c] := List.Perm.cons b (List.Perm.swap d a [c])
    have h4 : [b, d, a, c].Perm [d, b, a, c] := List.Perm.swap d b [a, c]
    exact h1.trans (h2.trans (h3.trans h4))
  · simpa using bigSep_focus_pair_wand P (xs := [a, b, c, d]) (i := 0) (j := 2)
      (by simp) (by simp) (by decide)

/-- Concrete boxed heap node predicate (`struct Node { uint32_t val; struct Node *next; };`). -/
private def BoxedNode (b : BlockId) (v : BitVec 32) (nxt : Val) : PProp :=
  Dealloc b 16 .heap ∗
  PointsTo [] b 0 Frac.full (.int .u32) (.int .u32 v) ∗
  PointsTo [] b 8 Frac.full (.ptr .void) nxt

/-- Test 6b (`LSeg` & `LList`): segment transitivity (`lseg_append`), `llist_push`, `llist_pop`,
and head magic-wand focus (`llist_focus_head_wand`) on concrete `BoxedNode` lists! -/
theorem test_lseg_llist_ops
    {b1 b2 : BlockId} {v1 v2 v3 v1' : BitVec 32} :
    (LSeg BoxedNode (.ptr b1 0) (.ptr b2 0) [v1] ∗
      LSeg BoxedNode (.ptr b2 0) .null [v2, v3] ⊢
      LList BoxedNode (.ptr b1 0) [v1, v2, v3]) ∧
    (BoxedNode b1 v1 (.ptr b2 0) ∗ LList BoxedNode (.ptr b2 0) [v2] ⊢
      LList BoxedNode (.ptr b1 0) [v1, v2]) ∧
    (LList BoxedNode (.ptr b1 0) [v1, v2] ⊢
      pexists fun nxt =>
        BoxedNode b1 v1 nxt ∗
        (BoxedNode b1 v1' nxt -∗ LList BoxedNode (.ptr b1 0) [v1', v2])) ∧
    (LList BoxedNode (.ptr b1 0) [v1', v2] ⊢
      pexists fun nxt => BoxedNode b1 v1' nxt ∗ LList BoxedNode nxt [v2]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lseg_append BoxedNode (.ptr b1 0) (.ptr b2 0) .null [v1] [v2, v3]
  · exact llist_push BoxedNode b1 v1 (.ptr b2 0) [v2]
  · refine (llist_focus_head_wand BoxedNode b1 v1 [v2]).trans ?_
    exact pexists_elim fun nxt => pexists_intro nxt (psep_mono_right (pforall_elim v1'))
  · refine (llist_pop BoxedNode (.ptr b1 0) v1' [v2]).trans ?_
    refine pexists_elim fun b' => pexists_elim fun nxt => ppure_sep_left fun hEq => ?_
    injection hEq with hb _
    subst hb
    exact pexists_intro nxt (Entails.refl _)

/-- Test 6c (`DynVec`): complete lifecycle of a typed `u32` dynamic vector:
alloc(cap=2) → push `v0` → push `v1` → borrow & read element 0 → `realloc` grow(cap 2 → 4)
preserving `[v0, v1]` → push `v2` into fresh slack → pop `v2` → free! -/
theorem test_dynVec_lifecycle
    {m0 : Mem} {base1 base2 : UInt64} {v0 v1 v2 : BitVec 32} {R : PProp} {F : Heaplet}
    (hs0 : PCMSt m0 R F)
    (hba1 : base1.toNat % 16 = 0) (hba2 : base2.toNat % 16 = 0) :
    let res1 := m0.alloc 8 16 .rw .heap base1 (fun _ => .undef) (by decide) (by decide) hba1
    let b1 := res1.1
    let m1 := res1.2
    ∃ (m2 m3 m4 m5 m6 m7 : Mem) (b2 : BlockId) (bm2 : BlockMeta),
      Sem.writeVal m1 b1 0 (.int .u32) (.int .u32 v0) = some m2 ∧
      Sem.writeVal m2 b1 4 (.int .u32) (.int .u32 v1) = some m3 ∧
      Sem.readVal [] m3 b1 0 (.int .u32) = some (.int .u32 v0) ∧
      m4.free b1 = some m5 ∧
      Sem.writeVal m5 b2 8 (.int .u32) (.int .u32 v2) = some m6 ∧
      PCMSt m6 (DynVec [] b2 bm2 (.int .u32) 4
        [.int .u32 v0, .int .u32 v1, .int .u32 v2] ∗ R) F ∧
      m6.free b2 = some m7 ∧
      PCMSt m7 R F := by
  intro res1 b1 m1
  let bm1 : BlockMeta := ⟨8, 16, .rw, .heap, base1⟩
  have hszU32 : sizeofTy [] (.int .u32) = 4 := by
    simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have halU32 : alignofTy [] (.int .u32) = 4 := by
    simp [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
  have hba1_4 : base1.toNat % alignofTy [] (.int .u32) = 0 := by rw [halU32]; omega
  have hba2_4 : base2.toNat % alignofTy [] (.int .u32) = 0 := by rw [halU32]; omega
  have hdiv4 : alignofTy [] (.int .u32) ∣ sizeofTy [] (.int .u32) := by
    rw [halU32, hszU32]; exact ⟨1, rfl⟩
  have hs1raw := PCMSt.alloc hs0 8 16 .rw .heap base1 (fun _ => .undef) (by decide) (by decide) hba1
  have hs1 : PCMSt m1 (DynVec [] b1 bm1 (.int .u32) 2 [] ∗ R) F := by
    refine hs1raw.conseq ?_
    have hOf := DynVec_of_alloc (tags := []) (b := b1) (cap := 2) (bm := bm1) (el := .int .u32)
      (raw := (List.range 8).map fun _ => .undef)
      (by simp [bm1, hszU32]) rfl rfl hba1_4 hdiv4 (by simp [hszU32])
    rw [hszU32] at hOf
    calc Dealloc b1 8 .heap ∗ BlockInfo b1 bm1 ∗
          PointsToRaw b1 0 Frac.full ((List.range 8).map fun _ => .undef) ∗ R
        ⊢ (Dealloc b1 (2 * 4) .heap ∗ BlockInfo b1 bm1 ∗
            PointsToRaw b1 0 Frac.full ((List.range 8).map fun _ => .undef)) ∗ R := by pcm_cancel
      _ ⊢ DynVec [] b1 bm1 (.int .u32) 2 [] ∗ R := psep_mono_left hOf
  -- Push v0 at index 0 (offset 0)
  obtain ⟨m2, hwr0, hs2⟩ :=
    PCMSt.dynVec_push_in_cap hs1 (by simp) rfl (encodeTyped?_int .u32 v0)
  simp only [List.nil_append, List.length_nil] at hwr0 hs2
  -- Push v1 at index 1 (offset 4)
  obtain ⟨m3, hwr1, hs3⟩ :=
    PCMSt.dynVec_push_in_cap hs2 (by simp) rfl (encodeTyped?_int .u32 v1)
  simp only [List.cons_append, List.nil_append, List.length_singleton] at hwr1 hs3
  rw [hszU32] at hwr1
  -- Borrow element 0 via `dynVec_focus_elem_wand` and read `v0`!
  have hrd0 : Sem.readVal [] m3 b1 0 (.int .u32) = some (.int .u32 v0) := by
    have hsFoc := hs3.conseq (psep_mono_left
      (dynVec_focus_elem_wand (tags := []) (b := b1) (cap := 2) (bm := bm1) (el := .int .u32)
        (vs := [.int .u32 v0, .int .u32 v1]) (i := 0) (by simp)))
    have hsFoc' : PCMSt m3
        (PointsTo [] b1 0 Frac.full (.int .u32) (.int .u32 v0) ∗
          ((pforall fun v' =>
            PointsTo [] b1 (0 * sizeofTy [] (.int .u32)) Frac.full (.int .u32) v' -∗
              DynVec [] b1 bm1 (.int .u32) 2 ([.int .u32 v0, .int .u32 v1].set 0 v')) ∗ R)) F := by
      refine hsFoc.conseq ?_
      simp only [Nat.zero_mul, List.getElem_cons_zero]
      exact (psep_assoc _ _ _).mp
    exact PCMSt.readVal hsFoc'
  -- `realloc` grow cap 2 → cap 4 (`newCap * 4 = 16` bytes) preserving `[v0, v1]`!
  have h16lt : 4 * sizeofTy [] (.int .u32) < ptrDiffLimit := by
    rw [hszU32]; decide
  obtain ⟨raw, m4, m5, _, _, hfree1, hs5⟩ :=
    PCMSt.dynVec_realloc_grow hs3 (newCap := 4) (align := 16) (base := base2)
      (by decide) h16lt (by decide) hba2 hba2_4
  let res2 := m3.alloc (4 * sizeofTy [] (.int .u32)) 16 .rw .heap base2 (fun _ => .undef)
    h16lt (by decide) hba2
  let b2 := res2.1
  let bm2 : BlockMeta := ⟨4 * sizeofTy [] (.int .u32), 16, .rw, .heap, base2⟩
  -- Push v2 into fresh slack at index 2 (offset 8) of new block `b2`!
  obtain ⟨m6, hwr2, hs6⟩ :=
    PCMSt.dynVec_push_in_cap hs5 (by simp) rfl (encodeTyped?_int .u32 v2)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hwr2 hs6
  -- Pop `v2` via `dynVec_pop`, then free `b2`!
  have hs6Pop : PCMSt m6 (DynVec [] b2 bm2 (.int .u32) 4 [.int .u32 v0, .int .u32 v1] ∗ R) F :=
    hs6.conseq (psep_mono_left (dynVec_pop (vs := [.int .u32 v0, .int .u32 v1]) (last := .int .u32 v2)))
  obtain ⟨m7, hfree2, hs7⟩ := PCMSt.dynVec_free hs6Pop
  have hwr0' : Sem.writeVal m1 b1 0 (.int .u32) (.int .u32 v0) = some m2 := by simpa using hwr0
  have hwr1' : Sem.writeVal m2 b1 4 (.int .u32) (.int .u32 v1) = some m3 := by simpa using hwr1
  have hwr2' : Sem.writeVal m5 b2 8 (.int .u32) (.int .u32 v2) = some m6 := by
    have hEq : (2 : Int64) * Int64.ofInt (IntKind.u32.bytes : Int) = 8 := by decide
    simpa [b2, res2, Mem.alloc, hEq] using hwr2
  exact ⟨m2, m3, m4, m5, m6, m7, b2, bm2, hwr0', hwr1', hrd0, hfree1, hwr2', hs6, hfree2, hs7⟩

/-- Test 6d (`RingBuf`): concrete circular buffer of capacity 4 starting at `head = 2`:
1. Push `bA` (offset 2, contiguous) → push `bB` (offset 3, contiguous),
2. Push `bC` (**WRAP-AROUND** to offset 0, contiguous → wrapped!),
3. Push `bD` (offset 1, stays wrapped, buffer now full `[bA, bB, bC, bD]`),
4. Borrow wrapped element `i = 2` (`bC` at physical offset `(2 + 2) % 4 = 0`) via `ringBuf_focus_wand`,
   overwrite `bC → bC'` in place, and close the `-∗` wand,
5. Pop `bA` (offset 2, `head: 2 → 3`, stays wrapped),
6. Pop `bB` (offset 3, **UNWRAP** `head: 3 → 0`, wrapped → contiguous!),
7. Pop `bC'` (offset 0, `head: 0 → 1`, contiguous), reading the mutated byte `bC'`! -/
theorem test_ringBuf_wraparound_push_focus_pop
    {m0 : Mem} {b o : Nat} {bm : BlockMeta} {bA bB bC bC' bD : MemByte}
    {R : PProp} {F : Heaplet}
    (hrw : bm.perm = .rw)
    (hs0 : PCMSt m0 (BlockInfo b bm ∗ Uninit b o 4 ∗ R) F) :
    ∃ m1 m2 m3 m4 m5,
      m0.writeBytes b (Int64.ofInt ((o + 2) : Int)) [bA] = some m1 ∧
      m1.writeBytes b (Int64.ofInt ((o + 3) : Int)) [bB] = some m2 ∧
      m2.writeBytes b (Int64.ofInt ((o + 0) : Int)) [bC] = some m3 ∧
      m3.writeBytes b (Int64.ofInt ((o + 1) : Int)) [bD] = some m4 ∧
      m4.writeBytes b (Int64.ofInt ((o + 0) : Int)) [bC'] = some m5 ∧
      m5.readBytes b (Int64.ofInt ((o + 2) : Int)) 1 = some [bA] ∧
      m5.readBytes b (Int64.ofInt ((o + 3) : Int)) 1 = some [bB] ∧
      m5.readBytes b (Int64.ofInt ((o + 0) : Int)) 1 = some [bC'] ∧
      PCMSt m5 (BlockInfo b bm ∗ RingBuf b o 4 1 [bD] ∗ R) F := by
  have hsRB0 : PCMSt m0 (BlockInfo b bm ∗ RingBuf b o 4 2 [] ∗ R) F :=
    hs0.conseq (psep_mono_right (psep_mono_left (ringBuf_empty (by decide) (by decide)).mp))
  -- 1. Push bA at (2 + 0) % 4 = 2
  obtain ⟨m1, hw1, hs1⟩ := PCMSt.ringBuf_push hsRB0 hrw (x := bA) (by simp)
  simp only [List.nil_append, List.length_nil] at hw1 hs1
  -- 2. Push bB at (2 + 1) % 4 = 3
  obtain ⟨m2, hw2, hs2⟩ := PCMSt.ringBuf_push hs1 hrw (x := bB) (by simp)
  simp only [List.cons_append, List.nil_append, List.length_singleton] at hw2 hs2
  -- 3. Push bC at (2 + 2) % 4 = 0 (WRAP-AROUND!)
  obtain ⟨m3, hw3, hs3⟩ := PCMSt.ringBuf_push hs2 hrw (x := bC) (by simp)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hw3 hs3
  -- 4. Push bD at (2 + 3) % 4 = 1 (WRAPPED!)
  obtain ⟨m4, hw4, hs4⟩ := PCMSt.ringBuf_push hs3 hrw (x := bD) (by simp)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hw4 hs4
  -- 5. Focus wrapped element i = 2 (physical offset `(2 + 2) % 4 = 0`), overwrite `bC → bC'`, restore wand!
  have hFoc := ringBuf_focus_wand (b := b) (o := o) (cap := 4) (head := 2)
    (xs := [bA, bB, bC, bD]) (i := 2) (by simp)
  have hsFoc : PCMSt m4 (BlockInfo b bm ∗ PointsToRaw b (o + 0) Frac.full [bC] ∗
      ((PointsToRaw b (o + 0) Frac.full [bC'] -∗ RingBuf b o 4 2 [bA, bB, bC', bD]) ∗ R)) F := by
    refine hs4.conseq ?_
    have hFoc' : RingBuf b o 4 2 [bA, bB, bC, bD] ⊢
        PointsToRaw b (o + 0) Frac.full [bC] ∗
        (PointsToRaw b (o + 0) Frac.full [bC'] -∗ RingBuf b o 4 2 [bA, bB, bC', bD]) := by
      simpa using hFoc.trans (psep_mono_right (pforall_elim bC'))
    refine (psep_mono_right (psep_mono_left hFoc')).trans ?_
    pcm_cancel
  obtain ⟨m5, hw5, hs5Raw⟩ := PCMSt.writeBytes hsFoc hrw (bs' := [bC']) rfl (by simp)
  have hs5 : PCMSt m5 (RingBuf b o 4 2 [bA, bB, bC', bD] ∗ (BlockInfo b bm ∗ R)) F := by
    refine hs5Raw.conseq ?_
    calc BlockInfo b bm ∗ PointsToRaw b (o + 0) Frac.full [bC'] ∗
          ((PointsToRaw b (o + 0) Frac.full [bC'] -∗ RingBuf b o 4 2 [bA, bB, bC', bD]) ∗ R)
        ⊢ ((PointsToRaw b (o + 0) Frac.full [bC'] -∗ RingBuf b o 4 2 [bA, bB, bC', bD]) ∗
            PointsToRaw b (o + 0) Frac.full [bC']) ∗ (BlockInfo b bm ∗ R) := by pcm_cancel
      _ ⊢ RingBuf b o 4 2 [bA, bB, bC', bD] ∗ (BlockInfo b bm ∗ R) :=
            psep_mono_left (pwand_mp _ _)
  -- 6. Pop bA at offset o + 2 (`head: 2 → 3`)
  obtain ⟨hr1, hsPop1⟩ := PCMSt.ringBuf_pop hs5
  -- 7. Pop bB at offset o + 3 (`head: 3 → 0`, UNWRAP!)
  obtain ⟨hr2, hsPop2⟩ := PCMSt.ringBuf_pop hsPop1
  -- 8. Pop bC' at offset o + 0 (`head: 0 → 1`)
  obtain ⟨hr3, hsPop3⟩ := PCMSt.ringBuf_pop hsPop2
  have hw1' : m0.writeBytes b (Int64.ofInt ((o + 2) : Int)) [bA] = some m1 := by simpa using hw1
  have hw2' : m1.writeBytes b (Int64.ofInt ((o + 3) : Int)) [bB] = some m2 := by simpa using hw2
  have hw3' : m2.writeBytes b (Int64.ofInt ((o + 0) : Int)) [bC] = some m3 := by simpa using hw3
  have hw4' : m3.writeBytes b (Int64.ofInt ((o + 1) : Int)) [bD] = some m4 := by simpa using hw4
  have hw5' : m4.writeBytes b (Int64.ofInt ((o + 0) : Int)) [bC'] = some m5 := by simpa using hw5
  have hr1' : m5.readBytes b (Int64.ofInt ((o + 2) : Int)) 1 = some [bA] := by simpa using hr1
  have hr2' : m5.readBytes b (Int64.ofInt ((o + 3) : Int)) 1 = some [bB] := by simpa using hr2
  have hr3' : m5.readBytes b (Int64.ofInt ((o + 0) : Int)) 1 = some [bC'] := by simpa using hr3
  exact ⟨m1, m2, m3, m4, m5, hw1', hw2', hw3', hw4', hw5', hr1', hr2', hr3',
    hsPop3.conseq (by pcm_cancel)⟩

end SepLogic.PCM.Phase2Tests
