import Logic.Interface
import Curl.Code.CurlxStrcopy

/-!
# Opaque-Barrier Proof of `curl/lib/curlx/strcopy.c` (`Curl.Proof.CurlxStrcopy`)

Mechanically verifies the real upstream `curlx_strcopy` function translated into
`Curl.Code.CurlxStrcopy.tu` strictly across the opaque program-logic barrier:
- NEVER imports `Semantics`, `Logic.Soundness`, or `Spec`.
- Proves memory safety AND exact functional behavior across all 3 paths:
  1. `slen < dsize`: `memcpy(dest, src, slen)` followed by `dest[slen] = 0`;
  2. `slen ≥ dsize ∧ dsize > 0`: truncation NUL-termination `dest[0] = 0`;
  3. `dsize = 0`: safe no-op.
-/

namespace Curl.Proof.CurlxStrcopy

open Core Logic.Interface Logic.Interface.VCGen Logic.Interface.Libc Curl.Code.CurlxStrcopy

/-- Pure expected post-call destination buffer contents for `curlx_strcopy`. -/
def strcopyResult (dstOld srcBs : List (Option UInt8)) : List (Option UInt8) :=
  if srcBs.length < dstOld.length then
    srcBs ++ [some 0] ++ dstOld.drop (srcBs.length + 1)
  else if 0 < dstOld.length then
    [some 0] ++ dstOld.drop 1
  else
    dstOld

/-- Internal (0 TCB) function summary for `void curlx_strcopy(char *dest, size_t dsize, const char *src, size_t slen)`.
Separating conjunction `ByteSlice bd doff dstOld ∗ ByteSlice bs soff srcBs` enforces
non-overlap for `memcpy`, while preserving arbitrary caller block metadata `M` verbatim. -/
def strcopySummary (L : CProgramLogic)
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp L.Heap) : FnSummary L.Heap where
  paramTys := [.ptr (.int .i8), .int .u64, .ptr (.const_ (.int .i8)), .int .u64]
  retTy := .void
  variadic := false
  pre args :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg
      (∃ dlo dhi slo shi,
        args = [.ptr bd doff dlo dhi, .int .u64 dstOld.length,
                .ptr bs soff slo shi, .int .u64 srcBs.length] ∧
        dstOld.length < 2 ^ 63 ∧ srcBs.length < 2 ^ 63 ∧ dsz < 2 ^ 63 ∧ ssz < 2 ^ 63 ∧
        0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + dstOld.length ≤ dhi ∧ dhi ≤ dsz ∧
        0 ≤ soff ∧ slo ≤ soff.toNat ∧ soff.toNat + srcBs.length ≤ shi ∧ shi ≤ ssz) ∗
    (M ∗ (L.ByteSlice bd doff dstOld ∗ L.ByteSlice bs soff srcBs))
  post _args rv :=
    letI : SepAlg L.Heap := L.sepAlg
    @IProp.pure L.Heap L.sepAlg (rv = .void) ∗
    (M ∗ (L.ByteSlice bd doff (strcopyResult dstOld srcBs) ∗ L.ByteSlice bs soff srcBs))

/-- Full opaque-barrier proof of `curl/lib/curlx/strcopy.c:curlx_strcopy`. -/
theorem curlx_strcopy_valid (L : CProgramLogic) (prog : Program)
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp L.Heap)
    (hFind : prog.findFn? ⟨none, "curlx_strcopy"⟩ = some tu.fns[0]!)
    (hExtMemcpy : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hMem : MemStrAxioms L)
    (hM : ∀ h, M h → L.WritableBlock bd dsz h ∧ L.ReadableBlock bs ssz h) :
    L.FnValid prog ⟨none, "curlx_strcopy"⟩
      (strcopySummary L bd bs dsz ssz doff soff dstOld srcBs M) := by
  letI : SepAlg L.Heap := L.sepAlg
  let fn := tu.fns[0]!
  apply L.fnValid_of_wp_void prog fn _ hFind rfl rfl (by decide) rfl rfl
  intro args _ _
  dsimp only
  intro h hpre
  rcases hpre with ⟨hP, hRest, _, heqP,
    ⟨⟨dlo, dhi, slo, shi, rfl, hdLt, hsLt, hdszLt, hsszLt, hdoff, hdlo, hdhi, hdsz, hsoff, hslo, hshi, hssz⟩, rfl⟩,
    hBody⟩
  change h = L.sepAlg.op L.sepAlg.emp hRest at heqP
  rw [L.sepAlg.op_emp_left] at heqP
  subst heqP
  let initEnv : AbsEnv := AbsEnv.ofFn (fun name =>
    ((fn.params.map (·.1)).zip
      [.ptr bd doff dlo dhi, .int .u64 dstOld.length,
       .ptr bs soff slo shi, .int .u64 srcBs.length]).lookup name)
  have hDest : initEnv "dest" = some (.ptr bd doff dlo dhi) := rfl
  have hDsize : initEnv "dsize" = some (.int .u64 dstOld.length) := rfl
  have hSrc : initEnv "src" = some (.ptr bs soff slo shi) := rfl
  have hSlen : initEnv "slen" = some (.int .u64 srcBs.length) := rfl
  -- 1. Strip `DEBUGASSERT(...)` empty `do {} while (0)` loop
  apply noop_do_while_zero_seq_wp L prog fn _ _ _ initEnv h
  -- 2. Branch on `if (slen < dsize)`
  by_cases hlt : srcBs.length < dstOld.length
  · -- Branch A: `slen < dsize`
    have hltI : (srcBs.length : Int) < (dstOld.length : Int) := by omega
    apply L.wp_if prog fn _ _ _ (.int .i32 1) true _ _ initEnv
    · simp [PureEval.evalExpr, hSlen, hDsize,
        evalIntBin_u64_lt (a := srcBs.length) (b := dstOld.length) (by omega) (by omega) (by omega) (by omega),
        hltI]
    · rfl
    simp only [↓reduceIte]
    -- 2a. `memcpy(dest, src, slen)` on the prefix `dstOld.take srcBs.length`
    apply L.wp_seq prog fn
    have hFocusPre :
        ((M ∗ (L.ByteSlice bd doff (dstOld.take srcBs.length) ∗ L.ByteSlice bs soff srcBs)) ∗
          L.ByteSlice bd (doff + srcBs.length) (dstOld.drop srcBs.length)) h := by
      have hsp := IProp.sep_mono (IProp.entails_refl M)
        (IProp.sep_mono
          (fun h1 h1P => by
            have := L.byteSlice_split bd doff (dstOld.take srcBs.length) (dstOld.drop srcBs.length) h1
              (by rwa [List.take_append_drop])
            have htl : (dstOld.take srcBs.length).length = srcBs.length := by simp; omega
            rwa [htl] at this)
          (IProp.entails_refl _)) h hBody
      exact SepExpr.cancel_eq
        (fun (k : Nat) => match k with
          | 0 => M
          | 1 => L.ByteSlice bd doff (dstOld.take srcBs.length)
          | 2 => L.ByteSlice bd (doff + srcBs.length) (dstOld.drop srcBs.length)
          | _ => L.ByteSlice bs soff srcBs)
        (.sep (.atom 0) (.sep (.sep (.atom 1) (.atom 2)) (.atom 3)))
        (.sep (.sep (.atom 0) (.sep (.atom 1) (.atom 3))) (.atom 2))
        (by decide) h hsp
    apply L.wp_call_ext_direct prog fn (some "__t0") ⟨none, "memcpy"⟩ (.ptr .void)
      [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [.cast (.ptr .void) (.var "dest" (.ptr (.int .i8))),
       .cast (.ptr (.const_ .void)) (.var "src" (.ptr (.const_ (.int .i8)))),
       .var "slen" (.int .u64)]
      [.ptr bd doff dlo dhi, .ptr bs soff slo shi, .int .u64 srcBs.length]
      (memcpySummary L bd bs dsz ssz doff soff (dstOld.take srcBs.length) srcBs M)
      _ _ initEnv
      hExtMemcpy (hMem.hMemcpy bd bs dsz ssz doff soff (dstOld.take srcBs.length) srcBs M hM)
      rfl rfl rfl
      (by simp [PureEval.evalExprList, PureEval.evalExpr, hDest, hSrc, hSlen,
            PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?])
      (by simp)
      (fun t v hm => by
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_succ_cons, List.take_zero,
          List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rfl
        · exact evalCast_u64_of_bounds (by omega) (by omega))
      (fun d hd rv _ hpost => by
        cases hd
        rcases hpost with ⟨_, _, _, _, ⟨hhead, _⟩, _⟩
        simp only [List.head?, Option.some.injEq] at hhead
        subst hhead; rfl)
    refine IProp.sep_mono
      (fun h1 h1P => ⟨L.sepAlg.emp, h1, L.sepAlg.compat_emp_left h1, (L.sepAlg.op_emp_left h1).symm,
        ⟨⟨dlo, dhi, slo, shi, rfl, by simp; omega, hsLt, hdoff, hdlo, by omega, hdsz, hsoff, hslo, hshi, hssz⟩, rfl⟩,
        h1P⟩)
      ?_ h hFocusPre
    intro hTail hTailP rv hPost hcPost ⟨hEmp, hPostBody, _, heqPost, ⟨_, hEmpEq⟩, hPostM⟩
    change hEmp = L.sepAlg.emp at hEmpEq
    subst hEmpEq
    change hPost = L.sepAlg.op L.sepAlg.emp hPostBody at heqPost
    rw [L.sepAlg.op_emp_left] at heqPost
    subst heqPost
    let env1 := initEnv.update "__t0" rv
    -- 2b. `__t1 = (i8)0; *(dest + slen) = __t1;`
    apply L.wp_seq prog fn
    apply L.wp_setLocal prog fn "__t1" (.cast (.int .i8) (.intLit .i32 0)) (.int .i8 0) (.int .i8 0)
    · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
        evalCast_i8_of_bounds (v := 0) (by omega) (by omega)]
    · exact evalCast_i8_of_bounds (k := .i8) (v := 0) (by omega) (by omega)
    let env2 := env1.update "__t1" (.int .i8 0)
    have hDest2 : env2 "dest" = some (.ptr bd doff dlo dhi) := rfl
    have hSlen2 : env2 "slen" = some (.int .u64 srcBs.length) := rfl
    have hT1 : env2 "__t1" = some (.int .i8 0) := rfl
    have hDropPos : 0 < (dstOld.drop srcBs.length).length := by simp; omega
    have hDropCons : dstOld.drop srcBs.length =
        [dstOld[srcBs.length]'hlt] ++ dstOld.drop (srcBs.length + 1) := by
      rw [List.drop_eq_getElem_cons hlt]; rfl
    have hTailSplit : (L.ByteSlice bd (doff + srcBs.length) [dstOld[srcBs.length]'hlt] ∗
        L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1))) hTail := by
      rw [hDropCons] at hTailP
      have hsp := L.byteSlice_split bd (doff + srcBs.length) [dstOld[srcBs.length]'hlt]
        (dstOld.drop (srcBs.length + 1)) hTail hTailP
      simpa using hsp
    have hAll2 : (L.ByteSlice bd (doff + srcBs.length) [dstOld[srcBs.length]'hlt] ∗
        ((M ∗ (L.ByteSlice bd doff srcBs ∗ L.ByteSlice bs soff srcBs)) ∗
          L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1))))
        (L.sepAlg.op hTail hPost) := by
      have h0 : ((L.ByteSlice bd (doff + srcBs.length) [dstOld[srcBs.length]'hlt] ∗
          L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1))) ∗
          (M ∗ (L.ByteSlice bd doff srcBs ∗ L.ByteSlice bs soff srcBs)))
          (L.sepAlg.op hTail hPost) :=
        ⟨hTail, hPost, hcPost, rfl, hTailSplit, hPostM⟩
      exact SepExpr.cancel_eq
        (fun (k : Nat) => match k with
          | 0 => L.ByteSlice bd (doff + srcBs.length) [dstOld[srcBs.length]'hlt]
          | 1 => L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1))
          | _ => M ∗ (L.ByteSlice bd doff srcBs ∗ L.ByteSlice bs soff srcBs))
        (.sep (.sep (.atom 0) (.atom 1)) (.atom 2))
        (.sep (.atom 0) (.sep (.atom 2) (.atom 1)))
        (by decide) _ h0
    have hWrAll : L.WritableBlock bd dsz (L.sepAlg.op hTail hPost) := by
      rcases hPostM with ⟨hM_, hS_, hcMS, heqPM, hMP, _⟩
      have hWrM := (hM hM_ hMP).1
      rw [heqPM] at hcPost ⊢
      exact L.writable_mono_right bd dsz hTail _ hcPost (L.writable_mono_left bd dsz hM_ hS_ hcMS hWrM)
    have hLiveDest : L.LivePtr (.ptr bd doff dlo dhi) (L.sepAlg.op hTail hPost) :=
      L.readable_livePtr bd dsz doff dlo dhi hdoff hdlo (by omega) hdsz _
        (L.writable_readable bd dsz _ hWrAll)
    have hdoff63 : doff + srcBs.length < 2 ^ 63 := by omega
    apply L.wp_store_byte prog fn
      (.ptrAdd (.var "dest" (.ptr (.int .i8))) (.int .i8) (.var "slen" (.int .u64)))
      [] [.ptr bd doff dlo dhi] [] .i8 (.var "__t1" (.int .i8))
      bd (doff + srcBs.length) dlo dhi dsz (dstOld[srcBs.length]'hlt) (.int .i8 0) 0 _ _ env2
      (Or.inl rfl)
      (by
        have hadd := evalPtrAdd_byte prog.tags (b := bd) (lo := dlo) (hi := dhi) (off := doff)
          (idx := srcBs.length) (by omega) hdoff63 (by omega) (by omega)
        simp [PureEval.evalRichExpr, PureEval.evalExpr, hDest2, hSlen2, PureEval.asInt?, hadd])
      (by simp [PureEval.evalExpr, hT1])
      (evalCast_i8_of_bounds (v := 0) (by omega) (by omega))
      (by omega) (by omega) (by omega) hdsz
    refine ⟨(fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hLiveDest),
      (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm), hWrAll, ?_⟩
    refine IProp.sep_mono (IProp.entails_refl _) ?_ _ hAll2
    intro hk hkP hp hcKP hByte
    have hComb : (((M ∗ (L.ByteSlice bd doff srcBs ∗ L.ByteSlice bs soff srcBs)) ∗
        L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1))) ∗
        L.ByteSlice bd (doff + srcBs.length) [some 0]) (L.sepAlg.op hk hp) :=
      ⟨hk, hp, hcKP, rfl, hkP, hByte⟩
    have hReord : (M ∗ ((L.ByteSlice bd doff srcBs ∗
        (L.ByteSlice bd (doff + srcBs.length) [some 0] ∗
          L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1)))) ∗
        L.ByteSlice bs soff srcBs)) (L.sepAlg.op hk hp) :=
      SepExpr.cancel_eq
        (fun (k : Nat) => match k with
          | 0 => M
          | 1 => L.ByteSlice bd doff srcBs
          | 2 => L.ByteSlice bs soff srcBs
          | 3 => L.ByteSlice bd (doff + srcBs.length + 1) (dstOld.drop (srcBs.length + 1))
          | _ => L.ByteSlice bd (doff + srcBs.length) [some 0])
        (.sep (.sep (.sep (.atom 0) (.sep (.atom 1) (.atom 2))) (.atom 3)) (.atom 4))
        (.sep (.atom 0) (.sep (.sep (.atom 1) (.sep (.atom 4) (.atom 3))) (.atom 2)))
        (by decide) _ hComb
    have hMerged : (M ∗ (L.ByteSlice bd doff (strcopyResult dstOld srcBs) ∗ L.ByteSlice bs soff srcBs))
        (L.sepAlg.op hk hp) := by
      simp only [strcopyResult, hlt, ↓reduceIte, List.append_assoc]
      refine IProp.sep_mono (IProp.entails_refl M) (IProp.sep_mono ?_ (IProp.entails_refl _)) _ hReord
      intro hx hxP
      have h1 := IProp.sep_mono (IProp.entails_refl _)
        (fun hy hyP => L.byteSlice_merge bd (doff + srcBs.length) [some 0]
          (dstOld.drop (srcBs.length + 1)) hy (by simpa using hyP)) hx hxP
      exact L.byteSlice_merge bd doff srcBs ([some 0] ++ dstOld.drop (srcBs.length + 1)) hx h1
    exact ⟨L.sepAlg.emp, L.sepAlg.op hk hp, L.sepAlg.compat_emp_left _, (L.sepAlg.op_emp_left _).symm,
      ⟨rfl, rfl⟩, hMerged⟩
  · -- Branch B: `¬ (slen < dsize)`
    have hltI : ¬ ((srcBs.length : Int) < (dstOld.length : Int)) := by omega
    apply L.wp_if prog fn _ _ _ (.int .i32 0) false _ _ initEnv
    · simp [PureEval.evalExpr, hSlen, hDsize,
        evalIntBin_u64_lt (a := srcBs.length) (b := dstOld.length) (by omega) (by omega) (by omega) (by omega),
        hltI]
    · rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hdPos : 0 < dstOld.length
    · -- Sub-branch B1: `dsize > 0` -> `dest[0] = 0`
      have hne0 : ((dstOld.length : Int) != 0) = true := bne_iff_ne.mpr (by omega)
      apply L.wp_if prog fn _ _ _ (.int .u64 dstOld.length) true _ _ initEnv
      · simp [PureEval.evalExpr, hDsize]
      · simp [PureEval.isTruthy, hne0]
      simp only [↓reduceIte]
      apply L.wp_seq prog fn
      apply L.wp_setLocal prog fn "__t2" (.cast (.int .i8) (.intLit .i32 0)) (.int .i8 0) (.int .i8 0)
      · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
          evalCast_i8_of_bounds (v := 0) (by omega) (by omega)]
      · exact evalCast_i8_of_bounds (k := .i8) (v := 0) (by omega) (by omega)
      let env2 := initEnv.update "__t2" (.int .i8 0)
      have hDest2 : env2 "dest" = some (.ptr bd doff dlo dhi) := rfl
      have hT2 : env2 "__t2" = some (.int .i8 0) := rfl
      have hDstCons : dstOld = [dstOld[0]'hdPos] ++ dstOld.drop 1 := by
        cases dstOld with
        | nil => simp at hdPos
        | cons x xs => rfl
      have hWrAll : L.WritableBlock bd dsz h := by
        rcases hBody with ⟨hM_, hS_, hcMS, heqB, hMP, _⟩
        rw [heqB]
        exact L.writable_mono_left bd dsz hM_ hS_ hcMS (hM hM_ hMP).1
      have hLiveDest : L.LivePtr (.ptr bd doff dlo dhi) h :=
        L.readable_livePtr bd dsz doff dlo dhi hdoff hdlo (by omega) hdsz h
          (L.writable_readable bd dsz h hWrAll)
      have hSplitB : (L.ByteSlice bd doff [dstOld[0]'hdPos] ∗
          (M ∗ (L.ByteSlice bd (doff + 1) (dstOld.drop 1) ∗ L.ByteSlice bs soff srcBs))) h := by
        have h1 := IProp.sep_mono (IProp.entails_refl M)
          (IProp.sep_mono
            (fun h1 h1P => by
              rw [hDstCons] at h1P
              have hsp := L.byteSlice_split bd doff [dstOld[0]'hdPos] (dstOld.drop 1) h1 h1P
              simp only [List.length_singleton, Int.natCast_one] at hsp
              exact hsp)
            (IProp.entails_refl _)) h hBody
        exact SepExpr.cancel_eq
          (fun (k : Nat) => match k with
            | 0 => M
            | 1 => L.ByteSlice bd doff [dstOld[0]'hdPos]
            | 2 => L.ByteSlice bd (doff + 1) (dstOld.drop 1)
            | _ => L.ByteSlice bs soff srcBs)
          (.sep (.atom 0) (.sep (.sep (.atom 1) (.atom 2)) (.atom 3)))
          (.sep (.atom 1) (.sep (.atom 0) (.sep (.atom 2) (.atom 3))))
          (by decide) h h1
      apply L.wp_store_byte prog fn
        (.ptrAdd (.var "dest" (.ptr (.int .i8))) (.int .i8) (.intLit .i32 0))
        [] [.ptr bd doff dlo dhi] [] .i8 (.var "__t2" (.int .i8))
        bd doff dlo dhi dsz (dstOld[0]'hdPos) (.int .i8 0) 0 _ _ env2
        (Or.inl rfl)
        (by
          have hadd := evalPtrAdd_byte prog.tags (b := bd) (lo := dlo) (hi := dhi) (off := doff) (idx := 0)
            (by omega) (by omega) (by simpa using hdlo) (by omega)
          simp [PureEval.evalRichExpr, PureEval.evalExpr, hDest2, PureEval.asInt?,
            ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega), hadd])
        (by simp [PureEval.evalExpr, hT2])
        (evalCast_i8_of_bounds (v := 0) (by omega) (by omega))
        hdoff hdlo (by omega) hdsz
      refine ⟨(fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hLiveDest),
        (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm), hWrAll, ?_⟩
      refine IProp.sep_mono (IProp.entails_refl _) ?_ h hSplitB
      intro hk hkP hp hcKP hByte
      have hReord : (M ∗ ((L.ByteSlice bd doff [some 0] ∗ L.ByteSlice bd (doff + 1) (dstOld.drop 1)) ∗
          L.ByteSlice bs soff srcBs)) (L.sepAlg.op hk hp) :=
        SepExpr.cancel_eq
          (fun (k : Nat) => match k with
            | 0 => M
            | 1 => L.ByteSlice bd (doff + 1) (dstOld.drop 1)
            | 2 => L.ByteSlice bs soff srcBs
            | _ => L.ByteSlice bd doff [some 0])
          (.sep (.sep (.atom 0) (.sep (.atom 1) (.atom 2))) (.atom 3))
          (.sep (.atom 0) (.sep (.sep (.atom 3) (.atom 1)) (.atom 2)))
          (by decide) _ ⟨hk, hp, hcKP, rfl, hkP, hByte⟩
      have hMerged : (M ∗ (L.ByteSlice bd doff (strcopyResult dstOld srcBs) ∗ L.ByteSlice bs soff srcBs))
          (L.sepAlg.op hk hp) := by
        simp only [strcopyResult, hlt, ↓reduceIte, hdPos]
        exact IProp.sep_mono (IProp.entails_refl M)
          (IProp.sep_mono (fun hx hxP => L.byteSlice_merge bd doff [some 0] (dstOld.drop 1) hx (by simpa using hxP))
            (IProp.entails_refl _)) _ hReord
      exact ⟨L.sepAlg.emp, L.sepAlg.op hk hp, L.sepAlg.compat_emp_left _, (L.sepAlg.op_emp_left _).symm,
        ⟨rfl, rfl⟩, hMerged⟩
    · -- Sub-branch B2: `dsize = 0` -> no-op
      apply L.wp_if prog fn _ _ _ (.int .u64 dstOld.length) false _ _ initEnv
      · simp [PureEval.evalExpr, hDsize]
      · have hd0 : (dstOld.length : Int) = 0 := by omega
        simp only [PureEval.isTruthy, hd0]
        rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply L.wp_skip prog fn
      dsimp only [strcopySummary]
      simp only [strcopyResult, hlt, ↓reduceIte, hdPos]
      exact ⟨L.sepAlg.emp, h, L.sepAlg.compat_emp_left h, (L.sepAlg.op_emp_left h).symm, ⟨trivial, rfl⟩, hBody⟩

end Curl.Proof.CurlxStrcopy
