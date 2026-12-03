import SepLogic.PCM

/-!
# End-to-End Verification Suite for Composable PCM Components (`SepLogic.PCM.ComponentTests`)

Zero-`sorry`, zero-`axiom`, zero-`native_decide`, `leanchecker --fresh`-verified
demonstrations of `SepLogic.PCM.Component` on concrete C99 AST translation units:

1. **Test 1 — Acyclic 2-Library Stack (`LibA` → `LibB`)**:
   - `LibA` defines `uint32_t add1(uint32_t x) { return x + 1u; }`.
   - `LibB` declares only `extern uint32_t add1(uint32_t);` and defines
     `uint32_t add2(uint32_t x) { return add1(x) + 1u; }`, proved strictly against
     `LibA`'s abstract `add1Spec`.
   - Linked via `PCMComponent.linkAcyclic` + `closeWithExt` + `adequacy` →
     `C99.Sem.Safe` and exact postcondition `rv = x + 2`.
2. **Test 2 — Horizontal Cross-TU Mutual Recursion (`TU_Even` ↔ `TU_Odd`)**:
   - `TU_Even` defines `is_even(n)` importing only `is_odd`'s spec;
     `TU_Odd` defines `is_odd(n)` importing only `is_even`'s spec.
   - Linked via `GuardedComponent.linkMutual` (step-indexed Löb induction) into empty
     imports → `C99.Sem.Safe` and exact parity postcondition for all `uint32_t n`.
3. **Test 3 — 3-Library Chain (`linkList`) + `closeWithExt` + 2-Thread C11 `drf_adequacy`**:
   - Links `[LibA, LibB, LibC]` via `PCMComponent.linkList` (`add3(x) = ext_inc(add2(x))`),
     discharging `add1` and `add2` internally and closing external `ext_inc` via
     `pcm_fnValid_of_ext` + `closeWithExt` → `C99.Sem.Safe` (`rv = x + 3`).
   - Proves 2-thread arbitrary-interleaving ISO C11 `ThreadPool.DRFSafe` via
     `PCMComponent.drf_adequacy_safeDRF` on the linked 3-library program, with two
     concurrent threads executing `priv = add1(shared);` over a shared `Frac.half`
     `uint32_t` cell, disjoint `Frac.full` private cells, and concurrent stack frames.
-/

namespace SepLogic.PCM.ComponentTests

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM

/-! ## Shared Helpers & Unary `uint32_t` Specification Template -/

private def testCfg : PointerConfig := {}

private abbrev u32FnSpec (fn : BitVec 32 → BitVec 32) : PCMFnSpec where
  paramTys := [.int .u32]
  retTy := .int .u32
  ghost := BitVec 32
  pre := fun x args => ⌜args = [.int .u32 x]⌝
  post := fun x _ rv => ⌜rv = .int .u32 (fn x)⌝

private def callU32State (f : String) (x : BitVec 32) (m : Mem) (os : OSState) : RunState :=
  .running (.expr
    (.ret (.rval (.int .u32 x) (.int .u32))
      [.callArgF f (.fnPtr (.int .u32) [.int .u32] false) [] []])
    .returnVal []) [] [] m os (.stop (.int .u32))

private theorem castVal_u32 (m : Mem) (v : BitVec 32) :
    castVal m (.int .u32) (.int .u32 v) = some (.int .u32 v) := by
  unfold castVal
  simp only [CTy.unqual, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, CTy.intKind?,
    IntKind.signed, IntKind.bits, ofIntCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

private theorem coerceCallArgs_u32 (m : Mem) (v : BitVec 32) :
    coerceCallArgs m [.int .u32] false [(.int .u32 v, .int .u32)] = some [.int .u32 v] := by
  simp [coerceCallArgs, castVal_u32]

private theorem stepDet_callU32 (p : Prog) (cfg : PointerConfig) (f : String)
    (x : BitVec 32) (m : Mem) (os : OSState) :
    stepDet p cfg (callU32State f x m os) =
      some (.callFn f (.fnPtr (.int .u32) [.int .u32] false)
        [(.int .u32 x, .int .u32)] [] .returnVal [] [] m os (.stop (.int .u32))) := rfl

private theorem pemp_pre_u32 {m : Mem} {x : BitVec 32} {F : Heaplet}
    (hH : Heaplet.Holds m .empty F) :
    PCMSt m ((u32FnSpec fn).pre x [.int .u32 x] ∗ pemp) F :=
  ⟨.empty, ⟨.empty, .empty, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm,
    ⟨rfl, rfl⟩, rfl⟩, hH⟩

/-! ## Test 1: Acyclic 2-Library Stack (`LibA` → `LibB`) -/

private abbrev add1Spec : PCMFnSpec := u32FnSpec (· + 1)
private abbrev add2Spec : PCMFnSpec := u32FnSpec (· + 2)

private def fnAdd1 : FnDef :=
  { name := "add1"
    retTy := .int .u32
    params := [{ name := "x", ty := .int .u32 }]
    body := .block [.returnStmt (some (.binary .add (.var "x") (.lit 1 .u32)))] }

private def tuLibA : TU := { fileName := "libA.c", items := [.fnDef fnAdd1] }
private def progLibA : Prog := progOfTUs [tuLibA]

private def fnAdd2 : FnDef :=
  { name := "add2"
    retTy := .int .u32
    params := [{ name := "x", ty := .int .u32 }]
    body := .block
      [ .returnStmt (some (.binary .add (.call (.var "add1") [.var "x"]) (.lit 1 .u32))) ] }

private def tuLibB : TU :=
  { fileName := "libB.c"
    items :=
      [ .fnProto .extern_ (.int .u32) "add1" [{ name := "x", ty := .int .u32 }] false
      , .fnDef fnAdd2 ] }
private def progLibB : Prog := progOfTUs [tuLibB]

private theorem usualArith_u32 : IntKind.u32.usualArith IntKind.u32 = .u32 := rfl

private theorem u32_ofInt_toNat (x : BitVec 32) :
    BitVec.ofInt IntKind.u32.bits (x.toNat : Int) = x := by
  simp only [IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem u32_eval_add1 (x : BitVec 32) :
    Val.int (IntKind.u32.usualArith IntKind.u32)
      (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
        ((if (IntKind.u32.usualArith IntKind.u32).signed = true then
            (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toInt
          else
            ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                  (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toNat) +
          if (IntKind.u32.usualArith IntKind.u32).signed = true then
            (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt
                else ↑(BitVec.ofInt IntKind.u32.bits 1).toNat)).toInt
          else
            ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                  (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt
                  else ↑(BitVec.ofInt IntKind.u32.bits 1).toNat)).toNat)) =
    Val.int .u32 (x + 1 : BitVec 32) := by
  simp only [usualArith_u32, IntKind.signed, Bool.false_eq_true, ↓reduceIte, u32_ofInt_toNat]
  have h1 : (BitVec.ofInt IntKind.u32.bits ↑(BitVec.ofInt IntKind.u32.bits 1).toNat).toNat = 1 := by decide
  rw [h1]
  change Val.int .u32 (BitVec.ofInt 32 ((x.toNat : Int) + (1 : Nat))) = Val.int .u32 (x + 1 : BitVec 32)
  rw [← Int.natCast_add, BitVec.ofInt_natCast]
  congr 1

/-- Verify `LibA` (`add1`) across every linked program extending `progLibA`. -/
def compLibA (cfg : PointerConfig) (ext : ExtHandler) : GuardedComponent cfg ext :=
  GuardedComponent.ofSingleFn progLibA .empty "add1" fnAdd1 add1Spec rfl ⟨rfl, rfl, rfl⟩
    fun pFull _ n _ _ => by
      pcm_enter
      change BitVec 32 at _g
      have ⟨heq, _hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      injection heq with harg; injection harg with _ hbv; subst _bv
      pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step
      refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) fun _hPost =>
        hk _ _ _ (PCMSt.intro_pure_only (u32_eval_add1 _g) _hPost) trivial

private theorem u32_add1_add1 (x : BitVec 32) :
    Val.int .u32 ((x + 1) + 1 : BitVec 32) = Val.int .u32 (x + 2 : BitVec 32) := by
  have h : ((x + 1) + 1 : BitVec 32) = (x + 2 : BitVec 32) := by bv_omega
  exact congrArg (Val.int .u32) h

private theorem u32_add2_add1 (x : BitVec 32) :
    Val.int .u32 ((x + 2) + 1 : BitVec 32) = Val.int .u32 (x + 3 : BitVec 32) := by
  have h : ((x + 2) + 1 : BitVec 32) = (x + 3 : BitVec 32) := by bv_omega
  exact congrArg (Val.int .u32) h

/-- Verify `LibB` (`add2`) strictly against `LibA`'s abstract `add1Spec`
(`progLibB.fns "add1" = none` — `LibA`'s implementation is completely hidden). -/
def compLibB (cfg : PointerConfig) (ext : ExtHandler) : GuardedComponent cfg ext :=
  GuardedComponent.ofSingleFn progLibB (.singleton "add1" add1Spec) "add2" fnAdd2 add2Spec
    rfl ⟨rfl, rfl, rfl⟩ fun pFull hExt n hImp _ => by
      have hAdd1 : PCMFnValid pFull cfg ext n "add1" add1Spec :=
        hImp "add1" add1Spec (by simp [PCMSpecTable.singleton])
      pcm_enter
      change BitVec 32 at _g
      have ⟨heq, _hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      injection heq with harg; injection harg with _ hbv; subst _bv
      pcm_steps
      refine WP.of_exprPure (hExt.stepExprPure_var_fnPtr
        (hExt.lookup_callEnv_none (localEnv := [("x", _b, .int .u32)]) (caller := "add2")
          rfl rfl rfl rfl rfl)
        rfl (by simp [progLibB, progOfTUs, tuLibB, collectTagEnv, enumConst?])) ?_
      pcm_steps
      refine WP.call_args_pcm (S := add1Spec) _g hAdd1 rfl (args := [.int .u32 _g])
        (coerceCallArgs_u32 _m _g)
        (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _)))
        trivial ?_
      intro rv m' os' _hSt _
      have ⟨hrv, _hSt0⟩ := _hSt.elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      subst hrv
      pcm_step; pcm_step; pcm_step
      refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) fun _hPost =>
        hk _ _ _ (PCMSt.intro_pure_only
          ((u32_eval_add1 (_g + 1)).trans (u32_add1_add1 _g))
          _hPost) trivial

private def progAB : Prog := progOfTUs ([tuLibA] ++ [tuLibB])

private theorem compatAB : TUsCompatible [tuLibA] [tuLibB] :=
  tusCompatible?_sound rfl

/-- Vertically linked 2-library stack `LibA → LibB` via `PCMComponent.linkAcyclic`. -/
def compAB (cfg : PointerConfig) (ext : ExtHandler) : PCMComponent cfg ext :=
  (compLibA cfg ext).toComponent.linkAcyclic (compLibB cfg ext).toComponent progAB
    (ProgExtends.of_tus_append_left compatAB)
    (ProgExtends.of_tus_append_right compatAB)
    (PCMSpecTable.Compatible.refl _)
    (PCMSpecTable.Compatible.empty_left _)

/-- **Test 1 Theorem**: `add2(x)` in the linked 2-library stack `LibA → LibB` is
operationally memory-safe (`C99.Sem.Safe`) and returns `x + 2` for every `uint32_t x`. -/
theorem test1_acyclic_stack_safe (cfg : PointerConfig) (ext : ExtHandler)
    (x : BitVec 32) (m0 : Mem) (os0 : OSState) (F : Heaplet)
    (hH0 : Heaplet.Holds m0 .empty F) :
    C99.Sem.Safe progAB cfg ext (callU32State "add2" x m0 os0) ∧
    ∀ rv m' os', Star (Step progAB cfg ext) (callU32State "add2" x m0 os0) (.returned rv m' os') →
      rv = .int .u32 (x + 2 : BitVec 32) := by
  have hClosed : (compAB cfg ext).imports.sub .empty :=
    PCMSpecTable.sub.union_elim (PCMSpecTable.sub.refl _)
      (PCMSpecTable.sub.diff_empty_of_sub (PCMSpecTable.sub.refl _))
  have hExp : (compAB cfg ext).exports "add2" = some add2Spec := by
    simp [compAB, PCMComponent.linkAcyclic, compLibA, compLibB, GuardedComponent.toComponent,
      GuardedComponent.ofSingleFn, GuardedComponent.ofBodyProofs, PCMSpecTable.union,
      PCMSpecTable.singleton]
  have ⟨hSafe, hPost⟩ := (compAB cfg ext).adequacy (ProgExtends.refl progAB) hClosed
    PCMTableValid.empty hExp (stepDet_callU32 progAB cfg "add2" x m0 os0) rfl
    (coerceCallArgs_u32 m0 x) (pemp_pre_u32 hH0) trivial
    (fun rv m' os' hs _ => by
      have ⟨hrv, _⟩ := hs.elim_pure_left
      subst hrv; exact Or.inr ⟨.int .u32 (x + 2 : BitVec 32), castVal_u32 m' (x + 2)⟩)
  refine ⟨hSafe, fun rv m' os' hrun => ?_⟩
  obtain ⟨rv0, hs, _, hcast⟩ := hPost rv m' os' hrun
  have ⟨hrv0, _⟩ := hs.elim_pure_left
  subst hrv0
  simp only [CTy.isVoid, castVal_u32, Option.some.injEq] at hcast
  exact hcast.symm

/-! ## Test 2: Horizontal Cross-TU Mutual Recursion (`TU_Even` ↔ `TU_Odd`) -/

private abbrev evenSpec : PCMFnSpec :=
  u32FnSpec (fun x => if x.toNat % 2 = 0 then 1 else 0)

private abbrev oddSpec : PCMFnSpec :=
  u32FnSpec (fun x => if x.toNat % 2 = 1 then 1 else 0)

private def fnIsEven : FnDef :=
  { name := "is_even"
    retTy := .int .u32
    params := [{ name := "n", ty := .int .u32 }]
    body := .block
      [ .ifStmt (.binary .eq (.var "n") (.lit 0 .u32)) (.returnStmt (some (.lit 1 .u32))) none
      , .returnStmt (some (.call (.var "is_odd") [.binary .sub (.var "n") (.lit 1 .u32)])) ] }

private def fnIsOdd : FnDef :=
  { name := "is_odd"
    retTy := .int .u32
    params := [{ name := "n", ty := .int .u32 }]
    body := .block
      [ .ifStmt (.binary .eq (.var "n") (.lit 0 .u32)) (.returnStmt (some (.lit 0 .u32))) none
      , .returnStmt (some (.call (.var "is_even") [.binary .sub (.var "n") (.lit 1 .u32)])) ] }

private def tuEven : TU :=
  { fileName := "even.c"
    items :=
      [ .fnProto .extern_ (.int .u32) "is_odd" [{ name := "n", ty := .int .u32 }] false
      , .fnDef fnIsEven ] }
private def progEven : Prog := progOfTUs [tuEven]

private def tuOdd : TU :=
  { fileName := "odd.c"
    items :=
      [ .fnProto .extern_ (.int .u32) "is_even" [{ name := "n", ty := .int .u32 }] false
      , .fnDef fnIsOdd ] }
private def progOdd : Prog := progOfTUs [tuOdd]

private theorem u32_cmpOrd_eq_zero (x : BitVec 32) :
    cmpOrd BinOp.eq
      (if (IntKind.u32.usualArith IntKind.u32).signed = true then
        (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toInt
      else
        ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toNat)
      (if (IntKind.u32.usualArith IntKind.u32).signed = true then
        (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt
          else ↑(BitVec.ofInt IntKind.u32.bits 0).toNat)).toInt
      else
        ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
          (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt
          else ↑(BitVec.ofInt IntKind.u32.bits 0).toNat)).toNat) =
    decide (x = 0) := by
  have hz : (BitVec.ofInt IntKind.u32.bits ↑(BitVec.ofInt IntKind.u32.bits 0).toNat).toNat = 0 := by decide
  simp only [usualArith_u32, IntKind.signed, Bool.false_eq_true, ↓reduceIte, u32_ofInt_toNat,
    cmpOrd, hz]
  apply decide_eq_decide.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => BitVec.eq_of_toNat_eq (by
    have h0n : (0 : BitVec 32).toNat = 0 := by decide
    rw [h0n]; exact Int.ofNat.inj h), fun h => by subst h; rfl⟩

private theorem u32_eq0_branch_eq_zero {x : BitVec 32}
    (h : ((if cmpOrd BinOp.eq
        (if (IntKind.u32.usualArith IntKind.u32).signed = true then
          (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toInt
        else
          ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toNat)
        (if (IntKind.u32.usualArith IntKind.u32).signed = true then
          (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt
            else ↑(BitVec.ofInt IntKind.u32.bits 0).toNat)).toInt
        else
          ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt
            else ↑(BitVec.ofInt IntKind.u32.bits 0).toNat)).toNat) = true
      then (1 : BitVec 32) else 0) : BitVec 32) ≠ 0) :
    x = 0 := by
  rw [u32_cmpOrd_eq_zero x] at h
  simpa using h

private theorem u32_eq0_branch_ne_zero {x : BitVec 32}
    (h : ((if cmpOrd BinOp.eq
        (if (IntKind.u32.usualArith IntKind.u32).signed = true then
          (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toInt
        else
          ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toNat)
        (if (IntKind.u32.usualArith IntKind.u32).signed = true then
          (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt
            else ↑(BitVec.ofInt IntKind.u32.bits 0).toNat)).toInt
        else
          ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
            (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt
            else ↑(BitVec.ofInt IntKind.u32.bits 0).toNat)).toNat) = true
      then (1 : BitVec 32) else 0) : BitVec 32) = 0) :
    x ≠ 0 := by
  rw [u32_cmpOrd_eq_zero x] at h
  intro hz; subst hz; simp at h

private theorem u32_eval_sub1 (x : BitVec 32) :
    BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
      ((if (IntKind.u32.usualArith IntKind.u32).signed = true then
          (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
              (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toInt
        else
          ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toNat) -
        if (IntKind.u32.usualArith IntKind.u32).signed = true then
          (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
              (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt
              else ↑(BitVec.ofInt IntKind.u32.bits 1).toNat)).toInt
        else
          ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt
                else ↑(BitVec.ofInt IntKind.u32.bits 1).toNat)).toNat) =
    (x - 1 : BitVec 32) := by
  simp only [usualArith_u32, IntKind.signed, Bool.false_eq_true, ↓reduceIte, u32_ofInt_toNat]
  have h1 : (BitVec.ofInt IntKind.u32.bits ↑(BitVec.ofInt IntKind.u32.bits 1).toNat).toNat = 1 := by decide
  rw [h1]
  change BitVec.ofInt 32 ((x.toNat : Int) - (1 : Nat)) = (x - 1 : BitVec 32)
  by_cases h0 : x = 0
  · subst h0; rfl
  · have hpos : 0 < x.toNat := Nat.pos_of_ne_zero fun h =>
      h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hsub : ((x.toNat : Int) - (1 : Nat)) = ((x.toNat - 1 : Nat) : Int) := by omega
    rw [hsub, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have h1n : (1 : BitVec 32).toNat = 1 := by decide
    rw [BitVec.toNat_ofNat, BitVec.toNat_sub_of_le (by show (1 : BitVec 32).toNat ≤ x.toNat; exact hpos), h1n]
    have hlt : x.toNat < 2 ^ 32 := x.isLt
    simp only [Nat.reducePow] at hlt ⊢
    omega

private theorem coerceCallArgs_u32_sub1 (m : Mem) (x : BitVec 32) :
    coerceCallArgs m [.int .u32] false
      [(Val.int (IntKind.u32.usualArith IntKind.u32)
        (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
          ((if (IntKind.u32.usualArith IntKind.u32).signed = true then
              (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                  (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toInt
            else
              ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                    (if IntKind.u32.signed = true then x.toInt else ↑x.toNat)).toNat) -
            if (IntKind.u32.usualArith IntKind.u32).signed = true then
              (BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                  (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt
                  else ↑(BitVec.ofInt IntKind.u32.bits 1).toNat)).toInt
            else
              ↑(BitVec.ofInt (IntKind.u32.usualArith IntKind.u32).bits
                    (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt
                    else ↑(BitVec.ofInt IntKind.u32.bits 1).toNat)).toNat)),
        .int (IntKind.u32.usualArith IntKind.u32))] =
      some [.int .u32 (x - 1 : BitVec 32)] := by
  rw [u32_eval_sub1 x]
  exact coerceCallArgs_u32 m (x - 1)

/-- Verify `TU_Even` (`is_even`) independently against only `is_odd`'s abstract spec. -/
def compEven (cfg : PointerConfig) (ext : ExtHandler) : GuardedComponent cfg ext :=
  GuardedComponent.ofSingleFn progEven (.singleton "is_odd" oddSpec) "is_even" fnIsEven evenSpec
    rfl ⟨rfl, rfl, rfl⟩ fun pFull hExt n hImp _ => by
      have hOdd : PCMFnValid pFull cfg ext n "is_odd" oddSpec :=
        hImp "is_odd" oddSpec (by simp [PCMSpecTable.singleton])
      pcm_enter
      change BitVec 32 at _g
      have ⟨heq, _hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      injection heq with harg; injection harg with _ hbv; subst _bv
      pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step
      · -- `n == 0`: substitute `_g = 0` and let `pcm_steps` close `return 1u;`
        have h0 : _g = 0 := u32_eq0_branch_eq_zero _hbr
        subst h0
        pcm_steps
      · -- `n != 0`: call `is_odd(n - 1)`
        have h0 : _g ≠ 0 := u32_eq0_branch_ne_zero _hbr
        pcm_steps
        refine WP.of_exprPure (hExt.stepExprPure_var_fnPtr
          (hExt.lookup_callEnv_none (localEnv := [("n", _b, .int .u32)]) (caller := "is_even")
            rfl rfl rfl rfl rfl)
          rfl (by simp [progEven, progOfTUs, tuEven, collectTagEnv, enumConst?])) ?_
        pcm_steps
        refine WP.call_args_pcm (S := oddSpec) (_g - 1) hOdd rfl (args := [.int .u32 (_g - 1 : BitVec 32)])
          (coerceCallArgs_u32_sub1 _m _g)
          (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _)))
          trivial ?_
        intro rv m' os' _hSt _
        have ⟨hrv, _hSt0⟩ := _hSt.elim_pure_left
        clear _hSt; have _hSt := _hSt0; clear _hSt0
        subst hrv
        have hpos : 0 < _g.toNat := Nat.pos_of_ne_zero fun h =>
          h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        have hsub : (_g - 1).toNat = _g.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by show (1 : BitVec 32).toNat ≤ _g.toNat; exact hpos)]
          simp
        have hpar : ((_g - 1).toNat % 2 = 1) ↔ (_g.toNat % 2 = 0) := by omega
        refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) fun _hPost =>
          hk _ _ _ (PCMSt.intro_pure_only (by
            by_cases hp : _g.toNat % 2 = 0
            · simp only [hp, hpar.mpr hp, ↓reduceIte]; rfl
            · simp only [hp, mt hpar.mp hp, ↓reduceIte]; rfl) _hPost) trivial

/-- Verify `TU_Odd` (`is_odd`) independently against only `is_even`'s abstract spec. -/
def compOdd (cfg : PointerConfig) (ext : ExtHandler) : GuardedComponent cfg ext :=
  GuardedComponent.ofSingleFn progOdd (.singleton "is_even" evenSpec) "is_odd" fnIsOdd oddSpec
    rfl ⟨rfl, rfl, rfl⟩ fun pFull hExt n hImp _ => by
      have hEven : PCMFnValid pFull cfg ext n "is_even" evenSpec :=
        hImp "is_even" evenSpec (by simp [PCMSpecTable.singleton])
      pcm_enter
      change BitVec 32 at _g
      have ⟨heq, _hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      injection heq with harg; injection harg with _ hbv; subst _bv
      pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step; pcm_step
      · -- `n == 0`: substitute `_g = 0` and let `pcm_steps` close `return 0u;`
        have h0 : _g = 0 := u32_eq0_branch_eq_zero _hbr
        subst h0
        pcm_steps
      · -- `n != 0`: call `is_even(n - 1)`
        have h0 : _g ≠ 0 := u32_eq0_branch_ne_zero _hbr
        pcm_steps
        refine WP.of_exprPure (hExt.stepExprPure_var_fnPtr
          (hExt.lookup_callEnv_none (localEnv := [("n", _b, .int .u32)]) (caller := "is_odd")
            rfl rfl rfl rfl rfl)
          rfl (by simp [progOdd, progOfTUs, tuOdd, collectTagEnv, enumConst?])) ?_
        pcm_steps
        refine WP.call_args_pcm (S := evenSpec) (_g - 1) hEven rfl (args := [.int .u32 (_g - 1 : BitVec 32)])
          (coerceCallArgs_u32_sub1 _m _g)
          (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _)))
          trivial ?_
        intro rv m' os' _hSt _
        have ⟨hrv, _hSt0⟩ := _hSt.elim_pure_left
        clear _hSt; have _hSt := _hSt0; clear _hSt0
        subst hrv
        have hpos : 0 < _g.toNat := Nat.pos_of_ne_zero fun h =>
          h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        have hsub : (_g - 1).toNat = _g.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by show (1 : BitVec 32).toNat ≤ _g.toNat; exact hpos)]
          simp
        have hpar : ((_g - 1).toNat % 2 = 0) ↔ (_g.toNat % 2 = 1) := by omega
        refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) fun _hPost =>
          hk _ _ _ (PCMSt.intro_pure_only (by
            by_cases hp : _g.toNat % 2 = 1
            · simp only [hp, hpar.mpr hp, ↓reduceIte]; rfl
            · simp only [hp, mt hpar.mp hp, ↓reduceIte]; rfl) _hPost) trivial

private def progEO : Prog := progOfTUs ([tuEven] ++ [tuOdd])

private theorem compatEO : TUsCompatible [tuEven] [tuOdd] :=
  tusCompatible?_sound rfl

private theorem compat_odd_even :
    PCMSpecTable.Compatible (.singleton "is_odd" oddSpec) (.singleton "is_even" evenSpec) :=
  PCMSpecTable.Compatible.of_disjoint fun f h1 h2 => by
    simp only [PCMSpecTable.singleton] at h1 h2
    split at h1 <;> split at h2 <;> simp_all

/-- Horizontally linked mutually recursive TUs (`TU_Even ↔ TU_Odd`) via Löb induction
(`GuardedComponent.linkMutual`), closing all cross-TU imports to `.empty`. -/
def compEO (cfg : PointerConfig) (ext : ExtHandler) : GuardedComponent cfg ext :=
  (compEven cfg ext).linkMutual (compOdd cfg ext) progEO
    (ProgExtends.of_tus_append_left compatEO)
    (ProgExtends.of_tus_append_right compatEO)
    compat_odd_even
    (PCMSpecTable.Compatible.union_left
      (PCMSpecTable.Compatible.union_right compat_odd_even (PCMSpecTable.Compatible.refl _))
      (PCMSpecTable.Compatible.union_right (PCMSpecTable.Compatible.refl _) compat_odd_even.symm))

/-- **Test 2 Theorem**: Cross-TU mutually recursive `is_even(x)` linked via `linkMutual`
(Löb induction) has empty imports, is operationally memory-safe (`C99.Sem.Safe`), and
returns `1` iff `x` is even for all `uint32_t x`. -/
theorem test2_mutual_recursion_safe (cfg : PointerConfig) (ext : ExtHandler)
    (x : BitVec 32) (m0 : Mem) (os0 : OSState) (F : Heaplet)
    (hH0 : Heaplet.Holds m0 .empty F) :
    C99.Sem.Safe progEO cfg ext (callU32State "is_even" x m0 os0) ∧
    ∀ rv m' os', Star (Step progEO cfg ext) (callU32State "is_even" x m0 os0) (.returned rv m' os') →
      rv = .int .u32 (if x.toNat % 2 = 0 then 1 else 0) := by
  have hClosed : (compEO cfg ext).imports.sub .empty :=
    PCMSpecTable.sub.diff_empty_of_sub
      (PCMSpecTable.sub.union_elim
        (PCMSpecTable.sub.union_right compat_odd_even.symm)
        (PCMSpecTable.sub.union_left _ _))
  have hExp : (compEO cfg ext).toComponent.exports "is_even" = some evenSpec := by
    simp [compEO, GuardedComponent.linkMutual, GuardedComponent.toComponent, compEven,
      GuardedComponent.ofSingleFn, GuardedComponent.ofBodyProofs, PCMSpecTable.union,
      PCMSpecTable.singleton]
  have ⟨hSafe, hPost⟩ := (compEO cfg ext).toComponent.adequacy (ProgExtends.refl progEO) hClosed
    PCMTableValid.empty hExp (stepDet_callU32 progEO cfg "is_even" x m0 os0) rfl
    (coerceCallArgs_u32 m0 x) (pemp_pre_u32 hH0) trivial
    (fun rv m' os' hs _ => by
      have ⟨hrv, _⟩ := hs.elim_pure_left
      subst hrv; exact Or.inr ⟨_, castVal_u32 m' _⟩)
  refine ⟨hSafe, fun rv m' os' hrun => ?_⟩
  obtain ⟨rv0, hs, _, hcast⟩ := hPost rv m' os' hrun
  have ⟨hrv0, _⟩ := hs.elim_pure_left
  subst hrv0
  simp only [CTy.isVoid, castVal_u32, Option.some.injEq] at hcast
  exact hcast.symm

/-! ## Test 3: 3-Library Chain (`linkList`) + `closeWithExt` + Multi-Thread C11 `drf_adequacy` -/

private abbrev extIncSpec : PCMFnSpec := u32FnSpec (· + 1)
private abbrev add3Spec : PCMFnSpec := u32FnSpec (· + 3)

private def fnAdd3 : FnDef :=
  { name := "add3"
    retTy := .int .u32
    params := [{ name := "x", ty := .int .u32 }]
    body := .block
      [ .returnStmt (some (.call (.var "ext_inc") [.call (.var "add2") [.var "x"]])) ] }

private def tuLibC : TU :=
  { fileName := "libC.c"
    items :=
      [ .fnProto .extern_ (.int .u32) "add2" [{ name := "x", ty := .int .u32 }] false
      , .fnProto .extern_ (.int .u32) "ext_inc" [{ name := "x", ty := .int .u32 }] false
      , .fnDef fnAdd3 ] }
private def progLibC : Prog := progOfTUs [tuLibC]

private def impLibC : PCMSpecTable :=
  (PCMSpecTable.singleton "add2" add2Spec).union (.singleton "ext_inc" extIncSpec)

/-- Verify `LibC` (`add3`) against abstract imports `add2` (internal library) and `ext_inc` (external). -/
def compLibC (cfg : PointerConfig) (ext : ExtHandler) : GuardedComponent cfg ext :=
  GuardedComponent.ofSingleFn progLibC impLibC "add3" fnAdd3 add3Spec rfl ⟨rfl, rfl, rfl⟩
    fun pFull hExt n hImp _ => by
      have hAdd2 : PCMFnValid pFull cfg ext n "add2" add2Spec :=
        hImp "add2" add2Spec (by simp [impLibC, PCMSpecTable.union, PCMSpecTable.singleton])
      have hExtInc : PCMFnValid pFull cfg ext n "ext_inc" extIncSpec :=
        hImp "ext_inc" extIncSpec (by simp [impLibC, PCMSpecTable.union, PCMSpecTable.singleton])
      pcm_enter
      change BitVec 32 at _g
      have ⟨heq, _hSt0⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      injection heq with harg; injection harg with _ hbv; subst _bv
      pcm_steps
      refine WP.of_exprPure (hExt.stepExprPure_var_fnPtr
        (hExt.lookup_callEnv_none (localEnv := [("x", _b, .int .u32)]) (caller := "add3")
          rfl rfl rfl rfl rfl)
        rfl (by simp [progLibC, progOfTUs, tuLibC, collectTagEnv, enumConst?])) ?_
      pcm_steps
      refine WP.of_exprPure (hExt.stepExprPure_var_fnPtr
        (hExt.lookup_callEnv_none (localEnv := [("x", _b, .int .u32)]) (caller := "add3")
          rfl rfl rfl rfl rfl)
        rfl (by simp [progLibC, progOfTUs, tuLibC, collectTagEnv, enumConst?])) ?_
      pcm_steps
      refine WP.call_args_pcm (S := add2Spec) _g hAdd2 rfl (args := [.int .u32 _g])
        (coerceCallArgs_u32 _m _g)
        (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _)))
        trivial ?_
      intro rv2 m2 os2 _hSt _
      have ⟨hrv2, _hSt0⟩ := _hSt.elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      subst hrv2
      pcm_steps
      refine WP.call_args_pcm (S := extIncSpec) (_g + 2) hExtInc rfl (args := [.int .u32 (_g + 2 : BitVec 32)])
        (coerceCallArgs_u32 m2 (_g + 2))
        (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _)))
        trivial ?_
      intro rv3 m3 os3 _hSt _
      have ⟨hrv3, _hSt0⟩ := _hSt.elim_pure_left
      clear _hSt; have _hSt := _hSt0; clear _hSt0
      subst hrv3
      refine WP.return_val_pcm rfl rfl (by pcm_cast) rfl (by pcm_free_stack) fun _hPost =>
        hk _ _ _ (PCMSt.intro_pure_only (u32_add2_add1 _g) _hPost) trivial

private def progABC : Prog := progOfTUs ([tuLibA, tuLibB, tuLibC])

private theorem compatAB_C : TUsCompatible [tuLibA, tuLibB] [tuLibC] :=
  tusCompatible?_sound rfl

private theorem extLibA_ABC : ProgExtends progLibA progABC :=
  (ProgExtends.of_tus_append_left compatAB).trans (ProgExtends.of_tus_append_left compatAB_C)

private theorem extLibB_ABC : ProgExtends progLibB progABC :=
  (ProgExtends.of_tus_append_right compatAB).trans (ProgExtends.of_tus_append_left compatAB_C)

private theorem extLibC_ABC : ProgExtends progLibC progABC :=
  ProgExtends.of_tus_append_right compatAB_C

private theorem compat_singleton_ne {f1 f2 : String} {S1 S2 : PCMFnSpec} (hne : f1 ≠ f2) :
    PCMSpecTable.Compatible (.singleton f1 S1) (.singleton f2 S2) :=
  PCMSpecTable.Compatible.of_disjoint fun f h1 h2 => by
    simp only [PCMSpecTable.singleton] at h1 h2
    split at h1 <;> split at h2 <;> simp_all

/-- 3-library vertical chain `[LibA, LibB, LibC]` linked via `PCMComponent.linkList`. -/
def compABC (cfg : PointerConfig) (ext : ExtHandler) : PCMComponent cfg ext :=
  PCMComponent.linkList progABC
    [(compLibA cfg ext).toComponent, (compLibB cfg ext).toComponent, (compLibC cfg ext).toComponent]
    (by intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact extLibA_ABC
        · exact extLibB_ABC
        · exact extLibC_ABC)
    (by intro c1 h1 c2 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        all_goals dsimp only [compLibA, compLibB, compLibC, impLibC, GuardedComponent.toComponent,
          GuardedComponent.ofSingleFn, GuardedComponent.ofBodyProofs]
        · exact PCMSpecTable.Compatible.empty_left _
        · exact PCMSpecTable.Compatible.empty_left _
        · exact PCMSpecTable.Compatible.empty_left _
        · exact PCMSpecTable.Compatible.empty_right _
        · exact PCMSpecTable.Compatible.refl _
        · exact PCMSpecTable.Compatible.union_right
            (compat_singleton_ne (by decide)) (compat_singleton_ne (by decide))
        · exact PCMSpecTable.Compatible.empty_right _
        · exact PCMSpecTable.Compatible.union_left
            (compat_singleton_ne (by decide)) (compat_singleton_ne (by decide))
        · exact PCMSpecTable.Compatible.refl _)
    (by intro c1 h1 c2 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        all_goals dsimp only [compLibA, compLibB, compLibC, impLibC, GuardedComponent.toComponent,
          GuardedComponent.ofSingleFn, GuardedComponent.ofBodyProofs]
        · exact PCMSpecTable.Compatible.empty_left _
        · exact PCMSpecTable.Compatible.empty_left _
        · exact PCMSpecTable.Compatible.empty_left _
        · exact PCMSpecTable.Compatible.refl _
        · exact compat_singleton_ne (by decide)
        · exact compat_singleton_ne (by decide)
        · exact PCMSpecTable.Compatible.union_left
            (compat_singleton_ne (by decide)) (compat_singleton_ne (by decide))
        · exact PCMSpecTable.Compatible.union_left
            (PCMSpecTable.Compatible.refl _) (compat_singleton_ne (by decide))
        · exact PCMSpecTable.Compatible.union_left
            (compat_singleton_ne (by decide)) (compat_singleton_ne (by decide)))

/-- Concrete external handler implementing `ext_inc(x) = x + 1u` without mutating memory. -/
private def extIncHandler : ExtHandler := fun sym args m os out =>
  sym = "ext_inc" ∧ ∃ x : BitVec 32, args = [.int .u32 x] ∧ out = .ok (.int .u32 (x + 1 : BitVec 32)) m os

private theorem extInc_tableValid (cfg : PointerConfig) (n : Nat) :
    PCMTableValid progABC cfg extIncHandler (.singleton "ext_inc" extIncSpec) n :=
  PCMTableValid.singleton (pcm_fnValid_of_ext rfl (fun args x F m os out hpre _ hout => by
    rcases hout with ⟨_, x', hargs, rfl⟩
    obtain ⟨h, ⟨heq, rfl⟩, hH⟩ := hpre
    rw [heq] at hargs
    injection hargs with hx; injection hx with _ hxeq; subst hxeq
    exact ⟨.int .u32 (x + 1 : BitVec 32), m, os, rfl, ⟨.empty, ⟨rfl, rfl⟩, hH⟩, trivial⟩) n)

private theorem compABC_imports_sub (cfg : PointerConfig) (ext : ExtHandler) :
    (compABC cfg ext).imports.sub (.singleton "ext_inc" extIncSpec) := by
  intro f S hf
  unfold compABC at hf
  rw [PCMComponent.linkList_imports] at hf
  simp only [PCMComponent.stackImports, List.foldl, compLibA, compLibB, compLibC, impLibC,
    GuardedComponent.toComponent, GuardedComponent.ofSingleFn, GuardedComponent.ofBodyProofs,
    PCMSpecTable.union, PCMSpecTable.diff, PCMSpecTable.empty, PCMSpecTable.singleton] at hf
  by_cases h1 : f == "add1"
  · simp [h1] at hf
  · by_cases h2 : f == "add2"
    · simp [h1, h2] at hf
    · by_cases h3 : f == "ext_inc"
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
          Option.some.injEq] at hf
        subst hf
        simp [PCMSpecTable.singleton, h3]
      · simp [h1, h2, h3] at hf

/-- **Test 3a Theorem**: 3-library chain `linkList` + `closeWithExt` (discharging external
`ext_inc`) yields `C99.Sem.Safe` and exact postcondition `add3(x) = x + 3`. -/
theorem test3a_three_lib_chain_safe (x : BitVec 32) (m0 : Mem) (os0 : OSState) (F : Heaplet)
    (hH0 : Heaplet.Holds m0 .empty F) :
    C99.Sem.Safe progABC testCfg extIncHandler (callU32State "add3" x m0 os0) ∧
    ∀ rv m' os', Star (Step progABC testCfg extIncHandler)
        (callU32State "add3" x m0 os0) (.returned rv m' os') →
      rv = .int .u32 (x + 3 : BitVec 32) := by
  have hExp : (compABC testCfg extIncHandler).exports "add3" = some add3Spec := by
    unfold compABC
    rw [PCMComponent.linkList_exports]
    simp [PCMComponent.stackExports, List.foldl, compLibA, compLibB, compLibC,
      GuardedComponent.toComponent, GuardedComponent.ofSingleFn, GuardedComponent.ofBodyProofs,
      PCMSpecTable.union, PCMSpecTable.empty, PCMSpecTable.singleton]
  have hProgABC : (compABC testCfg extIncHandler).prog = progABC := by
    unfold compABC; exact PCMComponent.linkList_prog _ _ _ _ _
  have ⟨hSafe, hPost⟩ := (compABC testCfg extIncHandler).adequacy
    (hProgABC ▸ ProgExtends.refl progABC)
    (compABC_imports_sub testCfg extIncHandler) (extInc_tableValid testCfg) hExp
    (stepDet_callU32 progABC testCfg "add3" x m0 os0) rfl
    (coerceCallArgs_u32 m0 x) (pemp_pre_u32 hH0) trivial
    (fun rv m' os' hs _ => by
      have ⟨hrv, _⟩ := hs.elim_pure_left
      subst hrv; exact Or.inr ⟨_, castVal_u32 m' _⟩)
  refine ⟨hSafe, fun rv m' os' hrun => ?_⟩
  obtain ⟨rv0, hs, _, hcast⟩ := hPost rv m' os' hrun
  have ⟨hrv0, _⟩ := hs.elim_pure_left
  subst hrv0
  simp only [CTy.isVoid, castVal_u32, Option.some.injEq] at hcast
  exact hcast.symm

/-! ### Test 3b: 2-Thread C11 `drf_adequacy` Calling Linked `add1` Concurrently -/

/-- Real C statement `priv = add1(shared);` executed concurrently by two C11 threads
inside the linked 3-library program `progABC`. -/
private def callAdd1CopyStmt : CStmt :=
  .expr (.assign .eq (.var "priv") (.call (.var "add1") [.var "shared"]))

private def copyEnv (bS bP : BlockId) : Env :=
  [("shared", bS, .int .u32), ("priv", bP, .int .u32)]

private def u32Bytes (v : BitVec 32) : List MemByte :=
  Mem.encodeInt .u32 v

private theorem u32Bytes_length (v : BitVec 32) : (u32Bytes v).length = 4 :=
  encodeInt_length .u32 v

private def u32Cell (b : BlockId) (bm : BlockMeta) (q : Frac) (v : BitVec 32) : Heaplet :=
  Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 q (u32Bytes v))

private theorem u32Cell_compat_meta (b : BlockId) (bm : BlockMeta) (q : Frac) (v : BitVec 32) :
    Heaplet.Compat (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 q (u32Bytes v)) :=
  ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ => .inl rfl⟩

private theorem u32Cell_satisfies (b : BlockId) (bm : BlockMeta) (q : Frac) (v : BitVec 32) :
    (BlockInfo b bm ∗ PointsToRaw b 0 q (u32Bytes v)) (u32Cell b bm q v) :=
  ⟨Heaplet.metaOnly b bm, Heaplet.bytesSlice b 0 q (u32Bytes v),
    u32Cell_compat_meta b bm q v, rfl, rfl, rfl⟩

private theorem u32Cell_disjoint_compat {b1 b2 : BlockId} (hne : b1 ≠ b2)
    (bm1 bm2 : BlockMeta) (q1 q2 : Frac) (v1 v2 : BitVec 32) :
    Heaplet.Compat (u32Cell b1 bm1 q1 v1) (u32Cell b2 bm2 q2 v2) := by
  refine ⟨?_, ?_, fun _ => .inl rfl⟩
  · intro ⟨x, i⟩ qa va qb vb e1 e2
    dsimp only [u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
    split at e1
    · next h1 =>
      split at e2
      · next h2 => exact False.elim (hne (h1.1.symm.trans h2.1))
      · cases e2
    · cases e1
  · intro x m1 m2 e1 e2
    dsimp only [u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
    by_cases hx : x = b1
    · subst hx; simp only [hne, ↓reduceIte] at e2; cases e2
    · simp only [hx, ↓reduceIte] at e1; cases e1

private theorem u32Cell_half_compat (b : BlockId) (bm : BlockMeta) (v : BitVec 32) :
    Heaplet.Compat (u32Cell b bm Frac.half v) (u32Cell b bm Frac.half v) := by
  refine ⟨?_, ?_, fun _ => .inl rfl⟩
  · intro ⟨x, i⟩ qa va qb vb e1 e2
    dsimp only [u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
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
    dsimp only [u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
    rw [e1, Option.some.injEq] at e2; exact e2

private theorem writeVal_u32 {m m' : Mem} {b : BlockId} {blk : Block} {v : BitVec 32}
    (hblk : m.blocks b = some blk)
    (hal : Mem.isAligned blk 0 4 = true)
    (hwb : m.writeBytes b 0 (u32Bytes v) = some m') :
    writeVal m b 0 (.int .u32) (.int .u32 v) = some m' := by
  unfold writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, hblk, CTy.unqual, CTy.intKind?,
    IntKind.align, IntKind.bytes, IntKind.bits, Nat.reduceDiv, hal, valAsInt?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    bind, Option.bind]
  exact hwb

private theorem readVal_u32_of_cell {m : Mem} {h F : Heaplet} {b : BlockId} {bm : BlockMeta}
    {q : Frac} {v : BitVec 32}
    (hal : bm.baseAddr.toNat % 4 = 0)
    (hH : Heaplet.Holds m (Heaplet.op (u32Cell b bm q v) h) F)
    (hc : Heaplet.Compat (u32Cell b bm q v) h) :
    readVal progABC.tags m b 0 (.int .u32) = some (.int .u32 v) := by
  have hCell := hH.assoc_in hc
  have hMeta : (u32Cell b bm q v).blockMeta b = some bm := by
    simp [u32Cell, Heaplet.op, Heaplet.metaOnly]
  have hB0 : (u32Cell b bm q v).bytes (b, 0) =
      some (q, (u32Bytes v)[0]'(by rw [u32Bytes_length]; decide)) := by
    have hcond : b = b ∧ 0 ≤ 0 ∧ 0 < 0 + (u32Bytes v).length :=
      ⟨rfl, Nat.zero_le _, by rw [u32Bytes_length]; decide⟩
    dsimp only [u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
    split
    · rfl
    · next hn => exact absurd hcond hn
  obtain ⟨blk, hblk, _, _⟩ := hCell.byte hB0
  have hbmEq : BlockMeta.ofBlock blk = bm := hCell.meta_eq hMeta hblk
  have hreadB : m.readBytes b 0 4 = some (u32Bytes v) := by
    have hrb := hCell.readBytes (b := b) (off := 0) (bs := u32Bytes v) (by decide)
      (by rw [u32Bytes_length]; decide) (by
        intro i hi
        refine ⟨q, ?_⟩
        have hz : (0 : Int64).toInt.toNat = 0 := by decide
        have hcond : b = b ∧ 0 ≤ (0 : Int64).toInt.toNat + i ∧
            (0 : Int64).toInt.toNat + i < 0 + (u32Bytes v).length := by
          rw [hz]; exact ⟨rfl, Nat.zero_le _, by simpa using hi⟩
        dsimp only [u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
        split
        · simp
        · next hn => exact absurd hcond hn)
    rwa [u32Bytes_length] at hrb
  have halBlk : Mem.isAligned blk 0 4 = true := by
    have hba : blk.baseAddr = bm.baseAddr := by
      have := congrArg BlockMeta.baseAddr hbmEq; simpa [BlockMeta.ofBlock] using this
    simp [Mem.isAligned, hba, hal]
  dsimp only [u32Bytes] at hreadB
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, hblk, IntKind.align, IntKind.bytes, IntKind.bits,
    Nat.reduceDiv, halBlk, hreadB, guard_true, bind, Option.bind, pure, Pure.pure]
  rw [decodeInt_encodeInt .u32 v]

private theorem safeDRF_of_det_running {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {t : ThreadControl}
    {ctrl' : Control} {env' : Env} {blks' : List BlockId} {os' : OSState} {k' : Cont} {h : Heaplet}
    (hnub : t ≠ .ub)
    (hdet : ∀ m, stepDet p cfg (t.resume m) = some (.next (.running ctrl' env' blks' m os' k')))
    (hfp : ∀ m, stepFootprint p cfg (t.resume m) = .empty)
    (hrest : SafeDRF p cfg ext Q (.running ctrl' env' blks' os' k') h) :
    SafeDRF p cfg ext Q t h :=
  SafeDRF.of_det (t' := .running ctrl' env' blks' os' k') hnub hdet hfp hrest

private theorem safeDRF_of_det_returned {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {t : ThreadControl}
    {v' : Val} {os' : OSState} {h : Heaplet}
    (hnub : t ≠ .ub)
    (hdet : ∀ m, stepDet p cfg (t.resume m) = some (.next (.returned v' m os')))
    (hfp : ∀ m, stepFootprint p cfg (t.resume m) = .empty)
    (hrest : SafeDRF p cfg ext Q (.returned v' os') h) :
    SafeDRF p cfg ext Q t h :=
  SafeDRF.of_det (t' := .returned v' os') hnub hdet hfp hrest

private theorem thread_call_add1_safeDRF {bS bP : BlockId} {bmS bmP : BlockMeta} {os : OSState}
    (v0 : BitVec 32) (hne : bS ≠ bP)
    (hSsz : 4 ≤ bmS.size) (hSal : bmS.baseAddr.toNat % 4 = 0)
    (hPsz : 4 ≤ bmP.size) (hPal : bmP.baseAddr.toNat % 4 = 0) (hPrw : bmP.perm = .rw) :
    SafeDRF progABC testCfg extIncHandler
      (fun rv _ => ⌜rv = .void⌝ ∗
        (BlockInfo bS bmS ∗ PointsToRaw bS 0 Frac.half (u32Bytes 42)) ∗
        (BlockInfo bP bmP ∗ PointsToRaw bP 0 Frac.full (u32Bytes 43)))
      (.running (.stmt callAdd1CopyStmt) (copyEnv bS bP) [] os (.stop .void))
      (Heaplet.op (u32Cell bS bmS Frac.half 42) (u32Cell bP bmP Frac.full v0)) := by
  let hSh := u32Cell bS bmS Frac.half 42
  let hPr := fun v => u32Cell bP bmP Frac.full v
  let hSP := fun v => Heaplet.op hSh (hPr v)
  have hcSP_any : ∀ v, Heaplet.Compat hSh (hPr v) :=
    fun v => u32Cell_disjoint_compat hne bmS bmP Frac.half Frac.full 42 v
  have hcSP : Heaplet.Compat hSh (hPr v0) := hcSP_any v0
  have hCovSh : hSh.coversFootprint (.readRange bS 0 4) := by
    dsimp only [hSh]
    simpa [u32Bytes_length] using
      Heaplet.coversFootprint_readRange_of_blockInfo_pointsToRaw
        (u32Cell_satisfies bS bmS Frac.half 42) (by simpa [u32Bytes_length] using hSsz)
  have hCovPr : ∀ v, (hPr v).coversFootprint (.writeRange bP 0 4) := fun v => by
    dsimp only [hPr]
    simpa [u32Bytes_length] using
      Heaplet.coversFootprint_writeRange_of_blockInfo_pointsToRaw
        (u32Cell_satisfies bP bmP Frac.full v) (by simpa [u32Bytes_length] using hPsz)
  -- Step through `priv = add1(shared);` via `safeDRF_of_det_running` and 5 heap-interacting steps:
  refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
  refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
  refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
  refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
  refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
  have hvarAdd1 : ∀ m, stepExprPure progABC testCfg (copyEnv bS bP) m []
      (.eval .rval (.var "add1")
        [.callFnF [.var "shared"], .assignRhsF .eq bP 0 (.int .u32)]) =
      some (.ret (.rval (.fnPtr "add1") (.fnPtr (.int .u32) [.int .u32] false))
        [.callFnF [.var "shared"], .assignRhsF .eq bP 0 (.int .u32)], m, []) := fun m =>
    (ProgExtends.refl progABC).stepExprPure_var_fnPtr
      (by simp [copyEnv, List.lookup]) rfl
      (by simp [progABC, progOfTUs, tuLibA, tuLibB, tuLibC, collectTagEnv, enumConst?])
  refine safeDRF_of_det_running (fun h => nomatch h)
    (fun m => by unfold stepDet; simp only [ThreadControl.resume, hvarAdd1 m, Option.map_some]; rfl)
    (fun _ => by simp [ThreadControl.resume, stepFootprint, stepExprFootprint, copyEnv, List.lookup]) ?_
  refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
  -- Step A: Read `shared` from `bS` (`Frac.half` covers `.readRange bS 0 4`)
  refine SafeDRF.step (fun h => nomatch h) (fun _ _ h => nomatch h) fun m Fr hH => ?_
  have hfpRead : stepFootprint progABC testCfg
      (.running (.expr (.eval .rval (.var "shared")
        [.callArgF "add1" (.fnPtr (.int .u32) [.int .u32] false) [] [],
         .assignRhsF .eq bP 0 (.int .u32)]) .discard []) (copyEnv bS bP) [] m os (.stop .void)) =
      .readRange bS 0 4 := by
    simp [stepFootprint, stepExprFootprint, copyEnv, readPlaceFp, CTy.isArray, CTy.unqual,
      sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt, show (0 : Int64).toInt = 0 by decide]
  refine ⟨by dsimp only [ThreadControl.resume]; rw [hfpRead]; exact Heaplet.coversFootprint_op_left hcSP hCovSh, fun out hs => ?_⟩
  have hrv : readVal progABC.tags m bS 0 (.int .u32) = some (.int .u32 42) :=
    readVal_u32_of_cell hSal hH hcSP
  have hdRead : stepDet progABC testCfg
      (.running (.expr (.eval .rval (.var "shared")
        [.callArgF "add1" (.fnPtr (.int .u32) [.int .u32] false) [] [],
         .assignRhsF .eq bP 0 (.int .u32)]) .discard []) (copyEnv bS bP) [] m os (.stop .void)) =
      some (.next (.running (.expr (.ret (.rval (.int .u32 42) (.int .u32))
        [.callArgF "add1" (.fnPtr (.int .u32) [.int .u32] false) [] [],
         .assignRhsF .eq bP 0 (.int .u32)]) .discard []) (copyEnv bS bP) [] m os (.stop .void))) := by
    dsimp [stepDet, stepExprPure, copyEnv, readPlace]
    simp [CTy.unqual, ModSet.conflicts, hrv, CTy.decay]
  have heq := step_det_unique hdRead hs; subst heq
  refine ⟨hSP v0, ?_, hH⟩
  -- Step B: Internal call `add1(42)` allocates fresh stack block `bx` (`.empty` footprint)
  refine SafeDRF.step (fun h => nomatch h) (fun _ _ h => nomatch h) fun m1 Fr1 hH1 => ?_
  have hfpCall : stepFootprint progABC testCfg
      (.running (.expr (.ret (.rval (.int .u32 42) (.int .u32))
        [.callArgF "add1" (.fnPtr (.int .u32) [.int .u32] false) [] [],
         .assignRhsF .eq bP 0 (.int .u32)]) .discard []) (copyEnv bS bP) [] m1 os (.stop .void)) =
      .empty := by
    simp [stepFootprint, callFnFootprint, progABC, progOfTUs, tuLibA, fnAdd1]
  refine ⟨by dsimp only [ThreadControl.resume, ThreadControl.suspend]; rw [hfpCall]; exact Heaplet.coversFootprint_empty _, fun out1 hs1 => ?_⟩
  have hfn : progABC.fns "add1" = some fnAdd1 := rfl
  have hco1 : coerceCallArgs m1 (fnAdd1.params.map (·.ty)) fnAdd1.variadic
      [(.int .u32 42, .int .u32)] = some [.int .u32 42] := coerceCallArgs_u32 m1 42
  have hsz4 : (4 : Nat) < ptrDiffLimit := by decide
  have hal4 : (0 : Nat) < 4 := by decide
  have hba0 : (0 : UInt64).toNat % 4 = 0 := by decide
  have hwit : ∃ ce cb m',
      pushCallParams progABC.tags m1 (fun _ => 0) 0 (fnAdd1.params.zip [.int .u32 42])
        (progABC.fnStatics "add1" ++ progABC.globalEnv) [] = some (ce, cb, m') := by
    have ⟨hcA0, hH1a0⟩ := hH1.alloc 4 4 .rw .stack 0 (fun _ => .undef) hsz4 hal4 hba0
    let aRes0 := m1.alloc 4 4 .rw .stack 0 (fun _ => .undef) hsz4 hal4 hba0
    let bm0 : BlockMeta := ⟨4, 4, .rw, .stack, 0⟩
    let hNewW := Heaplet.op (Heaplet.deallocOnly aRes0.1 4 .stack)
      (Heaplet.op (Heaplet.metaOnly aRes0.1 bm0) (Heaplet.bytesSlice aRes0.1 0 Frac.full
        ((List.range 4).map fun _ => .undef)))
    have hM0 : hNewW.blockMeta aRes0.1 = some bm0 := by
      simp [hNewW, Heaplet.op, Heaplet.deallocOnly, Heaplet.metaOnly]
    have hF0 : ∀ i < (u32Bytes 42).length, ∃ old,
        hNewW.bytes (aRes0.1, (0 : Int64).toInt.toNat + i) = some (Frac.full, old) := by
      intro i hi
      rw [u32Bytes_length] at hi
      refine ⟨.undef, ?_⟩
      simp [hNewW, Heaplet.op, Heaplet.deallocOnly, Heaplet.metaOnly, Heaplet.bytesSlice, hi]
    obtain ⟨m', hwb0, _⟩ := (hH1a0.assoc_in hcA0).writeBytes (bs := u32Bytes 42)
      hM0 rfl (by decide) (by rw [u32Bytes_length]; decide) hF0
    have hblk0 : aRes0.2.blocks aRes0.1 =
        some ⟨4, 4, .rw, .stack, 0, (fun _ => .undef), hsz4, hal4, hba0⟩ :=
      alloc_blocks_eq m1 4 4 .rw .stack 0 (fun _ => .undef) hsz4 hal4 hba0
    have hwr0 : writeVal aRes0.2 aRes0.1 0 (.int .u32) (.int .u32 42) = some m' :=
      writeVal_u32 hblk0 (by simp [Mem.isAligned]) hwb0
    refine ⟨[("x", aRes0.1, .int .u32)], [aRes0.1], m', ?_⟩
    simp only [pushCallParams, fnAdd1, progABC, progOfTUs, List.zip_cons_cons, List.zip_nil_left,
      List.append_nil, sizeofTy, sizeofAux, alignofTy, alignofAux, IntKind.bytes, IntKind.align,
      IntKind.bits, Nat.max_eq_right (show 1 ≤ 4 by decide), hsz4, hal4, hba0, ↓reduceDIte,
      CTy.stripConst]
    change (writeVal aRes0.2 aRes0.1 0 (CTy.int .u32) (.int .u32 42)).bind
      (fun m2 => some ([("x", aRes0.1, CTy.int .u32)], [aRes0.1], m2)) =
      some ([("x", aRes0.1, CTy.int .u32)], [aRes0.1], m')
    rw [hwr0]; rfl
  obtain ⟨base, callEnv, callBlks, m2, hpush, rfl⟩ :=
    step_call_internal_inv (hd := rfl) hfn (by decide) hco1 hwit hs1
  -- Extract concrete `bx` and updated `m2` from `pushCallParams` + `Holds.alloc` + `Holds.writeBytes`
  simp only [pushCallParams, fnAdd1, progABC, progOfTUs, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.zip_cons_cons, List.zip_nil_left,
    List.append_nil, sizeofTy, sizeofAux, alignofTy, alignofAux, IntKind.bytes, IntKind.align,
    IntKind.bits, Nat.max_eq_right (show 1 ≤ 4 by decide), hsz4, hal4, ↓reduceDIte,
    CTy.stripConst] at hpush
  split at hpush
  · next hba =>
    let aRes := m1.alloc 4 4 .rw .stack (base 0) (fun _ => .undef) hsz4 hal4 hba
    let bx := aRes.1
    let m1a := aRes.2
    have ⟨hcNew, hH1a⟩ := hH1.alloc 4 4 .rw .stack (base 0) (fun _ => .undef) hsz4 hal4 hba
    let bmX : BlockMeta := ⟨4, 4, .rw, .stack, base 0⟩
    let hNew0 := Heaplet.op (Heaplet.deallocOnly bx 4 .stack)
      (Heaplet.op (Heaplet.metaOnly bx bmX) (Heaplet.bytesSlice bx 0 Frac.full
        ((List.range 4).map fun _ => .undef)))
    have hNewMeta : hNew0.blockMeta bx = some bmX := by
      simp [hNew0, Heaplet.op, Heaplet.deallocOnly, Heaplet.metaOnly]
    have hNewFull : ∀ i < (u32Bytes 42).length, ∃ old,
        hNew0.bytes (bx, (0 : Int64).toInt.toNat + i) = some (Frac.full, old) := by
      intro i hi
      rw [u32Bytes_length] at hi
      refine ⟨.undef, ?_⟩
      simp [hNew0, Heaplet.op, Heaplet.deallocOnly, Heaplet.metaOnly, Heaplet.bytesSlice, hi]
    obtain ⟨m1w, hwbX, hH1w⟩ := (hH1a.assoc_in hcNew).writeBytes (bs := u32Bytes 42)
      hNewMeta rfl (by decide) (by rw [u32Bytes_length]; decide) hNewFull
    have hblkXa : m1a.blocks bx =
        some ⟨4, 4, .rw, .stack, base 0, (fun _ => .undef), hsz4, hal4, hba⟩ :=
      alloc_blocks_eq m1 4 4 .rw .stack (base 0) (fun _ => .undef) hsz4 hal4 hba
    have hwrX : writeVal m1a bx 0 (.int .u32) (.int .u32 42) = some m1w :=
      writeVal_u32 hblkXa (by simp [Mem.isAligned, hba]) hwbX
    change (writeVal m1a bx 0 (CTy.int .u32) (.int .u32 42)).bind
      (fun m2 => some ([("x", bx, CTy.int .u32)], [bx], m2)) = some (callEnv, callBlks, m2) at hpush
    rw [hwrX] at hpush
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hpush
    obtain ⟨rfl, rfl, rfl⟩ := hpush
    have ⟨hH2, hcX_SP⟩ := hH1w.assoc_out (Heaplet.compat_op_left hcNew hH1a.1).1
    let hX := Heaplet.updateBytes hNew0 bx 0 (u32Bytes 42)
    have hXMeta : hX.blockMeta bx = some bmX := by
      simp [hX, Heaplet.updateBytes, hNewMeta]
    have hXDealloc : hX.dealloc bx = some (4, .stack) := by
      simp [hX, Heaplet.updateBytes, hNew0, Heaplet.op, Heaplet.deallocOnly]
    have hXBytes : ∀ i (hi : i < 4), hX.bytes (bx, i) = some (Frac.full, (u32Bytes 42)[i]'(by
        rw [u32Bytes_length]; exact hi)) := by
      intro i hi
      simp [hX, Heaplet.updateBytes, u32Bytes_length, hi]
    refine ⟨Heaplet.op hX (hSP v0), ?_, hH2⟩
    -- Inside `add1(42)`: step `block`, `returnStmt`, `binary .add`, then read param `x`
    refine safeDRF_of_det_running
      (k' := .blockEnd [("x", bx, .int .u32)] [bx] (.callFrame (copyEnv bS bP) [] (.int .u32) fnAdd1.body
        [.assignRhsF .eq bP 0 (.int .u32)] .discard (.stop .void)))
      (fun h => nomatch h)
      (fun _ => by
        unfold stepDet
        simp only [ThreadControl.resume, ThreadControl.suspend, fnAdd1, List.isEmpty, ↓reduceIte]
        rfl)
      (fun _ => rfl) ?_
    refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
    refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
    -- Step C: Read param `x` from `bx` (owned at `Frac.full` by `hX`)
    refine SafeDRF.step (fun h => nomatch h) (fun _ _ h => nomatch h) fun m3 Fr3 hH3 => ?_
    have hCovXRead : hX.coversFootprint (.readRange bx 0 4) := by
      refine ⟨?_, fun _ _ h => False.elim h, fun _ h => False.elim h⟩
      rintro x i ⟨rfl, _, hi⟩
      exact ⟨⟨Frac.full, _, hXBytes i hi⟩, ⟨bmX, hXMeta, hi⟩⟩
    have hfpX : stepFootprint progABC testCfg
        (.running (.expr (.eval .rval (.var "x") [.binLhsF .add (.lit 1 .u32)]) .returnVal [])
          [("x", bx, .int .u32)] [] m3 os
          (.blockEnd [("x", bx, .int .u32)] [bx] (.callFrame (copyEnv bS bP) [] (.int .u32) fnAdd1.body
            [.assignRhsF .eq bP 0 (.int .u32)] .discard (.stop .void)))) =
        .readRange bx 0 4 := by
      simp [stepFootprint, stepExprFootprint, readPlaceFp, CTy.isArray, CTy.unqual,
        sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, readAt,
        show (0 : Int64).toInt = 0 by decide]
    refine ⟨by dsimp only [ThreadControl.resume]; rw [hfpX]; exact Heaplet.coversFootprint_op_left hcX_SP hCovXRead, fun out3 hs3 => ?_⟩
    have hH3X := hH3.assoc_in hcX_SP
    obtain ⟨blkX, hblkX, _, _⟩ := hH3X.byte (hXBytes 0 (by decide))
    have hbmXEq : BlockMeta.ofBlock blkX = bmX := hH3X.meta_eq hXMeta hblkX
    have hreadBX : m3.readBytes bx 0 4 = some (u32Bytes 42) := by
      have hrb := hH3X.readBytes (b := bx) (off := 0) (bs := u32Bytes 42) (by decide)
        (by rw [u32Bytes_length]; decide) (by
          intro i hi
          have hi4 : i < 4 := by rwa [u32Bytes_length] at hi
          exact ⟨Frac.full, by simpa using hXBytes i hi4⟩)
      rwa [u32Bytes_length] at hrb
    have halX3 : Mem.isAligned blkX 0 4 = true := by
      have hbaEq : blkX.baseAddr = base 0 := by
        have := congrArg BlockMeta.baseAddr hbmXEq; simpa [BlockMeta.ofBlock, bmX] using this
      simp [Mem.isAligned, hbaEq, hba]
    have hreadVX : readVal progABC.tags m3 bx 0 (.int .u32) = some (.int .u32 42) := by
      dsimp only [u32Bytes] at hreadBX
      unfold readVal
      simp only [CTy.unqual, CTy.intKind?, hblkX, IntKind.align, IntKind.bytes, IntKind.bits,
        Nat.reduceDiv, halX3, hreadBX, guard_true, bind, Option.bind, pure, Pure.pure]
      have hdec42 : Mem.decodeInt .u32 (Mem.encodeInt .u32 (42 : BitVec 32)) = some (42 : BitVec 32) :=
        decodeInt_encodeInt .u32 42
      rw [hdec42]; rfl
    have hdReadX : stepDet progABC testCfg
        (.running (.expr (.eval .rval (.var "x") [.binLhsF .add (.lit 1 .u32)]) .returnVal [])
          [("x", bx, .int .u32)] [] m3 os
          (.blockEnd [("x", bx, .int .u32)] [bx] (.callFrame (copyEnv bS bP) [] (.int .u32) fnAdd1.body
            [.assignRhsF .eq bP 0 (.int .u32)] .discard (.stop .void)))) =
        some (.next (.running (.expr (.ret (.rval (.int .u32 42) (.int .u32))
            [.binLhsF .add (.lit 1 .u32)]) .returnVal [])
          [("x", bx, .int .u32)] [] m3 os
          (.blockEnd [("x", bx, .int .u32)] [bx] (.callFrame (copyEnv bS bP) [] (.int .u32) fnAdd1.body
            [.assignRhsF .eq bP 0 (.int .u32)] .discard (.stop .void))))) := by
      dsimp [stepDet, stepExprPure, readPlace]
      simp [CTy.unqual, ModSet.conflicts, hreadVX, CTy.decay]
    have heq3 := step_det_unique hdReadX hs3; subst heq3
    refine ⟨Heaplet.op hX (hSP v0), ?_, hH3⟩
    -- Pure arithmetic `42u + 1u = 43u`
    refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
    refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
    refine safeDRF_of_det_running
      (ctrl' := .expr (.ret (.rval (.int .u32 43) (.int .u32)) []) .returnVal [])
      (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
    -- Step D: Return `43u` from `add1`, freeing stack parameter block `bx` (`Holds.freeStack`)
    refine SafeDRF.step (fun h => nomatch h) (fun _ _ h => nomatch h) fun m4 Fr4 hH4 => ?_
    have hCovXFree : hX.coversFootprint (.freeBlock bx) := by
      refine ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, ?_⟩
      rintro x rfl
      exact ⟨4, .stack, bmX, hXDealloc, hXMeta, rfl, fun o ho => ⟨_, hXBytes o ho⟩⟩
    have hfpRet : stepFootprint progABC testCfg
        (.running (.expr (.ret (.rval (.int .u32 43) (.int .u32)) []) .returnVal [])
          [("x", bx, .int .u32)] [] m4 os
          (.blockEnd [("x", bx, .int .u32)] [bx] (.callFrame (copyEnv bS bP) [] (.int .u32) fnAdd1.body
            [.assignRhsF .eq bP 0 (.int .u32)] .discard (.stop .void)))) =
        AccessFootprint.union (.freeBlock bx) .empty := by
      simp [stepFootprint, returnFreeBlks, freeList, AccessFootprint.unionList]
    refine ⟨by
        dsimp only [ThreadControl.resume]; rw [hfpRet]
        exact Heaplet.coversFootprint_op_left hcX_SP
          (Heaplet.coversFootprint_union hCovXFree (Heaplet.coversFootprint_empty _)),
      fun out4 hs4 => ?_⟩
    have hfsNil : m4.freeStack [] = m4 := by cases m4; simp [Mem.freeStack]
    have hdRet : stepDet progABC testCfg
        (.running (.expr (.ret (.rval (.int .u32 43) (.int .u32)) []) .returnVal [])
          [("x", bx, .int .u32)] [] m4 os
          (.blockEnd [("x", bx, .int .u32)] [bx] (.callFrame (copyEnv bS bP) [] (.int .u32) fnAdd1.body
            [.assignRhsF .eq bP 0 (.int .u32)] .discard (.stop .void)))) =
        some (.next (.running (.expr (.ret (.rval (.int .u32 43) (.int .u32))
            [.assignRhsF .eq bP 0 (.int .u32)]) .discard [])
          (copyEnv bS bP) [] (m4.freeStack [bx]) os (.stop .void))) := by
      have hc43 : castVal m4 (.int .u32) (.int .u32 43) = some (.int .u32 43) := rfl
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        hc43, unwindReturn, hfsNil, Option.bind_some, Option.map_some]
    have heq4 := step_det_unique hdRet hs4; subst heq4
    have hH4' : Heaplet.Holds (m4.freeStack [bx]) (hSP v0) Fr4 :=
      hH4.freeStack hcX_SP hXDealloc (fun o ho => ⟨_, hXBytes o ho⟩)
    refine ⟨hSP v0, ?_, hH4'⟩
    -- Step E: Write `43u` to private `bP` (`Frac.full` covers `.writeRange bP 0 4`)
    refine SafeDRF.step (fun h => nomatch h) (fun _ _ h => nomatch h) fun m5 Fr5 hH5 => ?_
    have hfpWr : stepFootprint progABC testCfg
        (.running (.expr (.ret (.rval (.int .u32 43) (.int .u32))
          [.assignRhsF .eq bP 0 (.int .u32)]) .discard []) (copyEnv bS bP) [] m5 os (.stop .void)) =
        .writeRange bP 0 4 := by
      simp [stepFootprint, stepExprFootprint, CTy.unqual, sizeofTy, sizeofAux,
        IntKind.bytes, IntKind.bits, writeAt, show (0 : Int64).toInt = 0 by decide]
    refine ⟨by dsimp only [ThreadControl.resume, ThreadControl.suspend]; rw [hfpWr]; exact Heaplet.coversFootprint_op_right hcSP (hCovPr v0), fun out5 hs5 => ?_⟩
    have hH5Rev : Heaplet.Holds m5 (Heaplet.op (hPr v0) hSh) Fr5 := by
      rw [Heaplet.op_comm hcSP.symm]; exact hH5
    have hH5P := hH5Rev.assoc_in hcSP.symm
    have hPMeta : (hPr v0).blockMeta bP = some bmP := by
      simp [hPr, u32Cell, Heaplet.op, Heaplet.metaOnly]
    have hPFull : ∀ i < (u32Bytes 43).length, ∃ old,
        (hPr v0).bytes (bP, (0 : Int64).toInt.toNat + i) = some (Frac.full, old) := by
      intro i hi
      rw [u32Bytes_length] at hi
      refine ⟨(u32Bytes v0)[i]'(by rw [u32Bytes_length]; exact hi), ?_⟩
      simp [hPr, u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice, u32Bytes_length, hi]
    obtain ⟨m6, hwbP, hH6P⟩ := hH5P.writeBytes (bs := u32Bytes 43) hPMeta hPrw (by decide)
      (by rw [u32Bytes_length]; decide) hPFull
    have hUpdP : Heaplet.updateBytes (hPr v0) bP 0 (u32Bytes 43) = hPr 43 := by
      apply Heaplet.ext
      · funext ⟨x, i⟩
        dsimp only [Heaplet.updateBytes, hPr, u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
        by_cases hc : x = bP ∧ 0 ≤ i ∧ i < 0 + 4
        · have hc43 : x = bP ∧ 0 ≤ i ∧ i < 0 + (u32Bytes 43).length := by rwa [u32Bytes_length]
          split
          · rfl
          · next hn => exact absurd hc43 hn
        · have hne43 : ¬ (x = bP ∧ 0 ≤ i ∧ i < 0 + (u32Bytes 43).length) := by rwa [u32Bytes_length]
          have hnev0 : ¬ (x = bP ∧ 0 ≤ i ∧ i < 0 + (u32Bytes v0).length) := by rwa [u32Bytes_length]
          rw [dite_eq_right hne43, dite_eq_right hnev0, dite_eq_right hne43]
      · rfl
      · rfl
    change Heaplet.Holds m6 (Heaplet.updateBytes (hPr v0) bP 0 (u32Bytes 43)) (Heaplet.op hSh Fr5) at hH6P
    rw [hUpdP] at hH6P
    have ⟨hH6Rev, _⟩ := hH6P.assoc_out (Heaplet.compat_op_left hcSP.symm hH5Rev.1).1
    have hH6 : Heaplet.Holds m6 (hSP 43) Fr5 := by
      dsimp only [hSP]; rw [Heaplet.op_comm (hcSP_any 43)]; exact hH6Rev
    have hPB0 : (hPr v0).bytes (bP, 0) =
        some (Frac.full, (u32Bytes v0)[0]'(by rw [u32Bytes_length]; decide)) := by
      have hcond : bP = bP ∧ 0 ≤ 0 ∧ 0 < 0 + (u32Bytes v0).length :=
        ⟨rfl, Nat.zero_le _, by rw [u32Bytes_length]; decide⟩
      dsimp only [hPr, u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice]
      split
      · rfl
      · next hn => exact absurd hcond hn
    obtain ⟨blkP, hblkP, _, _⟩ := hH5P.byte hPB0
    have hbmPEq : BlockMeta.ofBlock blkP = bmP := hH5P.meta_eq hPMeta hblkP
    have halP5 : Mem.isAligned blkP 0 4 = true := by
      have hbaEq : blkP.baseAddr = bmP.baseAddr := by
        have := congrArg BlockMeta.baseAddr hbmPEq; simpa [BlockMeta.ofBlock] using this
      simp [Mem.isAligned, hbaEq, hPal]
    have hwrValP : writeVal m5 bP 0 (.int .u32) (.int .u32 43) = some m6 :=
      writeVal_u32 hblkP halP5 hwbP
    have hwrP : writePlace progABC.tags m5 bP 0 (.int .u32) (.rval (.int .u32 43) (.int .u32)) =
        some (.rval (.int .u32 43) (.int .u32), m6) := by
      have hc43 : castVal m5 (.int .u32) (.int .u32 43) = some (.int .u32 43) := rfl
      unfold writePlace
      simp only [CTy.unqual, bind, Option.bind, pure, Pure.pure]
      rw [hc43]; dsimp only
      rw [hwrValP]
    have hdWr : stepDet progABC testCfg
        (.running (.expr (.ret (.rval (.int .u32 43) (.int .u32))
          [.assignRhsF .eq bP 0 (.int .u32)]) .discard []) (copyEnv bS bP) [] m5 os (.stop .void)) =
        some (.next (.running (.expr (.ret (.rval (.int .u32 43) (.int .u32)) [])
          .discard [⟨bP, 0, 4⟩]) (copyEnv bS bP) [] m6 os (.stop .void))) := by
      unfold stepDet stepExprPure
      simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits, Nat.reduceDiv, ModSet.conflicts,
        List.any_nil, Bool.not_false, guard_true, assignOpToBin?, bind, Option.bind]
      rw [hwrP]; rfl
    have heq5 := step_det_unique hdWr hs5; subst heq5
    refine ⟨hSP 43, ?_, hH6⟩
    -- Final discard + nop → `.returned .void os`
    refine safeDRF_of_det_running (fun h => nomatch h) (fun _ => rfl) (fun _ => rfl) ?_
    refine safeDRF_of_det_returned (v' := .void) (os' := os) (fun h => nomatch h) (fun m => by
      have hfs : m.freeStack [] = m := by cases m; simp [Mem.freeStack]
      unfold stepDet; simp [ThreadControl.resume, hfs, CTy.isVoid, CTy.unqual]) (fun _ => rfl) ?_
    refine SafeDRF.ret ?_
    exact ⟨.empty, hSP 43, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨rfl, rfl⟩,
      ⟨hSh, hPr 43, hcSP_any 43, rfl, u32Cell_satisfies bS bmS Frac.half 42,
        u32Cell_satisfies bP bmP Frac.full 43⟩⟩
  · next hba => cases hpush

/-- **Test 3b Theorem (Multi-Thread C11 `drf_adequacy` on Linked 3-Library Component)**:
Two concurrent C11 threads execute `priv = add1(shared);` inside the `linkList`-composed
3-library program `progABC`, concurrently reading a shared `uint32_t` (`Frac.half`),
calling the linked component's `add1` with concurrent stack allocation/deallocation, and
writing disjoint private `uint32_t` outputs (`Frac.full`) → machine-checked
`ThreadPool.DRFSafe` across all interleavings via `PCMComponent.drf_adequacy_safeDRF`! -/
theorem test3b_linked_component_two_thread_drf
    {bS bP0 bP1 : BlockId} {bmS bmP0 bmP1 : BlockMeta} {os0 os1 : OSState}
    {m0 : Mem} {F : Heaplet}
    (hne0 : bS ≠ bP0) (hne1 : bS ≠ bP1) (hne01 : bP0 ≠ bP1)
    (hSsz : 4 ≤ bmS.size) (hSal : bmS.baseAddr.toNat % 4 = 0)
    (hP0sz : 4 ≤ bmP0.size) (hP0al : bmP0.baseAddr.toNat % 4 = 0) (hP0rw : bmP0.perm = .rw)
    (hP1sz : 4 ≤ bmP1.size) (hP1al : bmP1.baseAddr.toNat % 4 = 0) (hP1rw : bmP1.perm = .rw)
    (hH0 : Heaplet.Holds m0
      (Heaplet.op (Heaplet.op (u32Cell bS bmS Frac.half 42) (u32Cell bP0 bmP0 Frac.full 0))
        (Heaplet.op (Heaplet.op (u32Cell bS bmS Frac.half 42) (u32Cell bP1 bmP1 Frac.full 0))
          .empty)) F) :
    ThreadPool.DRFSafe progABC testCfg extIncHandler
      ⟨m0, fun i : Fin 2 => match i with
        | ⟨0, _⟩ => .running (.stmt callAdd1CopyStmt) (copyEnv bS bP0) [] os0 (.stop .void)
        | ⟨1, _⟩ => .running (.stmt callAdd1CopyStmt) (copyEnv bS bP1) [] os1 (.stop .void)⟩ := by
  let H0 : Fin 2 → Heaplet := fun i => match i with
    | ⟨0, _⟩ => Heaplet.op (u32Cell bS bmS Frac.half 42) (u32Cell bP0 bmP0 Frac.full 0)
    | ⟨1, _⟩ => Heaplet.op (u32Cell bS bmS Frac.half 42) (u32Cell bP1 bmP1 Frac.full 0)
  have hc0_1 : Heaplet.Compat (H0 ⟨0, by decide⟩) (H0 ⟨1, by decide⟩) := by
    refine ⟨?_, ?_, fun _ => .inl rfl⟩
    · intro ⟨x, i⟩ qa va qb vb e1 e2
      dsimp only [H0, u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
      by_cases hS : x = bS ∧ 0 ≤ i ∧ i < 0 + (u32Bytes 42).length
      · have hneP0 : ¬ (x = bP0 ∧ 0 ≤ i ∧ i < 0 + (u32Bytes 0).length) :=
          fun h => hne0 (hS.1.symm.trans h.1)
        have hneP1 : ¬ (x = bP1 ∧ 0 ≤ i ∧ i < 0 + (u32Bytes 0).length) :=
          fun h => hne1 (hS.1.symm.trans h.1)
        rw [dite_eq_left hS, dite_eq_right hneP0] at e1
        rw [dite_eq_left hS, dite_eq_right hneP1] at e2
        dsimp only at e1 e2
        simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
        obtain ⟨rfl, rfl⟩ := e1
        obtain ⟨rfl, rfl⟩ := e2
        exact ⟨Frac.half_compat, rfl⟩
      · rw [dite_eq_right hS] at e1 e2
        dsimp only at e1 e2
        split at e1
        · next h0 =>
          split at e2
          · next h1 => exact False.elim (hne01 (h0.1.symm.trans h1.1))
          · cases e2
        · cases e1
    · intro x m1 m2 e1 e2
      dsimp only [H0, u32Cell, Heaplet.op, Heaplet.metaOnly, Heaplet.bytesSlice] at e1 e2
      by_cases hxS : x = bS
      · subst hxS
        simp only [↓reduceIte, Option.some.injEq] at e1 e2
        exact e1.symm.trans e2
      · simp only [hxS, ↓reduceIte] at e1 e2
        by_cases hx0 : x = bP0
        · subst hx0; simp only [hne01, ↓reduceIte] at e2; cases e2
        · simp only [hx0, ↓reduceIte] at e1; cases e1
  have hBig0 : Heaplet.BigCompat (List.ofFn H0) := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Heaplet.BigCompat,
      Heaplet.bigOp, Heaplet.op_empty_right]
    exact ⟨hc0_1, Heaplet.compat_empty_right _, trivial⟩
  have hProgABC : (compABC testCfg extIncHandler).prog = progABC := by
    unfold compABC; exact PCMComponent.linkList_prog _ _ _ _ _
  refine ((compABC testCfg extIncHandler).drf_adequacy_safeDRF
    (hProgABC ▸ ProgExtends.refl progABC)
    (compABC_imports_sub testCfg extIncHandler) (extInc_tableValid testCfg)
    (Q := fun i rv _ => match i with
      | ⟨0, _⟩ => ⌜rv = .void⌝ ∗
          (BlockInfo bS bmS ∗ PointsToRaw bS 0 Frac.half (u32Bytes 42)) ∗
          (BlockInfo bP0 bmP0 ∗ PointsToRaw bP0 0 Frac.full (u32Bytes 43))
      | ⟨1, _⟩ => ⌜rv = .void⌝ ∗
          (BlockInfo bS bmS ∗ PointsToRaw bS 0 Frac.half (u32Bytes 42)) ∗
          (BlockInfo bP1 bmP1 ∗ PointsToRaw bP1 0 Frac.full (u32Bytes 43)))
    (H0 := H0) hBig0 (by simpa [List.ofFn_succ, List.ofFn_zero, Heaplet.bigOp, H0] using hH0)
    fun _ i => match i with
      | ⟨0, _⟩ => thread_call_add1_safeDRF 0 hne0 hSsz hSal hP0sz hP0al hP0rw
      | ⟨1, _⟩ => thread_call_add1_safeDRF 0 hne1 hSsz hSal hP1sz hP1al hP1rw).1

end SepLogic.PCM.ComponentTests
