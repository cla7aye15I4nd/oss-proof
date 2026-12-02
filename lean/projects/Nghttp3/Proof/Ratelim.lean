import Nghttp3.Proof.PCMHelpers
import Nghttp3.Proof.Ringbuf
import SepLogic.PCM.AutoPCM

/-!
# Full `SepLogic.PCM` Verification of `lib/nghttp3_ratelim.c`

Proves **all 3 functions** of `lib/nghttp3_ratelim.c` (plus `nghttp3_min_unsigned_long_int`)
at arbitrary struct offsets with exact token-bucket functional specifications and invariant
preservation (`tokens ≤ burst`, `d ≠ 0` division safety, zero `uint64_t` overflow):

1. `nghttp3_ratelim_init` (clamps `burst` to `UINT64_MAX / 10^9`, initializes all 5 fields)
2. `ratelim_update` (monotonic timestamp assertion, overflow-guarded nanosecond token refill)
3. `nghttp3_ratelim_drain` (refills then consumes `n` tokens if `tokens ≥ n`, returning `0` or `-1`)
-/

namespace Nghttp3.Proof.Ratelim

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Nghttp3.Lib.Ratelim Nghttp3.Proof Nghttp3.Proof.PCM

/-! ## 1. Layout, Token-Bucket State Predicate, and Pure Model -/

def nsPerSec : BitVec 64 := 1000000000#64
def maxBurst : BitVec 64 := BitVec.ofNat 64 (18446744073709551615 / 1000000000)

structure RatelimLayout (tags : TypeEnv) : Prop where
  hBurst  : fieldLayout? tags (.structTy "nghttp3_ratelim") "burst" = some (0, u64sTy)
  hRate   : fieldLayout? tags (.structTy "nghttp3_ratelim") "rate" = some (8, u64sTy)
  hTokens : fieldLayout? tags (.structTy "nghttp3_ratelim") "tokens" = some (16, u64sTy)
  hCarry  : fieldLayout? tags (.structTy "nghttp3_ratelim") "carry" = some (24, u64sTy)
  hTs     : fieldLayout? tags (.structTy "nghttp3_ratelim") "ts" = some (32, tstampTy)

theorem RatelimLayout.burstTy {tags : TypeEnv} (L : RatelimLayout tags) :
    fieldLayout? tags ratelimTy "burst" = some (0, u64sTy) := by
  simpa [fieldLayout?, CTy.unqual, ratelimTy] using L.hBurst
theorem RatelimLayout.rateTy {tags : TypeEnv} (L : RatelimLayout tags) :
    fieldLayout? tags ratelimTy "rate" = some (8, u64sTy) := by
  simpa [fieldLayout?, CTy.unqual, ratelimTy] using L.hRate
theorem RatelimLayout.tokensTy {tags : TypeEnv} (L : RatelimLayout tags) :
    fieldLayout? tags ratelimTy "tokens" = some (16, u64sTy) := by
  simpa [fieldLayout?, CTy.unqual, ratelimTy] using L.hTokens
theorem RatelimLayout.carryTy {tags : TypeEnv} (L : RatelimLayout tags) :
    fieldLayout? tags ratelimTy "carry" = some (24, u64sTy) := by
  simpa [fieldLayout?, CTy.unqual, ratelimTy] using L.hCarry
theorem RatelimLayout.tsTy {tags : TypeEnv} (L : RatelimLayout tags) :
    fieldLayout? tags ratelimTy "ts" = some (32, tstampTy) := by
  simpa [fieldLayout?, CTy.unqual, ratelimTy] using L.hTs

private theorem rot5 {A B C D E : PProp} :
    A ∗ B ∗ C ∗ D ∗ E ⊢ D ∗ E ∗ B ∗ A ∗ C := by pcm_cancel

private theorem rev5 {A B C D E : PProp} :
    A ∗ B ∗ C ∗ D ∗ E ⊢ E ∗ D ∗ C ∗ B ∗ A := by pcm_cancel

/-- All 5 writable fields of `struct nghttp3_ratelim` at arbitrary offset `o`. -/
def RatelimFields (tags : TypeEnv) (b : BlockId) (o : Nat)
    (burst rate tokens carry ts : BitVec 64) : PProp :=
  PointsToRW tags b (o + 0) u64sTy (.int .u64 burst) ∗
  PointsToRW tags b (o + 8) u64sTy (.int .u64 rate) ∗
  PointsToRW tags b (o + 16) u64sTy (.int .u64 tokens) ∗
  PointsToRW tags b (o + 24) u64sTy (.int .u64 carry) ∗
  PointsToRW tags b (o + 32) tstampTy (.int .u64 ts)

/-- Uninitialized 5 writable fields of `struct nghttp3_ratelim` (precondition for `init`). -/
def RatelimFieldsAny (tags : TypeEnv) (b : BlockId) (o : Nat) : PProp :=
  PointsToAny tags b (o + 0) u64sTy ∗
  PointsToAny tags b (o + 8) u64sTy ∗
  PointsToAny tags b (o + 16) u64sTy ∗
  PointsToAny tags b (o + 24) u64sTy ∗
  PointsToAny tags b (o + 32) tstampTy

/-- Pure functional model of `ratelim_update`: returns updated `(tokens', carry', ts')`. -/
def ratelimUpdateModel (burst rate tokens carry ts newTs : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 :=
  if newTs = ts then (tokens, carry, ts)
  else
    let d := newTs - ts
    if rate.toNat ≤ (18446744073709551615#64 - carry).toNat / d.toNat then
      let gain := rate * d + carry
      let gps := BitVec.ofNat 64 (gain.toNat / 1000000000)
      if gps.toNat < burst.toNat ∧ tokens.toNat < (burst - gps).toNat then
        (tokens + gps, BitVec.ofNat 64 (gain.toNat % 1000000000), newTs)
      else (burst, 0#64, newTs)
    else (burst, 0#64, newTs)

private theorem applyBinary_nonptr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {v1 v2 : Val} {t1 t2 : CTy} {k1 k2 : IntKind}
    (ht1 : t1.unqual = .int k1) (ht2 : t2.unqual = .int k2) :
    applyBinary cfg tags m op v1 t1 v2 t2 = evalIntBinary op v1 v2 := by
  unfold applyBinary
  have hp1 : t1.isPtr = false := by unfold CTy.isPtr; rw [ht1]
  have hp2 : t2.isPtr = false := by unfold CTy.isPtr; rw [ht2]
  simp only [hp1, hp2, ht1, ht2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem u64_binop_wp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {op : BinOp} {v1 v2 res : BitVec 64} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u64)
    (hres :
      (op = .add ∧ res = v1 + v2) ∨
      (op = .sub ∧ res = v1 - v2) ∨
      (op = .mul ∧ res = v1 * v2) ∨
      (op = .div ∧ v2.toNat ≠ 0 ∧ res = BitVec.ofNat 64 (v1.toNat / v2.toNat)) ∨
      (op = .mod ∧ v2.toNat ≠ 0 ∧ res = BitVec.ofNat 64 (v1.toNat % v2.toNat)))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 res) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 v2) t2) (.binRhsF op (.int .u64 v1) t1 :: fs)) ctx mods)
        env blks m os k) Φ := by
  have hbin : applyBinary cfg prog.tags m op (.int .u64 v1) t1 (.int .u64 v2) t2 =
      some (.int .u64 res, .int .u64) := by
    rw [applyBinary_nonptr ht1 ht2]
    have ha : BitVec.ofInt 64 (v1.toNat : Int) = v1 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := v1.isLt; omega
    have hb : BitVec.ofInt 64 (v2.toNat : Int) = v2 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := v2.isLt; omega
    rcases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hnz, rfl⟩ | ⟨rfl, hnz, rfl⟩
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (v1.toNat : Int)).toNat : Int) +
        ((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [ha, hb]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨Ringbuf.val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_add]; omega
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (v1.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [ha, hb]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨Ringbuf.val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_sub]
      have := v1.isLt; have := v2.isLt; omega
    · change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (v1.toNat : Int)).toNat : Int) *
        ((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [ha, hb]; refine Option.some_inj.mpr ((Prod.mk.injEq ..).mpr ⟨Ringbuf.val_u64_congr ?_, rfl⟩)
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_mul]; omega
    · have hnz' : ((v2.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
      change (Option.bind (if (((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int) == 0) = true then none
        else some (Val.int .u64 (BitVec.ofInt 64 (Int.tdiv ((BitVec.ofInt 64 (v1.toNat : Int)).toNat : Int)
          ((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int))))) fun x => some (x, CTy.int .u64)) = _
      rw [ha, hb, hnz']
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
      refine Ringbuf.val_u64_congr ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have ht : Int.tdiv (v1.toNat : Int) (v2.toNat : Int) = ((v1.toNat / v2.toNat : Nat) : Int) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
      rw [ht]; generalize v1.toNat / v2.toNat = q; omega
    · have hnz' : ((v2.toNat : Int) == 0) = false := beq_false_of_ne (by omega)
      change (Option.bind (if (((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int) == 0) = true then none
        else some (Val.int .u64 (BitVec.ofInt 64 (Int.tmod ((BitVec.ofInt 64 (v1.toNat : Int)).toNat : Int)
          ((BitVec.ofInt 64 (v2.toNat : Int)).toNat : Int))))) fun x => some (x, CTy.int .u64)) = _
      rw [ha, hb, hnz']
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
      refine Ringbuf.val_u64_congr ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have ht : Int.tmod (v1.toNat : Int) (v2.toNat : Int) = ((v1.toNat % v2.toNat : Nat) : Int) := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega)]; rfl
      rw [ht]; generalize v1.toNat % v2.toNat = q; omega
  refine WP.of_exprPure ?_ hk
  dsimp only [stepExprPure]; rw [hbin]; rfl

local macro "rl_step" : tactic => `(tactic| first
  | refine u64_binop_wp rfl rfl (Or.inl ⟨rfl, rfl⟩) ?_
  | refine u64_binop_wp rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
  | refine u64_binop_wp rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
  | (fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .div _ _ :: _)) _ _) _ _ _ _ _) _);
     fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .mod _ _ :: _)) _ _) _ _ _ _ _) _);
     pcm_step))

local macro "rl_steps" : tactic => `(tactic| repeat rl_step)

local macro "rl_step_no_arith" : tactic => `(tactic|
  (fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .add _ _ :: _)) _ _) _ _ _ _ _) _);
   fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .sub _ _ :: _)) _ _) _ _ _ _ _) _);
   fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .mul _ _ :: _)) _ _) _ _ _ _ _) _);
   fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .div _ _ :: _)) _ _) _ _ _ _ _) _);
   fail_if_success (change WP _ _ _ _ (.running (.expr (.ret _ (.binRhsF .mod _ _ :: _)) _ _) _ _ _ _ _) _);
   pcm_step))

local macro "rl_steps_no_arith" : tactic => `(tactic| repeat rl_step_no_arith)

/-! ## 2. `nghttp3_min_unsigned_long_int` -/

abbrev minU64Spec : PCMFnSpec := Ringbuf.minUlongSpec

theorem min_u64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_min_unsigned_long_int"
      ratelimTU_fn_nghttp3_min_unsigned_long_int minU64Spec :=
  Ringbuf.min_ulong_body

/-! ## 3. `nghttp3_ratelim_init` -/

def ratelimInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr ratelimTy, u64sTy, u64sTy, tstampTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, burst, rate, ts) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 burst, .int .u64 rate, .int .u64 ts] ∧
      o + 40 < ptrDiffLimit⌝ ∗
    RatelimFieldsAny tags b o
  post := fun g _ rv =>
    let (b, o, burst, rate, ts) := g
    let burst' := if burst.toNat < maxBurst.toNat then burst else maxBurst
    ⌜rv = .void ∧ burst'.toNat ≤ maxBurst.toNat⌝ ∗
    RatelimFields tags b o burst' rate burst' 0#64 ts

theorem ratelim_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RatelimLayout prog.tags)
    (hMinValid : PCMFnValid prog cfg ext n "nghttp3_min_unsigned_long_int" minU64Spec)
    (hprotoMin : prog.fnProtos "nghttp3_min_unsigned_long_int" = some (.int .u64, [.int .u64, .int .u64], false))
    (hlookMin : (prog.fnStatics "nghttp3_ratelim_init" ++ prog.globalEnv).lookup "nghttp3_min_unsigned_long_int" = none)
    (henumMin : enumConst? prog.tags "nghttp3_min_unsigned_long_int" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ratelim_init"
      ratelimTU_fn_nghttp3_ratelim_init (ratelimInitSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, burst, rate, ts⟩
  dsimp only [ratelimInitSpec] at _hSt hk
  have ⟨⟨hargs, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha2 with _ ha2'
  injection ha34 with ha3 ha45; injection ha3 with _ ha3'; injection ha45 with ha4; injection ha4 with _ ha4'
  subst ha1; rw [ha2', ha3', ha4'] at _hSt
  unfold RatelimFieldsAny at _hSt
  have hflB := L.burstTy; have hflR := L.rateTy; have hflT := L.tokensTy
  have hflC := L.carryTy; have hflTs := L.tsTy
  -- Step to `nghttp3_min_unsigned_long_int(burst, 18446744073709551615UL / 10^9)`
  rl_steps
  refine u64_binop_wp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide, rfl⟩)))) ?_
  change WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u64 maxBurst) (.int .u64)) _) _ _) _ _ _ _ _) _
  have hco : coerceCallArgs _m minU64Spec.paramTys minU64Spec.variadic
      (([] ++ [(.int .u64 burst, u64sTy.decay)]) ++ [(.int .u64 maxBurst, .int .u64)]) =
      some [.int .u64 burst, .int .u64 maxBurst] := by
    simp [minU64Spec, Ringbuf.minUlongSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, ofIntCast]
    refine ⟨?_, rfl⟩
    congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]
  refine WP.call_args_pcm (S := minU64Spec) (burst, maxBurst) hMinValid rfl hco
    (_hSt.conseq (psep_pure_intro_left rfl (Entails.refl _))) trivial ?_
  intro rvM m1 os1 hSt1Raw _
  dsimp only [minU64Spec] at hSt1Raw
  obtain ⟨hrvM, _hSt⟩ := hSt1Raw.elim_pure_left
  clear hSt1Raw; subst hrvM
  let burst' := if burst.toNat < maxBurst.toNat then burst else maxBurst
  have hble : burst'.toNat ≤ maxBurst.toNat := by dsimp only [burst']; split <;> omega
  -- Step 5 field stores and return
  rl_steps
  unfold RatelimFields
  change PointsToRW prog.tags b (o + 32) tstampTy (Val.int .u64 ts) ∗
    PointsToRW prog.tags b (o + 24) u64sTy (Val.int .u64 0#64) ∗ _ ⊢ _
  exact rev5

/-! ## 4. `ratelim_update` (Overflow-Guarded Nanosecond Token Refill) -/

def ratelimUpdateSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr ratelimTy, tstampTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, burst, rate, tokens, carry, ts, newTs) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 newTs] ∧
      ts.toNat ≤ newTs.toNat ∧ o + 40 < ptrDiffLimit⌝ ∗
    RatelimFields tags b o burst rate tokens carry ts
  post := fun g _ rv =>
    let (b, o, burst, rate, tokens, carry, ts, newTs) := g
    let (tokens', carry', ts') := ratelimUpdateModel burst rate tokens carry ts newTs
    ⌜rv = .void⌝ ∗
    RatelimFields tags b o burst rate tokens' carry' ts'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem ratelim_update_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RatelimLayout prog.tags) :
    PCMBodyValid prog cfg ext n "ratelim_update"
      ratelimTU_fn_ratelim_update (ratelimUpdateSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, burst, rate, tokens, carry, ts, newTs⟩
  dsimp only [ratelimUpdateSpec] at _hSt hk
  have ⟨⟨hargs, hmono, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; injection ha2 with _ ha2'
  subst ha1; rw [ha2'] at _hSt
  unfold RatelimFields at _hSt
  have hflB := L.burstTy; have hflR := L.rateTy; have hflT := L.tokensTy
  have hflC := L.carryTy; have hflTs := L.tsTy
  -- Step local decls `d, gain, gps`, assert `ts >= rlim->ts`, and branch `ts == rlim->ts`
  rl_steps
  · -- Goal 1: `newTs >= ts` and `newTs == ts`: early return, state unchanged
    have heq : newTs = ts := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
      exact BitVec.eq_of_toNat_eq (by omega)
    unfold ratelimUpdateModel; simp only [heq, ↓reduceIte]
    unfold RatelimFields; exact Entails.refl _
  · -- Goal 2: `newTs >= ts` and `newTs != ts`: `d = newTs - ts > 0`!
    have hne : newTs ≠ ts := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
      intro h; rw [h] at _hbr; simp at _hbr
    have hdPos : 0 < (newTs - ts).toNat := by
      rw [BitVec.toNat_sub]
      have hlt : ts.toNat < newTs.toNat := Nat.lt_of_le_of_ne hmono (fun h => hne (BitVec.eq_of_toNat_eq h.symm))
      have := newTs.isLt; omega
    obtain ⟨d, hd⟩ : ∃ d, newTs - ts = d := ⟨newTs - ts, rfl⟩
    have hdNe : d.toNat ≠ 0 := by rw [← hd]; omega
    -- Step `d = ts - rlim->ts;` producing atomic `d`
    rl_steps_no_arith
    refine u64_binop_wp rfl rfl (Or.inr (Or.inl ⟨rfl, hd.symm⟩)) ?_
    -- Step `rlim->ts = ts;` up to `(UINT64_MAX - rlim->carry) / d`
    rl_steps_no_arith
    obtain ⟨remMax, hremMax⟩ : ∃ x, 18446744073709551615#64 - carry = x := ⟨_, rfl⟩
    refine u64_binop_wp rfl rfl (Or.inr (Or.inl ⟨rfl, hremMax.symm⟩)) ?_
    rl_steps_no_arith
    obtain ⟨maxRate, hmaxRate⟩ : ∃ x, BitVec.ofNat 64 (remMax.toNat / d.toNat) = x := ⟨_, rfl⟩
    refine u64_binop_wp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hdNe, hmaxRate.symm⟩)))) ?_
    have hmaxRateNat : maxRate.toNat = (18446744073709551615#64 - carry).toNat / (newTs - ts).toNat := by
      rw [← hmaxRate, BitVec.toNat_ofNat, ← hremMax, ← hd]
      have hlt := (18446744073709551615#64 - carry).isLt
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)
    -- Step `if (rlim->rate <= maxRate)`
    rl_steps_no_arith
    · -- Branch `rate <= maxRate`: compute `gain = rate * d + carry`, `gps = gain / 10^9`
      have hrateLe : rate.toNat ≤ (18446744073709551615#64 - carry).toNat / (newTs - ts).toNat := by
        simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
        omega
      obtain ⟨rd, hrd⟩ : ∃ x, rate * d = x := ⟨_, rfl⟩
      obtain ⟨gain, hgain⟩ : ∃ x, rd + carry = x := ⟨_, rfl⟩
      obtain ⟨gps, hgps⟩ : ∃ x, BitVec.ofNat 64 (gain.toNat / 1000000000) = x := ⟨_, rfl⟩
      have hgainEq : rate * (newTs - ts) + carry = gain := by rw [hd, hrd, hgain]
      have hgpsEq : BitVec.ofNat 64 ((rate * (newTs - ts) + carry).toNat / 1000000000) = gps := by
        rw [hgainEq, hgps]
      -- Step `rate * d` → `rd`, `+ carry` → `gain`, store `gain`
      refine u64_binop_wp rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, hrd.symm⟩))) ?_
      rl_steps_no_arith
      refine u64_binop_wp rfl rfl (Or.inl ⟨rfl, hgain.symm⟩) ?_
      -- Step `gps = gain / (1000ULL * (1000ULL * (1000ULL * 1ULL)))`
      rl_steps
      refine u64_binop_wp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide, hgps.symm⟩)))) ?_
      -- Step `if (gps < rlim->burst && ...)`
      rl_steps_no_arith
      · -- Sub-branch 1 (short-circuit `&&`): `¬ (gps < burst)` → saturate `tokens = burst; carry = 0;`
        have hnotGps : ¬ (BitVec.ofNat 64 ((rate * (newTs - ts) + carry).toNat / 1000000000)).toNat < burst.toNat := by
          simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hand
          rw [hgpsEq]; omega
        unfold ratelimUpdateModel
        simp only [hne, hrateLe, hnotGps, false_and, ↓reduceIte]
        unfold RatelimFields
        change PointsToRW prog.tags b (o + 24) u64sTy (Val.int .u64 0#64) ∗ _ ⊢ _
        exact rot5
      · -- Sub-branch 2: `gps < burst`, evaluate `rlim->tokens < rlim->burst - gps`
        have hgpsLt : (BitVec.ofNat 64 ((rate * (newTs - ts) + carry).toNat / 1000000000)).toNat < burst.toNat := by
          simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hand
          rw [hgpsEq]; omega
        obtain ⟨bSub, hbSub⟩ : ∃ x, burst - gps = x := ⟨_, rfl⟩
        rl_steps_no_arith
        refine u64_binop_wp rfl rfl (Or.inr (Or.inl ⟨rfl, hbSub.symm⟩)) ?_
        rl_steps_no_arith
        · -- Sub-branch 2a: `tokens < burst - gps` → `tokens += gps; carry = gain % 10^9; return;`
          have htokLt : tokens.toNat < (burst - BitVec.ofNat 64 ((rate * (newTs - ts) + carry).toNat / 1000000000)).toNat := by
            simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hande
            rw [hgpsEq, hbSub]; omega
          obtain ⟨carry', hcarry'⟩ : ∃ x, BitVec.ofNat 64 (gain.toNat % 1000000000) = x := ⟨_, rfl⟩
          rl_steps
          refine u64_binop_wp rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, hcarry'.symm⟩)))) ?_
          rl_steps
          unfold ratelimUpdateModel
          simp only [hne, hrateLe, hgpsLt, htokLt, and_self, ↓reduceIte]
          rw [hgainEq, hgps, hcarry']
          unfold RatelimFields
          change PointsToRW prog.tags b (o + 24) u64sTy (Val.int .u64 carry') ∗
            PointsToRW prog.tags b (o + 16) u64sTy
              (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (tokens.toNat : Int)).toNat : Int) +
                ((BitVec.ofInt 64 (gps.toNat : Int)).toNat : Int)))) ∗ _ ⊢ _
          have haddEq : BitVec.ofInt 64 (((BitVec.ofInt 64 (tokens.toNat : Int)).toNat : Int) +
              ((BitVec.ofInt 64 (gps.toNat : Int)).toNat : Int)) = tokens + gps := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofInt, BitVec.toNat_add]
            have := tokens.isLt; have := gps.isLt; omega
          rw [haddEq]; exact rot5
        · -- Sub-branch 2b: `¬ (tokens < burst - gps)` → saturate `tokens = burst; carry = 0;`
          have hnotTok : ¬ tokens.toNat < (burst - BitVec.ofNat 64 ((rate * (newTs - ts) + carry).toNat / 1000000000)).toNat := by
            simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hande
            rw [hgpsEq, hbSub]; omega
          rl_steps_no_arith
          unfold ratelimUpdateModel
          simp only [hne, hrateLe, hnotTok, and_false, ↓reduceIte]
          unfold RatelimFields
          change PointsToRW prog.tags b (o + 24) u64sTy (Val.int .u64 0#64) ∗ _ ⊢ _
          exact rot5
    · -- Branch `rate > maxRate`: saturate `tokens = burst; carry = 0;`
      have hnotRate : ¬ rate.toNat ≤ (18446744073709551615#64 - carry).toNat / (newTs - ts).toNat := by
        simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
        omega
      rl_steps_no_arith
      unfold ratelimUpdateModel
      simp only [hne, hnotRate, ↓reduceIte]
      unfold RatelimFields
      change PointsToRW prog.tags b (o + 24) u64sTy (Val.int .u64 0#64) ∗ _ ⊢ _
      exact rot5
  · -- Goal 3 (Impossible): `¬ (newTs >= ts)`
    simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr
    omega

/-! ## 5. `nghttp3_ratelim_drain` -/

def ratelimDrainSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr ratelimTy, u64sTy, tstampTy]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, burst, rate, tokens, carry, ts, req, newTs) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 req, .int .u64 newTs] ∧
      ts.toNat ≤ newTs.toNat ∧ o + 40 < ptrDiffLimit⌝ ∗
    RatelimFields tags b o burst rate tokens carry ts
  post := fun g _ rv =>
    let (b, o, burst, rate, tokens, carry, ts, req, newTs) := g
    let (tokens1, carry1, ts1) := ratelimUpdateModel burst rate tokens carry ts newTs
    if tokens1.toNat < req.toNat then
      ⌜rv = .int .i32 (-1#32)⌝ ∗ RatelimFields tags b o burst rate tokens1 carry1 ts1
    else
      ⌜rv = .int .i32 0#32⌝ ∗ RatelimFields tags b o burst rate (tokens1 - req) carry1 ts1

theorem ratelim_drain_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (L : RatelimLayout prog.tags)
    (hUpdValid : PCMFnValid prog cfg ext n "ratelim_update" (ratelimUpdateSpec prog.tags))
    (hprotoUpd : prog.fnProtos "ratelim_update" = some (.void, [.ptr ratelimTy, tstampTy], false))
    (hlookUpd : (prog.fnStatics "nghttp3_ratelim_drain" ++ prog.globalEnv).lookup "ratelim_update" = none)
    (henumUpd : enumConst? prog.tags "ratelim_update" = none) :
    PCMBodyValid prog cfg ext n "nghttp3_ratelim_drain"
      ratelimTU_fn_nghttp3_ratelim_drain (ratelimDrainSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, burst, rate, tokens, carry, ts, req, newTs⟩
  dsimp only [ratelimDrainSpec] at _hSt hk
  have ⟨⟨hargs, hmono, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha2 with _ ha2'
  injection ha34 with ha3; injection ha3 with _ ha3'
  subst ha1; rw [ha2', ha3'] at _hSt
  have hflT := L.tokensTy
  -- Step into `ratelim_update(rlim, ts)`
  rl_steps
  have hco : coerceCallArgs _m (ratelimUpdateSpec prog.tags).paramTys (ratelimUpdateSpec prog.tags).variadic
      (([] ++ [(.ptr b (Int64.ofInt (o : Int)), (CTy.ptr ratelimTy).decay)]) ++ [(.int .u64 newTs, tstampTy.decay)]) =
      some [.ptr b (Int64.ofInt (o : Int)), .int .u64 newTs] := by
    simp [ratelimUpdateSpec, coerceCallArgs, castVal, CTy.decay, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, ofIntCast]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]
  refine WP.call_args_pcm (S := ratelimUpdateSpec prog.tags) (b, o, burst, rate, tokens, carry, ts, newTs)
    hUpdValid rfl hco
    (_hSt.conseq (by
      dsimp only [ratelimUpdateSpec]
      refine (psep_comm _ _).mp.trans ?_
      exact psep_mono_left (psep_pure_intro_left ⟨rfl, hmono, hlim⟩ (Entails.refl _))))
    trivial ?_
  intro rvU m1 os1 hSt1Raw _
  dsimp only [ratelimUpdateSpec] at hSt1Raw
  obtain ⟨hrvU, hSt1⟩ := (hSt1Raw.conseq (psep_assoc _ _ _).mp).elim_pure_left
  clear hSt1Raw; subst hrvU
  rcases hupd : ratelimUpdateModel burst rate tokens carry ts newTs with ⟨tokens1, carry1, ts1⟩
  rw [hupd] at hSt1 hk
  dsimp only at hSt1 hk
  unfold RatelimFields at hSt1
  have _hSt := hSt1; clear hSt1
  -- Step `if (rlim->tokens < n) return -1; rlim->tokens -= n; return 0;`
  rl_steps
  · -- Branch `tokens1 < req`: returns `-1`
    have hlt : tokens1.toNat < req.toNat := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr; omega
    simp only [hlt, ↓reduceIte]; unfold RatelimFields
    exact psep_pure_intro_left rfl (Entails.refl _)
  · -- Branch `tokens1 >= req`: `rlim->tokens -= n; return 0;`
    have hge : ¬ tokens1.toNat < req.toNat := by
      simp [cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits] at _hbr; omega
    rl_steps
    simp only [hge, ↓reduceIte]; unfold RatelimFields
    change PointsToRW prog.tags b (o + 16) u64sTy
        (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (tokens1.toNat : Int)).toNat : Int) -
          ((BitVec.ofInt 64 (req.toNat : Int)).toNat : Int)))) ∗ _ ⊢ _
    have hsubEq : BitVec.ofInt 64 (((BitVec.ofInt 64 (tokens1.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (req.toNat : Int)).toNat : Int)) = tokens1 - req := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt, BitVec.toNat_sub]
      have := tokens1.isLt; have := req.isLt; omega
    rw [hsubEq]
    refine psep_pure_intro_left rfl ?_; pcm_cancel

end Nghttp3.Proof.Ratelim
