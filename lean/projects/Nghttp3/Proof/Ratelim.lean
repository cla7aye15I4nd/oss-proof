import Nghttp3.Proof.PCMHelpers
import Nghttp3.Proof.LoopFreeTerm
import Nghttp3.Proof.Ringbuf
import SepLogic.PCM.AutoPCM
import C99.Proof.InitNames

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
open Nghttp3.Spec Nghttp3.Lib.Ratelim Nghttp3.Proof Nghttp3.Proof.Linkage Nghttp3.Proof.PCM Nghttp3.Proof.LoopFreeTerm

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

private theorem ratelimMinName_scoped : ratelimMinName.startsWith "#" = true := by
  simp [ratelimMinName]

/-- The ratelim translation unit inlines the same header body under its qualified symbol. -/
theorem min_u64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n ratelimMinName ratelimMinFn minU64Spec :=
  Ringbuf.min_ulong_body_at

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
    (hMinValid : PCMFnValid prog cfg ext n ratelimMinName minU64Spec)
    (hprotoMin : prog.fnProtos ratelimMinName = some (.int .u64, [.int .u64, .int .u64], false))
    (hlookMin : (prog.fnStatics "nghttp3_ratelim_init" ++ prog.globalEnv).lookup "nghttp3_min_unsigned_long_int" = some (19, .typedef ratelimMinName .void)) :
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
  refine WP.of_exprPure (C99.Proof.stepExpr_var_bindingFn (x := "nghttp3_min_unsigned_long_int")
    (v := .fnPtr ratelimMinName) (ft := .fnPtr (.int .u64) [.int .u64, .int .u64] false)
    (by exact hlookMin) (by simp only [bindingFn?, ratelimMinName_scoped, ↓reduceIte, hprotoMin, Option.map_some])) ?_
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

/-! ## 6. `Goal.safety` Bridge (`ratelim_calls`) -/

private theorem ratelimFieldsAny_of_typedCell {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64}
    (hszR : sizeofTy tags (.structTy "nghttp3_ratelim") = 40)
    (halR : alignofTy tags (.structTy "nghttp3_ratelim") = 8)
    (hall : allowed b) (htc : TypedCell tags m (.ptr b off) (.structTy "nghttp3_ratelim")) :
    0 ≤ off.toInt ∧ off.toInt.toNat + 40 < ptrDiffLimit ∧
      PCMSt m (RatelimFieldsAny tags b off.toInt.toNat) (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hb, hrw, hin, hal⟩ := htc
  injection heq with h1 h2; subst h1 h2
  rw [hszR] at hin; rw [halR] at hal
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat + 40 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have halNat : (blk.baseAddr.toNat + off.toInt.toNat) % 8 = 0 := by
    unfold Mem.isAligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal; exact hal.2
  have hs := of_frameHalf_fullSlice (allowed := allowed) (o := off.toInt.toNat) (n := 40) hall hb hhi
  refine ⟨hlo, hlim, hs.conseq ?_⟩
  let o := off.toInt.toNat
  let bm := BlockMeta.ofBlock blk
  have hsplit : Uninit b o 40 ⊢
      Uninit b (o + 0) 8 ∗ Uninit b (o + 8) 8 ∗ Uninit b (o + 16) 8 ∗
      Uninit b (o + 24) 8 ∗ Uninit b (o + 32) 8 := by
    have s1 := (Uninit_add b o 8 32).mp
    have s2 := (Uninit_add b (o + 8) 8 24).mp
    have s3 := (Uninit_add b (o + 16) 8 16).mp
    have s4 := (Uninit_add b (o + 24) 8 8).mp
    have e0 : o + 0 = o := Nat.add_zero o
    have e16 : o + 8 + 8 = o + 16 := by omega
    have e24 : o + 16 + 8 = o + 24 := by omega
    have e32 : o + 24 + 8 = o + 32 := by omega
    rw [e0]
    refine s1.trans (psep_mono_right (s2.trans (psep_mono_right ?_)))
    rw [e16]; refine s3.trans (psep_mono_right ?_)
    rw [e24]; simpa [e32] using s4
  have hszU : sizeofTy tags u64sTy = 8 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have halU : alignofTy tags u64sTy = 8 := by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hszT : sizeofTy tags tstampTy = 8 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have halT : alignofTy tags tstampTy = 8 := by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits]
  have hA0 : BlockInfo b bm ∗ Uninit b (o + 0) 8 ⊢ PointsToAny tags b (o + 0) u64sTy := by
    simpa [hszU] using pointsToAny_of_blockInfo_uninit (tags := tags) (ty := u64sTy) (b := b) (bm := bm)
      (o := o + 0) hrw (by rw [halU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega) (by rw [hszU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega)
  have hA1 : BlockInfo b bm ∗ Uninit b (o + 8) 8 ⊢ PointsToAny tags b (o + 8) u64sTy := by
    simpa [hszU] using pointsToAny_of_blockInfo_uninit (tags := tags) (ty := u64sTy) (b := b) (bm := bm)
      (o := o + 8) hrw (by rw [halU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega) (by rw [hszU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega)
  have hA2 : BlockInfo b bm ∗ Uninit b (o + 16) 8 ⊢ PointsToAny tags b (o + 16) u64sTy := by
    simpa [hszU] using pointsToAny_of_blockInfo_uninit (tags := tags) (ty := u64sTy) (b := b) (bm := bm)
      (o := o + 16) hrw (by rw [halU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega) (by rw [hszU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega)
  have hA3 : BlockInfo b bm ∗ Uninit b (o + 24) 8 ⊢ PointsToAny tags b (o + 24) u64sTy := by
    simpa [hszU] using pointsToAny_of_blockInfo_uninit (tags := tags) (ty := u64sTy) (b := b) (bm := bm)
      (o := o + 24) hrw (by rw [halU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega) (by rw [hszU]; dsimp only [bm, o, BlockMeta.ofBlock]; omega)
  have hA4 : BlockInfo b bm ∗ Uninit b (o + 32) 8 ⊢ PointsToAny tags b (o + 32) tstampTy := by
    simpa [hszT] using pointsToAny_of_blockInfo_uninit (tags := tags) (ty := tstampTy) (b := b) (bm := bm)
      (o := o + 32) hrw (by rw [halT]; dsimp only [bm, o, BlockMeta.ofBlock]; omega) (by rw [hszT]; dsimp only [bm, o, BlockMeta.ofBlock]; omega)
  have hdup5 : BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm := by
    have d := duplicable_dup (BlockInfo b bm)
    calc BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm := d
      _ ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ BlockInfo b bm) := psep_mono_right d
      _ ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ (BlockInfo b bm ∗ BlockInfo b bm)) := psep_mono_right (psep_mono_right d)
      _ ⊢ _ := psep_mono_right (psep_mono_right (psep_mono_right d))
  unfold RatelimFieldsAny
  calc BlockInfo b bm ∗ Uninit b o 40
      ⊢ (BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm) ∗
        (Uninit b (o + 0) 8 ∗ Uninit b (o + 8) 8 ∗ Uninit b (o + 16) 8 ∗ Uninit b (o + 24) 8 ∗ Uninit b (o + 32) 8) :=
          psep_mono hdup5 hsplit
    _ ⊢ (BlockInfo b bm ∗ Uninit b (o + 0) 8) ∗ (BlockInfo b bm ∗ Uninit b (o + 8) 8) ∗
        (BlockInfo b bm ∗ Uninit b (o + 16) 8) ∗ (BlockInfo b bm ∗ Uninit b (o + 24) 8) ∗
        (BlockInfo b bm ∗ Uninit b (o + 32) 8) := by pcm_cancel
    _ ⊢ _ := psep_mono hA0 (psep_mono hA1 (psep_mono hA2 (psep_mono hA3 hA4)))

private theorem readField_u64_of_readNatField_rl {tags : TypeEnv} {m : Mem} {p : Val} {fld : String}
    {foff : Nat} {fty : CTy} {v : Nat}
    (hfl : fieldLayout? tags (.structTy "nghttp3_ratelim") fld = some (foff, fty))
    (hu : fty.unqual = .int .u64)
    (hr : readNatField? tags m p "nghttp3_ratelim" fld = some v) :
    ∃ b off, ∃ bv : BitVec 64, p = .ptr b off ∧
      readField? tags m p "nghttp3_ratelim" fld = some (.int .u64 bv) ∧ bv.toNat = v := by
  unfold readNatField? at hr
  cases hrf : readField? tags m p "nghttp3_ratelim" fld with
  | none => simp [hrf] at hr
  | some val =>
    rw [hrf] at hr; dsimp only [bind, Option.bind] at hr
    cases p with
    | ptr b off =>
      unfold readField? at hrf; simp only [hfl, bind, Option.bind] at hrf
      cases val with
      | «int» k bv =>
        have hk : k = .u64 := by
          unfold readVal at hrf; dsimp only at hrf; rw [hu] at hrf
          rw [show (CTy.int .u64).intKind? = some .u64 from rfl] at hrf
          simp only [bind, Option.bind, pure, Pure.pure] at hrf
          cases h1 : m.blocks b with
          | none => rw [h1] at hrf; cases hrf
          | some blk =>
            rw [h1] at hrf; dsimp only at hrf
            cases h2 : Mem.isAligned blk (Int64.ofInt (off.toInt + (foff : Nat))) IntKind.u64.align with
            | false => rw [h2] at hrf; simp [guard, Alternative.failure] at hrf
            | true =>
              rw [h2] at hrf; simp only [guard_true] at hrf
              cases h3 : m.readBytes b (Int64.ofInt (off.toInt + (foff : Nat))) IntKind.u64.bytes with
              | none => rw [h3] at hrf; cases hrf
              | some bs =>
                rw [h3] at hrf; dsimp only at hrf
                cases h4 : Mem.decodeInt .u64 bs with
                | none => rw [h4] at hrf; cases hrf
                | some dv => rw [h4] at hrf; dsimp only at hrf; injection hrf with hv; injection hv with hk; exact hk.symm
        subst hk
        simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
        exact ⟨b, off, bv, rfl, rfl, hr⟩
      | _ => simp at hr
    | _ => unfold readField? at hrf; cases hrf

private theorem ratelimFields_of_typedCell {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {off : Int64} {burst rate tokens carry ts : BitVec 64}
    (L : RatelimLayout tags)
    (hszR : sizeofTy tags (.structTy "nghttp3_ratelim") = 40)
    (hall : allowed b) (htc : TypedCell tags m (.ptr b off) (.structTy "nghttp3_ratelim"))
    (hrB : readField? tags m (.ptr b off) "nghttp3_ratelim" "burst" = some (.int .u64 burst))
    (hrR : readField? tags m (.ptr b off) "nghttp3_ratelim" "rate" = some (.int .u64 rate))
    (hrT : readField? tags m (.ptr b off) "nghttp3_ratelim" "tokens" = some (.int .u64 tokens))
    (hrC : readField? tags m (.ptr b off) "nghttp3_ratelim" "carry" = some (.int .u64 carry))
    (hrTs : readField? tags m (.ptr b off) "nghttp3_ratelim" "ts" = some (.int .u64 ts)) :
    0 ≤ off.toInt ∧ off.toInt.toNat + 40 < ptrDiffLimit ∧
      PCMSt m (RatelimFields tags b off.toInt.toNat burst rate tokens carry ts) (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hb, hrw, hin, _⟩ := htc
  injection heq with h1 h2; subst h1 h2
  rw [hszR] at hin
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat + 40 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  let o := off.toInt.toNat
  have ho_eq : off.toInt = (o : Int) := (Int.toNat_of_nonneg hlo).symm
  have hs := of_frameHalf_fullBytes (allowed := allowed) (o := o) (n := 40) hall hb hhi
  refine ⟨hlo, hlim, hs.conseq ?_⟩
  have hszU : sizeofTy tags u64sTy = 8 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have hszT : sizeofTy tags tstampTy = 8 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have hmk : ∀ {foff : Nat} {fty : CTy} {v : BitVec 64} {fld : String},
      fieldLayout? tags (.structTy "nghttp3_ratelim") fld = some (foff, fty) →
      readField? tags m (.ptr b off) "nghttp3_ratelim" fld = some (.int .u64 v) →
      SepLogic.PCM.ContractBridge.isValueTy fty = true →
      sizeofTy tags fty = 8 →
      foff ≤ 32 →
      BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b (o + foff) Frac.full ((List.range 8).map fun i => blk.bytes (o + foff + i)) ⊢
      PointsToRW tags b (o + foff) fty (.int .u64 v) := by
    intro foff fty v fld hfl hrf hvt hfsz hfle
    unfold readField? at hrf; simp only [hfl, bind, Option.bind] at hrf
    rw [ho_eq, ← Int.natCast_add] at hrf
    have h := pointsToRW_of_concrete_readVal (tags := tags) (o := o + foff) hb hrw hvt (by omega) hrf
    simpa [hfsz] using h
  have hR0 := hmk L.hBurst hrB rfl hszU (by decide)
  have hR1 := hmk L.hRate hrR rfl hszU (by decide)
  have hR2 := hmk L.hTokens hrT rfl hszU (by decide)
  have hR3 := hmk L.hCarry hrC rfl hszU (by decide)
  have hR4 := hmk L.hTs hrTs rfl hszT (by decide)
  have hsplit : PointsToRaw b o Frac.full ((List.range 40).map fun i => blk.bytes (o + i)) ⊢
      PointsToRaw b (o + 0) Frac.full ((List.range 8).map fun i => blk.bytes (o + 0 + i)) ∗
      PointsToRaw b (o + 8) Frac.full ((List.range 8).map fun i => blk.bytes (o + 8 + i)) ∗
      PointsToRaw b (o + 16) Frac.full ((List.range 8).map fun i => blk.bytes (o + 16 + i)) ∗
      PointsToRaw b (o + 24) Frac.full ((List.range 8).map fun i => blk.bytes (o + 24 + i)) ∗
      PointsToRaw b (o + 32) Frac.full ((List.range 8).map fun i => blk.bytes (o + 32 + i)) := by
    have s1 := pointsToRaw_split_range blk b o 8 32 Frac.full
    have s2 := pointsToRaw_split_range blk b (o + 8) 8 24 Frac.full
    have s3 := pointsToRaw_split_range blk b (o + 16) 8 16 Frac.full
    have s4 := pointsToRaw_split_range blk b (o + 24) 8 8 Frac.full
    have e16 : o + 8 + 8 = o + 16 := by omega
    have e24 : o + 16 + 8 = o + 24 := by omega
    have e32 : o + 24 + 8 = o + 32 := by omega
    simp only [Nat.add_zero]
    refine s1.trans (psep_mono_right (s2.trans (psep_mono_right ?_)))
    rw [e16]; refine s3.trans (psep_mono_right ?_)
    rw [e24]; simpa [e32] using s4
  let bm := BlockMeta.ofBlock blk
  have hdup5 : BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm := by
    have d := duplicable_dup (BlockInfo b bm)
    calc BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm := d
      _ ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ BlockInfo b bm) := psep_mono_right d
      _ ⊢ BlockInfo b bm ∗ (BlockInfo b bm ∗ (BlockInfo b bm ∗ BlockInfo b bm)) := psep_mono_right (psep_mono_right d)
      _ ⊢ _ := psep_mono_right (psep_mono_right (psep_mono_right d))
  unfold RatelimFields
  calc BlockInfo b bm ∗ PointsToRaw b o Frac.full ((List.range 40).map fun i => blk.bytes (o + i))
      ⊢ (BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm) ∗
        (PointsToRaw b (o + 0) Frac.full ((List.range 8).map fun i => blk.bytes (o + 0 + i)) ∗
         PointsToRaw b (o + 8) Frac.full ((List.range 8).map fun i => blk.bytes (o + 8 + i)) ∗
         PointsToRaw b (o + 16) Frac.full ((List.range 8).map fun i => blk.bytes (o + 16 + i)) ∗
         PointsToRaw b (o + 24) Frac.full ((List.range 8).map fun i => blk.bytes (o + 24 + i)) ∗
         PointsToRaw b (o + 32) Frac.full ((List.range 8).map fun i => blk.bytes (o + 32 + i))) :=
          psep_mono hdup5 hsplit
    _ ⊢ (BlockInfo b bm ∗ PointsToRaw b (o + 0) Frac.full ((List.range 8).map fun i => blk.bytes (o + 0 + i))) ∗
        (BlockInfo b bm ∗ PointsToRaw b (o + 8) Frac.full ((List.range 8).map fun i => blk.bytes (o + 8 + i))) ∗
        (BlockInfo b bm ∗ PointsToRaw b (o + 16) Frac.full ((List.range 8).map fun i => blk.bytes (o + 16 + i))) ∗
        (BlockInfo b bm ∗ PointsToRaw b (o + 24) Frac.full ((List.range 8).map fun i => blk.bytes (o + 24 + i))) ∗
        (BlockInfo b bm ∗ PointsToRaw b (o + 32) Frac.full ((List.range 8).map fun i => blk.bytes (o + 32 + i))) := by pcm_cancel
    _ ⊢ _ := psep_mono hR0 (psep_mono hR1 (psep_mono hR2 (psep_mono hR3 hR4)))

private theorem readNatField_of_ratelimFields {tags : TypeEnv} {m' : Mem} {b : BlockId} {o : Nat}
    {burst rate tokens carry ts : BitVec 64} {F : Heaplet}
    (L : RatelimLayout tags) (hlim : o + 40 < ptrDiffLimit)
    (hs : PCMSt m' (RatelimFields tags b o burst rate tokens carry ts) F) :
    readNatField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_ratelim" "burst" = some burst.toNat ∧
    readNatField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_ratelim" "rate" = some rate.toNat ∧
    readNatField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_ratelim" "tokens" = some tokens.toNat ∧
    readNatField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_ratelim" "carry" = some carry.toNat ∧
    readNatField? tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp3_ratelim" "ts" = some ts.toNat := by
  unfold RatelimFields at hs
  have hB := readField_of_pointsToRW L.hBurst (by omega) hs
  have hR := readField_of_pointsToRW L.hRate (by omega)
    (hs.conseq (show _ ⊢ PointsToRW tags b (o + 8) u64sTy (.int .u64 rate) ∗
      (PointsToRW tags b (o + 0) u64sTy (.int .u64 burst) ∗
       PointsToRW tags b (o + 16) u64sTy (.int .u64 tokens) ∗
       PointsToRW tags b (o + 24) u64sTy (.int .u64 carry) ∗
       PointsToRW tags b (o + 32) tstampTy (.int .u64 ts)) by pcm_cancel))
  have hT := readField_of_pointsToRW L.hTokens (by omega)
    (hs.conseq (show _ ⊢ PointsToRW tags b (o + 16) u64sTy (.int .u64 tokens) ∗
      (PointsToRW tags b (o + 0) u64sTy (.int .u64 burst) ∗
       PointsToRW tags b (o + 8) u64sTy (.int .u64 rate) ∗
       PointsToRW tags b (o + 24) u64sTy (.int .u64 carry) ∗
       PointsToRW tags b (o + 32) tstampTy (.int .u64 ts)) by pcm_cancel))
  have hC := readField_of_pointsToRW L.hCarry (by omega)
    (hs.conseq (show _ ⊢ PointsToRW tags b (o + 24) u64sTy (.int .u64 carry) ∗
      (PointsToRW tags b (o + 0) u64sTy (.int .u64 burst) ∗
       PointsToRW tags b (o + 8) u64sTy (.int .u64 rate) ∗
       PointsToRW tags b (o + 16) u64sTy (.int .u64 tokens) ∗
       PointsToRW tags b (o + 32) tstampTy (.int .u64 ts)) by pcm_cancel))
  have hTs := readField_of_pointsToRW L.hTs (by omega)
    (hs.conseq (show _ ⊢ PointsToRW tags b (o + 32) tstampTy (.int .u64 ts) ∗
      (PointsToRW tags b (o + 0) u64sTy (.int .u64 burst) ∗
       PointsToRW tags b (o + 8) u64sTy (.int .u64 rate) ∗
       PointsToRW tags b (o + 16) u64sTy (.int .u64 tokens) ∗
       PointsToRW tags b (o + 24) u64sTy (.int .u64 carry)) by pcm_cancel))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [readNatField?, hB, hR, hT, hC, hTs, IntKind.signed]; rfl)

private theorem castVal_i32_id_rl (m : Mem) (v : BitVec 32) :
    castVal m (.int .i32) (.int .i32 v) = some (.int .i32 v) := by
  unfold castVal CTy.isVoid CTy.intKind? CTy.unqual ofIntCast
  simp only [Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]

private theorem castVal_u64_id_rl (m : Mem) (ty : CTy) (hu : ty.unqual = .int .u64) (v : BitVec 64) :
    castVal m ty (.int .u64 v) = some (.int .u64 v) := by
  unfold castVal; dsimp only; rw [hu]
  change some (Val.int .u64 (BitVec.ofInt 64 (v.toNat : Int))) = some (Val.int .u64 v)
  congr 1; congr 1; apply BitVec.eq_of_toNat_eq
  simp

theorem ratelim_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Lib.Ratelim.ratelimTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨hfInit, hfUpd, hpUpd, hfDrain, hfMin, hpMin, hfAssert, hstat, hgenv, henum⟩,
    ⟨hszR, halR, hflB, hflR, hflT, hflC, hflTs⟩⟩ := ratelim_link hi
  obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, hpInit, hpDrain⟩, _⟩ := wave6_protos hi
  let L : RatelimLayout prog.tags := ⟨hflB, hflR, hflT, hflC, hflTs⟩
  have hMinValid : ∀ i, PCMFnValid prog strict ngExtNoAlloc i ratelimMinName minU64Spec :=
    fun i => PCMBodyValid.to_fnValid hfMin ⟨rfl, rfl, rfl⟩ (fun j => min_u64_body (n := j)) i
  have hUpdValid : ∀ i, PCMFnValid prog strict ngExtNoAlloc i "ratelim_update" (ratelimUpdateSpec prog.tags) :=
    fun i => PCMBodyValid.to_fnValid hfUpd ⟨rfl, rfl, rfl⟩ (fun j => ratelim_update_body (n := j) L) i
  have hctAssert : CalleeTerminates prog strict Libc.ExtStep "__assert_fail" :=
    calleeTerminates_ext hfAssert (libcExtStep_total "__assert_fail")
  have hctMin : CalleeTerminates prog strict Libc.ExtStep ratelimMinName :=
    calleeTerminates_internal (fun _ => false) hfMin (by decide)
      (by intro _ _; rfl)
      (by intro sym hsym; simp at hsym)
      (fun g hg => by simp at hg) (fun g hg => by simp at hg)
  -- The termination rule checks every name in its closure, including the source spelling.
  have hctRingMin : CalleeTerminates prog strict Libc.ExtStep "nghttp3_min_unsigned_long_int" :=
    calleeTerminates_internal (fun _ => false) (ringbuf_link hi).1.2.2.2.1 (by decide)
      (by intro _ _; rfl) (by intro _ h; contradiction)
      (by intro _ h; contradiction) (by intro _ h; contradiction)
  have hctUpd : CalleeTerminates prog strict Libc.ExtStep "ratelim_update" :=
    calleeTerminates_internal (fun s => s == "__assert_fail") hfUpd (by decide)
      (by intro p hp; simp [ratelimTU_fn_ratelim_update] at hp; rcases hp with rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl))
      (fun g hg => by simp at hg; subst hg; exact hctAssert)
  change c ∈ [nghttp3_ratelim_init_contract, nghttp3_ratelim_drain_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- 1. `nghttp3_ratelim_init`
    rcases args with _ | ⟨rArg, _ | ⟨bArg, _ | ⟨rtArg, _ | ⟨tsArg, _ | _⟩⟩⟩⟩ <;> try cases hlen
    obtain ⟨(burstBV : BitVec 64), rfl⟩ := hty u64sTy bArg (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨(rateBV : BitVec 64), rfl⟩ := hty u64sTy rtArg (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨(tsBV : BitVec 64), rfl⟩ := hty tstampTy tsArg (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    obtain ⟨htc, hdisj⟩ := hpre
    have ⟨b, off, blk, hrEq, _, _, _, _⟩ := htc
    subst hrEq
    have hallow : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    obtain ⟨hlo, hlim, hsAny⟩ := ratelimFieldsAny_of_typedCell hszR halR hallow htc
    have hoffEq : Int64.ofInt (off.toInt.toNat : Int) = off := int64_ofInt_toInt_toNat hlo
    have hcall : ∃ s, callState prog env m os "nghttp3_ratelim_init"
        [.ptr b off, .int .u64 burstBV, .int .u64 rateBV, .int .u64 tsBV] = some s := by
      unfold callState; rw [hpInit]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_ratelim_init"
        (.fnPtr .void [.ptr ratelimTy, u64sTy, u64sTy, tstampTy] false)
        [(.ptr b off, .void), (.int .u64 burstBV, .void), (.int .u64 rateBV, .void), (.int .u64 tsBV, .void)]
        [] .returnVal env [] m os (.stop .void)) := by
      unfold callState at hcall; rw [hpInit] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr ratelimTy, u64sTy, u64sTy, tstampTy] false
        [(.ptr b off, .void), (.int .u64 burstBV, .void), (.int .u64 rateBV, .void), (.int .u64 tsBV, .void)] =
        some [.ptr b (Int64.ofInt (off.toInt.toNat : Int)), .int .u64 burstBV, .int .u64 rateBV, .int .u64 tsBV] := by
      rw [hoffEq]
      unfold coerceCallArgs
      have hu1 := castVal_u64_id_rl m u64sTy rfl burstBV
      have hu2 := castVal_u64_id_rl m u64sTy rfl rateBV
      have hu3 := castVal_u64_id_rl m tstampTy rfl tsBV
      simp only [List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte,
        List.zip_cons_cons, List.zip_nil_right, List.mapM, List.mapM.loop, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, bind, Option.bind, pure, Pure.pure,
        show castVal m (.ptr ratelimTy) (.ptr b off) = some (.ptr b off) from rfl, hu1, hu2, hu3]
      rfl
    let burst' := if burstBV.toNat < maxBurst.toNat then burstBV else maxBurst
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (RatelimFields prog.tags b off.toInt.toNat burst' rateBV burst' 0#64 tsBV)
            (frameHalfPCM m (writes [.ptr b off])) ∧ rv = .void) := by
      intro n
      have hInitValid := PCMBodyValid.to_fnValid hfInit ⟨rfl, rfl, rfl⟩
        (fun i => ratelim_init_body (n := i) L (hMinValid i) hpMin (ratelim_init_min_binding hi)) n
      have hsInit : PCMSt m ((ratelimInitSpec prog.tags).pre (b, off.toInt.toNat, burstBV, rateBV, tsBV)
          [.ptr b (Int64.ofInt (off.toInt.toNat : Int)), .int .u64 burstBV, .int .u64 rateBV, .int .u64 tsBV])
          (frameHalfPCM m (writes [.ptr b off])) :=
        hsAny.intro_pure_left ⟨rfl, hlim⟩
      refine wp_of_callState_void hd hInitValid rfl hco hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨⟨rfl, _⟩, hs'⟩ := hsPost.elim_pure_left
      exact ⟨hs', rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    let allowed := fun s => s == "nghttp3_min_unsigned_long_int" || s == ratelimMinName
    have hterm := terminatesSafely_of_safe_call_bindings allowed hd hfInit (by decide)
      (by intro p hp; simp [ratelimTU_fn_nghttp3_ratelim_init] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
      (by
        intro sym h
        simp [allowed] at h
        rcases h with rfl | rfl
        · exact Or.inr ⟨19, ratelimMinName, ratelim_init_min_binding hi, ratelimMinName_scoped, rfl⟩
        · left; rw [hstat, hgenv]; rfl)
      (by intro sym h; simp [allowed] at h; rcases h with rfl | rfl <;> exact henum _ (by decide))
      (by intro sym h; simp [allowed] at h; rcases h with rfl | rfl
          · exact hctRingMin
          · exact hctMin) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun bx blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr b off] bx := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    obtain ⟨hrB', hrR', hrT', hrC', hrTs'⟩ := readNatField_of_ratelimFields L hlim hsPCM
    rw [hoffEq] at hrB' hrR' hrT' hrC' hrTs'
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, hkept'⟩
    dsimp only [nghttp3_ratelim_init_contract]
    refine ⟨⟨_, hrB'⟩, ⟨_, hrR'⟩, ⟨_, hrT'⟩, ⟨_, hrC'⟩, ⟨_, hrTs'⟩, ?_, ?_, ?_, ?_⟩
    · intro v hv; rw [hrR'] at hv; cases hv; rfl
    · intro v hv; rw [hrC'] at hv; cases hv; rfl
    · intro v hv; rw [hrTs'] at hv; cases hv; rfl
    · intro v1 hv1 v2 hv2; rw [hrT'] at hv1; rw [hrB'] at hv2; cases hv1; cases hv2; rfl
  · -- 2. `nghttp3_ratelim_drain`
    rcases args with _ | ⟨rArg, _ | ⟨nArg, _ | ⟨tsArg, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨(reqBV : BitVec 64), rfl⟩ := hty u64sTy nArg (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨(newTsBV : BitVec 64), rfl⟩ := hty tstampTy tsArg (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨⟨htc, hdisj⟩, ⟨⟨_, hrBn⟩, ⟨_, hrRn⟩, ⟨_, hrTn⟩, ⟨_, hrCn⟩, ⟨_, hrTsn⟩⟩, hmono⟩ := hpre
    obtain ⟨b, off, burstBV, rfl, hrB, _⟩ := readField_u64_of_readNatField_rl L.hBurst rfl hrBn
    obtain ⟨_, _, rateBV, heqR, hrR, _⟩ := readField_u64_of_readNatField_rl L.hRate rfl hrRn
    injection heqR with h1 h2; subst h1 h2
    obtain ⟨_, _, tokensBV, heqT, hrT, _⟩ := readField_u64_of_readNatField_rl L.hTokens rfl hrTn
    injection heqT with h1 h2; subst h1 h2
    obtain ⟨_, _, carryBV, heqC, hrC, _⟩ := readField_u64_of_readNatField_rl L.hCarry rfl hrCn
    injection heqC with h1 h2; subst h1 h2
    obtain ⟨_, _, tsBV, heqTs, hrTs, htsNat⟩ := readField_u64_of_readNatField_rl L.hTs rfl hrTsn
    injection heqTs with h1 h2; subst h1 h2
    have htsLe : tsBV.toNat ≤ newTsBV.toNat := by
      have h := hmono _ hrTsn; rw [← htsNat] at h; exact h
    have hallow : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
    obtain ⟨hlo, hlim, hsRL⟩ := ratelimFields_of_typedCell L hszR hallow htc hrB hrR hrT hrC hrTs
    have hoffEq : Int64.ofInt (off.toInt.toNat : Int) = off := int64_ofInt_toInt_toNat hlo
    have hcall : ∃ s, callState prog env m os "nghttp3_ratelim_drain"
        [.ptr b off, .int .u64 reqBV, .int .u64 newTsBV] = some s := by
      unfold callState; rw [hpDrain]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet prog strict s = some (.callFn "nghttp3_ratelim_drain"
        (.fnPtr (.int .i32) [.ptr ratelimTy, u64sTy, tstampTy] false)
        [(.ptr b off, .void), (.int .u64 reqBV, .void), (.int .u64 newTsBV, .void)]
        [] .returnVal env [] m os (.stop (.int .i32))) := by
      unfold callState at hcall; rw [hpDrain] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr ratelimTy, u64sTy, tstampTy] false
        [(.ptr b off, .void), (.int .u64 reqBV, .void), (.int .u64 newTsBV, .void)] =
        some [.ptr b (Int64.ofInt (off.toInt.toNat : Int)), .int .u64 reqBV, .int .u64 newTsBV] := by
      rw [hoffEq]
      unfold coerceCallArgs
      have hu1 := castVal_u64_id_rl m u64sTy rfl reqBV
      have hu2 := castVal_u64_id_rl m tstampTy rfl newTsBV
      simp only [List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte,
        List.zip_cons_cons, List.zip_nil_right, List.mapM, List.mapM.loop, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, bind, Option.bind, pure, Pure.pure,
        show castVal m (.ptr ratelimTy) (.ptr b off) = some (.ptr b off) from rfl, hu1, hu2]
      rfl
    rcases hupd : ratelimUpdateModel burstBV rateBV tokensBV carryBV tsBV newTsBV with ⟨tok1, car1, ts1⟩
    have hts1Eq : ts1 = newTsBV := by
      unfold ratelimUpdateModel at hupd
      by_cases he : newTsBV = tsBV
      · simp only [he, ↓reduceIte] at hupd; cases hupd; exact he.symm
      · simp only [he, ↓reduceIte] at hupd
        split at hupd
        · split at hupd <;> (cases hupd; rfl)
        · cases hupd; rfl
    let tokFin := if tok1.toNat < reqBV.toNat then tok1 else tok1 - reqBV
    let retFin : BitVec 32 := if tok1.toNat < reqBV.toNat then -1#32 else 0#32
    have hwp_all : ∀ n, WP prog strict ngExtNoAlloc n s
        (fun rv m' _ =>
          PCMSt m' (RatelimFields prog.tags b off.toInt.toNat burstBV rateBV tokFin car1 ts1)
            (frameHalfPCM m (writes [.ptr b off])) ∧ rv = .int .i32 retFin) := by
      intro n
      have hDrainValid := PCMBodyValid.to_fnValid hfDrain ⟨rfl, rfl, rfl⟩
        (fun i => ratelim_drain_body (n := i) L (hUpdValid i) hpUpd
          (by rw [hstat, hgenv]; rfl) (henum _ (by decide))) n
      have hsInit : PCMSt m ((ratelimDrainSpec prog.tags).pre
          (b, off.toInt.toNat, burstBV, rateBV, tokensBV, carryBV, tsBV, reqBV, newTsBV)
          [.ptr b (Int64.ofInt (off.toInt.toNat : Int)), .int .u64 reqBV, .int .u64 newTsBV])
          (frameHalfPCM m (writes [.ptr b off])) :=
        hsRL.intro_pure_left ⟨rfl, htsLe, hlim⟩
      refine wp_of_callState_ret hd hDrainValid rfl hco hsInit trivial rfl ?_
      intro rv m' os' hsPost _
      dsimp only [ratelimDrainSpec] at hsPost
      rw [hupd] at hsPost; dsimp only at hsPost
      by_cases hlt : tok1.toNat < reqBV.toNat
      · simp only [hlt, ↓reduceIte] at hsPost
        obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
        exact ⟨.int .i32 (-1#32), castVal_i32_id_rl m' (-1#32), by simpa [tokFin, hlt] using hs', by simp [retFin, hlt]⟩
      · simp only [hlt, ↓reduceIte] at hsPost
        obtain ⟨rfl, hs'⟩ := hsPost.elim_pure_left
        exact ⟨.int .i32 0#32, castVal_i32_id_rl m' 0#32, by simpa [tokFin, hlt] using hs', by simp [retFin, hlt]⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ngExtNoAlloc_oob (ngExtNoAlloc_newBlocksOk _) hwp_all
    have hsafe := PCM.safe_of_safe_restrict hsafeR
    have hterm := terminatesSafely_of_safe_call (fun s => s == "ratelim_update")
      hd hfDrain (by decide)
      (by intro p hp; simp [ratelimTU_fn_nghttp3_ratelim_drain] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (by intro sym hsym; rw [hstat, hgenv]; simp at hsym; subst hsym; rfl)
      (fun g hg => henum g (by simp at hg; subst hg; rfl))
      (fun g hg => by simp at hg; subst hg; exact hctUpd) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsPCM, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hkept' : GlobalsKept os0.errnoBlk m0 m' := fun bx blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr b off] bx := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj bx hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept bx blkx hb0 hne hgk
      exact (hfr.1 bx (by simp [hpres]) hnot).trans hpres
    obtain ⟨hrB', hrR', hrT', hrC', hrTs'⟩ := readNatField_of_ratelimFields L hlim hsPCM
    rw [hoffEq] at hrB' hrR' hrT' hrC' hrTs'
    rw [hts1Eq] at hrTs'
    refine ⟨fun h => absurd h (by decide), ⟨retFin, rfl⟩, ?_, hfr, hkept'⟩
    dsimp only [nghttp3_ratelim_drain_contract]
    refine ⟨?_, ⟨_, hrB'⟩, ⟨_, hrR'⟩, ⟨_, hrT'⟩, ⟨_, hrC'⟩, ⟨_, hrTs'⟩, ?_⟩
    · dsimp only [retFin]; split
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
    · intro v hv; rw [hrTs'] at hv; cases hv; rfl

end Nghttp3.Proof.Ratelim
