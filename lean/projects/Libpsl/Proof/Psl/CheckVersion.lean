import Libpsl
import Libpsl.Proof.Psl.SepBridge
import SepLogic.Run

/-! Proofs for the signed scalar version check and the DAFSA metadata's zero-version
predicate, against the imported `psl.c` definitions. -/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Proof C99.Logic
open scoped SepLogic.Stepper

private def checkVersionFn : FnDef := Libpsl.Psl.pslTU_fn_psl_check_version_number

private def checkVersionSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  ghost := BitVec 32
  pre := fun v args h => args = [.int .i32 v] ∧ h = PMem.empty
  post := fun v _ rv h =>
    rv = .int .i32 (if v = 0 ∨ 5891 ≤ v.toInt then 5891#32 else 0#32) ∧
      h = PMem.empty

private theorem lowByte (x : BitVec 32) : (x &&& 255#32).toInt = x.toInt % 256 := by
  have hn : (x &&& 255#32).toNat = x.toNat % 256 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn, BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem signedBmod (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) :
    x.bmod 4294967296 = x := Int.bmod_eq_of_le_mul_two (by omega) (by omega)

private theorem versionMinor (g : BitVec 32) :
    (BitVec.ofInt 32 (g.toInt / 256) &&& 255#32).toInt = g.toInt / 256 % 256 := by
  rw [lowByte, BitVec.toInt_ofInt]
  have hlo : -(2 ^ 31 : Int) ≤ g.toInt := BitVec.le_toInt g
  have hhi : g.toInt < 2 ^ 31 := BitVec.toInt_lt
  exact congrArg (fun x : Int => x % 256) (signedBmod _ (by omega))

private theorem flagZero (p : Prop) [Decidable p] :
    (if p then 1#32 else 0#32).toNat = 0 ↔ ¬p := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
/-- The imported C helper agrees with its version policy for every signed 32-bit
input: zero denotes the current version; otherwise values below 0.23.3 fail. -/
theorem psl_check_version_number_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    (n : Nat) :
    BodyValid prog strictC17 ext G n checkVersionFn.name checkVersionFn checkVersionSpec := by
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  change BitVec 32 at g
  obtain ⟨rfl, hEmpty⟩ := hpre
  have hparam : checkVersionFn.params.map (·.ty) = checkVersionSpec.paramTys := rfl
  have hscalar : AllScalar checkVersionFn.params := by
    change (∃ sk, scalarKind? (.int .i32) = some sk) ∧ True
    exact ⟨⟨.int .i32, rfl⟩, trivial⟩
  have hl : sepList [] h := by simpa [sepList, emp] using hEmpty
  refine body_enter (prog := prog) (cfg := strictC17) (ext := ext) (n := n)
    (f := checkVersionFn.name) (fn := checkVersionFn) (S := checkVersionSpec)
    (K := .callFrame env blks checkVersionFn.retTy checkVersionFn.body fs ctx k)
    (atoms0 := []) hparam rfl hscalar hco hH hl ?_
  intro m1 hS
  c_safe_run
  all_goals
    c_exit (fun _ hOwned => by
      refine ⟨?_, hOwned⟩
      have boundsLo : -(2 ^ 31 : Int) ≤ g.toInt := BitVec.le_toInt g
      have boundsHi : g.toInt < 2 ^ 31 := BitVec.toInt_lt
      have inputBmod : g.toInt.bmod 4294967296 = g.toInt := signedBmod _ (by omega)
      have zero : g = (0 : BitVec 32) ↔ g.toNat = 0 := by
        constructor
        · intro h
          simp [h]
        · intro h
          exact BitVec.eq_of_toNat_eq h
      have major : ((g.toInt.bmod 4294967296 / 65536).bmod 4294967296) = g.toInt / 65536 := by
        rw [inputBmod]
        exact signedBmod _ (by omega)
      have minorShift : ((g.toInt.bmod 4294967296 / 256).bmod 4294967296) = g.toInt / 256 := by
        rw [inputBmod]
        exact signedBmod _ (by omega)
      have mask : BitVec.ofInt 32 255 = 255#32 := rfl
      simp (config := { failIfUnchanged := false }) only [BitVec.ofInt_toInt,
        cmpOrd, IntKind.signed, IntKind.bits, decide_eq_true_eq, bne_iff_ne,
        mask, BitVec.toInt_ofInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
        Int.reduceBmod, Int.reducePow, Nat.reducePow, inputBmod, major, minorShift, zero] at *
      by_cases hz : g.toNat = 0 <;> by_cases hv : 5891 ≤ g.toInt <;>
        simp [hz, hv] <;> first | rfl | exfalso
      all_goals
        try c_norm at *
        all_goals
          simp (config := {failIfUnchanged := false}) only [flagZero, Decidable.not_not,
            bmod_256, bmod_65536, bmod_4294967296] at *
          all_goals
            try have : g.toInt / 256 % 256 < 23 := by rw [← versionMinor g]; assumption
            try have : 23 ≤ g.toInt / 256 % 256 := by rw [← versionMinor g]; first | assumption | exact Int.not_lt.mp (by assumption)
            try have : g.toInt / 256 % 256 = 23 := by rw [← versionMinor g]; assumption
            try have : g.toInt / 256 % 256 ≠ 23 := by rw [← versionMinor g]; assumption
            try have : g.toInt % 256 < 3 := by rw [← lowByte g]; assumption
            try have : 3 ≤ g.toInt % 256 := by rw [← lowByte g]; first | assumption | exact Int.not_lt.mp (by assumption)
            omega
      )

/-- The linked public version-number check satisfies its source contract for every
32-bit signed argument, leaving memory and OS state completely untouched. -/
theorem psl_check_version_number_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0)) :
    Libpsl.Spec.ApiCallSafeAt prog gEnv ext view m Libpsl.Psl.psl_check_version_number_contract := by
  have hprog := VCGen.Call.initProg_progOfTUs init
  have hfn : prog.fns checkVersionFn.name = some checkVersionFn := by
    rw [hprog.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]; rfl
  have hproto : prog.fnProtos checkVersionFn.name =
      some (checkVersionSpec.retTy, checkVersionSpec.paramTys, checkVersionSpec.variadic) := by
    rw [hprog.2.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]; rfl
  refine apiCallSafe_of_pure_body (G := PMem.empty) (S := checkVersionSpec)
    init rfl hfn hproto ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [checkVersionSpec, CTy.unqual])
    (fun ext' n => psl_check_version_number_body (prog := prog) (ext := ext') (G := PMem.empty) n) ?_
  intro os args herrno _ htyped
  have hlen : args.length = 1 := htyped.1
  rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have ha : C99.Spec.ValHasCTy (.int .i32) a := htyped.2 (.int .i32) a
      (by simp [Libpsl.Psl.psl_check_version_number_contract, Libpsl.Psl.pslTU_fn_psl_check_version_number])
    obtain ⟨v, rfl⟩ := ha
    refine ⟨v, PMem.empty, ⟨rfl, rfl⟩, (fun _ _ hb => by cases hb), trivial,
      (fun _ _ hb => by cases hb), ?_, ?_⟩
    · rintro rv h' m' ⟨rfl, _⟩
      exact .inr ⟨_, C99.Logic.castVal_int_self (k := .i32) _ rfl⟩
    · rintro ret m' ⟨rv, h', ⟨rfl, _⟩, _, hcast⟩
      simp only [checkVersionSpec, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hcast
      rw [C99.Logic.castVal_int_self (ty := .int .i32) (k := .i32) _ rfl] at hcast
      cases hcast
      simp [Libpsl.Psl.psl_check_version_number_contract]
  · simp at hlen

/-- The metadata parser’s 32-bit zero test agrees with signed integer equality. -/
theorem metadata_version_predicate (version : BitVec 32) :
    (version.toNat != 0) = false ↔ version.toInt = 0 := by
  have hzero : (version.toNat != 0) = false ↔ version.toNat = 0 := by
    by_cases hz : version.toNat = 0 <;> simp [hz]
  constructor
  · intro h
    have hz := hzero.mp h
    have heq : version = (0 : BitVec 32) := BitVec.eq_of_toNat_eq hz
    simp [heq]
  · intro h
    have heq : version = (0 : BitVec 32) := BitVec.eq_of_toInt_eq h
    simp [heq]

end Libpsl.Proof.Psl
