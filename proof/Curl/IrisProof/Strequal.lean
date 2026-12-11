import Logic.Auto
import Curl.Code.All.Lib__strequal
import Curl.IrisProof.Strcase

/-! # `curl/lib/strequal.c` on the Iris-based logic (`Curl.IrisProof.Strequal`)
Verifies all 5 functions of `Curl.Code.All.Lib__strequal.tu` (`Curl_raw_toupper`, `casecompare`,
`ncasecompare`, `curl_strequal`, `curl_strnequal`), reusing `Strcase.toupperTable`. -/
namespace Curl.IrisProof.Strequal
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness Curl.Code.All.Lib__strequal Curl.IrisProof.Strcase
open Logic.Interface (AbsVal u8ToI8 u8ToI8_inj u8ToI8_eq_zero_iff)
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

private theorem evalUpper (tags : TypeEnv) :
    evalPureConstBytes tags Curl.Code.All.Lib__strcase.tu.globals[0]! = some toupperTable := by
  rw [evalPureConstBytes_noTags tags Curl.Code.All.Lib__strcase.tu.globals[0]! rfl]; decide +kernel
private theorem toupperByte_eq_zero_iff (c : UInt8) : toupperByte c = 0 ↔ c = 0 := by
  unfold toupperByte; split <;> constructor <;> intro h
  · have h1 := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at h1; omega
  · subst h; simp at *
  · exact h
  · exact h
private theorem u8_eq0 {s : List UInt8} {k : Nat} (h : s.getD k 0 = 0) : u8ToI8 (s[k]?.getD 0) = 0 := by change u8ToI8 (s.getD k 0) = 0; rw [h]; exact Logic.Interface.u8ToI8_zero
private theorem u8_ne0 {s : List UInt8} {k : Nat} (h : s.getD k 0 ≠ 0) : u8ToI8 (s[k]?.getD 0) ≠ 0 := mt (u8ToI8_eq_zero_iff _).mp h
private theorem u8_eq {a b : UInt8} (h : a = b) : u8ToI8 a = u8ToI8 b := congrArg u8ToI8 h
private theorem u8_ne {a b : UInt8} (h : a ≠ b) : u8ToI8 a ≠ u8ToI8 b := fun e => h (u8ToI8_inj.mp e)

/-- Readable buffer valid for `n`-bounded comparison: either `n ≤ bs.length` or `bs` contains NUL. -/
def BoundedBuf (bs : List UInt8) (n : Nat) : Prop := n ≤ bs.length ∨ ∃ j, ∃ hj : j < bs.length, bs[j]'hj = 0
private abbrev CStrOk (s : List UInt8) (off : Int) (lo hi sz : Nat) : Prop :=
  s.all (· != 0) = true ∧ s.length < 2 ^ 63 ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + s.length + 1 ≤ hi ∧ hi ≤ sz ∧ hi < 2 ^ 63
private abbrev BufOk (bs : List UInt8) (n : Nat) (off : Int) (lo hi sz : Nat) : Prop :=
  BoundedBuf bs n ∧ bs.length < 2 ^ 63 ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + bs.length ≤ hi ∧ hi ≤ sz ∧ hi < 2 ^ 63
/-- Optional pointer to a readable concrete byte buffer valid for `n`-bounded comparison. -/
def optBoundedBuf (p : AbsVal) (bs? : Option (List UInt8)) (n : Nat) : IProp GF :=
  match bs? with
  | none => iprop(⌜p = .null⌝)
  | some bs => iprop(∃ (b sz lo hi : Nat) (off : Int) (w : Bool), ⌜p = .ptr b off lo hi ∧ BufOk bs n off lo hi sz⌝ ∗
      lift (c99SharedBlock b sz w) ∗ lift (c99ByteSlice b off (bs.map some)))
private abbrev pairRes (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (w1 w2 : Bool) (bs1 bs2 : List (Option UInt8)) : IProp GF :=
  iprop(stackFuel 1 ∗ lift (c99SharedBlock b1 sz1 w1) ∗ lift (c99ByteSlice b1 off1 bs1) ∗ lift (c99SharedBlock b2 sz2 w2) ∗ lift (c99ByteSlice b2 off2 bs2))
def casecompareSpec (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (w1 w2 : Bool) (s1 s2 : List UInt8) : FnSpec GF where
  pre args := iprop(∃ lo1 hi1 lo2 hi2 : Nat, ⌜args = [.ptr b1 off1 lo1 hi1, .ptr b2 off2 lo2 hi2] ∧ CStrOk s1 off1 lo1 hi1 sz1 ∧ CStrOk s2 off2 lo2 hi2 sz2⌝ ∗
    pairRes b1 b2 sz1 sz2 off1 off2 w1 w2 (s1.map some ++ [some 0]) (s2.map some ++ [some 0]))
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = 1)⌝ ∗ pairRes b1 b2 sz1 sz2 off1 off2 w1 w2 (s1.map some ++ [some 0]) (s2.map some ++ [some 0]))
def ncasecompareSpec (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (w1 w2 : Bool) (bs1 bs2 : List UInt8) (n : Nat) : FnSpec GF where
  pre args := iprop(∃ lo1 hi1 lo2 hi2 : Nat, ⌜args = [.ptr b1 off1 lo1 hi1, .ptr b2 off2 lo2 hi2, .int .u64 n] ∧ n < 2 ^ 64 ∧ BufOk bs1 n off1 lo1 hi1 sz1 ∧ BufOk bs2 n off2 lo2 hi2 sz2⌝ ∗
    pairRes b1 b2 sz1 sz2 off1 off2 w1 w2 (bs1.map some) (bs2.map some))
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = 1)⌝ ∗ pairRes b1 b2 sz1 sz2 off1 off2 w1 w2 (bs1.map some) (bs2.map some))
def strequalSpec (s1? s2? : Option (List UInt8)) : FnSpec GF where
  pre args := iprop(∃ a b, ⌜args = [a, b]⌝ ∗ stackFuel 2 ∗ c99OptCStr a s1? ∗ c99OptCStr b s2?)
  post args rv := match args with | [a, b] => iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = 1)⌝ ∗ stackFuel 2 ∗ c99OptCStr a s1? ∗ c99OptCStr b s2?) | _ => iprop(False)
def strnequalSpec (bs1? bs2? : Option (List UInt8)) (n : Nat) : FnSpec GF where
  pre args := iprop(∃ a b, ⌜args = [a, b, .int .u64 n] ∧ n < 2 ^ 64⌝ ∗ stackFuel 2 ∗ optBoundedBuf a bs1? n ∗ optBoundedBuf b bs2? n)
  post args rv := match args with | [a, b, _] => iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = 1)⌝ ∗ stackFuel 2 ∗ optBoundedBuf a bs1? n ∗ optBoundedBuf b bs2? n) | _ => iprop(False)

local macro "wp_toupper_pair " hRaw:ident c1:term:max c2:term:max : tactic => `(tactic| (
  wp_call tu.fns[0]! $hRaw; isplitl []; · (iexists $c1; wp_post)
  iintro %_ ⟨%_, %hc1⟩; obtain ⟨hc1Eq, hEq1⟩ := hc1; subst hEq1; have := u8ToI8_inj.mp hc1Eq; subst this; wp_bind; iintro Hfuel; wp_straight
  wp_call tu.fns[0]! $hRaw; isplitl []; · (iexists $c2; wp_post)
  iintro %_ ⟨%_, %hc2⟩; obtain ⟨hc2Eq, hEq2⟩ := hc2; subst hEq2; have := u8ToI8_inj.mp hc2Eq; subst this; wp_bind; iintro Hfuel; wp_straight))
local macro "ret01 " v:term:max p:term:max : tactic => `(tactic| (
  wp_run; iexists $v; isplitr; (ipureintro; exact ⟨by simp [*], $p⟩); (try dsimp only [pairRes]); wp_post))
local macro "opt_null_l" : tactic => `(tactic| (
  iintro Hfuel ⟨%ha, ⟨%b2, %sz2, %lo2, %hi2, %off2, %w2, %hp2, Hsh2, Hs2⟩⟩; subst ha; obtain ⟨hp2Eq, _⟩ := hp2; subst hp2Eq
  wp_run; iexists 0; isplitr; (ipureintro; exact ⟨Eq.refl _, .inl (Eq.refl _)⟩); isplitl [Hfuel]; iexact Hfuel; isplitr; (ipureintro; exact Eq.refl _); iexists b2, sz2, lo2, hi2, off2, w2; wp_post))
local macro "opt_null_r" : tactic => `(tactic| (
  iintro Hfuel ⟨⟨%b1, %sz1, %lo1, %hi1, %off1, %w1, %hp1, Hsh1, Hs1⟩, %hb⟩; subst hb; obtain ⟨hp1Eq, _⟩ := hp1; subst hp1Eq
  wp_run; iexists 0; isplitr; (ipureintro; exact ⟨Eq.refl _, .inl (Eq.refl _)⟩); isplitl [Hfuel]; iexact Hfuel; isplitl [Hsh1 Hs1]; (iexists b1, sz1, lo1, hi1, off1, w1; wp_post); ipureintro; exact Eq.refl _))
local macro "opt_both " fnIdx:term:max hC:ident : tactic => `(tactic| (
  rename_i v1 v2; iintro Hfuel ⟨⟨%b1, %sz1, %lo1, %hi1, %off1, %w1, %hp1, Hsh1, Hs1⟩, ⟨%b2, %sz2, %lo2, %hi2, %off2, %w2, %hp2, Hsh2, Hs2⟩⟩
  obtain ⟨hp1Eq, _⟩ := hp1; subst hp1Eq; obtain ⟨hp2Eq, _⟩ := hp2; subst hp2Eq
  wp_straight; wp_call tu.fns[$fnIdx]! ($hC b1 b2 sz1 sz2 off1 off2 w1 w2 v1 v2); isplitl [Hfuel Hsh1 Hs1 Hsh2 Hs2]; (iexists lo1, hi1, lo2, hi2; dsimp only [pairRes]; wp_post)
  iintro %_ ⟨%r, %hr, Hfuel0, Hsh1, Hs1, Hsh2, Hs2⟩; obtain ⟨hrEq, hr01⟩ := hr; subst hrEq; wp_bind; iintro Hfuel1
  have _ : IntKind.i32.inRange r := by rcases hr01 with hr0 | hr1 <;> first | (rw [hr0]; decide) | (rw [hr1]; decide)
  wp_run; iexists r; isplitr; (ipureintro; exact ⟨Eq.refl _, hr01⟩); isplitr [Hsh1 Hs1 Hsh2 Hs2]; (wp_merge_fuel; iframe)
  isplitl [Hsh1 Hs1]; (iexists b1, sz1, lo1, hi1, off1, w1; wp_post); iexists b2, sz2, lo2, hi2, off2, w2; wp_post))

theorem Curl_raw_toupper_holds (prog : Program) (ext : ExtFn) (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (rawCaseSpec toupperByte) := by
  have _ := evalUpper prog.tags; wp_start; iintro ⟨%c, %hargs⟩; subst hargs
  have _ : c.toNat < toupperTable.length := by simp [toupperTable]; exact c.toBitVec.isLt
  wp_run; iexists c; ipureintro; exact ⟨rfl, by simp [toupperTable, UInt8.ofNat_toNat]⟩

theorem casecompare_holds (prog : Program) (ext : ExtFn) (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (w1 w2 : Bool) (s1 s2 : List UInt8)
    (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals) (hRawFind : prog.findFn? ⟨some "strequal.c", "Curl_raw_toupper"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (casecompareSpec b1 b2 sz1 sz2 off1 off2 w1 w2 s1 s2) := by
  have hRaw := Curl_raw_toupper_holds (GF := GF) prog ext hUpper
  wp_start; iintro ⟨%lo1, %hi1, %lo2, %hi2, %hp, Hfuel, Hsh1, Hs1, Hsh2, Hs2⟩
  obtain ⟨rfl, ⟨hnn1, hl1, ho1, hlo1, hhi1, hsz1, hhi1_63⟩, ⟨hnn2, hl2, ho2, hlo2, hhi2, hsz2, hhi2_63⟩⟩ := hp
  let inv : Interface.AbsEnv → IProp GF := fun e => iprop(∃ k : Nat,
    ⌜k ≤ min s1.length s2.length ∧ e.vals "first" = some (.ptr b1 (off1 + k) lo1 hi1) ∧ e.vals "second" = some (.ptr b2 (off2 + k) lo2 hi2)⌝ ∗
    pairRes b1 b2 sz1 sz2 off1 off2 w1 w2 (s1.map some ++ [some 0]) (s2.map some ++ [some 0]))
  wp_straight; wp_while inv inv
  · iexists 0; isplitr; (ipureintro; simp [Logic.envOfList_vals, List.lookup_cons]); dsimp only [pairRes]; iframe
  · iintro ⟨%k, %hinv, Hfuel, Hsh1, Hs1, Hsh2, Hs2⟩ IH; obtain ⟨hk, hf, hs⟩ := hinv
    have _ := Logic.Interface.getElem?_cstr_gen (s := s1) (i := k) (by omega); have _ := Logic.Interface.getElem?_cstr_gen (s := s2) (i := k) (by omega)
    wp_step; wp_straight; by_cases h1z : s1.getD k 0 = 0
    · have _ := u8_eq0 h1z; wp_run; iexists k; dsimp only [pairRes]; wp_post
    · have hkl1 : k < s1.length := by have := mt (Logic.Interface.cstr_getD_eq_zero_iff hnn1 (i := k) (by omega)).mpr h1z; omega
      have h1nz : s1[k]'hkl1 ≠ 0 := by simpa [List.getD, hkl1] using h1z
      have _ := u8_ne0 h1z; have _ : u8ToI8 (s1[k]'hkl1) ≠ 0 := mt (u8ToI8_eq_zero_iff _).mp h1nz
      wp_straight; wp_toupper_pair hRaw (s1[k]'hkl1) (s2[k]?.getD 0)
      by_cases hneq : toupperByte (s1[k]'hkl1) ≠ toupperByte (s2[k]?.getD 0)
      · have _ := u8_ne hneq; ret01 0 (.inl rfl)
      · have heqUp := Classical.not_not.mp hneq; have _ := u8_eq heqUp
        have h2nz : s2.getD k 0 ≠ 0 := fun h2z => h1nz ((toupperByte_eq_zero_iff _).mp (by change s2[k]?.getD 0 = 0 at h2z; rw [h2z] at heqUp; exact heqUp.trans ((toupperByte_eq_zero_iff 0).mpr rfl)))
        have _ : k < s2.length := by have := mt (Logic.Interface.cstr_getD_eq_zero_iff hnn2 (i := k) (by omega)).mpr h2nz; omega
        wp_straight; wp_next IH; iexists (k + 1); isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; exact ⟨by omega, by omega, by omega⟩); dsimp only [pairRes]; iframe
  · iintro ⟨%k, %hinv, Hfuel, Hsh1, Hs1, Hsh2, Hs2⟩; obtain ⟨hk, hf, hs⟩ := hinv
    have _ := Logic.Interface.getElem?_cstr_gen (s := s1) (i := k) (by omega); have _ := Logic.Interface.getElem?_cstr_gen (s := s2) (i := k) (by omega)
    wp_straight; by_cases h1z : s1.getD k 0 = 0 <;> by_cases h2z : s2.getD k 0 = 0
    · have _ := u8_eq0 h1z; have _ := u8_eq0 h2z; ret01 1 (.inr rfl)
    · have _ := u8_eq0 h1z; have _ := u8_ne0 h2z; ret01 0 (.inl rfl)
    · have _ := u8_ne0 h1z; have _ := u8_eq0 h2z; ret01 0 (.inl rfl)
    · have _ := u8_ne0 h1z; have _ := u8_ne0 h2z; ret01 1 (.inr rfl)

private theorem boundedBuf_lt {bs : List UInt8} {n k : Nat} (hb : BoundedBuf bs n)
    (hk : k < n) (hnz : ∀ i < k, ∃ h : i < bs.length, bs[i]'h ≠ 0) : k < bs.length :=
  hb.elim (fun _ => by omega) fun ⟨j, hj, hnul⟩ => Classical.byContradiction fun hge => let ⟨_, hne⟩ := hnz j (by omega); hne hnul

theorem ncasecompare_holds (prog : Program) (ext : ExtFn) (b1 b2 sz1 sz2 : Nat) (off1 off2 : Int) (w1 w2 : Bool) (bs1 bs2 : List UInt8) (n : Nat)
    (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals) (hRawFind : prog.findFn? ⟨some "strequal.c", "Curl_raw_toupper"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (ncasecompareSpec b1 b2 sz1 sz2 off1 off2 w1 w2 bs1 bs2 n) := by
  have hRaw := Curl_raw_toupper_holds (GF := GF) prog ext hUpper
  wp_start; iintro ⟨%lo1, %hi1, %lo2, %hi2, %hp, Hfuel, Hsh1, Hs1, Hsh2, Hs2⟩
  obtain ⟨rfl, hn64, ⟨hb1, hl1, ho1, hlo1, hhi1, hsz1, hhi1_63⟩, ⟨hb2, hl2, ho2, hlo2, hhi2, hsz2, hhi2_63⟩⟩ := hp
  let res := pairRes (GF := GF) b1 b2 sz1 sz2 off1 off2 w1 w2 (bs1.map some) (bs2.map some); wp_straight
  wp_while (fun e => iprop(∃ k : Nat, ⌜k ≤ n ∧ (∀ i < k, ∃ h1 : i < bs1.length, bs1[i]'h1 ≠ 0) ∧
      (∀ i < k, ∃ h2 : i < bs2.length, bs2[i]'h2 ≠ 0) ∧ e.vals "first" = some (.ptr b1 (off1 + k) lo1 hi1) ∧
      e.vals "second" = some (.ptr b2 (off2 + k) lo2 hi2) ∧ e.vals "max" = some (.int .u64 (n - k))⌝ ∗ res))
    (fun e => iprop(∃ k : Nat, ⌜k ≤ n ∧ (k = n ∨ (k < bs1.length ∧ k < bs2.length)) ∧
      e.vals "first" = some (.ptr b1 (off1 + k) lo1 hi1) ∧ e.vals "second" = some (.ptr b2 (off2 + k) lo2 hi2) ∧ e.vals "max" = some (.int .u64 (n - k))⌝ ∗ res))
  · iexists 0; isplitr; (ipureintro; simp [Logic.envOfList_vals, List.lookup_cons]); dsimp only [res, pairRes]; iframe
  · iintro ⟨%k, %hinv, Hfuel, Hsh1, Hs1, Hsh2, Hs2⟩ IH; obtain ⟨hkn, hnz1, hnz2, hf, hs, hm⟩ := hinv
    wp_step; wp_straight; by_cases hdone : k = n
    · subst hdone; rw [show (k : Int) - (k : Int) = 0 by omega] at hm
      wp_run; iexists k; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, hf, hs, hm]); dsimp only [res, pairRes]; iframe
    · have hkl1 := boundedBuf_lt hb1 (by omega) hnz1; have hkl2 := boundedBuf_lt hb2 (by omega) hnz2
      have _ : (bs1.map some)[k]? = some (some (bs1[k]'hkl1)) := by simp [hkl1]
      have _ : (bs2.map some)[k]? = some (some (bs2[k]'hkl2)) := by simp [hkl2]
      wp_straight; by_cases h1z : bs1[k]'hkl1 = 0
      · have _ : u8ToI8 (bs1[k]'hkl1) = 0 := by rw [h1z]; exact Logic.Interface.u8ToI8_zero
        wp_run; iexists k; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, hf, hs, hm]; exact ⟨by omega, .inr ⟨hkl1, hkl2⟩⟩); dsimp only [res, pairRes]; iframe
      · have _ : u8ToI8 (bs1[k]'hkl1) ≠ 0 := mt (u8ToI8_eq_zero_iff _).mp h1z
        wp_straight; wp_toupper_pair hRaw (bs1[k]'hkl1) (bs2[k]'hkl2)
        by_cases hneq : toupperByte (bs1[k]'hkl1) ≠ toupperByte (bs2[k]'hkl2)
        · have _ := u8_ne hneq; ret01 0 (.inl rfl)
        · have heqUp := Classical.not_not.mp hneq; have _ := u8_eq heqUp
          have h2nz : bs2[k]'hkl2 ≠ 0 := fun h2z => h1z ((toupperByte_eq_zero_iff _).mp (by rw [h2z] at heqUp; exact heqUp.trans ((toupperByte_eq_zero_iff 0).mpr rfl)))
          wp_straight; wp_next IH; iexists (k + 1)
          isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; exact ⟨by omega,
            fun i hi => if h : i < k then hnz1 i h else ⟨by omega, by simpa [show i = k by omega] using h1z⟩,
            fun i hi => if h : i < k then hnz2 i h else ⟨by omega, by simpa [show i = k by omega] using h2nz⟩, by omega, by omega, by omega⟩); dsimp only [res, pairRes]; iframe
  · iintro ⟨%k, %hinv, Hfuel, Hsh1, Hs1, Hsh2, Hs2⟩; obtain ⟨hkn, hcase, hf, hs, hm⟩ := hinv
    rcases hcase with rfl | ⟨hkl1, hkl2⟩
    · rw [show (k : Int) - (k : Int) = 0 by omega] at hm; ret01 1 (.inr rfl)
    · by_cases hdone : k = n
      · subst hdone; rw [show (k : Int) - (k : Int) = 0 by omega] at hm; ret01 1 (.inr rfl)
      · have _ : (bs1.map some)[k]? = some (some (bs1[k]'hkl1)) := by simp [hkl1]
        have _ : (bs2.map some)[k]? = some (some (bs2[k]'hkl2)) := by simp [hkl2]
        wp_straight; wp_toupper_pair hRaw (bs1[k]'hkl1) (bs2[k]'hkl2)
        by_cases hEq : toupperByte (bs1[k]'hkl1) = toupperByte (bs2[k]'hkl2)
        · have _ := u8_eq hEq; ret01 1 (.inr rfl)
        · have _ := u8_ne hEq; ret01 0 (.inl rfl)

theorem curl_strequal_holds (prog : Program) (ext : ExtFn) (s1? s2? : Option (List UInt8))
    (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals) (hRawFind : prog.findFn? ⟨some "strequal.c", "Curl_raw_toupper"⟩ = some tu.fns[0]!)
    (hCmpFind : prog.findFn? ⟨some "strequal.c", "casecompare"⟩ = some tu.fns[1]!) : ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (strequalSpec s1? s2?) := by
  have hC := fun b1 b2 sz1 sz2 o1 o2 w1 w2 s1 s2 => casecompare_holds (GF := GF) prog ext b1 b2 sz1 sz2 o1 o2 w1 w2 s1 s2 hUpper hRawFind
  wp_start; iintro ⟨%a, %b, %hargs, Hfuel, Hab⟩; subst hargs; irevert Hfuel Hab; cases s1? <;> cases s2? <;> dsimp only [c99OptCStr]
  · iintro Hfuel ⟨%ha, %hb⟩; subst ha; subst hb; ret01 1 (.inr rfl)
  · opt_null_l
  · opt_null_r
  · opt_both 1 hC
theorem curl_strnequal_holds (prog : Program) (ext : ExtFn) (bs1? bs2? : Option (List UInt8)) (n : Nat)
    (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals) (hRawFind : prog.findFn? ⟨some "strequal.c", "Curl_raw_toupper"⟩ = some tu.fns[0]!)
    (hNcmpFind : prog.findFn? ⟨some "strequal.c", "ncasecompare"⟩ = some tu.fns[2]!) : ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (strnequalSpec bs1? bs2? n) := by
  have hC := fun b1 b2 sz1 sz2 o1 o2 w1 w2 s1 s2 => ncasecompare_holds (GF := GF) prog ext b1 b2 sz1 sz2 o1 o2 w1 w2 s1 s2 n hUpper hRawFind
  wp_start; iintro ⟨%a, %b, %hp, Hfuel, Hab⟩; obtain ⟨rfl, hn64⟩ := hp; irevert Hfuel Hab; cases bs1? <;> cases bs2? <;> dsimp only [optBoundedBuf]
  · iintro Hfuel ⟨%ha, %hb⟩; subst ha; subst hb; by_cases hn0 : n = 0 <;> first | (subst hn0; ret01 0 (.inl rfl)) | ret01 1 (.inr rfl)
  · opt_null_l
  · opt_null_r
  · opt_both 2 hC
end
end Curl.IrisProof.Strequal
