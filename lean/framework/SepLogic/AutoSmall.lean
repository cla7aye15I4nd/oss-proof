import Lean
import SepLogic.Run
import SepLogic.Unit

/-!
# Fast Compound Tactics for Small Functions (`SepLogic.AutoSmall`)

Automates `BodyValid` / `SafeN` proofs for small C99 functions without writing manual
entry boilerplate, per-arm `switch` splits, or null-guard case analyses:

- `c_arith`: normalises C integer promotions, `decide`, and `Int.bmod`, and discharges
  arithmetic side conditions with `rfl` / `decide` / `omega`.
- `c_switch_step`: splits a symbolic `switch` in `O(N)` via `SafeN.switch_auto` without
  accumulating quadratic negated hypotheses across arms.
- `c_small_step` / `c_small_steps`: extended `SafeN` stepper covering `switch`, `if`,
  ternary `?:`, `&&`/`||`, `break`, string literals, `sizeof`, casts, and scalar ops.
- `c_null_guard`: splits a pointer null-guard (`if (!p)`, `if (p == NULL)`, `if (p != NULL)`,
  `if (p)`, or `if (!p || !q)`) and automatically closes early-return branch(es).
- `c_auto_leaf` / `c_switch_leaf`: closes pure scalar, constant, boolean, if-else, and
  `switch`-table leaf functions in 1–3 lines.
- `c_auto_small`: zero-boilerplate prover for trivial/leaf functions (unpacking coerced
  arguments automatically when no explicit pattern is needed).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Additional integer normalization and cast helpers -/

theorem toInt_range8 (e : BitVec 8) : -128 ≤ e.toInt ∧ e.toInt ≤ 127 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

theorem toInt_range16 (e : BitVec 16) : -32768 ≤ e.toInt ∧ e.toInt ≤ 32767 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

theorem toInt_range64 (e : BitVec 64) :
    -9223372036854775808 ≤ e.toInt ∧ e.toInt ≤ 9223372036854775807 := by
  have h1 := BitVec.toInt_lt (x := e)
  have h2 := BitVec.le_toInt (x := e)
  omega

theorem toInt_bmod_bits {w : Nat} (e : BitVec w) : e.toInt.bmod (2 ^ w) = e.toInt := by
  have h : (BitVec.ofInt w e.toInt).toInt = e.toInt.bmod (2 ^ w) := BitVec.toInt_ofInt _
  rw [BitVec.ofInt_toInt] at h
  exact h.symm

theorem toInt_bmod8 (e : BitVec 8) : e.toInt.bmod 256 = e.toInt := toInt_bmod_bits e
theorem toInt_bmod16 (e : BitVec 16) : e.toInt.bmod 65536 = e.toInt := toInt_bmod_bits e
theorem toInt_bmod64 (e : BitVec 64) : e.toInt.bmod 18446744073709551616 = e.toInt := toInt_bmod_bits e

theorem toInt_bmod_i8 (e : BitVec IntKind.i8.bits) : e.toInt.bmod 256 = e.toInt := toInt_bmod8 e
theorem toInt_bmod_i16 (e : BitVec IntKind.i16.bits) : e.toInt.bmod 65536 = e.toInt := toInt_bmod16 e
theorem toInt_bmod_i32 (e : BitVec IntKind.i32.bits) : e.toInt.bmod 4294967296 = e.toInt := toInt_bmod32 e
theorem toInt_bmod_i64 (e : BitVec IntKind.i64.bits) : e.toInt.bmod 18446744073709551616 = e.toInt := toInt_bmod64 e

theorem bmod_18446744073709551616 (x : Int) :
    x.bmod 18446744073709551616 =
      (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  rw [Int.bmod_def]
  split <;> omega

private theorem isVoid_false_of_intKind {ty : CTy} {k : IntKind}
    (hk : ty.unqual.intKind? = some k) : ty.unqual.isVoid = false := by
  have hu : ty.unqual.unqual = ty.unqual := unqual_idemp ty
  unfold CTy.intKind? at hk
  unfold CTy.isVoid
  rw [hu] at hk ⊢
  cases h : ty.unqual <;> rw [h] at hk <;> simp at hk ⊢

theorem ite_bitvec_toInt {w : Nat} {c : Prop} [Decidable c] (a b : BitVec w) :
    (if c then a else b).toInt = if c then a.toInt else b.toInt := by
  by_cases h : c <;> simp [h]

theorem applyBinary_i32_mul {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 32}
    (h : -2147483648 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2147483647) :
    applyBinary cfg tags m .mul (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 (a.toInt * b.toInt)), .int .i32) := by
  have hr : IntKind.i32.inRange (a.toInt * b.toInt) = true := by
    simp [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, h.1, h.2]
  have ha : a.toInt.bmod 4294967296 = a.toInt := toInt_bmod32 a
  have hb : b.toInt.bmod 4294967296 = b.toInt := toInt_bmod32 b
  simp [applyBinary, evalIntBinary, CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed,
    IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.bits, ofIntExact, ha, hb, hr,
    bind, Option.bind]

theorem applyBinary_i32_mul_ite {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {c : Prop} [Decidable c] {a : BitVec 32} :
    applyBinary cfg tags m .mul (.int .i32 a) (.int .i32)
      (.int .i32 (if c then 1#32 else 0#32)) (.int .i32) =
      some (.int .i32 (if c then a else 0#32), .int .i32) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    have h1 : (1#32 : BitVec 32).toInt = 1 := by decide
    have hr := toInt_range32 a
    have hm := applyBinary_i32_mul (cfg := cfg) (tags := tags) (m := m) (a := a) (b := 1#32)
      (by rw [h1]; omega)
    simpa [h1, BitVec.ofInt_toInt] using hm
  · simp only [h, ↓reduceIte]
    have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
    have hm := applyBinary_i32_mul (cfg := cfg) (tags := tags) (m := m) (a := a) (b := 0#32)
      (by rw [h0]; omega)
    simpa [h0] using hm

theorem applyBinary_i32_ite_mul {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {c : Prop} [Decidable c] {b : BitVec 32} :
    applyBinary cfg tags m .mul (.int .i32 (if c then 1#32 else 0#32)) (.int .i32)
      (.int .i32 b) (.int .i32) =
      some (.int .i32 (if c then b else 0#32), .int .i32) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    have h1 : (1#32 : BitVec 32).toInt = 1 := by decide
    have hr := toInt_range32 b
    have hm := applyBinary_i32_mul (cfg := cfg) (tags := tags) (m := m) (a := 1#32) (b := b)
      (by rw [h1]; omega)
    simpa [h1, BitVec.ofInt_toInt] using hm
  · simp only [h, ↓reduceIte]
    have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
    have hm := applyBinary_i32_mul (cfg := cfg) (tags := tags) (m := m) (a := 0#32) (b := b)
      (by rw [h0]; omega)
    simpa [h0] using hm

theorem castVal_int_self {m : Mem} {ty : CTy} {k : IntKind} (bv : BitVec k.bits)
    (hk : ty.unqual.intKind? = some k) :
    castVal m ty (.int k bv) = some (.int k bv) := by
  have hnv : ty.unqual.isVoid = false := isVoid_false_of_intKind hk
  unfold castVal
  simp only [hnv, Bool.false_eq_true, ↓reduceIte, hk, ofIntCast]
  by_cases hs : k.signed
  · simp [hs, BitVec.ofInt_toInt]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Val.int.injEq, heq_eq_eq,
      true_and]
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem castVal_int_int {m : Mem} {ty : CTy} {k k1 : IntKind} (bv : BitVec k1.bits)
    (hk : ty.unqual.intKind? = some k) :
    castVal m ty (.int k1 bv) =
      some (ofIntCast k (if k1.signed then bv.toInt else (bv.toNat : Int))) := by
  have hnv : ty.unqual.isVoid = false := isVoid_false_of_intKind hk
  unfold castVal
  simp only [hnv, Bool.false_eq_true, ↓reduceIte, hk]

theorem castVal_ptr_null {m : Mem} {ty el : CTy} (hty : ty.unqual = .ptr el) :
    castVal m ty .null = some .null := by
  unfold castVal
  simp [hty, CTy.isVoid, CTy.intKind?, CTy.unqual]

theorem castVal_ptr_ptr {m : Mem} {ty el : CTy} {b : BlockId} {o : Int64}
    (hty : ty.unqual = .ptr el) :
    castVal m ty (.ptr b o) = some (.ptr b o) := by
  unfold castVal
  simp [hty, CTy.isVoid, CTy.intKind?, CTy.unqual]

theorem castVal_ptr_zero {m : Mem} {ty el : CTy} {k : IntKind} {bv : BitVec k.bits}
    (hty : ty.unqual = .ptr el) (hz : bv.toNat = 0) :
    castVal m ty (.int k bv) = some .null := by
  unfold castVal
  simp [hty, CTy.isVoid, CTy.intKind?, CTy.unqual, hz]

theorem castVal_ptr_canon {m : Mem} {ty el : CTy} {v : Val}
    (hty : ty.unqual = .ptr el) (hcan : Canon .ptr v) :
    castVal m ty v = some v := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · exact castVal_ptr_null hty
  · exact castVal_ptr_ptr hty

/-! ## Decidable `AllScalar` and automatic argument unpacking from `Coerced` -/

/-- Decidable check that every parameter has a scalar type. -/
def allScalarB : List Param → Bool
  | [] => true
  | p :: ps => (scalarKind? p.ty).isSome && allScalarB ps

theorem allScalar_of_allScalarB : ∀ {ps : List Param}, allScalarB ps = true → AllScalar ps
  | [], _ => True.intro
  | p :: ps, h => by
    simp only [allScalarB, Bool.and_eq_true] at h
    rcases h with ⟨hp, hps⟩
    cases hsk : scalarKind? p.ty with
    | none => simp [hsk] at hp
    | some sk => exact ⟨⟨sk, hsk⟩, allScalar_of_allScalarB hps⟩

theorem Coerced.elim_nil {m : Mem} {args : List Val} (h : Coerced m [] args) : args = [] := by
  cases args with
  | nil => rfl
  | cons _ _ => exact False.elim h

theorem Coerced.elim_int {m : Mem} {t : CTy} {ts : List CTy} {args : List Val} {k : IntKind}
    (hsk : scalarKind? t = some (.int k)) (h : Coerced m (t :: ts) args) :
    ∃ (bv : BitVec k.bits) (rest : List Val), args = .int k bv :: rest ∧ Coerced m ts rest := by
  cases args with
  | nil => exact False.elim h
  | cons a rest =>
    obtain ⟨⟨v, hc⟩, hrest⟩ := h
    obtain ⟨bv, rfl⟩ := (castVal_canon hsk hc).int_cases
    exact ⟨bv, rest, rfl, hrest⟩

theorem Coerced.elim_ptr {m : Mem} {t : CTy} {ts : List CTy} {args : List Val}
    (hsk : scalarKind? t = some .ptr) (h : Coerced m (t :: ts) args) :
    ∃ (p : Val) (rest : List Val), args = p :: rest ∧ Canon .ptr p ∧ Coerced m ts rest := by
  cases args with
  | nil => exact False.elim h
  | cons a rest =>
    obtain ⟨⟨v, hc⟩, hrest⟩ := h
    exact ⟨a, rest, rfl, castVal_canon hsk hc, hrest⟩

theorem Coerced.elim_fn {m : Mem} {t : CTy} {ts : List CTy} {args : List Val}
    (hsk : scalarKind? t = some .fn) (h : Coerced m (t :: ts) args) :
    ∃ (p : Val) (rest : List Val), args = p :: rest ∧ Canon .fn p ∧ Coerced m ts rest := by
  cases args with
  | nil => exact False.elim h
  | cons a rest =>
    obtain ⟨⟨v, hc⟩, hrest⟩ := h
    exact ⟨a, rest, rfl, castVal_canon hsk hc, hrest⟩

/-! ## `O(N)` `switch` decomposition without quadratic negated hypotheses -/

mutual
/-- Collect every `(case_value, target_stmt_list)` reachable in a statement list. -/
def collectSwitchList : List CStmt → List (Int × List CStmt)
  | [] => []
  | hd :: tl =>
    (collectSwitchStmt hd).map (fun p => (p.1, p.2 :: tl)) ++ collectSwitchList tl

/-- Collect every `(case_value, target_stmt)` reachable in a `switch` body. -/
def collectSwitchStmt : CStmt → List (Int × CStmt)
  | .caseStmt v body => (v, body) :: collectSwitchStmt body
  | .defaultStmt body => collectSwitchStmt body
  | .labelStmt _ body => collectSwitchStmt body
  | .block ss => (collectSwitchList ss).map (fun p => (p.1, .block p.2))
  | .ifStmt _ t f? =>
    collectSwitchStmt t ++ match f? with | some f => collectSwitchStmt f | none => []
  | _ => []
end

/-- Conjunction over every `(case_value, target_stmt)` arm of a `switch`. -/
def SwitchCasesSafe (P : Int → CStmt → Prop) : List (Int × CStmt) → Prop
  | [] => True
  | (v, s) :: rest => P v s ∧ SwitchCasesSafe P rest

theorem SwitchCasesSafe.mem {P : Int → CStmt → Prop} :
    ∀ {xs : List (Int × CStmt)} {v : Int} {s : CStmt},
      SwitchCasesSafe P xs → (v, s) ∈ xs → P v s
  | [], _, _, _, h => by cases h
  | (v', s') :: rest, v, s, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact h1
    · exact SwitchCasesSafe.mem h2 hm'

private theorem fsl_nil (scrut : Int) (w : Bool) : findSwitchList scrut w [] = none := rfl
private theorem fsl_cons (scrut : Int) (w : Bool) (hd : CStmt) (tl : List CStmt) :
    findSwitchList scrut w (hd :: tl) = (match findSwitchStmt scrut w hd with
      | some found => some (found :: tl) | none => findSwitchList scrut w tl) := rfl
private theorem fss_case (scrut : Int) (w : Bool) (v : Int) (body : CStmt) :
    findSwitchStmt scrut w (.caseStmt v body) =
      if !w && v == scrut then some body else findSwitchStmt scrut w body := rfl
private theorem fss_default (scrut : Int) (w : Bool) (body : CStmt) :
    findSwitchStmt scrut w (.defaultStmt body) =
      if w then some body else findSwitchStmt scrut w body := rfl
private theorem fss_label (scrut : Int) (w : Bool) (l : String) (body : CStmt) :
    findSwitchStmt scrut w (.labelStmt l body) = findSwitchStmt scrut w body := rfl
private theorem fss_block (scrut : Int) (w : Bool) (ss : List CStmt) :
    findSwitchStmt scrut w (.block ss) = (findSwitchList scrut w ss).map .block := rfl
set_option smartUnfolding false in
private theorem fss_if_none (scrut : Int) (w : Bool) (c : CExpr) (t : CStmt) :
    findSwitchStmt scrut w (.ifStmt c t none) = (match findSwitchStmt scrut w t with
      | some s => some s | none => none) := rfl
set_option smartUnfolding false in
private theorem fss_if_some (scrut : Int) (w : Bool) (c : CExpr) (t f : CStmt) :
    findSwitchStmt scrut w (.ifStmt c t (some f)) = (match findSwitchStmt scrut w t with
      | some s => some s | none => findSwitchStmt scrut w f) := rfl

private theorem csl_nil : collectSwitchList [] = [] := rfl
private theorem csl_cons (hd : CStmt) (tl : List CStmt) :
    collectSwitchList (hd :: tl) =
      (collectSwitchStmt hd).map (fun p => (p.1, p.2 :: tl)) ++ collectSwitchList tl := rfl
private theorem css_case (v : Int) (body : CStmt) :
    collectSwitchStmt (.caseStmt v body) = (v, body) :: collectSwitchStmt body := rfl
private theorem css_default (body : CStmt) :
    collectSwitchStmt (.defaultStmt body) = collectSwitchStmt body := rfl
private theorem css_label (l : String) (body : CStmt) :
    collectSwitchStmt (.labelStmt l body) = collectSwitchStmt body := rfl
private theorem css_block (ss : List CStmt) :
    collectSwitchStmt (.block ss) = (collectSwitchList ss).map (fun p => (p.1, .block p.2)) := rfl
set_option smartUnfolding false in
private theorem css_if_none (c : CExpr) (t : CStmt) :
    collectSwitchStmt (.ifStmt c t none) = collectSwitchStmt t := by
  change collectSwitchStmt t ++ [] = collectSwitchStmt t
  exact List.append_nil _
set_option smartUnfolding false in
private theorem css_if_some (c : CExpr) (t f : CStmt) :
    collectSwitchStmt (.ifStmt c t (some f)) = collectSwitchStmt t ++ collectSwitchStmt f := rfl

mutual
theorem findSwitchList_mem_collect (scrut : Int) :
    ∀ (ss res : List CStmt),
      findSwitchList scrut false ss = some res → (scrut, res) ∈ collectSwitchList ss
  | [], _, h => by rw [fsl_nil] at h; cases h
  | hd :: tl, res, h => by
    rw [fsl_cons] at h
    rw [csl_cons, List.mem_append]
    cases hf : findSwitchStmt scrut false hd with
    | some found =>
      rw [hf] at h
      cases h
      exact .inl (List.mem_map.mpr ⟨(scrut, found), findSwitchStmt_mem_collect scrut hd found hf, rfl⟩)
    | none =>
      rw [hf] at h
      exact .inr (findSwitchList_mem_collect scrut tl res h)

theorem findSwitchStmt_mem_collect (scrut : Int) :
    ∀ (s res : CStmt),
      findSwitchStmt scrut false s = some res → (scrut, res) ∈ collectSwitchStmt s
  | .caseStmt v body, res, h => by
    rw [fss_case] at h
    rw [css_case, List.mem_cons]
    by_cases hv : (v == scrut) = true
    · simp only [Bool.not_false, Bool.true_and, hv, ↓reduceIte, Option.some.injEq] at h
      have heq : v = scrut := beq_iff_eq.mp hv
      subst heq; subst h
      exact .inl rfl
    · have hvf : (v == scrut) = false := Bool.eq_false_iff.mpr hv
      simp only [Bool.not_false, Bool.true_and, hvf, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr (findSwitchStmt_mem_collect scrut body res h)
  | .defaultStmt body, res, h => by
    rw [fss_default] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [css_default]
    exact findSwitchStmt_mem_collect scrut body res h
  | .labelStmt _ body, res, h => by
    rw [fss_label] at h; rw [css_label]
    exact findSwitchStmt_mem_collect scrut body res h
  | .block ss, res, h => by
    rw [fss_block] at h; rw [css_block]
    cases hf : findSwitchList scrut false ss with
    | none => rw [hf] at h; cases h
    | some ss' =>
      rw [hf] at h; cases h
      exact List.mem_map.mpr ⟨(scrut, ss'), findSwitchList_mem_collect scrut ss ss' hf, rfl⟩
  | .ifStmt c t none, res, h => by
    rw [fss_if_none] at h; rw [css_if_none]
    cases hf : findSwitchStmt scrut false t with
    | none => rw [hf] at h; cases h
    | some st => rw [hf] at h; cases h; exact findSwitchStmt_mem_collect scrut t res hf
  | .ifStmt c t (some f), res, h => by
    rw [fss_if_some] at h; rw [css_if_some, List.mem_append]
    cases hf : findSwitchStmt scrut false t with
    | some st => rw [hf] at h; cases h; exact .inl (findSwitchStmt_mem_collect scrut t res hf)
    | none => rw [hf] at h; exact .inr (findSwitchStmt_mem_collect scrut f res h)
  | .nop, _, h | .expr _, _, h | .decl _, _, h | .decls _, _, h | .whileStmt _ _, _, h
  | .doWhileStmt _ _, _, h | .forStmt _ _ _ _, _, h | .switchStmt _ _, _, h | .breakStmt, _, h
  | .continueStmt, _, h | .gotoStmt _, _, h | .returnStmt _, _, h => by
    cases h
end

mutual
theorem findSwitchList_none_not_mem (scrut : Int) :
    ∀ (ss : List CStmt),
      findSwitchList scrut false ss = none → ∀ p ∈ collectSwitchList ss, p.1 ≠ scrut
  | [], _, p, hp => by rw [csl_nil] at hp; cases hp
  | hd :: tl, h, p, hp => by
    rw [fsl_cons] at h
    cases hf : findSwitchStmt scrut false hd with
    | some found => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      rw [csl_cons, List.mem_append] at hp
      rcases hp with hhd | htl
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hhd
        exact findSwitchStmt_none_not_mem scrut hd hf q hq
      · exact findSwitchList_none_not_mem scrut tl h p htl

theorem findSwitchStmt_none_not_mem (scrut : Int) :
    ∀ (s : CStmt),
      findSwitchStmt scrut false s = none → ∀ p ∈ collectSwitchStmt s, p.1 ≠ scrut
  | .caseStmt v body, h, p, hp => by
    rw [fss_case] at h
    by_cases hv : (v == scrut) = true
    · simp only [Bool.not_false, Bool.true_and, hv, ↓reduceIte] at h; cases h
    · have hvf : (v == scrut) = false := Bool.eq_false_iff.mpr hv
      simp only [Bool.not_false, Bool.true_and, hvf, Bool.false_eq_true, ↓reduceIte] at h
      rw [css_case, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact fun heq => hv (beq_iff_eq.mpr heq)
      · exact findSwitchStmt_none_not_mem scrut body h p hp'
  | .defaultStmt body, h, p, hp => by
    rw [fss_default] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [css_default] at hp
    exact findSwitchStmt_none_not_mem scrut body h p hp
  | .labelStmt _ body, h, p, hp => by
    rw [fss_label] at h; rw [css_label] at hp
    exact findSwitchStmt_none_not_mem scrut body h p hp
  | .block ss, h, p, hp => by
    rw [fss_block] at h; rw [css_block] at hp
    cases hf : findSwitchList scrut false ss with
    | some _ => rw [hf] at h; cases h
    | none =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact findSwitchList_none_not_mem scrut ss hf q hq
  | .ifStmt c t none, h, p, hp => by
    rw [fss_if_none] at h; rw [css_if_none] at hp
    cases hf : findSwitchStmt scrut false t with
    | some _ => rw [hf] at h; cases h
    | none => exact findSwitchStmt_none_not_mem scrut t hf p hp
  | .ifStmt c t (some f), h, p, hp => by
    rw [fss_if_some] at h; rw [css_if_some, List.mem_append] at hp
    cases hf : findSwitchStmt scrut false t with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      rcases hp with ht | hfp
      · exact findSwitchStmt_none_not_mem scrut t hf p ht
      · exact findSwitchStmt_none_not_mem scrut f h p hfp
  | .nop, _, _, hp | .expr _, _, _, hp | .decl _, _, _, hp | .decls _, _, _, hp
  | .whileStmt _ _, _, _, hp | .doWhileStmt _ _, _, _, hp | .forStmt _ _ _ _, _, _, hp
  | .switchStmt _ _, _, _, hp | .breakStmt, _, _, hp | .continueStmt, _, _, hp
  | .gotoStmt _, _, _, hp | .returnStmt _, _, _, hp => by
    cases hp
end

mutual
theorem findSwitchList_true_indep (scrut : Int) :
    ∀ (ss : List CStmt), findSwitchList scrut true ss = findSwitchList 0 true ss
  | [] => rfl
  | hd :: tl => by
    rw [fsl_cons, fsl_cons, findSwitchStmt_true_indep scrut hd, findSwitchList_true_indep scrut tl]

theorem findSwitchStmt_true_indep (scrut : Int) :
    ∀ (s : CStmt), findSwitchStmt scrut true s = findSwitchStmt 0 true s
  | .caseStmt v body => by
    rw [fss_case, fss_case]
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact findSwitchStmt_true_indep scrut body
  | .defaultStmt body => rfl
  | .labelStmt _ body => by
    rw [fss_label, fss_label]
    exact findSwitchStmt_true_indep scrut body
  | .block ss => by
    rw [fss_block, fss_block, findSwitchList_true_indep scrut ss]
  | .ifStmt c t none => by
    rw [fss_if_none, fss_if_none, findSwitchStmt_true_indep scrut t]
  | .ifStmt c t (some f) => by
    rw [fss_if_some, fss_if_some, findSwitchStmt_true_indep scrut t, findSwitchStmt_true_indep scrut f]
  | .nop | .expr _ | .decl _ | .decls _ | .whileStmt _ _ | .doWhileStmt _ _
  | .forStmt _ _ _ _ | .switchStmt _ _ | .breakStmt | .continueStmt
  | .gotoStmt _ | .returnStmt _ | .fallthrough | .asmStmt _ _ _ _ => rfl
end

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Default / fall-off branch obligation for `SafeN.switch_auto`. -/
def SwitchDefaultSafe (P : CStmt → Prop) (Q : Prop) : Option CStmt → Prop
  | some tgt => P tgt
  | none => Q

/-- Split a symbolic `switch` statement into one flat goal per `case` arm plus one
default/fall-off goal, with zero accumulated negated hypotheses across arms. -/
theorem SafeN.switch_auto {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {body : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont}
    (hcases : SwitchCasesSafe (fun v tgt =>
      (if kk.signed then bv.toInt else (bv.toNat : Int)) = v →
      SafeN prog cfg ext n (.running (.stmt tgt) env blks m os (.switchCont k)))
      (collectSwitchStmt body))
    (hdef : (∀ p ∈ collectSwitchStmt body, p.1 ≠ (if kk.signed then bv.toInt else (bv.toNat : Int))) →
      SwitchDefaultSafe
        (fun tgt => SafeN prog cfg ext n (.running (.stmt tgt) env blks m os (.switchCont k)))
        (SafeN prog cfg ext n (.running (.stmt .nop) env blks m os k))
        (findSwitchStmt 0 true body)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.switchScrut body) mods) env blks m os k) := by
  let iv : Int := if kk.signed then bv.toInt else (bv.toNat : Int)
  refine SafeN.of_det (s' := match findSwitchTarget iv body with
    | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
    | none => .running (.stmt .nop) env blks m os k) rfl ?_
  unfold findSwitchTarget
  cases hf : findSwitchStmt iv false body with
  | some tgt =>
    simp only [Option.orElse]
    exact SwitchCasesSafe.mem hcases (findSwitchStmt_mem_collect iv body tgt hf) rfl
  | none =>
    simp only [Option.orElse]
    rw [findSwitchStmt_true_indep iv body]
    have hnone := hdef (findSwitchStmt_none_not_mem iv body hf)
    cases hfd : findSwitchStmt 0 true body with
    | some tgt => rw [hfd] at hnone; exact hnone
    | none => rw [hfd] at hnone; exact hnone

/-! ## Canonical pointer branching and null-guard rules -/

/-- `if (p)` on a canonical pointer value `p`: split into `p = .null` and `p = .ptr b o`. -/
theorem SafeN.branch_ptr_canon {n : Nat} {v : Val} {vty : CTy}
    {t f : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont}
    (hcan : Canon .ptr v)
    (hnull : v = .null → SafeN prog cfg ext n (.running (.stmt f) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n (.running (.stmt t) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) []) (.branch t f) mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · exact SafeN.of_det rfl (hnull rfl)
  · exact SafeN.of_det rfl (hptr b o rfl)

/-- `!p` on a canonical pointer value `p`: split into `p = .null` (`1`) and `p = .ptr b o` (`0`). -/
theorem SafeN.log_not_ptr_canon {n : Nat} {v : Val} {vty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.unaryF .logNot :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · exact SafeN.of_exprPure rfl (hnull rfl)
  · exact SafeN.of_exprPure rfl (hptr b o rfl)

/-- `p || r` on a canonical pointer value `p`. -/
theorem SafeN.log_or_ptr_canon {n : Nat} {v : Val} {vty : CTy} {r : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.eval .rval r (.logOrEndF :: fs)) ctx []) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.logOrF r :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · exact SafeN.of_exprPure rfl (hnull rfl)
  · exact SafeN.of_exprPure rfl (hptr b o rfl)

/-- `p && r` on a canonical pointer value `p`. -/
theorem SafeN.log_and_ptr_canon {n : Nat} {v : Val} {vty : CTy} {r : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.eval .rval r (.logAndEndF :: fs)) ctx []) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.logAndF r :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · exact SafeN.of_exprPure rfl (hnull rfl)
  · exact SafeN.of_exprPure rfl (hptr b o rfl)

/-- `p ? t : f` on a canonical pointer value `p`. -/
theorem SafeN.cond_ptr_canon {n : Nat} {v : Val} {vty : CTy} {t f : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.eval .rval f fs) ctx []) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.eval .rval t fs) ctx []) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.condF t f :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · exact SafeN.of_exprPure rfl (hnull rfl)
  · exact SafeN.of_exprPure rfl (hptr b o rfl)

/-- `p == NULL` or `p == 0` on a canonical pointer `p`. -/
theorem SafeN.ptr_eq_null_canon {n : Nat} {v q : Val} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hptrTy : t1.isPtr = true)
    (hq : q = .null ∨ ∃ (kk : IntKind) (bv : BitVec kk.bits), q = .int kk bv ∧ bv.toNat = 0)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval q t2) (.binRhsF .eq v t1 :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · refine SafeN.binop (rv := .int .i32 1) (rt := .int .i32) ?_ (hnull rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]
  · refine SafeN.binop (rv := .int .i32 0) (rt := .int .i32) ?_ (hptr b o rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]

/-- `p != NULL` or `p != 0` on a canonical pointer `p`. -/
theorem SafeN.ptr_ne_null_canon {n : Nat} {v q : Val} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hptrTy : t1.isPtr = true)
    (hq : q = .null ∨ ∃ (kk : IntKind) (bv : BitVec kk.bits), q = .int kk bv ∧ bv.toNat = 0)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval q t2) (.binRhsF .ne v t1 :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · refine SafeN.binop (rv := .int .i32 0) (rt := .int .i32) ?_ (hnull rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]
  · refine SafeN.binop (rv := .int .i32 1) (rt := .int .i32) ?_ (hptr b o rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]

/-- `NULL == p` or `0 == p` on a canonical pointer `p`. -/
theorem SafeN.null_eq_ptr_canon {n : Nat} {v q : Val} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hptrTy : t2.isPtr = true)
    (hq : q = .null ∨ ∃ (kk : IntKind) (bv : BitVec kk.bits), q = .int kk bv ∧ bv.toNat = 0)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .eq q t1 :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · refine SafeN.binop (rv := .int .i32 1) (rt := .int .i32) ?_ (hnull rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]
  · refine SafeN.binop (rv := .int .i32 0) (rt := .int .i32) ?_ (hptr b o rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]

/-- `NULL != p` or `0 != p` on a canonical pointer `p`. -/
theorem SafeN.null_ne_ptr_canon {n : Nat} {v q : Val} {t1 t2 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcan : Canon .ptr v)
    (hptrTy : t2.isPtr = true)
    (hq : q = .null ∨ ∃ (kk : IntKind) (bv : BitVec kk.bits), q = .int kk bv ∧ bv.toNat = 0)
    (hnull : v = .null → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k))
    (hptr : ∀ b o, v = .ptr b o → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v t2) (.binRhsF .ne q t1 :: fs)) ctx mods) env blks m os k) := by
  rcases hcan.ptr_cases with rfl | ⟨b, o, rfl⟩
  · refine SafeN.binop (rv := .int .i32 0) (rt := .int .i32) ?_ (hnull rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]
  · refine SafeN.binop (rv := .int .i32 1) (rt := .int .i32) ?_ (hptr b o rfl)
    rcases hq with rfl | ⟨kk, bv, rfl, hz⟩
    · simp [applyBinary, hptrTy, evalPtrCmp]
    · simp [applyBinary, hptrTy, evalPtrCmp, hz]

end

/-! ## Tactic helpers -/

open Lean Elab Tactic Meta in
/-- Add signed-range bounds for `BitVec 8/16/32/64` variables currently in context
(including inaccessible variables and type aliases like `S.ghost`). -/
elab "c_bv_bounds" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut added := 0
  for decl in lctx do
    if decl.isImplementationDetail || added >= 8 then continue
    let ty ← whnf (← instantiateMVars decl.type)
    if ty.isAppOfArity ``BitVec 1 then
      let w ← whnf ty.getAppArgs[0]!
      let n? := w.rawNatLit?.orElse (fun _ => w.nat?)
      let thm? : Option Name := match n? with
        | some 8 => some ``toInt_range8
        | some 16 => some ``toInt_range16
        | some 32 => some ``toInt_range32
        | some 64 => some ``toInt_range64
        | _ => none
      if let some thm := thm? then
        try
          let proof ← mkAppM thm #[decl.toExpr]
          let (_, g') ← (← getMainGoal).note (Name.mkSimple s!"_bv_bound_{added}") proof
          replaceMainGoal [g']
          added := added + 1
        catch _ => pure ()

/-- Helper for `c_switch_step`: rewrite `collectSwitchStmt body` by kernel equality. -/
theorem switchCases_of_eq {P : Int → CStmt → Prop} {xs ys : List (Int × CStmt)}
    (heq : xs = ys) (h : SwitchCasesSafe P ys) : SwitchCasesSafe P xs :=
  heq ▸ h

theorem switchCases_nil {P : Int → CStmt → Prop} : SwitchCasesSafe P [] := True.intro

theorem switchCases_cons {P : Int → CStmt → Prop} {v : Int} {s : CStmt} {rest : List (Int × CStmt)}
    (h1 : P v s) (h2 : SwitchCasesSafe P rest) : SwitchCasesSafe P ((v, s) :: rest) :=
  ⟨h1, h2⟩

theorem switch_def_some {body tgt : CStmt} {P : CStmt → Prop} {Q : Prop}
    (h : findSwitchStmt 0 true body = some tgt) (hp : P tgt) :
    SwitchDefaultSafe P Q (findSwitchStmt 0 true body) := by
  rw [h]; exact hp

theorem switch_def_none {body : CStmt} {P : CStmt → Prop} {Q : Prop}
    (h : findSwitchStmt 0 true body = none) (hq : Q) :
    SwitchDefaultSafe P Q (findSwitchStmt 0 true body) := by
  rw [h]; exact hq

/-- Fast arithmetic closer for C integer promotions, comparisons, `decide`, and `Int.bmod`. -/
macro "c_arith" : tactic => `(tactic| first
  | rfl
  | decide
  | omega
  | (try c_norm at *
     try simp only [toInt_bmod_bits, toInt_bmod8, toInt_bmod16, toInt_bmod32, toInt_bmod64,
        toInt_bmod_i8, toInt_bmod_i16, toInt_bmod_i32, toInt_bmod_i64,
        decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne] at *
     first
       | rfl
       | decide
       | omega
       | (try simp only [bmod_256, bmod_65536, bmod_4294967296, bmod_18446744073709551616] at *
          first | rfl | decide | omega | (c_bv_bounds; omega))))

open Lean Elab Tactic Meta in
private def reduceListSpine : Nat → Expr → MetaM Expr
  | 0, e => pure e
  | fuel + 1, e => do
    let w ← whnf e
    if w.isAppOfArity ``List.cons 3 then
      let cArgs := w.getAppArgs
      let tl ← reduceListSpine fuel cArgs[2]!
      return mkApp3 w.getAppFn cArgs[0]! cArgs[1]! tl
    else
      return w

open Lean Elab Tactic Meta in
/-- Reduce the parameter-type list in `hcoerced : Coerced m ptys args` to a concrete
`List CTy` spine so `Coerced.elim_*` can unpack every argument automatically. -/
elab "c_whnf_coerced_tys" : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hcoerced | return
  let ty ← instantiateMVars decl.type
  unless ty.isAppOfArity ``C99.Logic.Coerced 3 do return
  let args := ty.getAppArgs
  let ptys' ← reduceListSpine 64 args[1]!
  let newTy := mkApp3 ty.getAppFn args[0]! ptys' args[2]!
  let goal ← getMainGoal
  let goal' ← goal.changeLocalDecl decl.fvarId newTy
  replaceMainGoal [goal']

open Lean Elab Tactic Meta in
/-- Reduce the list argument of `SwitchCasesSafe P xs` in the current goal directly
in `MetaM`, without ever unfolding `SafeN`. -/
elab "c_split_switch_cases" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``C99.Logic.SwitchCasesSafe 2 do
    throwError "c_split_switch_cases: expected SwitchCasesSafe goal"
  let xs := target.getAppArgs[1]!
  let ys ← reduceListSpine 512 xs
  let newTarget := mkApp2 target.getAppFn target.getAppArgs[0]! ys
  let goal' ← goal.change newTarget
  replaceMainGoal [goal']
  evalTactic (← `(tactic| focus (
    repeat' (first | exact switchCases_nil | apply switchCases_cons)
    all_goals (intro hc; try exact absurd hc (by decide)))))

/-- Reduce the default target `findSwitchStmt 0 true body` in the default arm of
`SafeN.switch_auto`, without ever unfolding `SafeN`. -/
macro "c_reduce_switch_def" : tactic => `(tactic| first
  | (refine switch_def_some rfl ?_)
  | (refine switch_def_none rfl ?_))

open Lean Elab Tactic Meta in
/-- Inspect the current `SafeN` goal and unfold any named `FnDef` constant appearing in
`fn.body` / `paramSlotsC` / `paramEnv` / `paramBlks`, so `c_small_steps` can immediately
see the function's AST and parameter slots without passing the `FnDef` name manually. -/
elab "c_unfold_body_fn" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let args := target.getAppArgs
  let mut fnConst? : Option Name := none
  if target.isAppOf ``C99.Logic.SafeN && args.size == 5 then
    let st := args[4]!.consumeMData
    if st.isAppOf ``C99.Sem.RunState.running then
      let ctrl := st.getAppArgs[0]!.consumeMData
      if ctrl.isAppOf ``C99.Sem.Control.stmt then
        let stmt := ctrl.getAppArgs[0]!.consumeMData
        if stmt.isAppOf ``C99.FnDef.body then
          let fnExpr := stmt.getAppArgs[0]!.consumeMData
          if let .const n _ := fnExpr.getAppFn then
            fnConst? := some n
  if let some n := fnConst? then
    let id := mkIdent n
    try evalTactic (← `(tactic| dsimp only [$id:ident] at *)) catch _ => pure ()
  try evalTactic (← `(tactic| simp only [paramSlotsC, paramEnv, paramBlks, List.zip, List.zipWith] at *))
    catch _ => pure ()

open Lean Elab Tactic Meta in
/-- Split a `switchScrut` state. For closed integer scrutinees, computes the target in
one step via `SafeN.of_det rfl`; for symbolic integers, splits in `O(N)` via `SafeN.switch_auto`. -/
elab "c_switch_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let args := target.getAppArgs
  unless target.isAppOf ``C99.Logic.SafeN && args.size == 5 do
    throwError "c_switch_step: goal is not SafeN"
  let st := args[4]!.consumeMData
  unless st.isAppOf ``C99.Sem.RunState.running do
    throwError "c_switch_step: not running"
  let ctrl := st.getAppArgs[0]!.consumeMData
  unless ctrl.isAppOf ``C99.Sem.Control.expr do
    throwError "c_switch_step: not an expr state"
  let es := ctrl.getAppArgs[0]!.consumeMData
  let ctx := ctrl.getAppArgs[1]!.consumeMData
  unless ctx.isAppOf ``C99.Sem.ExprCtx.switchScrut && es.isAppOf ``C99.Sem.ExprState.ret do
    throwError "c_switch_step: not at switchScrut return"
  let res := es.getAppArgs[0]!.consumeMData
  let frames := es.getAppArgs[1]!.consumeMData
  unless frames.isAppOf ``List.nil && res.isAppOf ``C99.Sem.ExprRes.rval do
    throwError "c_switch_step: switchScrut expression not yet reduced to value"
  let val := res.getAppArgs[0]!.consumeMData
  if !val.hasFVar then
    let saved ← saveState
    try
      evalTactic (← `(tactic| apply SafeN.of_det rfl))
      return
    catch _ =>
      saved.restore
  evalTactic (← `(tactic| (
    apply SafeN.switch_auto
    rotate_left
    intro hdef
    c_reduce_switch_def
    rotate_right
    c_split_switch_cases)))

set_option hygiene false in
/-- Discharge `castVal` obligations on symbolic integers and pointers, preferring
identity casts (`castVal_int_self`) so symbolic BitVecs stay clean without `BitVec.ofInt` wrappers. -/
macro "c_cast_ok" : tactic => `(tactic| first
  | assumption
  | (exact castVal_int_self _ rfl)
  | (exact castVal_ptr_null rfl)
  | (exact castVal_ptr_ptr rfl)
  | (exact castVal_ptr_zero rfl (by decide))
  | (exact castVal_ptr_canon rfl (by assumption))
  | rfl
  | (exact castVal_int_int _ rfl)
  | (simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]))

open Lean Elab Tactic Meta in
/-- Close an impossible concrete branch condition `hc` via `decide` (skipping `decide`
immediately if `hc` contains any free variable), or normalize compact symbolic `hc`. -/
elab "c_small_norm_hc" : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? `hc | return
  let ty ← instantiateMVars decl.type
  if !ty.hasFVar then
    let saved ← saveState
    try
      evalTactic (← `(tactic| exact absurd $(mkIdent `hc):ident (by decide)))
      return
    catch _ =>
      saved.restore
  if ty.approxDepth ≤ 20 then
    try evalTactic (← `(tactic| c_norm at $(mkIdent `hc):ident)) catch _ => pure ()

open Lean Elab Tactic in
set_option hygiene false in
/-- One step of the extended small-function `SafeN` executor. Handles `switch`, `if`,
ternary `?:`, short-circuit `&&`/`||`, `break`, string literals, `sizeof`, casts,
compound scalar assignment, and deterministic reductions. -/
elab "c_small_step" : tactic => do
  let alternatives : Array (Array Syntax) := #[
    #[← `(tactic| c_switch_step)],
    #[← `(tactic| apply SafeN.branch_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.cond_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.log_or_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.log_and_int),
      ← `(tactic| all_goals (intro hc; c_small_norm_hc))],
    #[← `(tactic| apply SafeN.loop_cond_int),
      ← `(tactic| all_goals (intro hc; try exact absurd hc (by decide)))],
    #[← `(tactic| apply SafeN.read_var (hS := hS)), ← `(tactic| c_lookup),
      ← `(tactic| c_nth), ← `(tactic| first | assumption | rfl),
      ← `(tactic| first | assumption | rfl)],
    #[← `(tactic| apply SafeN.assign (hS := hS)), ← `(tactic| c_nth),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_cast_ok),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.assign_op (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| c_nth), ← `(tactic| rfl), ← `(tactic| rfl), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| c_cast_ok),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_none (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_some (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| intro; c_cast_ok),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_storage (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | (simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux]; decide)),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.str_lit (hS := hS)), ← `(tactic| decide),
      ← `(tactic| clear hS; intro _ _ hS)],
    #[← `(tactic| apply SafeN.break_stmt (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| c_pop), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.return_void (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.return_val (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_cast_ok),
      ← `(tactic| c_pop), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.fall_off (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.block_end (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.size_of), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.discard)],
    #[← `(tactic| apply SafeN.bin_lhs)],
    #[← `(tactic| apply SafeN.call_arg_next)],
    #[← `(tactic| apply SafeN.cast), ← `(tactic| c_cast_ok)],
    #[← `(tactic| apply SafeN.unop), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.binop), ← `(tactic| rfl)],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_mul_ite))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_ite_mul))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_add (by first | c_arith | (simp only [ite_bitvec_toInt]; constructor <;> (try split) <;> c_arith))))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_sub (by first | c_arith | (simp only [ite_bitvec_toInt]; constructor <;> (try split) <;> c_arith))))],
    #[← `(tactic| apply SafeN.binop (hop := applyBinary_i32_mul (by first | c_arith | (simp only [ite_bitvec_toInt]; constructor <;> (try split) <;> c_arith))))],
    #[← `(tactic| apply SafeN.of_exprPure rfl)],
    #[← `(tactic| apply SafeN.of_det rfl)]]
  for tac in alternatives do
    let saved ← saveState
    try
      focus do
        for step in tac do
          evalTactic step
          if (← getGoals).isEmpty then return
        evalTactic (← `(tactic| all_goals c_val))
      return
    catch _ =>
      saved.restore
  throwError "c_small_step: no SafeN small-step rule applies at the current goal"

/-- Repeat `c_small_step` across all open subgoals created by branches/switches. -/
macro "c_small_steps" : tactic => `(tactic| repeat (any_goals c_small_step))

/-! ## Automatic postcondition discharge & function-body entry -/

set_option hygiene false in
/-- Close a function return goal with an explicit postcondition proof, or try to discharge
common scalar/pure/canonical postconditions automatically when no term is given. -/
syntax "c_auto_exit" (colGt term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_auto_exit $post:term) => `(tactic| c_exit $post)
  | `(tactic| c_auto_exit) => `(tactic| (
      try dsimp [paramSlotsC, removeAt, replaceAt] at *
      try simp only [sepList, emp] at *
      refine body_exit hk hS (fun h' howned => ?_)
      try simp only [hpure, sepList, emp, Canon, removeAt, replaceAt] at howned ⊢
      first
        | exact howned
        | exact ⟨trivial, howned⟩
        | exact ⟨rfl, howned⟩
        | exact ⟨⟨_, rfl⟩, howned⟩
        | exact ⟨by c_arith, howned⟩
        | (refine ⟨⟨_, rfl, ?_⟩, howned⟩; first
            | exact ⟨by c_arith, by c_arith⟩
            | (refine ⟨by intro h; first | cases h | exact absurd h (by decide) | c_arith,
                       by intro h; first | cases h | exact absurd h (by decide) | c_arith⟩)
            | (refine ⟨by c_arith, by c_arith, ?_⟩; first | exact .inl rfl | exact .inr rfl | c_arith)
            | (constructor <;> intro <;> c_arith)
            | (first | exact .inl (by c_arith) | exact .inr (by c_arith))
            | c_arith)))

set_option hygiene false in
/-- Unpack every coerced parameter in `hco` into symbolic integer/pointer values when `hpre`
does not already equate `args` to a concrete list. -/
macro "c_unpack_coerced" : tactic => `(tactic| (
  have hcoerced := coerce_inv hco
  c_whnf_coerced_tys
  repeat (first
    | (have hargs_nil := Coerced.elim_nil hcoerced
       clear hcoerced
       subst hargs_nil)
    | (have hnext := Coerced.elim_int rfl hcoerced
       clear hcoerced
       obtain ⟨_, _, hargs_cons, hcoerced⟩ := hnext
       subst hargs_cons)
    | (have hnext := Coerced.elim_ptr rfl hcoerced
       clear hcoerced
       obtain ⟨_, _, hargs_cons, _, hcoerced⟩ := hnext
       subst hargs_cons)
    | (have hnext := Coerced.elim_fn rfl hcoerced
       clear hcoerced
       obtain ⟨_, _, hargs_cons, _, hcoerced⟩ := hnext
       subst hargs_cons))))

set_option hygiene false in
/-- Enter a `BodyValid` proof whose owned precondition heap is empty (`atoms0 := []`),
automatically verifying `AllScalar` and unfolding parameter slots and body. -/
syntax "c_enter_leaf" (colGt rcasesPat)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_enter_leaf $pat:rcasesPat) => `(tactic| (
      c_intro
      try dsimp only [hpure] at hpre
      obtain ⟨$pat:rcasesPat, hl⟩ := hpre
      refine body_enter (atoms0 := []) rfl rfl (allScalar_of_allScalarB rfl) hco hH hl ?_
      intro m1 hS
      c_unfold_body_fn))
  | `(tactic| c_enter_leaf) => `(tactic| (
      c_intro
      try dsimp only [hpure, sepList, emp] at hpre
      (first
        | (have hl : sepList [] h := hpre
           try c_unpack_coerced
           refine body_enter (atoms0 := []) rfl rfl (allScalar_of_allScalarB rfl) hco hH hl ?_)
        | (obtain ⟨hargs_eq, hl⟩ := hpre
           try (subst hargs_eq)
           try c_unpack_coerced
           refine body_enter (atoms0 := []) rfl rfl (allScalar_of_allScalarB rfl) hco hH hl ?_))
      intro m1 hS
      c_unfold_body_fn))

/-! ## Pointer null-guard splitter (`c_null_guard`) -/

set_option hygiene false in
/-- Perform one canonical-pointer split at the current null-guard expression (`!p`,
`p == NULL`, `p != NULL`, `NULL == p`, `NULL != p`, `if (p)`, `p || q`, `p && q`, `p ? a : b`).
Applies the rule BEFORE discharging `Canon .ptr p` by `assumption` so `p` is unified with the
actual pointer at the top of the expression stack. -/
macro "c_null_split_step" : tactic => `(tactic| first
  | (apply SafeN.log_not_ptr_canon
     · assumption
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.branch_ptr_canon
     · assumption
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.ptr_eq_null_canon
     · assumption
     · rfl
     · first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.ptr_ne_null_canon
     · assumption
     · rfl
     · first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.null_eq_ptr_canon
     · assumption
     · rfl
     · first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.null_ne_ptr_canon
     · assumption
     · rfl
     · first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.log_or_ptr_canon
     · assumption
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.log_and_ptr_canon
     · assumption
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right)
  | (apply SafeN.cond_ptr_canon
     · assumption
     intro hnull; try (subst hnull); try (rw [hnull] at *)
     rotate_left
     intro _ _ hptr; try (subst hptr); try (rw [hptr] at *)
     rotate_right))

set_option hygiene false in
/-- Split a null-pointer guard (`if (!p) return ...;`, `if (p == NULL) return ...;`,
`if (!p || !q) return ...;`, etc.), step through both branches, and automatically close
any early-return branch with `c_auto_exit`, leaving only the non-null continuation.

Forms:
- `c_null_guard`
- `c_null_guard returning post`
- `c_null_guard on discr`
- `c_null_guard on discr returning post`
-/
syntax "c_null_guard" (colGt "on " Lean.Parser.Tactic.elimTarget)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_null_guard) => `(tactic| (
      try c_small_steps
      c_null_split_step
      all_goals (try c_small_steps; try c_auto_exit)))
  | `(tactic| c_null_guard returning $post:term) => `(tactic| (
      try c_small_steps
      c_null_split_step
      all_goals (try c_small_steps; try c_exit $post)))
  | `(tactic| c_null_guard on $discr:elimTarget) => `(tactic| (
      cases $discr
      all_goals (try dsimp only at *; try c_small_steps; try c_auto_exit)))
  | `(tactic| c_null_guard on $discr:elimTarget returning $post:term) => `(tactic| (
      cases $discr
      all_goals (try dsimp only at *; try c_small_steps; try c_exit $post)))

/-! ## Top-level small-function compound tactics -/

set_option hygiene false in
/-- Verify a scalar-parameter leaf with empty owned heap (matching `origin/dev`'s `c_leaf`
interface while also supporting `switch`, ternary `?:`, `sizeof`, string literals, and
automatic `AllScalar` + `FnDef` unfolding). -/
syntax "c_leaf" colGt rcasesPat (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_leaf $pat:rcasesPat) => `(tactic| (
      c_enter_leaf $pat
      c_small_steps
      all_goals c_auto_exit))
  | `(tactic| c_leaf $pat:rcasesPat returning $post:term) => `(tactic| (
      c_enter_leaf $pat
      c_small_steps
      all_goals c_exit $post))

set_option hygiene false in
/-- Automatically close pure scalar, constant, boolean, ternary, and if-else leaf functions
in `BodyValid` (`SafeN`). Supports both explicit-pattern specs and zero-ghost safety specs. -/
syntax "c_auto_leaf" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_auto_leaf) => `(tactic| (
      c_enter_leaf
      c_small_steps
      all_goals c_auto_exit))
  | `(tactic| c_auto_leaf returning $post:term) => `(tactic| (
      c_enter_leaf
      c_small_steps
      all_goals c_exit $post))
  | `(tactic| c_auto_leaf $pat:rcasesPat) => `(tactic| c_leaf $pat)
  | `(tactic| c_auto_leaf $pat:rcasesPat returning $post:term) =>
      `(tactic| c_leaf $pat returning $post)

set_option hygiene false in
/-- Automatically close `switch`-table leaf functions (including fallthrough cases, `break`,
default arms, and string-literal returns) in `O(N)` without quadratic hypothesis blowup. -/
syntax "c_switch_leaf" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_switch_leaf) => `(tactic| c_auto_leaf)
  | `(tactic| c_switch_leaf returning $post:term) => `(tactic| c_auto_leaf returning $post)
  | `(tactic| c_switch_leaf $pat:rcasesPat) => `(tactic| c_leaf $pat)
  | `(tactic| c_switch_leaf $pat:rcasesPat returning $post:term) =>
      `(tactic| c_leaf $pat returning $post)

set_option hygiene false in
/-- One-line automatic prover for trivial/leaf functions (`CLASS_0_TRIVIAL` and null-guarded
scalar leaves): enters the body, steps straight-line/if-else/ternary/switch code, splits
pointer null-guards if encountered, and discharges postconditions with `c_arith`. -/
syntax "c_auto_small" (colGt rcasesPat)? (colGt "returning " term)? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| c_auto_small) => `(tactic| (
      c_enter_leaf
      repeat (any_goals (first | c_small_step | c_null_split_step))
      all_goals c_auto_exit))
  | `(tactic| c_auto_small returning $post:term) => `(tactic| (
      c_enter_leaf
      repeat (any_goals (first | c_small_step | c_null_split_step))
      all_goals c_exit $post))
  | `(tactic| c_auto_small $pat:rcasesPat) => `(tactic| (
      c_enter_leaf $pat
      repeat (any_goals (first | c_small_step | c_null_split_step))
      all_goals c_auto_exit))
  | `(tactic| c_auto_small $pat:rcasesPat returning $post:term) => `(tactic| (
      c_enter_leaf $pat
      repeat (any_goals (first | c_small_step | c_null_split_step))
      all_goals c_exit $post))

/-! ## Self-Contained Verification Tests -/

section SelfTests

/-- 1. Constant query: `int const_version(void) { return 0x011300; }` -/
private def testConstFn : FnDef where
  name := "const_version"
  retTy := .int .i32
  params := []
  body := .block [.returnStmt (some (.lit 0x011300))]

private def testConstSpec : FnSpec where
  paramTys := []
  retTy := .int .i32
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (rv = .int .i32 (BitVec.ofInt 32 0x011300))

private theorem test_const_query_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "const_version" testConstFn testConstSpec := by
  c_auto_leaf

/-- 2. Constant string literal query: `const char *const_str(void) { return "1.19.0"; }` -/
private def testConstStrFn : FnDef where
  name := "const_str"
  retTy := .ptr (.const_ (.int .i8))
  params := []
  body := .block [.returnStmt (some (.strLit "1.19.0"))]

private def testConstStrSpec : FnSpec where
  paramTys := []
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (Canon .ptr rv)

private theorem test_const_str_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "const_str" testConstStrFn testConstStrSpec := by
  c_auto_small

/-- 3. 5-arm `switch` error table with fallthrough and `default:` returning string literals
(modeled after `nghttp3_strerror` / `ZSTD_getErrorName`). -/
private def testSwitchErrFn : FnDef where
  name := "err_name"
  retTy := .ptr (.const_ (.int .i8))
  params := [{ name := "err", ty := .int .i32 }]
  body := .block [
    .switchStmt (.var "err") (.block [
      .caseStmt (-101) (.returnStmt (some (.strLit "ERR_INVALID_ARGUMENT"))),
      .caseStmt (-102) (.returnStmt (some (.strLit "ERR_INVALID_STATE"))),
      .caseStmt (-103) (.returnStmt (some (.strLit "ERR_WOULDBLOCK"))),
      .caseStmt (-104) (.caseStmt (-105) (.returnStmt (some (.strLit "ERR_STREAM")))),
      .defaultStmt (.returnStmt (some (.strLit "(unknown)")))
    ])
  ]

private def testSwitchErrSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (Canon .ptr rv)

private theorem test_switch_err_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "err_name" testSwitchErrFn testSwitchErrSpec := by
  c_switch_leaf

/-- 4. 5-arm `switch` integer mapping with `break` and local accumulator
(modeled after `nghttp3_err_infer_quic_app_error_code`). -/
private def testSwitchCodeFn : FnDef where
  name := "err_code"
  retTy := .int .i32
  params := [{ name := "e", ty := .int .i32 }]
  body := .block [
    .decl { name := "out", ty := .int .i32, init? := some (.expr (.lit 257)) },
    .switchStmt (.var "e") (.block [
      .caseStmt 0 (.block [.expr (.assign .eq (.var "out") (.lit 256)), .breakStmt]),
      .caseStmt (-401) (.block [.expr (.assign .eq (.var "out") (.lit 512)), .breakStmt]),
      .caseStmt (-402) (.block [.expr (.assign .eq (.var "out") (.lit 513)), .breakStmt]),
      .caseStmt (-403) (.caseStmt (-404) (.block [.expr (.assign .eq (.var "out") (.lit 514)), .breakStmt])),
      .defaultStmt (.breakStmt)
    ]),
    .returnStmt (some (.var "out"))
  ]

private def testSwitchCodeSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  ghost := BitVec 32
  pre := fun e args => hpure (args = [.int .i32 e])
  post := fun _ _ rv => hpure (∃ r : BitVec 32, rv = .int .i32 r ∧ 256 ≤ r.toInt ∧ r.toInt ≤ 514)

private theorem test_switch_code_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "err_code" testSwitchCodeFn testSwitchCodeSpec := by
  c_switch_leaf rfl

/-- 5. Null-guarded scalar return: `int guarded(const int *p) { if (!p) return -1; return 1; }` -/
private def testNullGuardFn : FnDef where
  name := "guarded"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr (.const_ (.int .i32)) }]
  body := .block [
    .ifStmt (.unary .logNot (.var "p")) (.returnStmt (some (.unary .neg (.lit 1)))) none,
    .returnStmt (some (.lit 1))
  ]

private def testNullGuardSpec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i32))]
  retTy := .int .i32
  ghost := Val
  pre := fun p args => hpure (args = [p] ∧ Canon .ptr p)
  post := fun p _ rv => hpure (∃ r : BitVec 32, rv = .int .i32 r ∧
    (p = .null → r.toInt = -1) ∧ (p ≠ .null → r.toInt = 1))

private theorem test_null_guard_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "guarded" testNullGuardFn testNullGuardSpec := by
  c_enter_leaf ⟨rfl, hcan⟩
  c_null_guard

/-- 6. Compound null-guard with `||`: `int guarded2(const char *p, const char *q) { if (!p || !q) return 1; return 0; }` -/
private def testNullGuard2Fn : FnDef where
  name := "guarded2"
  retTy := .int .i32
  params := [{ name := "p", ty := .ptr (.const_ (.int .i8)) },
             { name := "q", ty := .ptr (.const_ (.int .i8)) }]
  body := .block [
    .ifStmt (.logOr (.unary .logNot (.var "p")) (.unary .logNot (.var "q")))
      (.returnStmt (some (.lit 1))) none,
    .returnStmt (some (.lit 0))
  ]

private def testNullGuard2Spec : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .ptr (.const_ (.int .i8))]
  retTy := .int .i32
  pre := fun _ _ => emp
  post := fun _ _ rv => hpure (∃ r : BitVec 32, rv = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = 1))

private theorem test_null_guard2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "guarded2" testNullGuard2Fn testNullGuard2Spec := by
  c_auto_small

/-- 7. Pure arithmetic ternary helper: `unsigned max_u(unsigned a, unsigned b) { return a > b ? a : b; }` -/
private def testMaxUFn : FnDef where
  name := "max_u"
  retTy := .int .u32
  params := [{ name := "a", ty := .int .u32 }, { name := "b", ty := .int .u32 }]
  body := .block [
    .returnStmt (some (.cond (.binary .gt (.var "a") (.var "b")) (.var "a") (.var "b")))
  ]

private def testMaxUSpec : FnSpec where
  paramTys := [.int .u32, .int .u32]
  retTy := .int .u32
  ghost := BitVec 32 × BitVec 32
  pre := fun g args => hpure (args = [.int .u32 g.1, .int .u32 g.2])
  post := fun g _ rv => hpure (∃ r : BitVec 32, rv = .int .u32 r ∧
    g.1.toNat ≤ r.toNat ∧ g.2.toNat ≤ r.toNat ∧ (r = g.1 ∨ r = g.2))

private theorem test_max_u_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "max_u" testMaxUFn testMaxUSpec := by
  c_auto_leaf rfl

/-- 8. Pure boolean helper: `int is_fatal(int err) { return err < -900; }` -/
private def testIsFatalFn : FnDef where
  name := "is_fatal"
  retTy := .int .i32
  params := [{ name := "err", ty := .int .i32 }]
  body := .block [
    .returnStmt (some (.binary .lt (.var "err") (.unary .neg (.lit 900))))
  ]

private def testIsFatalSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  ghost := BitVec 32
  pre := fun e args => hpure (args = [.int .i32 e])
  post := fun e _ rv => hpure (∃ r : BitVec 32, rv = .int .i32 r ∧
    (r.toNat ≠ 0 ↔ e.toInt < -900))

private theorem test_is_fatal_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {G : PMem} {n : Nat} :
    BodyValid prog cfg ext G n "is_fatal" testIsFatalFn testIsFatalSpec := by
  c_auto_small rfl

end SelfTests

end C99.Logic
