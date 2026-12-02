import C99.Semantics

/-!
# Fast Struct Layout & Structurally-Recursive `enumConst?` Helpers (`Nghttp2.Proof.LayoutFast`)

Standalone, project-independent kernel-fast evaluators for `sizeofTy`, `alignofTy`,
`fieldLayout?`, and `enumConst?` on large `TypeEnv`s.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.LayoutFast

open C99 C99.Sem

private def stepFastSize (recTag : CTy → Nat × Nat) : CTy → Nat × Nat
  | .void => (0, 1)
  | .int k => (k.bytes, k.align)
  | .const_ t | .typedef _ t | .atomic t => stepFastSize recTag t
  | .ptr _ | .fnPtr _ _ _ => (8, 8)
  | .array t (some n) => let p := stepFastSize recTag t; (n * p.1, p.2)
  | .array t none => (0, (stepFastSize recTag t).2)
  | .anonStruct flds => (stepFastStructSize recTag 0 1 flds, stepFastAlignFields recTag flds 1)
  | .anonUnion flds => (stepFastUnionSize recTag 0 1 flds, stepFastAlignFields recTag flds 1)
  | .structTy tag => recTag (.structTy tag)
  | .unionTy tag => recTag (.unionTy tag)
  | .enumTy _ _ => (4, 4)
  | .vaList => (24, 8)
  | .bitField t w sh => ((sh + w + 7) / 8, (stepFastSize recTag t).2)
  | .bool => (1, 1)
  | .flt k => (k.bytes, k.bytes)
  | .aligned n t => ((stepFastSize recTag t).1, n)
  | .int128 _ => (16, 16)
  | .vector _ n => (n, n)
where
  stepFastStructSize (recTag : CTy → Nat × Nat) (bo align : Nat) : List (String × CTy) → Nat
    | [] => alignUp ((bo + 7) / 8) align
    | (fname, fty) :: rest =>
      let p := stepFastSize recTag fty
      let fa := max 1 p.2
      let fsz := p.1
      let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
      stepFastStructSize recTag (start + fty.bitWidth?.getD (8 * fsz))
        (if fname == "" && fty.bitWidth?.isSome then align else max align fa) rest
  stepFastUnionSize (recTag : CTy → Nat × Nat) (sz align : Nat) : List (String × CTy) → Nat
    | [] => alignUp sz align
    | (fname, fty) :: rest =>
      let p := stepFastSize recTag fty
      let fsz := match fty.bitWidth? with | some w => (w + 7) / 8 | none => p.1
      stepFastUnionSize recTag (max sz fsz)
        (if fname == "" && fty.bitWidth?.isSome then align else max align p.2) rest
  stepFastAlignFields (recTag : CTy → Nat × Nat) : List (String × CTy) → Nat → Nat
    | [], acc => acc
    | (fname, fty) :: rest, acc =>
      stepFastAlignFields recTag rest
        (if fname == "" && fty.bitWidth?.isSome then acc else max acc (stepFastSize recTag fty).2)

def fastLayout (small : TypeEnv) : Nat → CTy → Nat × Nat
  | 0, ty => stepFastSize (fun | .structTy _ => (0, 1) | .unionTy _ => (0, 1) | _ => (0, 1)) ty
  | d + 1, ty =>
    let recPrev : CTy → Nat × Nat := fun
      | .structTy t => fastLayout small d (.structTy t)
      | .unionTy t => fastLayout small d (.unionTy t)
      | _ => (0, 1)
    stepFastSize (fun
      | .structTy tag =>
        match small.lookup tag with
        | some (.structDef flds a) =>
          (stepFastSize.stepFastStructSize recPrev 0 a flds,
           stepFastSize.stepFastAlignFields recPrev flds a)
        | _ => (0, 1)
      | .unionTy tag =>
        match small.lookup tag with
        | some (.unionDef flds a) =>
          (stepFastSize.stepFastUnionSize recPrev 0 a flds,
           stepFastSize.stepFastAlignFields recPrev flds a)
        | _ => (0, 1)
      | _ => (0, 1)) ty

private def stepClosedIn (recTag : CTy → Bool) : CTy → Bool
  | .void | .int _ | .ptr _ | .enumTy _ _ | .fnPtr _ _ _
  | .vaList | .bool | .flt _ | .int128 _ | .vector _ _ => true
  | .const_ t | .array t _ | .bitField t _ _ | .typedef _ t
  | .aligned _ t | .atomic t => stepClosedIn recTag t
  | .anonStruct flds | .anonUnion flds => stepClosedInFields recTag flds
  | .structTy tag => recTag (.structTy tag)
  | .unionTy tag => recTag (.unionTy tag)
where
  stepClosedInFields (recTag : CTy → Bool) : List (String × CTy) → Bool
    | [] => true
    | (_, t) :: rest => stepClosedIn recTag t && stepClosedInFields recTag rest

def tyClosedIn (small : TypeEnv) : Nat → CTy → Bool
  | 0, ty => stepClosedIn (fun _ => false) ty
  | d + 1, ty => stepClosedIn (fun
      | .structTy tag =>
        match small.lookup tag with
        | some (.structDef flds _) => stepClosedIn.stepClosedInFields (fun
            | .structTy t => tyClosedIn small d (.structTy t)
            | .unionTy t => tyClosedIn small d (.unionTy t)
            | _ => true) flds
        | _ => false
      | .unionTy tag =>
        match small.lookup tag with
        | some (.unionDef flds _) => stepClosedIn.stepClosedInFields (fun
            | .structTy t => tyClosedIn small d (.structTy t)
            | .unionTy t => tyClosedIn small d (.unionTy t)
            | _ => true) flds
        | _ => false
      | _ => true) ty

def fieldsClosedIn (small : TypeEnv) (d : Nat) : List (String × CTy) → Bool
  | [] => true
  | (_, t) :: rest => tyClosedIn small d t && fieldsClosedIn small d rest

def fastFindStructField (small : TypeEnv) (d bo : Nat) (target : String) :
    List (String × CTy) → Option (Nat × CTy)
  | [] => none
  | (fname, fty) :: rest =>
    let p := fastLayout small d fty
    let fsz := p.1
    let fa := max 1 p.2
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    if fname == target then
      some (start / 8, match fty with | .bitField t w _ => .bitField t w (start % 8) | t => t)
    else fastFindStructField small d (start + fty.bitWidth?.getD (8 * fsz)) target rest

private theorem stepFast_eq {env : TypeEnv} {fl : Nat}
    {recTag : CTy → Bool} {recLay : CTy → Nat × Nat}
    (hTag : ∀ tag,
      (recTag (.structTy tag) = true →
        sizeofAux env fl (.structTy tag) = (recLay (.structTy tag)).1 ∧
        alignofAux env fl (.structTy tag) = (recLay (.structTy tag)).2) ∧
      (recTag (.unionTy tag) = true →
        sizeofAux env fl (.unionTy tag) = (recLay (.unionTy tag)).1 ∧
        alignofAux env fl (.unionTy tag) = (recLay (.unionTy tag)).2)) :
    (∀ ty, stepClosedIn recTag ty = true →
      sizeofAux env fl ty = (stepFastSize recLay ty).1 ∧
      alignofAux env fl ty = (stepFastSize recLay ty).2) ∧
    (∀ flds, stepClosedIn.stepClosedInFields recTag flds = true →
      (∀ bo al, sizeofStructFields env fl bo al flds = stepFastSize.stepFastStructSize recLay bo al flds) ∧
      (∀ sz al, sizeofUnionFields env fl sz al flds = stepFastSize.stepFastUnionSize recLay sz al flds) ∧
      (∀ al, alignofFields env fl flds al = stepFastSize.stepFastAlignFields recLay flds al)) := by
  suffices h : ∀ (n : Nat),
      (∀ ty, sizeOf ty ≤ n → stepClosedIn recTag ty = true →
        sizeofAux env fl ty = (stepFastSize recLay ty).1 ∧
        alignofAux env fl ty = (stepFastSize recLay ty).2) ∧
      (∀ flds, sizeOf flds ≤ n → stepClosedIn.stepClosedInFields recTag flds = true →
        (∀ bo al, sizeofStructFields env fl bo al flds = stepFastSize.stepFastStructSize recLay bo al flds) ∧
        (∀ sz al, sizeofUnionFields env fl sz al flds = stepFastSize.stepFastUnionSize recLay sz al flds) ∧
        (∀ al, alignofFields env fl flds al = stepFastSize.stepFastAlignFields recLay flds al)) by
    exact ⟨fun ty ht => (h (sizeOf ty)).1 ty (Nat.le_refl _) ht,
           fun fs hf => (h (sizeOf fs)).2 fs (Nat.le_refl _) hf⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun ty hle => ?_, fun fs hle => ?_⟩
    · cases ty <;> simp_all
    · cases fs <;> simp_all
  | succ n ih =>
    refine ⟨fun ty hle hcl => ?_, fun fs hle hcl => ?_⟩
    · cases ty with
      | «void» => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | «int» _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | ptr _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | enumTy _ _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | fnPtr _ _ _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | vaList => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | bool => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | flt _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | int128 _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | vector _ _ => exact ⟨by unfold sizeofAux stepFastSize; rfl, by unfold alignofAux stepFastSize; rfl⟩
      | structTy tag => exact (hTag tag).1 hcl
      | unionTy tag => exact (hTag tag).2 hcl
      | const_ t =>
        simp only [sizeofAux, alignofAux, stepFastSize]
        exact ih.1 t (by simp at hle; omega) hcl
      | typedef _ t =>
        simp only [sizeofAux, alignofAux, stepFastSize]
        exact ih.1 t (by simp at hle; omega) hcl
      | atomic t =>
        simp only [sizeofAux, alignofAux, stepFastSize]
        exact ih.1 t (by simp at hle; omega) hcl
      | aligned _ t =>
        have h1 := ih.1 t (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize, h1.1], by simp [alignofAux, stepFastSize]⟩
      | bitField t _ _ =>
        have h1 := ih.1 t (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize], by simp [alignofAux, stepFastSize, h1.2]⟩
      | array t sz =>
        have h1 := ih.1 t (by simp at hle; omega) hcl
        cases sz <;> simp [sizeofAux, alignofAux, stepFastSize, h1.1, h1.2]
      | anonStruct flds =>
        have h1 := ih.2 flds (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize, h1.1 0 1], by simp [alignofAux, stepFastSize, h1.2.2 1]⟩
      | anonUnion flds =>
        have h1 := ih.2 flds (by simp at hle; omega) hcl
        exact ⟨by simp [sizeofAux, stepFastSize, h1.2.1 0 1], by simp [alignofAux, stepFastSize, h1.2.2 1]⟩
    · cases fs with
      | nil => exact ⟨fun _ _ => by simp [sizeofStructFields, stepFastSize.stepFastStructSize],
                      fun _ _ => by simp [sizeofUnionFields, stepFastSize.stepFastUnionSize],
                      fun _ => by simp [alignofFields, stepFastSize.stepFastAlignFields]⟩
      | cons hd tl =>
        rcases hd with ⟨fname, fty⟩
        simp only [stepClosedIn.stepClosedInFields, Bool.and_eq_true] at hcl
        have h1 := ih.1 fty (by simp at hle; omega) hcl.1
        have h2 := ih.2 tl (by simp at hle; omega) hcl.2
        refine ⟨fun bo al => ?_, fun sz al => ?_, fun al => ?_⟩
        · unfold sizeofStructFields stepFastSize.stepFastStructSize
          rw [h1.1, h1.2]; exact h2.1 _ _
        · unfold sizeofUnionFields stepFastSize.stepFastUnionSize
          rw [h1.1, h1.2]; exact h2.2.1 _ _
        · unfold alignofFields stepFastSize.stepFastAlignFields
          rw [h1.2]; exact h2.2.2 _

private theorem tyClosedIn_fast_eq {env small : TypeEnv}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn) :
    ∀ d fl, d ≤ fl →
      ∀ ty, tyClosedIn small d ty = true →
        sizeofAux env fl ty = (fastLayout small d ty).1 ∧
        alignofAux env fl ty = (fastLayout small d ty).2 := by
  intro d
  induction d with
  | zero =>
    intro fl _ ty hcl
    exact (stepFast_eq (env := env) (fl := fl) (recTag := fun _ => false)
      (recLay := fun | .structTy _ => (0, 1) | .unionTy _ => (0, 1) | _ => (0, 1))
      (fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩)).1 ty hcl
  | succ d ihD =>
    intro fl hle ty hcl
    cases fl with
    | zero => omega
    | succ fl' =>
      have ihPrev := ihD fl' (by omega)
      have hSubStep := stepFast_eq (env := env) (fl := fl')
        (recTag := fun
          | .structTy t => tyClosedIn small d (.structTy t)
          | .unionTy t => tyClosedIn small d (.unionTy t)
          | _ => true)
        (recLay := fun
          | .structTy t => fastLayout small d (.structTy t)
          | .unionTy t => fastLayout small d (.unionTy t)
          | _ => (0, 1))
        (fun tag => ⟨fun h => ihPrev (.structTy tag) h, fun h => ihPrev (.unionTy tag) h⟩)
      refine (stepFast_eq (env := env) (fl := fl' + 1) ?_).1 ty hcl
      intro tag
      refine ⟨?_, ?_⟩
      · intro h
        cases hl : small.lookup tag with
        | none => simp only [hl] at h; cases h
        | some defn =>
          simp only [hl] at h
          cases defn with
          | unionDef _ _ => cases h
          | enumDef _ => cases h
          | structDef flds a =>
            unfold sizeofAux alignofAux
            rw [hsub tag _ hl]; simp only [hl]
            exact ⟨(hSubStep.2 flds h).1 0 a, (hSubStep.2 flds h).2.2 a⟩
      · intro h
        cases hl : small.lookup tag with
        | none => simp only [hl] at h; cases h
        | some defn =>
          simp only [hl] at h
          cases defn with
          | structDef _ _ => cases h
          | enumDef _ => cases h
          | unionDef flds a =>
            unfold sizeofAux alignofAux
            rw [hsub tag _ hl]; simp only [hl]
            exact ⟨(hSubStep.2 flds h).2.1 0 a, (hSubStep.2 flds h).2.2 a⟩

theorem sizeofTy_eq_fast {env small : TypeEnv} {d : Nat} {ty : CTy}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn)
    (hd : d ≤ env.length + 1) (hcl : tyClosedIn small d ty = true) :
    sizeofTy env ty = (fastLayout small d ty).1 :=
  (tyClosedIn_fast_eq hsub d (env.length + 1) hd ty hcl).1

theorem alignofTy_eq_fast {env small : TypeEnv} {d : Nat} {ty : CTy}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn)
    (hd : d ≤ env.length + 1) (hcl : tyClosedIn small d ty = true) :
    alignofTy env ty = (fastLayout small d ty).2 :=
  (tyClosedIn_fast_eq hsub d (env.length + 1) hd ty hcl).2

theorem findStructField_eq_fast_small {env small : TypeEnv} {d : Nat} {bo : Nat} {fld : String}
    {flds : List (String × CTy)}
    (hsub : ∀ tag defn, small.lookup tag = some defn → env.lookup tag = some defn)
    (hd1 : d ≤ env.length + 1)
    (hcl : fieldsClosedIn small d flds = true) :
    findStructField env bo fld flds = fastFindStructField small d bo fld flds := by
  induction flds generalizing bo with
  | nil => rfl
  | cons hd tl ih =>
    simp only [fieldsClosedIn, Bool.and_eq_true] at hcl
    have h1 := tyClosedIn_fast_eq hsub d (env.length + 1) hd1 hd.2 hcl.1
    have hsz : sizeofTy env hd.2 = (fastLayout small d hd.2).1 := h1.1
    have hal : alignofTy env hd.2 = (fastLayout small d hd.2).2 := h1.2
    unfold findStructField fastFindStructField
    rw [hsz, hal]
    by_cases heq : (hd.1 == fld) = true
    · simp only [heq, ↓reduceIte]; rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact ih hcl.2

theorem fieldLayout_struct_eq_fast_small {env small : TypeEnv} {d : Nat} {tag fld : String}
    {flds : List (String × CTy)} {a : Nat}
    (hsub : ∀ t defn, small.lookup t = some defn → env.lookup t = some defn)
    (hl : small.lookup tag = some (.structDef flds a))
    (hd1 : d ≤ env.length + 1)
    (hcl : fieldsClosedIn small d flds = true) :
    fieldLayout? env (.structTy tag) fld = fastFindStructField small d 0 fld flds := by
  unfold fieldLayout?; simp only [CTy.unqual, hsub tag _ hl]
  exact findStructField_eq_fast_small hsub hd1 hcl

def scanEnumAux (nextVal : Int) : List (String × Option Int) → String → Option Int
  | [], _ => none
  | (k, v?) :: tl, name =>
    let v := v?.getD nextVal
    if k == name then some v else scanEnumAux (v + 1) tl name

def enumConstAux : TypeEnv → String → Option Int
  | [], _ => none
  | (_, .enumDef items _) :: rest, name =>
    match scanEnumAux 0 items name with
    | some v => some v
    | none => enumConstAux rest name
  | _ :: rest, name => enumConstAux rest name

private theorem enumConst_scan_eq (rest : TypeEnv) (name : String) :
    ∀ (nextVal : Int) (items : List (String × Option Int)),
      enumConst?.scan rest name nextVal items =
        match scanEnumAux nextVal items name with
        | some v => some v
        | none => enumConst? rest name
  | _, [] => by unfold enumConst?.scan scanEnumAux; rfl
  | nextVal, (k, v?) :: tl => by
    unfold enumConst?.scan scanEnumAux
    dsimp only
    by_cases hkn : (k == name) = true
    · simp [hkn]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      exact enumConst_scan_eq rest name (v?.getD nextVal + 1) tl

theorem enumConst_eq_aux : ∀ (tags : TypeEnv) (name : String),
    enumConst? tags name = enumConstAux tags name
  | [], _ => by unfold enumConst? enumConstAux; rfl
  | (_, .structDef _ _) :: rest, name => by
    unfold enumConst? enumConstAux; exact enumConst_eq_aux rest name
  | (_, .unionDef _ _) :: rest, name => by
    unfold enumConst? enumConstAux; exact enumConst_eq_aux rest name
  | (_, .enumDef items _) :: rest, name => by
    unfold enumConst? enumConstAux
    rw [enumConst_scan_eq rest name 0 items, enumConst_eq_aux rest name]

end Nghttp2.Proof.LayoutFast
