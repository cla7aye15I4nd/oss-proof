import SepLogic.PCM.WP
import SepLogic.PCM.DRF

/-!
# Composable Multi-TU & Cross-Library Verification Components (`SepLogic.PCM.Component`)

Layer-2 module-composition algebra over the byte-granular fractional PCM (`SepLogic.PCM`),
adding zero lines to the trusted computing base:

1. **Program Inclusion / Linking Refinement (`ProgExtends` & `TUsCompatible`)**:
   - `ProgExtends pSub pFull`: preorder capturing C99 linking refinement (preserving defined
     functions, prototypes, type tags, enumerators, globals, function-local statics, and
     non-shadowing of identifiers).
   - `ProgExtends.of_tus_append_left` / `ProgExtends.of_tus_append_right` linking
     `progOfTUs (tusA ++ tusB)`, backed by the computable checker `tusCompatible?` and
     its kernel-checked soundness proof `tusCompatible?_sound`.
2. **`PCMSpecTable` Algebra**:
   - `empty`, `singleton`, `union`, `sub`, `diff`, `restrict`, `Compatible`, and the
     corresponding `PCMTableValid` closure laws (`empty`, `union`, `mono`, `diff_elim`),
     plus `pcm_fnValid_of_ext` for external libc handlers.
3. **Composable `PCMComponent` & `GuardedComponent`**:
   - `PCMComponent` (unshifted `n → n`): supports interface hiding (`weakenImports`,
     `restrictExports`, `hideExports`), vertical linking (`linkAcyclic`), N-library
     stack linking (`linkList` / `linkChain`), external closure (`closeWithExt`, `close`),
     and 1-line `adequacy` into `C99.Sem.Safe`.
   - `GuardedComponent` (step-guarded `n → n + 1`): constructed directly from per-function
     `PCMBodyValid` proofs (`ofBodyProofs`, `ofSingleFn`) and supporting horizontal linking
     of **mutually recursive cross-TU components** (`linkMutual`) via step-indexed Löb
     induction, with automatic coercion `GuardedComponent.toComponent`.
4. **Multi-Thread C11 DRF Composition Bridge (`SafeDRF`, `drf_adequacy`, `drf_shared_table_adequacy`)**:
   - Direct bridges from a closed `PCMComponent` to arbitrary-interleaving ISO C11
     `ThreadPool.DRFSafe` (both general cohorts and N-reader shared immutable tables
     with full post-join reclamation).
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic

/-! ## 1. Program Inclusion / Linking Refinement (`ProgExtends`) -/

/-- Linking refinement `ProgExtends pSub pFull`: every function, prototype, type tag,
enumerator, global variable, and function-local static of `pSub` is preserved in `pFull`,
and no prototype or enumerator visible in `pSub` becomes shadowed in `pFull`. -/
structure ProgExtends (pSub pFull : Prog) : Prop where
  fns             : ∀ f fn, pSub.fns f = some fn → pFull.fns f = some fn
  fnProtos        : ∀ f sig, pSub.fnProtos f = some sig → pFull.fnProtos f = some sig
  tags            : ∀ t td, pSub.tags.lookup t = some td → pFull.tags.lookup t = some td
  enumConsts      : ∀ x v, enumConst? pSub.tags x = some v → enumConst? pFull.tags x = some v
  globalEnv       : ∀ x entry, pSub.globalEnv.lookup x = some entry → pFull.globalEnv.lookup x = some entry
  fnStatics       : ∀ f fn, pSub.fns f = some fn → pFull.fnStatics f = pSub.fnStatics f
  fnProtoNoGlobal : ∀ f sig, pSub.fnProtos f = some sig →
      pSub.globalEnv.lookup f = none → pFull.globalEnv.lookup f = none
  fnProtoNoEnum   : ∀ f sig, pSub.fnProtos f = some sig →
      enumConst? pSub.tags f = none → enumConst? pFull.tags f = none
  enumNoGlobal    : ∀ x v, enumConst? pSub.tags x = some v →
      pSub.globalEnv.lookup x = none → pFull.globalEnv.lookup x = none

namespace ProgExtends

theorem refl (p : Prog) : ProgExtends p p where
  fns             := fun _ _ h => h
  fnProtos        := fun _ _ h => h
  tags            := fun _ _ h => h
  enumConsts      := fun _ _ h => h
  globalEnv       := fun _ _ h => h
  fnStatics       := fun _ _ _ => rfl
  fnProtoNoGlobal := fun _ _ _ h => h
  fnProtoNoEnum   := fun _ _ _ h => h
  enumNoGlobal    := fun _ _ _ h => h

theorem trans {p1 p2 p3 : Prog} (h12 : ProgExtends p1 p2) (h23 : ProgExtends p2 p3) :
    ProgExtends p1 p3 where
  fns             := fun f fn h => h23.fns f fn (h12.fns f fn h)
  fnProtos        := fun f sig h => h23.fnProtos f sig (h12.fnProtos f sig h)
  tags            := fun t td h => h23.tags t td (h12.tags t td h)
  enumConsts      := fun x v h => h23.enumConsts x v (h12.enumConsts x v h)
  globalEnv       := fun x e h => h23.globalEnv x e (h12.globalEnv x e h)
  fnStatics       := fun f fn h => (h23.fnStatics f fn (h12.fns f fn h)).trans (h12.fnStatics f fn h)
  fnProtoNoGlobal := fun f sig hp hg =>
    h23.fnProtoNoGlobal f sig (h12.fnProtos f sig hp) (h12.fnProtoNoGlobal f sig hp hg)
  fnProtoNoEnum   := fun f sig hp he =>
    h23.fnProtoNoEnum f sig (h12.fnProtos f sig hp) (h12.fnProtoNoEnum f sig hp he)
  enumNoGlobal    := fun x v he hg =>
    h23.enumNoGlobal x v (h12.enumConsts x v he) (h12.enumNoGlobal x v he hg)

private theorem list_lookup_append {α β : Type _} [BEq α] (k : α) (xs ys : List (α × β)) :
    (xs ++ ys).lookup k = match xs.lookup k with | some v => some v | none => ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.lookup]
    cases (k == hd.1) <;> simp [ih]

/-- Resolving a function identifier `.var f` inside any linked program `pFull` extending `pSub`. -/
theorem stepExprPure_var_fnPtr {pSub pFull : Prog} (hExt : ProgExtends pSub pFull)
    {cfg : PointerConfig} {env : Env} {m : Mem} {mods : ModSet} {fs : List ExprFrame}
    {f : String} {r : CTy} {ps : List CTy} {v : Bool}
    (hEnv : env.lookup f = none)
    (hProto : pSub.fnProtos f = some (r, ps, v))
    (hNoEnum : enumConst? pSub.tags f = none) :
    stepExprPure pFull cfg env m mods (.eval .rval (.var f) fs) =
      some (.ret (.rval (.fnPtr f) (.fnPtr r ps v)) fs, m, mods) := by
  simp only [stepExprPure, hEnv, hExt.fnProtoNoEnum f (r, ps, v) hProto hNoEnum,
    hExt.fnProtos f (r, ps, v) hProto]
  rfl

/-- Calling environment `(localEnv ++ (pFull.fnStatics caller ++ pFull.globalEnv))` does not
shadow a prototype `f` unshadowed in `pSub`. -/
theorem lookup_callEnv_none {pSub pFull : Prog} (hExt : ProgExtends pSub pFull)
    {localEnv : Env} {caller f : String} {fn : FnDef} {sig : FnSig}
    (hLoc : localEnv.lookup f = none)
    (hCaller : pSub.fns caller = some fn)
    (hStat : (pSub.fnStatics caller).lookup f = none)
    (hProto : pSub.fnProtos f = some sig)
    (hGlob : pSub.globalEnv.lookup f = none) :
    (localEnv ++ (pFull.fnStatics caller ++ pFull.globalEnv)).lookup f = none := by
  rw [list_lookup_append, hLoc, list_lookup_append, hExt.fnStatics caller fn hCaller,
    hStat, hExt.fnProtoNoGlobal f sig hProto hGlob]

end ProgExtends

/-! ### Linking Translation Units (`progOfTUs (tusA ++ tusB)`) & Computable Compatibility Checker -/

/-- Function definitions extracted from a list of translation units (matching `progOfTUs`). -/
def tuFnDefs (tus : List TU) : List (String × FnDef) :=
  (tus.flatMap (·.items)).filterMap fun | .fnDef f => some (f.name, f) | _ => none

/-- Non-libc function prototypes extracted from a list of translation units (matching `progOfTUs`). -/
def tuItemProtos (tus : List TU) : List (String × FnSig) :=
  (tus.flatMap (·.items)).filterMap fun
    | .fnDef f => some (f.name, (f.retTy, f.params.map (·.ty), f.variadic))
    | .fnProto _ r n ps v => some (n, (r, ps.map (·.ty), v))
    | _ => none

/-- Tag environment extracted from a list of translation units (matching `progOfTUs`). -/
def tuTags (tus : List TU) : TypeEnv :=
  collectTagEnv (tus.flatMap (·.items))

/-- All enumerator names declared in a `TypeEnv`. -/
def tagEnumNames : TypeEnv → List String
  | [] => []
  | (_, .enumDef items _) :: rest => items.map (·.1) ++ tagEnumNames rest
  | _ :: rest => tagEnumNames rest

/-- Semantic linking compatibility between two translation-unit lists `tusA` and `tusB`:
overlapping definitions, tags, enumerators, and prototypes agree identically, and no
enumerator in one side collides with any function prototype in the other. -/
structure TUsCompatible (tusA tusB : List TU) : Prop where
  noLocalA  : (fnScopes tusA).isNone = true
  noLocalB  : (fnScopes tusB).isNone = true
  noLocalAB : (fnScopes (tusA ++ tusB)).isNone = true
  fnsAgree       : ∀ f fnA fnB, (tuFnDefs tusA).lookup f = some fnA →
      (tuFnDefs tusB).lookup f = some fnB → fnA = fnB
  tagsAgree      : ∀ t tdA tdB, (tuTags tusA).lookup t = some tdA →
      (tuTags tusB).lookup t = some tdB → tdA = tdB
  enumsAgree     : ∀ x vA vB, enumConst? (tuTags tusA) x = some vA →
      enumConst? (tuTags tusB) x = some vB → vA = vB
  protosAgree    : ∀ f sA sB, (tuItemProtos tusA).lookup f = some sA →
      (tuItemProtos tusB ++ stdLibcProtos).lookup f = some sB → sA = sB
  protosRightStd : ∀ f sB sStd, (tuItemProtos tusB).lookup f = some sB →
      stdLibcProtos.lookup f = some sStd → sB = sStd
  noProtoEnumR   : ∀ f s, (tuItemProtos tusA ++ stdLibcProtos).lookup f = some s →
      enumConst? (tuTags tusB) f = none
  noProtoEnumL   : ∀ f s, (tuItemProtos tusB ++ stdLibcProtos).lookup f = some s →
      enumConst? (tuTags tusA) f = none

private theorem enumConst?_scan_append (rest ts2 : TypeEnv) (name : String) :
    ∀ (nextVal : Int) (items : List (String × Option Int)),
      (enumConst? (rest ++ ts2) name =
        match enumConst? rest name with | some v => some v | none => enumConst? ts2 name) →
      enumConst?.scan (rest ++ ts2) name nextVal items =
        match enumConst?.scan rest name nextVal items with
        | some v => some v
        | none => enumConst? ts2 name
  | _, [], hrest => by
    simp only [enumConst?.scan]
    exact hrest
  | nextVal, (k, v?) :: tl, hrest => by
    unfold enumConst?.scan
    by_cases hkn : k == name
    · simp [hkn]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte]
      exact enumConst?_scan_append rest ts2 name (v?.getD nextVal + 1) tl hrest

private theorem enumConst?_append (ts1 ts2 : TypeEnv) (name : String) :
    enumConst? (ts1 ++ ts2) name =
      match enumConst? ts1 name with | some v => some v | none => enumConst? ts2 name := by
  induction ts1 with
  | nil => simp [enumConst?]
  | cons hd tl ih =>
    rcases hd with ⟨t, td⟩
    cases td with
    | structDef _ => simp only [List.cons_append, enumConst?]; exact ih
    | unionDef _ => simp only [List.cons_append, enumConst?]; exact ih
    | enumDef items isU =>
      simp only [List.cons_append, enumConst?]
      exact enumConst?_scan_append tl ts2 name 0 items ih

private theorem enumConst?_scan_mem {rest : TypeEnv} {name : String} {v : Int}
    (ih : enumConst? rest name = some v → name ∈ tagEnumNames rest) :
    ∀ (nextVal : Int) (items : List (String × Option Int)),
      enumConst?.scan rest name nextVal items = some v →
      name ∈ items.map (·.1) ++ tagEnumNames rest
  | _, [], h => by
    simp only [enumConst?.scan] at h
    exact List.mem_append_right _ (ih h)
  | nextVal, (k, v?) :: tl, h => by
    unfold enumConst?.scan at h
    by_cases hkn : k == name
    · have hk : k = name := beq_iff_eq.mp hkn
      subst hk
      exact List.mem_append_left _ List.mem_cons_self
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
      have hm := enumConst?_scan_mem ih (v?.getD nextVal + 1) tl h
      rcases List.mem_append.mp hm with h1 | h2
      · exact List.mem_append_left _ (List.mem_cons_of_mem k h1)
      · exact List.mem_append_right _ h2

private theorem enumConst?_mem_tagEnumNames {tags : TypeEnv} {x : String} {v : Int}
    (h : enumConst? tags x = some v) : x ∈ tagEnumNames tags := by
  induction tags with
  | nil => simp [enumConst?] at h
  | cons hd tl ih =>
    rcases hd with ⟨t, td⟩
    cases td with
    | structDef _ => simp only [enumConst?, tagEnumNames] at h ⊢; exact ih h
    | unionDef _ => simp only [enumConst?, tagEnumNames] at h ⊢; exact ih h
    | enumDef items isU =>
      simp only [enumConst?, tagEnumNames] at h ⊢
      exact enumConst?_scan_mem ih 0 items h

private theorem tuTags_append (tusA tusB : List TU) :
    tuTags (tusA ++ tusB) = tuTags tusA ++ tuTags tusB := by
  simp [tuTags, collectTagEnv, List.flatMap_append, List.filterMap_append]

private theorem tuFnDefs_append (tusA tusB : List TU) :
    tuFnDefs (tusA ++ tusB) = tuFnDefs tusA ++ tuFnDefs tusB := by
  simp [tuFnDefs, List.flatMap_append, List.filterMap_append]

private theorem tuItemProtos_append (tusA tusB : List TU) :
    tuItemProtos (tusA ++ tusB) = tuItemProtos tusA ++ tuItemProtos tusB := by
  simp [tuItemProtos, List.flatMap_append, List.filterMap_append]

private def flatProgOfTUs (tus : List TU) : Prog :=
  { tags := tuTags tus, globals := tus.flatMap (tuOwnGlobals ·.items),
    fns := (List.lookup · (tuFnDefs tus)), fnProtos := (List.lookup · (tuItemProtos tus ++ stdLibcProtos)),
    fnStatics := fun _ => [] }

private theorem flatProgOfTUs_tags (tus : List TU) : (flatProgOfTUs tus).tags = tuTags tus := rfl
private theorem flatProgOfTUs_fns (tus : List TU) (f : String) :
    (flatProgOfTUs tus).fns f = (tuFnDefs tus).lookup f := rfl
private theorem flatProgOfTUs_fnProtos (tus : List TU) (f : String) :
    (flatProgOfTUs tus).fnProtos f = (tuItemProtos tus ++ stdLibcProtos).lookup f := rfl

/-- Left linking refinement: `flatProgOfTUs tusA` extends to `flatProgOfTUs (tusA ++ tusB)`. -/
private theorem ProgExtends.of_flat_append_left {tusA tusB : List TU} (hc : TUsCompatible tusA tusB) :
    ProgExtends (flatProgOfTUs tusA) (flatProgOfTUs (tusA ++ tusB)) where
  fns f fn h := by
    rw [flatProgOfTUs_fns, tuFnDefs_append, ProgExtends.list_lookup_append]
    rw [flatProgOfTUs_fns] at h; simp [h]
  fnProtos f sig h := by
    rw [flatProgOfTUs_fnProtos, tuItemProtos_append, List.append_assoc, ProgExtends.list_lookup_append]
    rw [flatProgOfTUs_fnProtos, ProgExtends.list_lookup_append] at h
    cases hA : (tuItemProtos tusA).lookup f with
    | some sA => simp only [hA] at h; exact h
    | none =>
      simp only [hA] at h
      rw [ProgExtends.list_lookup_append]
      cases hB : (tuItemProtos tusB).lookup f with
      | none => exact h
      | some sB => exact congrArg some (hc.protosRightStd f sB sig hB h)
  tags t td h := by
    rw [flatProgOfTUs_tags, tuTags_append, ProgExtends.list_lookup_append]
    rw [flatProgOfTUs_tags] at h; simp [h]
  enumConsts x v h := by
    rw [flatProgOfTUs_tags, tuTags_append, enumConst?_append]
    rw [flatProgOfTUs_tags] at h; simp [h]
  globalEnv _ _ h := h
  fnStatics _ _ _ := rfl
  fnProtoNoGlobal _ _ _ h := h
  fnProtoNoEnum f sig hp hne := by
    rw [flatProgOfTUs_tags, tuTags_append, enumConst?_append]
    rw [flatProgOfTUs_tags] at hne; rw [flatProgOfTUs_fnProtos] at hp
    simp [hne, hc.noProtoEnumR f sig hp]
  enumNoGlobal _ _ _ h := h

/-- Right linking refinement: `flatProgOfTUs tusB` extends to `flatProgOfTUs (tusA ++ tusB)`. -/
private theorem ProgExtends.of_flat_append_right {tusA tusB : List TU} (hc : TUsCompatible tusA tusB) :
    ProgExtends (flatProgOfTUs tusB) (flatProgOfTUs (tusA ++ tusB)) where
  fns f fn h := by
    rw [flatProgOfTUs_fns, tuFnDefs_append, ProgExtends.list_lookup_append]
    rw [flatProgOfTUs_fns] at h
    cases hA : (tuFnDefs tusA).lookup f with
    | none => exact h
    | some fnA => exact congrArg some (hc.fnsAgree f fnA fn hA h)
  fnProtos f sig h := by
    rw [flatProgOfTUs_fnProtos, tuItemProtos_append, List.append_assoc, ProgExtends.list_lookup_append]
    rw [flatProgOfTUs_fnProtos] at h
    cases hA : (tuItemProtos tusA).lookup f with
    | none => exact h
    | some sA => exact congrArg some (hc.protosAgree f sA sig hA h)
  tags t td h := by
    rw [flatProgOfTUs_tags, tuTags_append, ProgExtends.list_lookup_append]
    rw [flatProgOfTUs_tags] at h
    cases hA : (tuTags tusA).lookup t with
    | none => exact h
    | some tdA => exact congrArg some (hc.tagsAgree t tdA td hA h)
  enumConsts x v h := by
    rw [flatProgOfTUs_tags, tuTags_append, enumConst?_append]
    rw [flatProgOfTUs_tags] at h
    cases hA : enumConst? (tuTags tusA) x with
    | none => exact h
    | some vA => exact congrArg some (hc.enumsAgree x vA v hA h)
  globalEnv _ _ h := h
  fnStatics _ _ _ := rfl
  fnProtoNoGlobal _ _ _ h := h
  fnProtoNoEnum f sig hp hne := by
    rw [flatProgOfTUs_tags, tuTags_append, enumConst?_append]
    rw [flatProgOfTUs_tags] at hne; rw [flatProgOfTUs_fnProtos] at hp
    simp [hc.noProtoEnumL f sig hp, hne]
  enumNoGlobal _ _ _ h := h

/-- Component refinement uses the same function identities on each side and after linking. -/
theorem ProgExtends.of_tus_append_left {tusA tusB : List TU} (hc : TUsCompatible tusA tusB) :
    ProgExtends (progOfTUs tusA) (progOfTUs (tusA ++ tusB)) := by
  simpa [progOfTUs, progOfScopedTUs, flatProgOfTUs, tuTags, tuFnDefs, tuItemProtos, linkTUs, Option.isNone_iff_eq_none.mp hc.noLocalA, Option.isNone_iff_eq_none.mp hc.noLocalAB] using ProgExtends.of_flat_append_left hc

theorem ProgExtends.of_tus_append_right {tusA tusB : List TU} (hc : TUsCompatible tusA tusB) :
    ProgExtends (progOfTUs tusB) (progOfTUs (tusA ++ tusB)) := by
  simpa [progOfTUs, progOfScopedTUs, flatProgOfTUs, tuTags, tuFnDefs, tuItemProtos, linkTUs, Option.isNone_iff_eq_none.mp hc.noLocalB, Option.isNone_iff_eq_none.mp hc.noLocalAB] using ProgExtends.of_flat_append_right hc

/-! ### Computable `tusCompatible?` Checker with Soundness Proof -/

mutual
/-- Sound structural equality checker for `CTy`. -/
def ctyEq? : CTy → CTy → Bool
  | .void, .void => true
  | .int k1, .int k2 => k1 == k2
  | .const_ t1, .const_ t2 => ctyEq? t1 t2
  | .ptr t1, .ptr t2 => ctyEq? t1 t2
  | .array e1 n1, .array e2 n2 => ctyEq? e1 e2 && n1 == n2
  | .structTy s1, .structTy s2 => s1 == s2
  | .unionTy s1, .unionTy s2 => s1 == s2
  | .anonStruct f1, .anonStruct f2 => fieldListEq? f1 f2
  | .anonUnion f1, .anonUnion f2 => fieldListEq? f1 f2
  | .enumTy s1 u1, .enumTy s2 u2 => s1 == s2 && u1 == u2
  | .fnPtr r1 p1 v1, .fnPtr r2 p2 v2 => ctyEq? r1 r2 && ctyListEq? p1 p2 && v1 == v2
  | .vaList, .vaList => true
  | .typedef n1 t1, .typedef n2 t2 => n1 == n2 && ctyEq? t1 t2
  | .bitField b1 w1 s1, .bitField b2 w2 s2 => ctyEq? b1 b2 && w1 == w2 && s1 == s2
  | _, _ => false

def ctyListEq? : List CTy → List CTy → Bool
  | [], [] => true
  | x :: xs, y :: ys => ctyEq? x y && ctyListEq? xs ys
  | _, _ => false

def fieldListEq? : List (String × CTy) → List (String × CTy) → Bool
  | [], [] => true
  | (n1, t1) :: xs, (n2, t2) :: ys => n1 == n2 && ctyEq? t1 t2 && fieldListEq? xs ys
  | _, _ => false
end

mutual
private theorem ctyEq?_sound : ∀ (t1 t2 : CTy), ctyEq? t1 t2 = true → t1 = t2
  | .void, .void, _ => rfl
  | .int k1, .int k2, h => congrArg CTy.int (beq_iff_eq.mp h)
  | .const_ t1, .const_ t2, h => congrArg CTy.const_ (ctyEq?_sound t1 t2 h)
  | .ptr t1, .ptr t2, h => congrArg CTy.ptr (ctyEq?_sound t1 t2 h)
  | .array e1 n1, .array e2 n2, h => by
    simp only [ctyEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [ctyEq?_sound e1 e2 h.1, h.2]
  | .structTy s1, .structTy s2, h => congrArg CTy.structTy (beq_iff_eq.mp h)
  | .unionTy s1, .unionTy s2, h => congrArg CTy.unionTy (beq_iff_eq.mp h)
  | .anonStruct f1, .anonStruct f2, h => congrArg CTy.anonStruct (fieldListEq?_sound f1 f2 h)
  | .anonUnion f1, .anonUnion f2, h => congrArg CTy.anonUnion (fieldListEq?_sound f1 f2 h)
  | .enumTy s1 u1, .enumTy s2 u2, h => by
    simp only [ctyEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .fnPtr r1 p1 v1, .fnPtr r2 p2 v2, h => by
    simp only [ctyEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [ctyEq?_sound r1 r2 h.1.1, ctyListEq?_sound p1 p2 h.1.2, h.2]
  | .vaList, .vaList, _ => rfl
  | .typedef n1 t1, .typedef n2 t2, h => by
    simp only [ctyEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, ctyEq?_sound t1 t2 h.2]
  | .bitField b1 w1 s1, .bitField b2 w2 s2, h => by
    simp only [ctyEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [ctyEq?_sound b1 b2 h.1.1, h.1.2, h.2]

private theorem ctyListEq?_sound : ∀ (xs ys : List CTy), ctyListEq? xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [ctyListEq?, Bool.and_eq_true] at h
    rw [ctyEq?_sound x y h.1, ctyListEq?_sound xs ys h.2]

private theorem fieldListEq?_sound :
    ∀ (xs ys : List (String × CTy)), fieldListEq? xs ys = true → xs = ys
  | [], [], _ => rfl
  | (n1, t1) :: xs, (n2, t2) :: ys, h => by
    simp only [fieldListEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, ctyEq?_sound t1 t2 h.1.2, fieldListEq?_sound xs ys h.2]
end

/-- Sound equality checker for `FnSig`. -/
def fnSigEq? (s1 s2 : FnSig) : Bool :=
  ctyEq? s1.1 s2.1 && ctyListEq? s1.2.1 s2.2.1 && s1.2.2 == s2.2.2

private theorem fnSigEq?_sound {s1 s2 : FnSig} (h : fnSigEq? s1 s2 = true) : s1 = s2 := by
  rcases s1 with ⟨r1, p1, v1⟩; rcases s2 with ⟨r2, p2, v2⟩
  simp only [fnSigEq?, Bool.and_eq_true, beq_iff_eq] at h
  rw [ctyEq?_sound r1 r2 h.1.1, ctyListEq?_sound p1 p2 h.1.2, h.2]

/-- Sound equality checker for `TagDef`. -/
def tagDefEq? : TagDef → TagDef → Bool
  | .structDef f1, .structDef f2 => fieldListEq? f1 f2
  | .unionDef f1, .unionDef f2 => fieldListEq? f1 f2
  | .enumDef i1 u1, .enumDef i2 u2 => i1 == i2 && u1 == u2
  | _, _ => false

private theorem tagDefEq?_sound : ∀ {d1 d2 : TagDef}, tagDefEq? d1 d2 = true → d1 = d2
  | .structDef _, .structDef _, h => congrArg TagDef.structDef (fieldListEq?_sound _ _ h)
  | .unionDef _, .unionDef _, h => congrArg TagDef.unionDef (fieldListEq?_sound _ _ h)
  | .enumDef _ _, .enumDef _ _, h => by
    simp only [tagDefEq?, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

/-- Computable compatibility checker for linking `tusA ++ tusB` via `progOfTUs`:
checks ODR disjointness of function definitions, agreement on shared tags/enumerators/
prototypes, and absence of prototype-vs-enumerator name collisions. -/
def tusCompatible? (tusA tusB : List TU) : Bool :=
  let fnsA := tuFnDefs tusA
  let fnsB := tuFnDefs tusB
  let tagsA := tuTags tusA
  let tagsB := tuTags tusB
  let protosA := tuItemProtos tusA
  let protosB := tuItemProtos tusB
  let allProtosA := protosA ++ stdLibcProtos
  let allProtosB := protosB ++ stdLibcProtos
  (fnsA.all fun (f, _) => (fnsB.lookup f).isNone) &&
  (tagsA.all fun (t, tdA) =>
    match tagsB.lookup t with | none => true | some tdB => tagDefEq? tdA tdB) &&
  ((tagEnumNames tagsA).all fun x =>
    match enumConst? tagsA x, enumConst? tagsB x with
    | some vA, some vB => vA == vB | _, _ => true) &&
  (protosA.all fun (f, sA) =>
    match allProtosB.lookup f with | none => true | some sB => fnSigEq? sA sB) &&
  (protosB.all fun (f, sB) =>
    match stdLibcProtos.lookup f with | none => true | some sStd => fnSigEq? sB sStd) &&
  ((tagEnumNames tagsB).all fun x => (allProtosA.lookup x).isNone) &&
  ((tagEnumNames tagsA).all fun x => (allProtosB.lookup x).isNone) &&
  ((fnScopes tusA).isNone && (fnScopes tusB).isNone &&
    (fnScopes (tusA ++ tusB)).isNone)

private theorem list_lookup_mem {β : Type _} {xs : List (String × β)} {k : String} {v : β}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    split at h
    · next heq =>
      injection h with hv
      have hk : k = hd.1 := beq_iff_eq.mp heq
      rcases hd with ⟨k', v'⟩
      subst hk; subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd (ih h)

/-- Kernel-checked soundness of `tusCompatible?` (`by decide` discharges `TUsCompatible`). -/
theorem tusCompatible?_sound {tusA tusB : List TU} (h : tusCompatible? tusA tusB = true) :
    TUsCompatible tusA tusB := by
  unfold tusCompatible? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hFns, hTags⟩, hEnums⟩, hProtos⟩, hStd⟩, hNoER⟩, hNoEL⟩, ⟨hA, hB⟩, hAB⟩
  refine ⟨hA, hB, hAB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f fnA fnB hA hB
    have hnone := hFns (f, fnA) (list_lookup_mem hA)
    simp [hB] at hnone
  · intro t tdA tdB hA hB
    have hEq := hTags (t, tdA) (list_lookup_mem hA)
    simp only [hB] at hEq
    exact tagDefEq?_sound hEq
  · intro x vA vB hA hB
    have hEq := hEnums x (enumConst?_mem_tagEnumNames hA)
    simp only [hA, hB, beq_iff_eq] at hEq
    exact hEq
  · intro f sA sB hA hB
    have hEq := hProtos (f, sA) (list_lookup_mem hA)
    simp only [hB] at hEq
    exact fnSigEq?_sound hEq
  · intro f sB sStd hB hS
    have hEq := hStd (f, sB) (list_lookup_mem hB)
    simp only [hS] at hEq
    exact fnSigEq?_sound hEq
  · intro f s hP
    cases hE : enumConst? (tuTags tusB) f with
    | none => rfl
    | some v =>
      have hnone := hNoER f (enumConst?_mem_tagEnumNames hE)
      simp [hP] at hnone
  · intro f s hP
    cases hE : enumConst? (tuTags tusA) f with
    | none => rfl
    | some v =>
      have hnone := hNoEL f (enumConst?_mem_tagEnumNames hE)
      simp [hP] at hnone

/-! ## 2. `PCMSpecTable` Algebra & `PCMTableValid` Laws -/

namespace PCMSpecTable

/-- Empty specification table. -/
def empty : PCMSpecTable := fun _ => none

/-- Singleton specification table binding symbol `f` to specification `S`. -/
def singleton (f : String) (S : PCMFnSpec) : PCMSpecTable :=
  fun g => if g == f then some S else none

/-- Left-biased union of specification tables. -/
def union (Γ1 Γ2 : PCMSpecTable) : PCMSpecTable :=
  fun f => match Γ1 f with | some s => some s | none => Γ2 f

/-- Pointwise inclusion `Γ1 ⊆ Γ2`. -/
def sub (Γ1 Γ2 : PCMSpecTable) : Prop :=
  ∀ f S, Γ1 f = some S → Γ2 f = some S

/-- Hide/subtract all symbols present in `hide` from `Γ`. -/
def diff (Γ hide : PCMSpecTable) : PCMSpecTable :=
  fun f => if (hide f).isSome then none else Γ f

/-- Restrict `Γ` to symbols satisfying predicate `keep`. -/
def restrict (Γ : PCMSpecTable) (keep : String → Bool) : PCMSpecTable :=
  fun f => if keep f then Γ f else none

/-- Two specification tables are compatible if they assign identical specs on shared symbols. -/
def Compatible (Γ1 Γ2 : PCMSpecTable) : Prop :=
  ∀ f S1 S2, Γ1 f = some S1 → Γ2 f = some S2 → S1 = S2

theorem sub.refl (Γ : PCMSpecTable) : Γ.sub Γ := fun _ _ h => h

theorem sub.trans {Γ1 Γ2 Γ3 : PCMSpecTable} (h12 : Γ1.sub Γ2) (h23 : Γ2.sub Γ3) :
    Γ1.sub Γ3 := fun f S h => h23 f S (h12 f S h)

theorem sub.empty_left (Γ : PCMSpecTable) : PCMSpecTable.empty.sub Γ :=
  fun _ _ h => by cases h

theorem sub.union_left (Γ1 Γ2 : PCMSpecTable) : Γ1.sub (Γ1.union Γ2) := by
  intro f S h; simp [union, h]

theorem sub.union_right {Γ1 Γ2 : PCMSpecTable} (hc : Compatible Γ1 Γ2) :
    Γ2.sub (Γ1.union Γ2) := by
  intro f S h2
  simp only [union]
  cases h1 : Γ1 f with
  | none => exact h2
  | some S1 => exact congrArg some (hc f S1 S h1 h2)

theorem sub.union_elim {Γ1 Γ2 Δ : PCMSpecTable} (h1 : Γ1.sub Δ) (h2 : Γ2.sub Δ) :
    (Γ1.union Γ2).sub Δ := by
  intro f S h
  simp only [union] at h
  cases hΓ1 : Γ1 f with
  | some S1 =>
    simp only [hΓ1, Option.some.injEq] at h; subst h
    exact h1 f S1 hΓ1
  | none =>
    simp only [hΓ1] at h
    exact h2 f S h

theorem sub.diff_self (Γ hide : PCMSpecTable) : (Γ.diff hide).sub Γ := by
  intro f S h
  simp only [diff] at h
  split at h
  · cases h
  · exact h

theorem sub.diff_mono {Γ1 Γ2 hide : PCMSpecTable} (h : Γ1.sub Γ2) :
    (Γ1.diff hide).sub (Γ2.diff hide) := by
  intro f S hf
  simp only [diff] at hf ⊢
  split at hf
  · cases hf
  · next hn => simp only [hn]; exact h f S hf

theorem sub.diff_empty_of_sub {Γ hide : PCMSpecTable} (h : Γ.sub hide) :
    (Γ.diff hide).sub .empty := by
  intro f S hf
  simp only [diff] at hf
  split at hf
  · cases hf
  · next hn =>
    have hH := h f S hf
    simp [hH] at hn

theorem sub.restrict_self (Γ : PCMSpecTable) (keep : String → Bool) :
    (Γ.restrict keep).sub Γ := by
  intro f S h
  simp only [restrict] at h
  split at h
  · exact h
  · cases h

theorem Compatible.refl (Γ : PCMSpecTable) : Compatible Γ Γ := by
  intro f S1 S2 h1 h2; rw [h1, Option.some.injEq] at h2; exact h2

theorem Compatible.symm {Γ1 Γ2 : PCMSpecTable} (h : Compatible Γ1 Γ2) : Compatible Γ2 Γ1 :=
  fun f S1 S2 h1 h2 => (h f S2 S1 h2 h1).symm

theorem Compatible.empty_left (Γ : PCMSpecTable) : Compatible .empty Γ :=
  fun _ _ _ h => by cases h

theorem Compatible.empty_right (Γ : PCMSpecTable) : Compatible Γ .empty :=
  fun _ _ _ _ h => by cases h

theorem Compatible.of_disjoint {Γ1 Γ2 : PCMSpecTable}
    (hd : ∀ f, (Γ1 f).isSome → (Γ2 f).isSome → False) : Compatible Γ1 Γ2 :=
  fun f _ _ h1 h2 => False.elim (hd f (by simp [h1]) (by simp [h2]))

theorem Compatible.sub_left {Γ1 Γ1' Γ2 : PCMSpecTable}
    (hs : Γ1.sub Γ1') (hc : Compatible Γ1' Γ2) : Compatible Γ1 Γ2 :=
  fun f S1 S2 h1 h2 => hc f S1 S2 (hs f S1 h1) h2

theorem Compatible.sub_right {Γ1 Γ2 Γ2' : PCMSpecTable}
    (hs : Γ2.sub Γ2') (hc : Compatible Γ1 Γ2') : Compatible Γ1 Γ2 :=
  fun f S1 S2 h1 h2 => hc f S1 S2 h1 (hs f S2 h2)

theorem Compatible.diff_left {Γ1 Γ2 H : PCMSpecTable} (hc : Compatible Γ1 Γ2) :
    Compatible (Γ1.diff H) Γ2 :=
  hc.sub_left (sub.diff_self Γ1 H)

theorem Compatible.diff_right {Γ1 Γ2 H : PCMSpecTable} (hc : Compatible Γ1 Γ2) :
    Compatible Γ1 (Γ2.diff H) :=
  hc.sub_right (sub.diff_self Γ2 H)

theorem Compatible.union_left {Γ1 Γ2 Γ3 : PCMSpecTable}
    (h13 : Compatible Γ1 Γ3) (h23 : Compatible Γ2 Γ3) : Compatible (Γ1.union Γ2) Γ3 := by
  intro f S1 S3 hu h3
  simp only [union] at hu
  cases h1 : Γ1 f with
  | some S =>
    simp only [h1, Option.some.injEq] at hu; subst hu
    exact h13 f S S3 h1 h3
  | none =>
    simp only [h1] at hu
    exact h23 f S1 S3 hu h3

theorem Compatible.union_right {Γ1 Γ2 Γ3 : PCMSpecTable}
    (h12 : Compatible Γ1 Γ2) (h13 : Compatible Γ1 Γ3) : Compatible Γ1 (Γ2.union Γ3) :=
  (Compatible.union_left h12.symm h13.symm).symm

end PCMSpecTable

section TableValidLaws
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}

theorem PCMTableValid.zero (Γ : PCMSpecTable) : PCMTableValid prog cfg ext Γ 0 :=
  fun f S _ => PCMFnValid.zero f S

theorem PCMTableValid.empty (n : Nat) : PCMTableValid prog cfg ext .empty n :=
  fun _ _ h => by cases h

theorem PCMTableValid.singleton {n : Nat} {f : String} {S : PCMFnSpec}
    (hv : PCMFnValid prog cfg ext n f S) :
    PCMTableValid prog cfg ext (.singleton f S) n := by
  intro g S' h
  simp only [PCMSpecTable.singleton] at h
  split at h
  · next heq =>
    have hgf : g = f := beq_iff_eq.mp heq
    subst hgf
    injection h with hS; subst hS
    exact hv
  · cases h

theorem PCMTableValid.mono {Γ1 Γ2 : PCMSpecTable} {n : Nat}
    (hsub : Γ1.sub Γ2) (h2 : PCMTableValid prog cfg ext Γ2 n) :
    PCMTableValid prog cfg ext Γ1 n :=
  fun f S h => h2 f S (hsub f S h)

theorem PCMTableValid.union {Γ1 Γ2 : PCMSpecTable} {n : Nat}
    (h1 : PCMTableValid prog cfg ext Γ1 n) (h2 : PCMTableValid prog cfg ext Γ2 n) :
    PCMTableValid prog cfg ext (Γ1.union Γ2) n := by
  intro f S hu
  simp only [PCMSpecTable.union] at hu
  cases hΓ1 : Γ1 f with
  | some S1 =>
    simp only [hΓ1, Option.some.injEq] at hu; subst hu
    exact h1 f S1 hΓ1
  | none =>
    simp only [hΓ1] at hu
    exact h2 f S hu

theorem PCMTableValid.diff_elim {Γ H : PCMSpecTable} {n : Nat}
    (hc : PCMSpecTable.Compatible Γ H)
    (hDiff : PCMTableValid prog cfg ext (Γ.diff H) n)
    (hH : PCMTableValid prog cfg ext H n) :
    PCMTableValid prog cfg ext Γ n := by
  intro f S hΓ
  cases hHf : H f with
  | none =>
    exact hDiff f S (by simp [PCMSpecTable.diff, hHf, hΓ])
  | some S' =>
    have hEq := hc f S S' hΓ hHf
    subst hEq
    exact hH f S hHf

/-- Lift an external-libc `ExtHandler` soundness proof into `∀ n, PCMFnValid prog cfg ext n sym S`. -/
theorem pcm_fnValid_of_ext {sym : String} {S : PCMFnSpec}
    (hnfn : prog.fns sym = none)
    (hext : ∀ (args : List Val) (g : S.ghost) (F : Heaplet) (m : Mem) (os : OSState)
      (out : ExtOutcome),
      PCMSt m (S.pre g args) F → S.preOS g args os → ext sym args m os out →
      ∃ rv m' os', out = .ok rv m' os' ∧ PCMSt m' (S.post g args rv) F ∧ S.postOS g args os rv os') :
    ∀ n, PCMFnValid prog cfg ext n sym S := by
  intro n j _ s fnTy argVals fs ctx env blks m os k args g F Φ hd hsig hco hpre hpreOS hk
  have hnub : ¬ s.isUB := by
    cases s with
    | ub => cases hd
    | returned _ _ _ => cases hd
    | running _ _ _ _ _ _ => exact Bool.false_ne_true
  have hnret : ∀ v m' os', s ≠ .returned v m' os' := by
    intro v m' os' heq; subst heq; cases hd
  refine WP.of_step hnub (fun v m' os' heq => False.elim (hnret v m' os' heq)) ?_
  intro s' hstep
  cases hstep with
  | call_ext hd' _ hsig' hco' hout =>
    rw [hd] at hd'; cases hd'
    rw [hsig] at hsig'; cases hsig'
    rw [hco] at hco'; cases hco'
    obtain ⟨rv, m', os', rfl, hq, hqOS⟩ := hext args g F m os _ hpre hpreOS hout
    exact hk rv m' os' hq hqOS
  | call_ext_ub hd' _ hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad ⟨S.retTy, S.paramTys, S.variadic, args, hsig, hco⟩)
  | call_internal hd' hfn | call_internal_ub hd' hfn =>
    rw [hd] at hd'; cases hd'; rw [hnfn] at hfn; cases hfn
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

end TableValidLaws

/-! ## 3. Composable `PCMComponent` & `GuardedComponent` -/

/-- A verified, relocatable C99 library/TU component with unshifted (`n → n`) assumption-guarantee
validity across every linked super-program `pFull` extending `prog`. -/
structure PCMComponent (cfg : PointerConfig) (ext : ExtHandler) where
  prog      : Prog
  imports   : PCMSpecTable
  exports   : PCMSpecTable
  stepValid : ∀ (pFull : Prog), ProgExtends prog pFull →
    ∀ n, PCMTableValid pFull cfg ext imports n → PCMTableValid pFull cfg ext exports n

/-- A step-guarded (`n → n + 1`) verified C99 component whose exported symbols are backed by
internal C function bodies. Supports horizontal linking of **mutually recursive cross-TU
components** (`linkMutual`) via step-indexed Löb induction. -/
structure GuardedComponent (cfg : PointerConfig) (ext : ExtHandler) where
  prog         : Prog
  imports      : PCMSpecTable
  exports      : PCMSpecTable
  guardedValid : ∀ (pFull : Prog), ProgExtends prog pFull →
    ∀ n, PCMTableValid pFull cfg ext imports n → PCMTableValid pFull cfg ext exports (n + 1)

namespace GuardedComponent

/-- Every `GuardedComponent` automatically lowers to a `PCMComponent` via step-index monotonicity. -/
def toComponent {cfg : PointerConfig} {ext : ExtHandler}
    (G : GuardedComponent cfg ext) : PCMComponent cfg ext where
  prog := G.prog
  imports := G.imports
  exports := G.exports
  stepValid := fun pFull hExt n hImp => (G.guardedValid pFull hExt n hImp).le (Nat.le_succ n)

instance (cfg : PointerConfig) (ext : ExtHandler) :
    Coe (GuardedComponent cfg ext) (PCMComponent cfg ext) :=
  ⟨GuardedComponent.toComponent⟩

/-- Construct a `GuardedComponent` directly from per-function `PCMBodyValid` proofs
(closing arbitrary direct and intra-TU mutual recursion automatically via Löb induction). -/
def ofBodyProofs {cfg : PointerConfig} {ext : ExtHandler}
    (prog : Prog) (imports exports : PCMSpecTable)
    (hbodies : ∀ f S, exports f = some S →
      ∃ fn, prog.fns f = some fn ∧ PCMFnDefOK fn S ∧
        ∀ pFull, ProgExtends prog pFull →
          ∀ n, PCMTableValid pFull cfg ext imports n →
            PCMTableValid pFull cfg ext exports n →
            PCMBodyValid pFull cfg ext n f fn S) :
    GuardedComponent cfg ext where
  prog := prog
  imports := imports
  exports := exports
  guardedValid := by
    intro pFull hExt n hImp
    have hStep : ∀ k, PCMTableValid pFull cfg ext imports k →
        PCMTableValid pFull cfg ext exports k →
        PCMTableValid pFull cfg ext exports (k + 1) := by
      intro k hIk hEk f S hExpF
      obtain ⟨fn, hfn, hok, hbody⟩ := hbodies f S hExpF
      exact pcm_fnValid_succ_of_body (hExt.fns f fn hfn) hok
        (fun i hi => hbody pFull hExt i (hIk.le hi) (hEk.le hi))
    induction n with
    | zero => exact hStep 0 hImp (PCMTableValid.zero _)
    | succ k ih =>
      exact hStep (k + 1) hImp (ih (hImp.le (Nat.le_succ k)))

/-- Convenience constructor for a single-function `GuardedComponent`. -/
def ofSingleFn {cfg : PointerConfig} {ext : ExtHandler}
    (prog : Prog) (imports : PCMSpecTable) (f : String) (fn : FnDef) (S : PCMFnSpec)
    (hfn : prog.fns f = some fn) (hok : PCMFnDefOK fn S)
    (hbody : ∀ pFull, ProgExtends prog pFull →
      ∀ n, PCMTableValid pFull cfg ext imports n →
        PCMFnValid pFull cfg ext n f S →
        PCMBodyValid pFull cfg ext n f fn S) :
    GuardedComponent cfg ext :=
  ofBodyProofs prog imports (.singleton f S) fun g S' h => by
    simp only [PCMSpecTable.singleton] at h
    split at h
    · next heq =>
      have hgf : g = f := beq_iff_eq.mp heq
      subst g
      injection h with hS; subst hS
      exact ⟨fn, hfn, hok, fun pFull hExt n hImp hExp =>
        hbody pFull hExt n hImp (hExp f S (by simp [PCMSpecTable.singleton]))⟩
    · cases h

def weakenImports {cfg : PointerConfig} {ext : ExtHandler}
    (G : GuardedComponent cfg ext) {imports' : PCMSpecTable} (hSub : G.imports.sub imports') :
    GuardedComponent cfg ext where
  prog := G.prog
  imports := imports'
  exports := G.exports
  guardedValid := fun pFull hExt n hImp => G.guardedValid pFull hExt n (hImp.mono hSub)

def restrictExports {cfg : PointerConfig} {ext : ExtHandler}
    (G : GuardedComponent cfg ext) {exports' : PCMSpecTable} (hSub : exports'.sub G.exports) :
    GuardedComponent cfg ext where
  prog := G.prog
  imports := G.imports
  exports := exports'
  guardedValid := fun pFull hExt n hImp => (G.guardedValid pFull hExt n hImp).mono hSub

def hideExports {cfg : PointerConfig} {ext : ExtHandler}
    (G : GuardedComponent cfg ext) (hide : PCMSpecTable) : GuardedComponent cfg ext :=
  G.restrictExports (PCMSpecTable.sub.diff_self G.exports hide)

/-- **Horizontal Mutual Linking (`linkMutual`)**: composes two mutually recursive components
`A` and `B` (where `A` calls `B.exports` AND `B` calls `A.exports`) via step-indexed Löb
induction (`Nat.rec`), dropping ALL internally resolved symbols from `imports` and returning
a `GuardedComponent` (supporting arbitrary nested multi-TU mutual cycles). -/
def linkMutual {cfg : PointerConfig} {ext : ExtHandler}
    (A B : GuardedComponent cfg ext)
    (pAB : Prog) (hExtA : ProgExtends A.prog pAB) (hExtB : ProgExtends B.prog pAB)
    (hCompatImp : PCMSpecTable.Compatible A.imports B.imports)
    (hCompatImpExp : PCMSpecTable.Compatible (A.imports.union B.imports) (A.exports.union B.exports)) :
    GuardedComponent cfg ext where
  prog := pAB
  imports := (A.imports.union B.imports).diff (A.exports.union B.exports)
  exports := A.exports.union B.exports
  guardedValid := by
    intro pFull hExt n hImp
    have hgo : ∀ k, k ≤ n → PCMTableValid pFull cfg ext (A.exports.union B.exports) (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hImpAB0 : PCMTableValid pFull cfg ext (A.imports.union B.imports) 0 :=
          PCMTableValid.zero _
        have hExpA1 := A.guardedValid pFull (hExtA.trans hExt) 0
          (hImpAB0.mono (PCMSpecTable.sub.union_left _ _))
        have hExpB1 := B.guardedValid pFull (hExtB.trans hExt) 0
          (hImpAB0.mono (PCMSpecTable.sub.union_right hCompatImp))
        exact PCMTableValid.union hExpA1 hExpB1
      | succ j ih =>
        intro hjle
        have hExpJ1 : PCMTableValid pFull cfg ext (A.exports.union B.exports) (j + 1) :=
          ih (Nat.le_of_succ_le hjle)
        have hImpJ1 : PCMTableValid pFull cfg ext
            ((A.imports.union B.imports).diff (A.exports.union B.exports)) (j + 1) :=
          hImp.le hjle
        have hImpAB : PCMTableValid pFull cfg ext (A.imports.union B.imports) (j + 1) :=
          PCMTableValid.diff_elim hCompatImpExp hImpJ1 hExpJ1
        have hExpA := A.guardedValid pFull (hExtA.trans hExt) (j + 1)
          (hImpAB.mono (PCMSpecTable.sub.union_left _ _))
        have hExpB := B.guardedValid pFull (hExtB.trans hExt) (j + 1)
          (hImpAB.mono (PCMSpecTable.sub.union_right hCompatImp))
        exact PCMTableValid.union hExpA hExpB
    exact hgo n (Nat.le_refl n)

theorem closeWithExt {cfg : PointerConfig} {ext : ExtHandler}
    (G : GuardedComponent cfg ext) {pFull : Prog} (hExt : ProgExtends G.prog pFull)
    {extSpecs : PCMSpecTable} (hSub : G.imports.sub extSpecs)
    (hExtValid : ∀ n, PCMTableValid pFull cfg ext extSpecs n) :
    ∀ n, PCMTableValid pFull cfg ext G.exports n :=
  fun n => G.toComponent.stepValid pFull hExt n ((hExtValid n).mono hSub)

theorem close {cfg : PointerConfig} {ext : ExtHandler}
    (G : GuardedComponent cfg ext) {pFull : Prog} (hExt : ProgExtends G.prog pFull)
    (hClosed : G.imports.sub .empty) :
    ∀ n, PCMTableValid pFull cfg ext G.exports n :=
  G.closeWithExt hExt hClosed PCMTableValid.empty

end GuardedComponent

namespace PCMComponent

/-- Empty component exporting and importing nothing. -/
def empty {cfg : PointerConfig} {ext : ExtHandler} (prog : Prog) : PCMComponent cfg ext where
  prog := prog
  imports := .empty
  exports := .empty
  stepValid := fun _ _ n _ => PCMTableValid.empty n

/-- Identity / re-export component. -/
def id {cfg : PointerConfig} {ext : ExtHandler} (prog : Prog) (Γ : PCMSpecTable) :
    PCMComponent cfg ext where
  prog := prog
  imports := Γ
  exports := Γ
  stepValid := fun _ _ _ h => h

def weakenImports {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {imports' : PCMSpecTable} (hSub : C.imports.sub imports') :
    PCMComponent cfg ext where
  prog := C.prog
  imports := imports'
  exports := C.exports
  stepValid := fun pFull hExt n hImp => C.stepValid pFull hExt n (hImp.mono hSub)

def restrictExports {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {exports' : PCMSpecTable} (hSub : exports'.sub C.exports) :
    PCMComponent cfg ext where
  prog := C.prog
  imports := C.imports
  exports := exports'
  stepValid := fun pFull hExt n hImp => (C.stepValid pFull hExt n hImp).mono hSub

/-- Interface hiding: drop private/static helper symbols from `C.exports`. -/
def hideExports {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) (hide : PCMSpecTable) : PCMComponent cfg ext :=
  C.restrictExports (PCMSpecTable.sub.diff_self C.exports hide)

def restrictProg {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) (pFull : Prog) (hExt : ProgExtends C.prog pFull) :
    PCMComponent cfg ext where
  prog := pFull
  imports := C.imports
  exports := C.exports
  stepValid := fun p' hExt' n hImp => C.stepValid p' (hExt.trans hExt') n hImp

/-- **Vertical Acyclic Linking (`linkAcyclic`)**: composes library `A` and client `B`,
discharging all imports of `B` satisfied by `A.exports` without re-verifying either component. -/
def linkAcyclic {cfg : PointerConfig} {ext : ExtHandler}
    (A B : PCMComponent cfg ext)
    (pAB : Prog) (hExtA : ProgExtends A.prog pAB) (hExtB : ProgExtends B.prog pAB)
    (hCompatBA : PCMSpecTable.Compatible B.imports A.exports)
    (hCompatImp : PCMSpecTable.Compatible A.imports (B.imports.diff A.exports)) :
    PCMComponent cfg ext where
  prog := pAB
  imports := A.imports.union (B.imports.diff A.exports)
  exports := A.exports.union B.exports
  stepValid := by
    intro pFull hExt n hImp
    have hImpA : PCMTableValid pFull cfg ext A.imports n :=
      hImp.mono (PCMSpecTable.sub.union_left _ _)
    have hExpA : PCMTableValid pFull cfg ext A.exports n :=
      A.stepValid pFull (hExtA.trans hExt) n hImpA
    have hImpBDiff : PCMTableValid pFull cfg ext (B.imports.diff A.exports) n :=
      hImp.mono (PCMSpecTable.sub.union_right hCompatImp)
    have hImpB : PCMTableValid pFull cfg ext B.imports n :=
      PCMTableValid.diff_elim hCompatBA hImpBDiff hExpA
    have hExpB : PCMTableValid pFull cfg ext B.exports n :=
      B.stepValid pFull (hExtB.trans hExt) n hImpB
    exact PCMTableValid.union hExpA hExpB

/-- Left-to-right cumulative exports of a dependency-ordered component stack. -/
def stackExports {cfg : PointerConfig} {ext : ExtHandler} :
    List (PCMComponent cfg ext) → PCMSpecTable :=
  List.foldl (fun acc c => acc.union c.exports) .empty

/-- Left-to-right unresolved imports of a dependency-ordered component stack. -/
def stackImports {cfg : PointerConfig} {ext : ExtHandler}
    (cs : List (PCMComponent cfg ext)) : PCMSpecTable :=
  (cs.foldl (fun (imp, exp) c => (imp.union (c.imports.diff exp), exp.union c.exports))
    (.empty, .empty)).1

private def linkListAux {cfg : PointerConfig} {ext : ExtHandler}
    (pLink : Prog) (acc : PCMComponent cfg ext) (hAccProg : acc.prog = pLink) :
    (rest : List (PCMComponent cfg ext)) →
    (∀ c ∈ rest, ProgExtends c.prog pLink) →
    (∀ c ∈ rest, PCMSpecTable.Compatible c.imports acc.exports) →
    (∀ c ∈ rest, PCMSpecTable.Compatible acc.imports c.imports) →
    (∀ c1 ∈ rest, ∀ c2 ∈ rest, PCMSpecTable.Compatible c1.imports c2.imports) →
    (∀ c1 ∈ rest, ∀ c2 ∈ rest, PCMSpecTable.Compatible c1.imports c2.exports) →
    PCMComponent cfg ext
  | [], _, _, _, _, _ => acc
  | c :: rest, hExt, hCAccExp, hAccImpC, hImpImp, hImpExp =>
    let acc' := acc.linkAcyclic c pLink (hAccProg ▸ ProgExtends.refl pLink)
      (hExt c List.mem_cons_self)
      (hCAccExp c List.mem_cons_self)
      ((hAccImpC c List.mem_cons_self).diff_right)
    linkListAux pLink acc' rfl rest
      (fun d hd => hExt d (List.mem_cons_of_mem c hd))
      (fun d hd => PCMSpecTable.Compatible.union_right
        (hCAccExp d (List.mem_cons_of_mem c hd))
        (hImpExp d (List.mem_cons_of_mem c hd) c List.mem_cons_self))
      (fun d hd => PCMSpecTable.Compatible.union_left
        (hAccImpC d (List.mem_cons_of_mem c hd))
        ((hImpImp c List.mem_cons_self d (List.mem_cons_of_mem c hd)).diff_left))
      (fun d1 hd1 d2 hd2 => hImpImp d1 (List.mem_cons_of_mem c hd1) d2 (List.mem_cons_of_mem c hd2))
      (fun d1 hd1 d2 hd2 => hImpExp d1 (List.mem_cons_of_mem c hd1) d2 (List.mem_cons_of_mem c hd2))

/-- **N-Library Stack Linking (`linkList`)**: folds a dependency-ordered list of verified
components `[C1, C2, ..., Ck]` (where each `Cj` may call any earlier `Ci`, `i < j`) into
a single `PCMComponent` over `pLink`. -/
def linkList {cfg : PointerConfig} {ext : ExtHandler}
    (pLink : Prog) (cs : List (PCMComponent cfg ext))
    (hExt : ∀ c ∈ cs, ProgExtends c.prog pLink)
    (hCompatImp : ∀ c1 ∈ cs, ∀ c2 ∈ cs, PCMSpecTable.Compatible c1.imports c2.imports)
    (hCompatImpExp : ∀ c1 ∈ cs, ∀ c2 ∈ cs, PCMSpecTable.Compatible c1.imports c2.exports) :
    PCMComponent cfg ext :=
  linkListAux pLink (.empty pLink) rfl cs hExt
    (fun _ _ => PCMSpecTable.Compatible.empty_right _)
    (fun _ _ => PCMSpecTable.Compatible.empty_left _)
    hCompatImp hCompatImpExp

/-- Alias for `linkList` emphasizing vertical multi-library chains (`zlib → openssl → curl`). -/
abbrev linkChain := @linkList

private theorem linkListAux_spec {cfg : PointerConfig} {ext : ExtHandler}
    (pLink : Prog) (acc : PCMComponent cfg ext) (hAccProg : acc.prog = pLink)
    (rest : List (PCMComponent cfg ext))
    (hExt : ∀ c ∈ rest, ProgExtends c.prog pLink)
    (h1 : ∀ c ∈ rest, PCMSpecTable.Compatible c.imports acc.exports)
    (h2 : ∀ c ∈ rest, PCMSpecTable.Compatible acc.imports c.imports)
    (h3 : ∀ c1 ∈ rest, ∀ c2 ∈ rest, PCMSpecTable.Compatible c1.imports c2.imports)
    (h4 : ∀ c1 ∈ rest, ∀ c2 ∈ rest, PCMSpecTable.Compatible c1.imports c2.exports) :
    let res := linkListAux pLink acc hAccProg rest hExt h1 h2 h3 h4
    res.prog = pLink ∧
    res.exports = rest.foldl (fun e c => e.union c.exports) acc.exports ∧
    res.imports = (rest.foldl (fun (i, e) c => (i.union (c.imports.diff e), e.union c.exports))
      (acc.imports, acc.exports)).1 := by
  induction rest generalizing acc with
  | nil => exact ⟨hAccProg, rfl, rfl⟩
  | cons c rest ih => exact ih _ rfl _ _ _ _ _

theorem linkList_prog {cfg : PointerConfig} {ext : ExtHandler}
    (pLink : Prog) (cs : List (PCMComponent cfg ext))
    (hExt hImp hImpExp) :
    (linkList pLink cs hExt hImp hImpExp).prog = pLink :=
  (linkListAux_spec pLink (.empty pLink) rfl cs hExt _ _ hImp hImpExp).1

theorem linkList_exports {cfg : PointerConfig} {ext : ExtHandler}
    (pLink : Prog) (cs : List (PCMComponent cfg ext))
    (hExt hImp hImpExp) :
    (linkList pLink cs hExt hImp hImpExp).exports = stackExports cs :=
  (linkListAux_spec pLink (.empty pLink) rfl cs hExt _ _ hImp hImpExp).2.1

theorem linkList_imports {cfg : PointerConfig} {ext : ExtHandler}
    (pLink : Prog) (cs : List (PCMComponent cfg ext))
    (hExt hImp hImpExp) :
    (linkList pLink cs hExt hImp hImpExp).imports = stackImports cs :=
  (linkListAux_spec pLink (.empty pLink) rfl cs hExt _ _ hImp hImpExp).2.2

/-- Discharge all remaining imports of `C` using an external-libc specification table `extSpecs`,
yielding closed validity `∀ n, PCMTableValid pFull cfg ext C.exports n`. -/
theorem closeWithExt {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {pFull : Prog} (hExt : ProgExtends C.prog pFull)
    {extSpecs : PCMSpecTable}
    (hSub : C.imports.sub extSpecs)
    (hExtValid : ∀ n, PCMTableValid pFull cfg ext extSpecs n) :
    ∀ n, PCMTableValid pFull cfg ext C.exports n :=
  fun n => C.stepValid pFull hExt n ((hExtValid n).mono hSub)

/-- Close a self-contained component whose imports are empty. -/
theorem close {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {pFull : Prog} (hExt : ProgExtends C.prog pFull)
    (hClosed : C.imports.sub .empty) :
    ∀ n, PCMTableValid pFull cfg ext C.exports n :=
  C.closeWithExt hExt hClosed PCMTableValid.empty

/-- **Component Adequacy Theorem**: 1-line bridge from a closed `PCMComponent` directly into
operational memory safety `C99.Sem.Safe` and exact PCM postcondition preservation. -/
theorem adequacy {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {pFull : Prog} (hExt : ProgExtends C.prog pFull)
    {extSpecs : PCMSpecTable}
    (hSub : C.imports.sub extSpecs)
    (hExtValid : ∀ n, PCMTableValid pFull cfg ext extSpecs n)
    {f : String} {S : PCMFnSpec} (hf : C.exports f = some S)
    {s0 : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {env : Env} {m0 : Mem} {os0 : OSState} {args : List Val}
    {g : S.ghost} {R : PProp} {F : Heaplet}
    (hd : stepDet pFull cfg s0 =
      some (.callFn f fnTy argVals [] .returnVal env [] m0 os0 (.stop S.retTy)))
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m0 S.paramTys S.variadic argVals = some args)
    (hpre : PCMSt m0 (S.pre g args ∗ R) F)
    (hpreOS : S.preOS g args os0)
    (hret : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) F → S.postOS g args os0 rv os' →
      (S.retTy.isVoid = true ∧ rv = .void) ∨ ∃ cv, castVal m' S.retTy rv = some cv) :
    C99.Sem.Safe pFull cfg ext s0 ∧
    ∀ rv m' os', Star (Step pFull cfg ext) s0 (.returned rv m' os') →
      ∃ rv0, PCMSt m' (S.post g args rv0 ∗ R) F ∧ S.postOS g args os0 rv0 os' ∧
        (if S.retTy.isVoid then rv = .void else castVal m' S.retTy rv0 = some rv) :=
  WP.entry_adequacy (C.closeWithExt hExt hSub hExtValid) hf hd hsig hco hpre hpreOS hret

end PCMComponent

/-! ## 4. Multi-Thread ISO C11 DRF Composition Bridge (`SafeDRF`, `drf_adequacy`) -/

/-- Compositional single-thread DRF safety judgment over an arbitrary sibling frame `Fr`:
coinductively (greatest fixed point) guarantees that from `(t, h)`, every small step avoids `.ub`,
has its `AccessFootprint` covered by the thread's owned heaplet `h`, preserves `Heaplet.Holds`
against `Fr`, and satisfies postcondition `Q` upon returning. -/
def SafeDRF (p : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (Q : Val → OSState → PProp) (t : ThreadControl) (h : Heaplet) : Prop :=
  ∃ I : ThreadControl → Heaplet → Prop,
    I t h ∧
    ∀ t' h', I t' h' →
      (∀ v os, t' = .returned v os → Q v os h') ∧
      t' ≠ .ub ∧
      ∀ m Fr, Heaplet.Holds m h' Fr →
        h'.coversFootprint (stepFootprint p cfg (t'.resume m)) ∧
        ∀ out, Sem.Step p cfg ext (t'.resume m) out →
          ∃ h'', I (.suspend out) h'' ∧ Heaplet.Holds (threadMemory out m) h'' Fr

namespace SafeDRF

/-- Coinduction principle: any DRF-preserving thread invariant entails `SafeDRF`. -/
theorem of_inv {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {t : ThreadControl} {h : Heaplet}
    (I : ThreadControl → Heaplet → Prop)
    (h0 : I t h)
    (hInv : ∀ t' h', I t' h' →
      (∀ v os, t' = .returned v os → Q v os h') ∧
      t' ≠ .ub ∧
      ∀ m Fr, Heaplet.Holds m h' Fr →
        h'.coversFootprint (stepFootprint p cfg (t'.resume m)) ∧
        ∀ out, Sem.Step p cfg ext (t'.resume m) out →
          ∃ h'', I (.suspend out) h'' ∧ Heaplet.Holds (threadMemory out m) h'' Fr) :
    SafeDRF p cfg ext Q t h :=
  ⟨I, h0, hInv⟩

/-- Unfold one coinductive step of `SafeDRF`. -/
theorem unfold {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {t : ThreadControl} {h : Heaplet}
    (hS : SafeDRF p cfg ext Q t h) :
    (∀ v os, t = .returned v os → Q v os h) ∧
    t ≠ .ub ∧
    ∀ m Fr, Heaplet.Holds m h Fr →
      h.coversFootprint (stepFootprint p cfg (t.resume m)) ∧
      ∀ out, Sem.Step p cfg ext (t.resume m) out →
        ∃ h', SafeDRF p cfg ext Q (.suspend out) h' ∧ Heaplet.Holds (threadMemory out m) h' Fr := by
  obtain ⟨I, hI, hInv⟩ := hS
  obtain ⟨hret, hnub, hnext⟩ := hInv t h hI
  refine ⟨hret, hnub, fun m Fr hH => ?_⟩
  obtain ⟨hcov, hstep⟩ := hnext m Fr hH
  exact ⟨hcov, fun out hs =>
    let ⟨h', hI', hH'⟩ := hstep out hs
    ⟨h', ⟨I, hI', hInv⟩, hH'⟩⟩

/-- Extract the postcondition from a returned `SafeDRF` thread. -/
theorem post_of_returned {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {v : Val} {os : OSState} {h : Heaplet}
    (hS : SafeDRF p cfg ext Q (.returned v os) h) : Q v os h :=
  (unfold hS).1 v os rfl

/-- Returned thread satisfying `Q` is `SafeDRF`. -/
theorem ret {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {v : Val} {os : OSState} {h : Heaplet}
    (hQ : Q v os h) : SafeDRF p cfg ext Q (.returned v os) h := by
  refine of_inv (fun t' h' => t' = .returned v os ∧ h' = h) ⟨rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun v' os' heq => by cases heq; exact hQ, (fun h => nomatch h), fun m Fr _ => ?_⟩
  exact ⟨Heaplet.coversFootprint_empty _, fun _ hs => False.elim (C99.Proof.step_not_returned hs)⟩

/-- One-step constructor for `SafeDRF`. -/
theorem step {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {t : ThreadControl} {h : Heaplet}
    (hnub : t ≠ .ub)
    (hret : ∀ v os, t = .returned v os → Q v os h)
    (hnext : ∀ m Fr, Heaplet.Holds m h Fr →
      h.coversFootprint (stepFootprint p cfg (t.resume m)) ∧
      ∀ out, Sem.Step p cfg ext (t.resume m) out →
        ∃ h', SafeDRF p cfg ext Q (.suspend out) h' ∧
          Heaplet.Holds (threadMemory out m) h' Fr) :
    SafeDRF p cfg ext Q t h := by
  refine of_inv (fun t' h' => (t' = t ∧ h' = h) ∨ SafeDRF p cfg ext Q t' h') (Or.inl ⟨rfl, rfl⟩) ?_
  rintro t' h' (⟨rfl, rfl⟩ | hS)
  · refine ⟨hret, hnub, fun m Fr hH => ?_⟩
    obtain ⟨hcov, hstep⟩ := hnext m Fr hH
    exact ⟨hcov, fun out hs =>
      let ⟨h'', hS'', hH''⟩ := hstep out hs
      ⟨h'', Or.inr hS'', hH''⟩⟩
  · obtain ⟨hret', hnub', hnext'⟩ := unfold hS
    refine ⟨hret', hnub', fun m Fr hH => ?_⟩
    obtain ⟨hcov, hstep⟩ := hnext' m Fr hH
    exact ⟨hcov, fun out hs =>
      let ⟨h'', hS'', hH''⟩ := hstep out hs
      ⟨h'', Or.inr hS'', hH''⟩⟩

/-- Pure deterministic step with empty footprint preserving `SafeDRF`. -/
theorem of_det {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → OSState → PProp} {t t' : ThreadControl} {h : Heaplet}
    (hnub : t ≠ .ub)
    (hdet : ∀ m, stepDet p cfg (t.resume m) = some (.next (t'.resume m)))
    (hfp : ∀ m, stepFootprint p cfg (t.resume m) = .empty)
    (hrest : SafeDRF p cfg ext Q t' h) :
    SafeDRF p cfg ext Q t h := by
  refine step hnub (fun v os heq => ?_) (fun m Fr hH => ?_)
  · have h0 := hdet Mem.empty
    rw [heq] at h0
    cases h0
  · refine ⟨by rw [hfp]; exact Heaplet.coversFootprint_empty h, fun out hstep => ?_⟩
    have heq : out = t'.resume m := step_det_unique (hdet m) hstep
    subst heq
    cases t' with
    | running ctrl env bs os k => exact ⟨h, hrest, hH⟩
    | returned v os => exact ⟨h, hrest, hH⟩
    | ub => exact ⟨h, hrest, hH⟩

end SafeDRF

namespace PCMComponent

/-- **Multi-Thread C11 DRF Component Adequacy (`drf_adequacy`)**:
bridges a closed `PCMComponent` (via `closeWithExt`) directly into ISO C11 arbitrary-interleaving
`ThreadPool.DRFSafe` and reachable global PCM decomposition via `ThreadPool.pcm_cohort_drf_safe_with_inv`. -/
theorem drf_adequacy {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {pFull : Prog} (hExt : ProgExtends C.prog pFull)
    {extSpecs : PCMSpecTable}
    (hSub : C.imports.sub extSpecs)
    (hExtValid : ∀ n, PCMTableValid pFull cfg ext extSpecs n)
    {n : Nat} {start : ThreadPool (Fin n)} {H0 : Fin n → Heaplet} {F : Heaplet}
    (TInv : Fin n → ThreadControl → Heaplet → Prop)
    (hBig0 : Heaplet.BigCompat (List.ofFn H0))
    (hHolds0 : Heaplet.Holds start.memory (Heaplet.bigOp (List.ofFn H0)) F)
    (hTInv0 : ∀ i, TInv i (start.threads i) (H0 i))
    (hLocal : (∀ k, PCMTableValid pFull cfg ext C.exports k) →
      ∀ (i : Fin n) (t : ThreadControl) (h Fr : Heaplet) (m : Mem),
        TInv i t h →
        Heaplet.Holds m h Fr →
        t ≠ .ub ∧
        h.coversFootprint (stepFootprint pFull cfg (t.resume m)) ∧
        ∀ out, Sem.Step pFull cfg ext (t.resume m) out →
          ∃ h', TInv i (.suspend out) h' ∧ Heaplet.Holds (threadMemory out m) h' Fr) :
    ThreadPool.DRFSafe pFull cfg ext start ∧
    ∀ finish, Star (ThreadPool.Step pFull cfg ext) start finish →
      ∃ H : Fin n → Heaplet,
        Heaplet.BigCompat (List.ofFn H) ∧
        Heaplet.Holds finish.memory (Heaplet.bigOp (List.ofFn H)) F ∧
        ∀ i, TInv i (finish.threads i) (H i) :=
  ThreadPool.pcm_cohort_drf_safe_with_inv TInv hBig0 hHolds0 hTInv0
    (hLocal (C.closeWithExt hExt hSub hExtValid))

/-- Cohort C11 DRF adequacy specialized to per-thread `SafeDRF` derivations. -/
theorem drf_adequacy_safeDRF {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {pFull : Prog} (hExt : ProgExtends C.prog pFull)
    {extSpecs : PCMSpecTable}
    (hSub : C.imports.sub extSpecs)
    (hExtValid : ∀ n, PCMTableValid pFull cfg ext extSpecs n)
    {n : Nat} {start : ThreadPool (Fin n)} {H0 : Fin n → Heaplet} {F : Heaplet}
    (Q : Fin n → Val → OSState → PProp)
    (hBig0 : Heaplet.BigCompat (List.ofFn H0))
    (hHolds0 : Heaplet.Holds start.memory (Heaplet.bigOp (List.ofFn H0)) F)
    (hThreads : (∀ k, PCMTableValid pFull cfg ext C.exports k) →
      ∀ i, SafeDRF pFull cfg ext (Q i) (start.threads i) (H0 i)) :
    ThreadPool.DRFSafe pFull cfg ext start ∧
    ∀ finish, Star (ThreadPool.Step pFull cfg ext) start finish →
      ∃ H : Fin n → Heaplet,
        Heaplet.BigCompat (List.ofFn H) ∧
        Heaplet.Holds finish.memory (Heaplet.bigOp (List.ofFn H)) F ∧
        ∀ i, SafeDRF pFull cfg ext (Q i) (finish.threads i) (H i) := by
  have hClosed := C.closeWithExt hExt hSub hExtValid
  refine C.drf_adequacy hExt hSub hExtValid
    (fun i t h => SafeDRF pFull cfg ext (Q i) t h) hBig0 hHolds0 (hThreads hClosed) ?_
  intro _ i t h Fr m hS hH
  obtain ⟨_, hnub, hnext⟩ := SafeDRF.unfold hS
  obtain ⟨hcov, hstep⟩ := hnext m Fr hH
  exact ⟨hnub, hcov, hstep⟩

/-- **Shared Read-Only Table Multi-Thread C11 DRF Component Adequacy**:
bridges a closed `PCMComponent` directly into `ThreadPool.pcm_shared_readonly_table_drf_safe`
for `n > 0` concurrent readers sharing `hTable` (`scaleDiv n`) with disjoint private heaplets
`hPriv0`, yielding both `ThreadPool.DRFSafe` and full post-join ownership reclamation of `hTable`. -/
theorem drf_shared_table_adequacy {cfg : PointerConfig} {ext : ExtHandler}
    (C : PCMComponent cfg ext) {pFull : Prog} (hExt : ProgExtends C.prog pFull)
    {extSpecs : PCMSpecTable}
    (hSub : C.imports.sub extSpecs)
    (hExtValid : ∀ n, PCMTableValid pFull cfg ext extSpecs n)
    {n : Nat} (hn : 0 < n) {start : ThreadPool (Fin n)}
    {hTable : Heaplet} {hPriv0 : Fin n → Heaplet} {F : Heaplet}
    (RInv : Fin n → ThreadControl → Heaplet → Prop)
    (hBigPriv0 : Heaplet.BigCompat (List.ofFn hPriv0))
    (hCompatTablePriv0 : Heaplet.Compat hTable (Heaplet.bigOp (List.ofFn hPriv0)))
    (hHolds0 : Heaplet.Holds start.memory
      (Heaplet.op hTable (Heaplet.bigOp (List.ofFn hPriv0))) F)
    (hRInv0 : ∀ i, RInv i (start.threads i) (hPriv0 i))
    (hLocal : (∀ k, PCMTableValid pFull cfg ext C.exports k) →
      ∀ (i : Fin n) (t : ThreadControl) (hPriv Fr : Heaplet) (m : Mem),
        RInv i t hPriv →
        Heaplet.Compat (hTable.scaleDiv n hn) hPriv →
        Heaplet.Holds m (Heaplet.op (hTable.scaleDiv n hn) hPriv) Fr →
        t ≠ .ub ∧
        (Heaplet.op (hTable.scaleDiv n hn) hPriv).coversFootprint
          (stepFootprint pFull cfg (t.resume m)) ∧
        ∀ out, Sem.Step pFull cfg ext (t.resume m) out →
          ∃ hPriv',
            RInv i (.suspend out) hPriv' ∧
            Heaplet.Compat (hTable.scaleDiv n hn) hPriv' ∧
            Heaplet.Holds (threadMemory out m)
              (Heaplet.op (hTable.scaleDiv n hn) hPriv') Fr) :
    ThreadPool.DRFSafe pFull cfg ext start ∧
    ∀ finish, Star (ThreadPool.Step pFull cfg ext) start finish →
      ∃ hPrivF : Fin n → Heaplet,
        Heaplet.BigCompat (List.ofFn hPrivF) ∧
        Heaplet.Compat hTable (Heaplet.bigOp (List.ofFn hPrivF)) ∧
        Heaplet.Holds finish.memory
          (Heaplet.op hTable (Heaplet.bigOp (List.ofFn hPrivF))) F ∧
        ∀ i, RInv i (finish.threads i) (hPrivF i) :=
  ThreadPool.pcm_shared_readonly_table_drf_safe hn RInv hBigPriv0 hCompatTablePriv0 hHolds0
    hRInv0 (hLocal (C.closeWithExt hExt hSub hExtValid))

end PCMComponent

end SepLogic.PCM
