import SepLogic.Rules

/-! Heap decomposition for calls that consume selected symbolic atoms. -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

theorem sep_assoc {P Q R : HProp} {h : PMem} : sep (sep P Q) R h ↔ sep P (sep Q R) h := by
  constructor
  · rintro ⟨h12, h3, hd, rfl, ⟨h1, h2, hd12, rfl, hp, hq⟩, hr⟩
    have hd' := PMem.disj_union_left.mp hd
    exact ⟨h1, PMem.union h2 h3, PMem.disj_union_right.mpr ⟨hd12, hd'.1⟩,
      PMem.union_assoc _ _ _, hp, h2, h3, hd'.2, rfl, hq, hr⟩
  · rintro ⟨h1, h23, hd, rfl, hp, h2, h3, hd23, rfl, hq, hr⟩
    have hd' := PMem.disj_union_right.mp hd
    exact ⟨PMem.union h1 h2, h3, PMem.disj_union_left.mpr ⟨hd'.2, hd23⟩,
      (PMem.union_assoc _ _ _).symm, ⟨h1, h2, hd'.1, rfl, hp, hq⟩, hr⟩

theorem sep_emp_left {P : HProp} {h : PMem} : sep emp P h ↔ P h := by
  constructor
  · rintro ⟨h1, h2, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨PMem.empty, h, PMem.disj_empty_left h, by simp, rfl, hp⟩

/-- `picked` are atoms of `atoms`, removed one-by-one; `rest` is what remains. -/
def Pick : List HProp → List HProp → List HProp → Prop
  | atoms, [], rest => rest = atoms
  | atoms, A :: ps, rest => ∃ i, nth? atoms i = some A ∧ Pick (removeAt atoms i) ps rest

theorem Pick.nil {atoms : List HProp} : Pick atoms [] atoms := rfl

theorem Pick.cons {atoms ps rest : List HProp} {A : HProp} {i : Nat}
    (hi : nth? atoms i = some A) (h : Pick (removeAt atoms i) ps rest) :
    Pick atoms (A :: ps) rest := ⟨i, hi, h⟩

theorem Pick.split {picked : List HProp} :
    ∀ {atoms rest : List HProp} {h : PMem}, Pick atoms picked rest → sepList atoms h →
      sep (sepList picked) (sepList rest) h := by
  induction picked with
  | nil =>
    intro atoms rest h hp hl
    have : rest = atoms := hp
    subst this
    exact sep_emp_left.mpr hl
  | cons A ps ih =>
    intro atoms rest h hp hl
    obtain ⟨i, hi, hp'⟩ := hp
    obtain ⟨h1, h2, hd, rfl, hA, hrest⟩ := (sepList_nth hi).mp hl
    exact sep_assoc.mpr ⟨h1, h2, hd, rfl, hA, ih hp' hrest⟩

/-- The symbolic heap may be listed in any order. -/
theorem St.pick_all {m : Mem} {atoms picked : List HProp} {F : PMem}
    (hS : St m atoms F) (hp : Pick atoms picked []) : St m picked F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, sep_emp_right.mp (hp.split hl), hH⟩

/-- Flatten a list of atoms stored as the first heap predicate. -/
theorem St.flat_head {m : Mem} {as rest : List HProp} {F : PMem}
    (hS : St m (sepList as :: rest) F) : St m (as ++ rest) F := by
  obtain ⟨h, hl, hH⟩ := hS
  exact ⟨h, sepList_append.mpr hl, hH⟩

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Call a function while transferring a selected set of owned atoms to its contract. -/
theorem SafeN.call_pick {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms picked rest : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpick : Pick atoms picked rest)
    (hpre : ∀ h, sepList picked h → S.pre g args h)
    (hro : ∀ h2, sepList rest h2 → PMem.Disj h2 F → S.ro g args (PMem.union h2 F))
    (hk : ∀ rv m' os', St m' (S.post g args rv :: rest) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call g hd hΓ hsig hco hS hG
    (fun _ hl => sep_mono_left hpre (hpick.split hl)) hro hk

/-- An `unsigned long` converted to the same `size_t` representation is unchanged. -/
theorem u64_arg (x : BitVec 64) :
    BitVec.ofInt IntKind.u64.bits
      (if IntKind.u64.signed = true then x.toInt else (x.toNat : Int)) = x := by
  show BitVec.ofInt 64 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem u64_arg' (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end C99.Logic
