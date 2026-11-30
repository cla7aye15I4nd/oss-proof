import C99.Component

namespace Spec.Compose

open C99 C99.Sem Spec

/-- Joint invariant of two components `C1` and `C2` maintaining disjoint heap ownership. -/
def JointInv (C1 C2 : Component) (m0 : Mem) (v : C1.View × C2.View)
    (owned : BlockSet) (m : Mem) (os : OSState) : Prop :=
  ∃ o1 o2 : BlockSet,
    (∀ b, owned b ↔ o1 b ∨ o2 b) ∧
    DisjointSets o1 o2 ∧
    C1.Inv m0 v.1 o1 m os ∧
    C2.Inv m0 v.2 o2 m os

/-- Joint `ClientFrame` preserving both components' frames. -/
def JointClientFrame (C1 C2 : Component) (tags : TypeEnv) (m0 : Mem)
    (v : C1.View × C2.View) (owned : BlockSet) (m m' : Mem) (os os' : OSState) : Prop :=
  ∀ o1 o2 : BlockSet,
    (∀ b, owned b ↔ o1 b ∨ o2 b) → DisjointSets o1 o2 →
    C1.ClientFrame tags m0 v.1 o1 m m' os os' ∧
    C2.ClientFrame tags m0 v.2 o2 m m' os os'

theorem jointInv_init (C1 C2 : Component) {m0 : Mem} {os0 : OSState}
    (h1 : C1.Inv m0 C1.emptyView EmptySet m0 os0)
    (h2 : C2.Inv m0 C2.emptyView EmptySet m0 os0) :
    JointInv C1 C2 m0 (C1.emptyView, C2.emptyView) EmptySet m0 os0 := by
  refine ⟨EmptySet, EmptySet, ?_, ?_, h1, h2⟩
  · intro b; simp [EmptySet]
  · intro x hx; exact hx.1

theorem jointInv_frame (C1 C2 : Component) {tags : TypeEnv} {m0 : Mem}
    (hf1 : ∀ v o m m' os os', C1.Inv m0 v o m os →
      C1.ClientFrame tags m0 v o m m' os os' → C1.Inv m0 v o m' os')
    (hf2 : ∀ v o m m' os os', C2.Inv m0 v o m os →
      C2.ClientFrame tags m0 v o m m' os os' → C2.Inv m0 v o m' os')
    {v : C1.View × C2.View} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    (hinv : JointInv C1 C2 m0 v owned m os)
    (hframe : JointClientFrame C1 C2 tags m0 v owned m m' os os') :
    JointInv C1 C2 m0 v owned m' os' := by
  rcases hinv with ⟨o1, o2, heq, hdisj, hi1, hi2⟩
  obtain ⟨hc1, hc2⟩ := hframe o1 o2 heq hdisj
  exact ⟨o1, o2, heq, hdisj, hf1 v.1 o1 m m' os os' hi1 hc1, hf2 v.2 o2 m m' os os' hi2 hc2⟩

/-- Cross-component frame condition: a call to `C1` that respects `FramePreserved`
outside `o1 ∪ o1' ∪ mod1 ∪ userWrite` induces a valid `ClientFrame` on `C2` whenever
`C2`'s `ClientFrame` follows from preserving `C2`-protected blocks and `C2`-disjointness. -/
theorem compose_two_components (C1 C2 : Component)
    {prog : Prog} {gEnv : Env} {cfg : PointerConfig} {ext : ExtHandler}
    {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (_hv1 : ComponentVerified prog gEnv cfg ext m0 os0 C1 userWrite)
    (hv2 : ComponentVerified prog gEnv cfg ext m0 os0 C2 userWrite)
    (hcross12 : ∀ v1 v2 o1 o1' o2 m m' os os' (mod1 : BlockSet),
      C1.Inv m0 v1 o1 m os → C2.Inv m0 v2 o2 m os → DisjointSets o1 o2 →
      DisjointSets o1' o2 →
      (∀ b, o2 b → (m.blocks b).isSome) →
      FramePreserved m m' (fun b =>
        o1 b ∨ o1' b ∨ mod1 b ∨ userWrite b ∨
        b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) →
      (∀ b, o2 b → ¬ (o1 b ∨ o1' b ∨ mod1 b ∨ userWrite b ∨
        b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b)) →
      C2.ClientFrame prog.tags m0 v2 o2 m m' os os')
    {v1 : C1.View} {v2 : C2.View} {o1 o1' o2 : BlockSet} {m m' : Mem} {os os' : OSState}
    {mod1 : BlockSet}
    (hi1 : C1.Inv m0 v1 o1 m os) (hi2 : C2.Inv m0 v2 o2 m os)
    (hdisj : DisjointSets o1 o2)
    (hnewDisj : ∀ b, (m.blocks b).isNone → o1' b → ¬ o2 b)
    (ho2live : ∀ b, o2 b → (m.blocks b).isSome)
    (hfr : FramePreserved m m' (fun b =>
      o1 b ∨ o1' b ∨ mod1 b ∨ userWrite b ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b))
    (hl1 : NoHeapLeak m m' o1')
    (hnoOverlap : ∀ b, o2 b → ¬ (o1 b ∨ o1' b ∨ mod1 b ∨ userWrite b ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b))
    (hi1' : C1.Inv m0 v1 o1' m' os') :
    ∃ owned',
      (∀ b, owned' b ↔ o1' b ∨ o2 b) ∧
      JointInv C1 C2 m0 (v1, v2) owned' m' os' ∧
      NoHeapLeak m m' owned' := by
  have hdisj' : DisjointSets o1' o2 := by
    intro b ⟨hb1, hb2⟩
    by_cases hlive : (m.blocks b).isSome
    · exact hnoOverlap b hb2 (Or.inr (Or.inl hb1))
    · have hnone : (m.blocks b).isNone := by
        cases hb : m.blocks b <;> simp_all
      exact hnewDisj b hnone hb1 hb2
  have hc2 : C2.ClientFrame prog.tags m0 v2 o2 m m' os os' :=
    hcross12 v1 v2 o1 o1' o2 m m' os os' mod1 hi1 hi2 hdisj hdisj' ho2live hfr hnoOverlap
  have hi2' : C2.Inv m0 v2 o2 m' os' := hv2.2.1 v2 o2 m m' os os' hi2 hc2
  exact ⟨UnionSets o1' o2, fun b => by rfl, ⟨o1', o2, fun _ => Iff.rfl, hdisj', hi1', hi2'⟩,
    NoHeapLeak.mono hl1 (fun _ h => Or.inl h)⟩

/-- Lifting `NoHeapLeak` into a disjoint union of component ownership sets. -/
theorem noHeapLeak_union {m m' : Mem} {o1' o2 : BlockSet}
    (hl : NoHeapLeak m m' o1') :
    NoHeapLeak m m' (UnionSets o1' o2) :=
  NoHeapLeak.mono hl (fun _ h => Or.inl h)

/-- Lifting `FramePreserved` into a disjoint union of component ownership sets. -/
theorem framePreserved_union {m m' : Mem} {o1 o1' o2 modSet : BlockSet}
    (hfr : FramePreserved m m' (fun b => o1 b ∨ o1' b ∨ modSet b)) :
    FramePreserved m m' (fun b => UnionSets o1 o2 b ∨ UnionSets o1' o2 b ∨ modSet b) :=
  FramePreserved.mono hfr (fun _ h => by
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr h))

/-- Heterogeneous tuple of abstract views across a stack of components. -/
def StackView : List Component → Type
  | [] => PUnit
  | c :: cs => c.View × StackView cs

def stackEmptyView : (cs : List Component) → StackView cs
  | [] => PUnit.unit
  | c :: cs => (c.emptyView, stackEmptyView cs)

def stackIsEmptyView : (cs : List Component) → StackView cs → Prop
  | [], _ => True
  | c :: cs, (v, vs) => c.isEmptyView v ∧ stackIsEmptyView cs vs

/-- Disjoint ownership invariant generalized to an arbitrary list of components. -/
def StackInv : (cs : List Component) → Mem → StackView cs → BlockSet → Mem → OSState → Prop
  | [], _, _, owned, _, _ => ∀ b, ¬ owned b
  | c :: cs, m0, (v, vs), owned, m, os =>
    ∃ o1 o2 : BlockSet,
      (∀ b, owned b ↔ o1 b ∨ o2 b) ∧ DisjointSets o1 o2 ∧
      c.Inv m0 v o1 m os ∧ StackInv cs m0 vs o2 m os

def ComponentStackVerified (prog : Prog) (gEnv : Env) (cfg : PointerConfig) (ext : ExtHandler)
    (m0 : Mem) (os0 : OSState) (cs : List Component) (userWrite : BlockSet) : Prop :=
  ∀ c ∈ cs, ComponentVerified prog gEnv cfg ext m0 os0 c userWrite

theorem stackInv_init (cs : List Component) {m0 : Mem} {os0 : OSState}
    (hinit : ∀ c ∈ cs, c.Inv m0 c.emptyView EmptySet m0 os0) :
    StackInv cs m0 (stackEmptyView cs) EmptySet m0 os0 := by
  induction cs with
  | nil => intro b h; exact h
  | cons c cs ih =>
    refine ⟨EmptySet, EmptySet, fun b => ?_, fun _ h => h.1,
      hinit c (.head _), ih (fun c' hc' => hinit c' (.tail _ hc'))⟩
    simp [EmptySet]

theorem stackInv_init_of_verified {prog : Prog} {gEnv : Env} {cfg : PointerConfig} {ext : ExtHandler}
    {m0 : Mem} {os0 : OSState} {cs : List Component} {userWrite : BlockSet}
    (hv : ComponentStackVerified prog gEnv cfg ext m0 os0 cs userWrite) :
    StackInv cs m0 (stackEmptyView cs) EmptySet m0 os0 :=
  stackInv_init cs (fun c hc => (hv c hc).1)

theorem stackInv_empty_owned (cs : List Component) {m0 : Mem} {vs : StackView cs}
    {owned : BlockSet} {m : Mem} {os : OSState}
    (hinv : StackInv cs m0 vs owned m os)
    (hempty : ∀ c ∈ cs, ∀ v o, c.Inv m0 v o m os → c.isEmptyView v → ∀ b, ¬ o b)
    (hv : stackIsEmptyView cs vs) :
    ∀ b, ¬ owned b := by
  induction cs generalizing owned with
  | nil => exact hinv
  | cons c cs ih =>
    rcases vs with ⟨v, vs'⟩
    rcases hv with ⟨hv1, hv2⟩
    rcases hinv with ⟨o1, o2, heq, _, hi1, hi2⟩
    intro b hb
    rcases (heq b).mp hb with h1 | h2
    · exact hempty c (.head _) v o1 hi1 hv1 b h1
    · exact ih hi2 (fun c' hc' => hempty c' (.tail _ hc')) hv2 b h2

end Spec.Compose
