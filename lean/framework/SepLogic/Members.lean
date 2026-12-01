import SepLogic.Tactic

/-!
# Member-Value Maps (`SepLogic.Members`)

Facts about the map `vals : String → Option Val` of a struct object that specs state
about a whole object rather than member by member.

`StaysInit vals vals'`: every member that was initialised still is. A function that only
assigns to members establishes it for free (`c_stays`), and it is what lets a caller keep
"this member is initialised" across a call whose spec does not mention the member.
-/

namespace C99.Logic

open Machine C99

/-- Every member that `vals` initialises, `vals'` initialises too. -/
def StaysInit (vals vals' : String → Option Val) : Prop :=
  ∀ f, (vals f).isSome = true → (vals' f).isSome = true

theorem StaysInit.refl (vals : String → Option Val) : StaysInit vals vals := fun _ h => h

theorem StaysInit.trans {a b c : String → Option Val} (h1 : StaysInit a b) (h2 : StaysInit b c) :
    StaysInit a c := fun f h => h2 f (h1 f h)

/-- An assignment to a member keeps every member initialised. -/
theorem StaysInit.setFld {a b : String → Option Val} {f : String} {v : Val}
    (h : StaysInit a b) : StaysInit a (setFld b f (some v)) := by
  intro g hg
  unfold C99.Logic.setFld
  split
  · rfl
  · exact h g hg

/-- A member that was initialised holds some value afterwards. -/
theorem StaysInit.get {a b : String → Option Val} {f : String} {x : Val}
    (h : StaysInit a b) (hx : a f = some x) : ∃ y, b f = some y :=
  Option.isSome_iff_exists.mp (h f (by rw [hx]; rfl))

/-- `StaysInit vals0 vals` for `vals` the member map of the object at position `i` of the
symbolic heap, as it is written there: `St.stays_at hS (i := k) rfl (by c_stays)`. After
a call the caller has `StaysInit vals vals'` for the callee's result, and the two compose
without `vals` having to be written out. -/
theorem St.stays_at {tags : TypeEnv} {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat}
    {kd : AllocKind} {b : BlockId} {L : SLayout} {vals0 vals : String → Option Val}
    (_hS : St m atoms F) (_hi : nth? atoms i = some (sobj tags kd b L vals))
    (h : StaysInit vals0 vals) : StaysInit vals0 vals := h

/-- `c_stays`: prove `StaysInit vals vals'` when `vals'` is `vals` after assignments to
members, possibly through maps `w` for which `StaysInit _ w` is a hypothesis (the result
of a call). -/
syntax "c_stays" : tactic

macro_rules
  | `(tactic| c_stays) => `(tactic| first
    | exact StaysInit.refl _
    | assumption
    | (apply StaysInit.setFld; c_stays)
    | (refine StaysInit.trans ?_ (by assumption); c_stays))

end C99.Logic
