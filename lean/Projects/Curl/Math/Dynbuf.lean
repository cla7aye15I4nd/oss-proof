/-!
# Pure Mathematical Model of `curl/lib/curlx/dynbuf.c` (`Curl.Math.Dynbuf`)

Pillar 4 (Stage 2): Pure functional model and algebraic invariants for `libcurl`'s
dynamic buffer (`struct dynbuf`), completely independent of `Core`, `Semantics`,
`Logic`, and `Spec` (enforced by `check-arch`).
-/

namespace Curl.Math.Dynbuf

/-- Initial minimum allocation size (`DYNINIT = 32` in `curl/lib/curlx/dynbuf.c`). -/
def dynInit : Nat := 32

/-- `CURLcode` return values produced by `curlx/dynbuf.c`. -/
def curleOk : Int := 0
def curleOutOfMemory : Int := 27
def curleBadFunctionArgument : Int := 43
def curleTooLarge : Int := 100

/-- Pure mathematical state of `struct dynbuf`:
- `data`: logical payload bytes (excluding the NUL terminator);
- `allc`: current heap allocation capacity (`0` iff `bufr == NULL`);
- `toobig`: configured hard upper bound on allocation size (including NUL). -/
structure DynbufModel where
  data : List UInt8
  allc : Nat
  toobig : Nat
  deriving DecidableEq, Repr

/-- Well-formedness invariant preserved by all `curlx_dyn_*` operations:
- `toobig < 2^62` (prevents `fit = len + idx + 1` and `a *= 2` overflow in 64-bit `size_t`);
- `allc ≤ toobig`;
- `allc = 0 → data = []`;
- `0 < allc → data.length < allc` (guarantees space for trailing NUL byte at index `data.length`). -/
def DynbufModel.wf (m : DynbufModel) : Prop :=
  m.toobig < 2 ^ 62 ∧
  m.allc ≤ m.toobig ∧
  (m.allc = 0 → m.data = []) ∧
  (0 < m.allc → m.data.length < m.allc)

theorem DynbufModel.len_le_toobig {m : DynbufModel} (h : m.wf) : m.data.length ≤ m.toobig := by
  rcases h with ⟨_, hle, h0, hpos⟩
  by_cases ha : m.allc = 0
  · rw [h0 ha]; simp
  · have := hpos (Nat.pos_of_ne_zero ha); omega

theorem DynbufModel.len_lt_allc_of_pos {m : DynbufModel} (h : m.wf) (hp : 0 < m.data.length) :
    0 < m.allc ∧ m.data.length < m.allc := by
  rcases h with ⟨_, _, h0, hpos⟩
  by_cases ha : m.allc = 0
  · rw [h0 ha] at hp; simp at hp
  · have hap : 0 < m.allc := Nat.pos_of_ne_zero ha
    exact ⟨hap, hpos hap⟩

/-- Pure model of `curlx_dyn_init(s, toobig)`. -/
def init (toobig : Nat) : DynbufModel :=
  { data := [], allc := 0, toobig := toobig }

theorem init_wf {toobig : Nat} (ht : toobig < 2 ^ 62) : (init toobig).wf :=
  ⟨ht, Nat.zero_le _, fun _ => rfl, fun h => by simp [init] at h⟩

/-- Pure model of `curlx_dyn_free(s)` (preserves `toobig`, frees buffer). -/
def free (m : DynbufModel) : DynbufModel :=
  { m with data := [], allc := 0 }

theorem free_wf {m : DynbufModel} (h : m.wf) : (free m).wf :=
  ⟨h.1, Nat.zero_le _, fun _ => rfl, fun hp => by simp [free] at hp⟩

/-- Pure model of `curlx_dyn_reset(s)` (retains buffer capacity, sets length to 0). -/
def reset (m : DynbufModel) : DynbufModel :=
  { m with data := [] }

theorem reset_wf {m : DynbufModel} (h : m.wf) : (reset m).wf :=
  ⟨h.1, h.2.1, fun _ => rfl, fun hp => by simpa [reset] using hp⟩

/-- Pure model of `curlx_dyn_setlen(s, set)` on the success path (`set ≤ data.length`). -/
def setlen (m : DynbufModel) (set : Nat) : DynbufModel :=
  { m with data := m.data.take set }

theorem setlen_wf {m : DynbufModel} (h : m.wf) {set : Nat} (hle : set ≤ m.data.length) :
    (setlen m set).wf := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro ha; simp [setlen, h.2.2.1 ha]
  · intro hp; have := h.2.2.2 hp; simp [setlen]; omega

/-- Pure model of `curlx_dyn_tail(s, trail)` on the success path (`trail ≤ data.length`). -/
def tail (m : DynbufModel) (trail : Nat) : DynbufModel :=
  { m with data := m.data.drop (m.data.length - trail) }

theorem tail_wf {m : DynbufModel} (h : m.wf) {trail : Nat} (hle : trail ≤ m.data.length) :
    (tail m trail).wf := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro ha; simp [tail, h.2.2.1 ha]
  · intro hp; have := h.2.2.2 hp; simp [tail]; omega

/-- Pure doubling step matching `while (a < fit) a *= 2;` in `dyn_nappend`. -/
def doubleToFit (a fit : Nat) : Nat :=
  if h : 0 < a ∧ a < fit then
    doubleToFit (2 * a) fit
  else a
termination_by fit - a

theorem doubleToFit_ge {a fit : Nat} (ha : 0 < a) :
    fit ≤ doubleToFit a fit ∧ a ≤ doubleToFit a fit := by
  unfold doubleToFit
  split
  · rename_i h
    have ih := doubleToFit_ge (a := 2 * a) (fit := fit) (by omega)
    exact ⟨ih.1, by omega⟩
  · rename_i h
    exact ⟨by omega, Nat.le_refl _⟩
termination_by fit - a

theorem doubleToFit_lt_two_mul {a fit : Nat} (ha : 0 < a) (hfit : 0 < fit) :
    doubleToFit a fit < max (a + 1) (2 * fit) := by
  unfold doubleToFit
  split
  · rename_i h
    have ih := doubleToFit_lt_two_mul (a := 2 * a) (fit := fit) (by omega) hfit
    omega
  · omega
termination_by fit - a

/-- Target capacity chosen by `dyn_nappend` when `fit = data.length + add.length + 1 ≤ toobig`. -/
def nextCap (allc fit toobig : Nat) : Nat :=
  if allc = 0 then
    if dynInit > toobig then toobig
    else if fit < dynInit then dynInit
    else fit
  else
    let doubled := doubleToFit allc fit
    if doubled > toobig then toobig else doubled

theorem nextCap_bounds {allc fit toobig : Nat}
    (hfitPos : 0 < fit) (hfitLe : fit ≤ toobig) :
    fit ≤ nextCap allc fit toobig ∧ nextCap allc fit toobig ≤ toobig ∧ 0 < nextCap allc fit toobig := by
  unfold nextCap
  split
  · split
    · exact ⟨hfitLe, Nat.le_refl _, by omega⟩
    · split
      · exact ⟨by omega, by omega, by decide⟩
      · exact ⟨Nat.le_refl _, hfitLe, hfitPos⟩
  · rename_i hne
    have hge := doubleToFit_ge (a := allc) (fit := fit) (Nat.pos_of_ne_zero hne)
    dsimp only
    split
    · exact ⟨hfitLe, Nat.le_refl _, by omega⟩
    · exact ⟨hge.1, by omega, by omega⟩

/-- Pure model of `dyn_nappend` on the success path (`fit ≤ toobig` and allocation succeeds). -/
def appendOk (m : DynbufModel) (add : List UInt8) : DynbufModel :=
  { data := m.data ++ add
    allc := nextCap m.allc (m.data.length + add.length + 1) m.toobig
    toobig := m.toobig }

theorem appendOk_wf {m : DynbufModel} {add : List UInt8}
    (h : m.wf) (hfit : m.data.length + add.length + 1 ≤ m.toobig) :
    (appendOk m add).wf := by
  have hnc := nextCap_bounds (allc := m.allc) (by omega : 0 < m.data.length + add.length + 1) hfit
  refine ⟨h.1, hnc.2.1, ?_, ?_⟩
  · intro ha; simp only [appendOk] at ha; omega
  · intro _; simp only [appendOk, List.length_append]; omega

end Curl.Math.Dynbuf
