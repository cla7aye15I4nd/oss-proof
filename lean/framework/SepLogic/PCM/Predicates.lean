import SepLogic.PCM.LayoutDerive

/-!
# Reusable Inductive Representation Predicates (`SepLogic.PCM.Predicates`)

High-level separation-logic representation predicates built on the byte-granular fractional PCM
(`SepLogic.PCM`):

1. **`BigSep` (`bigSep`, `bigSepRange`)** — Iterated separating conjunction over lists and index
   ranges with full structural laws (`bigSep_nil`, `bigSep_cons`, `bigSep_append`),
   **list permutation invariance** (`bigSep_perm`), **element & pair magic-wand focus**
   (`bigSep_focus_wand`, `bigSep_focus_pair_wand`), and **in-place swap equivalence** (`bigSep_swap`)
   for `qsort` / sorting / array permutation proofs.
2. **`LSeg` & `LList`** — Singly-linked list segments and null-terminated lists parametric over
   any node predicate `node : BlockId → α → Val → PProp` (covering boxed and intrusive C lists such
   as `nghttp3_opl`, `curl`, `openssl`), with segment transitivity (`lseg_append`), splitting
   (`lseg_split`), `llist_push`, `llist_pop`, and head magic-wand focus (`llist_focus_head_wand`).
3. **`GrowBuf` & `DynVec`** — Growable byte buffers and typed dynamic vectors (`libpsl`, `curl`)
   combining `Dealloc ∗ BlockInfo ∗ ArrayAt/PointsToRaw ∗ Uninit`, with in-capacity push
   (`PCMSt.dynVec_push_in_cap`, `PCMSt.growBuf_push_in_cap`), pop (`dynVec_pop`), element magic-wand
   focus (`dynVec_focus_elem_wand`), deallocation (`PCMSt.dynVec_free`), and full `realloc`
   growth (`PCMSt.dynVec_realloc_grow`, `PCMSt.growBuf_realloc_grow`) preserving the initialized
   prefix `[0, len)` and yielding fresh `Uninit [len, newCap)`.
4. **`RingBuf`** — Circular sliding byte buffer `[0, cap)` parameterized by `(head, xs)` wrapping
   modulo `cap` (`zlib`, `zstd`, `brotli`), with contiguous/wrapped segment splits
   (`ringBuf_split_contiguous`, `ringBuf_split_wrapped`), concrete wrap-around push & pop
   (`PCMSt.ringBuf_push`, `PCMSt.ringBuf_pop`), and modulo-indexed element magic-wand focus
   (`ringBuf_focus_wand`).
-/

namespace SepLogic.PCM

open Machine C99 C99.Sem C99.Proof C99.Logic

/-! ## 1. Iterated Separating Conjunction (`BigSep`) -/

/-- Iterated separating conjunction over a list of indices or values. -/
def bigSep {ι : Type _} (P : ι → PProp) : List ι → PProp
  | [] => pemp
  | x :: xs => P x ∗ bigSep P xs

/-- Iterated separating conjunction over index range `0, 1, ..., n - 1`. -/
abbrev bigSepRange (P : Nat → PProp) (n : Nat) : PProp :=
  bigSep P (List.range n)

@[simp] theorem bigSep_nil {ι : Type _} (P : ι → PProp) :
    bigSep P [] = pemp := rfl

@[simp] theorem bigSep_cons {ι : Type _} (P : ι → PProp) (x : ι) (xs : List ι) :
    bigSep P (x :: xs) = (P x ∗ bigSep P xs) := rfl

theorem bigSep_singleton {ι : Type _} (P : ι → PProp) (x : ι) :
    bigSep P [x] ⊣⊢ P x :=
  psep_emp_right (P x)

theorem bigSep_eq_psepList_map {ι : Type _} (P : ι → PProp) (xs : List ι) :
    bigSep P xs = psepList (xs.map P) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [bigSep_cons, List.map_cons, psepList, ih]

/-- Exact splitting and merging of `bigSep` over list append. -/
theorem bigSep_append {ι : Type _} (P : ι → PProp) (xs ys : List ι) :
    bigSep P (xs ++ ys) ⊣⊢ bigSep P xs ∗ bigSep P ys := by
  induction xs with
  | nil => exact (psep_emp_left _).symm
  | cons x rest ih =>
    simp only [List.cons_append, bigSep_cons]
    calc P x ∗ bigSep P (rest ++ ys)
        ⊣⊢ P x ∗ (bigSep P rest ∗ bigSep P ys) := psep_congr (Equiv.refl _) ih
      _ ⊣⊢ (P x ∗ bigSep P rest) ∗ bigSep P ys := (psep_assoc _ _ _).symm

/-- Pointwise entailment monotonicity for `bigSep`. -/
theorem bigSep_mono {ι : Type _} {P Q : ι → PProp} {xs : List ι}
    (h : ∀ x ∈ xs, P x ⊢ Q x) :
    bigSep P xs ⊢ bigSep Q xs := by
  induction xs with
  | nil => exact Entails.refl _
  | cons x rest ih =>
    exact psep_mono (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Pointwise logical equivalence congruence for `bigSep`. -/
theorem bigSep_congr {ι : Type _} {P Q : ι → PProp} {xs : List ι}
    (h : ∀ x ∈ xs, P x ⊣⊢ Q x) :
    bigSep P xs ⊣⊢ bigSep Q xs :=
  Equiv.of_entails
    (bigSep_mono fun x hx => (h x hx).mp)
    (bigSep_mono fun x hx => (h x hx).mpr)

/-- Separating conjunction distributes over `bigSep`. -/
theorem bigSep_sep {ι : Type _} (P Q : ι → PProp) (xs : List ι) :
    bigSep (fun x => P x ∗ Q x) xs ⊣⊢ bigSep P xs ∗ bigSep Q xs := by
  induction xs with
  | nil => exact (psep_emp_left pemp).symm
  | cons x rest ih =>
    simp only [bigSep_cons]
    calc (P x ∗ Q x) ∗ bigSep (fun y => P y ∗ Q y) rest
        ⊣⊢ (P x ∗ Q x) ∗ (bigSep P rest ∗ bigSep Q rest) := psep_congr (Equiv.refl _) ih
      _ ⊣⊢ P x ∗ (Q x ∗ (bigSep P rest ∗ bigSep Q rest)) := psep_assoc _ _ _
      _ ⊣⊢ P x ∗ (bigSep P rest ∗ (Q x ∗ bigSep Q rest)) :=
          psep_congr (Equiv.refl _) (psep_left_comm _ _ _)
      _ ⊣⊢ (P x ∗ bigSep P rest) ∗ (Q x ∗ bigSep Q rest) := (psep_assoc _ _ _).symm

/-- **Permutation invariance of `bigSep`**: permuting the index/value list yields an
equivalent separation-logic assertion (essential for `qsort`, heapsort, and partition proofs!). -/
theorem bigSep_perm {ι : Type _} (P : ι → PProp) {xs ys : List ι} (hp : xs.Perm ys) :
    bigSep P xs ⊣⊢ bigSep P ys := by
  induction hp with
  | nil => exact Equiv.refl _
  | cons x _ ih => exact psep_congr (Equiv.refl (P x)) ih
  | swap x y l => exact psep_left_comm (P y) (P x) (bigSep P l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Single-element magic-wand focus on `bigSep`**: borrows `P xs[i]` with a `-∗` restoration
token yielding `bigSep P (xs.set i x')` for any replacement `x'`. -/
theorem bigSep_focus_wand {ι : Type _} (P : ι → PProp) {xs : List ι} {i : Nat}
    (hi : i < xs.length) :
    bigSep P xs ⊢
      P xs[i] ∗ pforall fun x' => P x' -∗ bigSep P (xs.set i x') := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, bigSep_cons]
      refine psep_mono_right (pforall_intro fun x' => pwand_intro ?_)
      exact (psep_comm _ _).mp
    | succ k =>
      simp only [List.getElem_cons_succ, List.set_cons_succ, bigSep_cons]
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      refine (psep_mono_right (ih hk)).trans ?_
      refine (psep_left_comm _ _ _).mp.trans ?_
      refine psep_mono_right ?_
      refine (psep_comm _ _).mp.trans ?_
      refine pforall_intro fun x' => pwand_intro ?_
      calc ((pforall fun w => P w -∗ bigSep P (rest.set k w)) ∗ P x) ∗ P x'
          ⊢ (P x ∗ pforall fun w => P w -∗ bigSep P (rest.set k w)) ∗ P x' :=
              psep_mono_left (psep_comm _ _).mp
        _ ⊢ P x ∗ ((pforall fun w => P w -∗ bigSep P (rest.set k w)) ∗ P x') :=
              (psep_assoc _ _ _).mp
        _ ⊢ P x ∗ ((P x' -∗ bigSep P (rest.set k x')) ∗ P x') :=
              psep_mono_right (psep_mono_left (pforall_elim x'))
        _ ⊢ P x ∗ bigSep P (rest.set k x') :=
              psep_mono_right (pwand_mp _ _)

/-- **Pair-element magic-wand focus on `bigSep`**: simultaneously borrows TWO distinct elements
`i ≠ j` (e.g. for an in-place `swap(a[i], a[j])` in `qsort`!) and returns a two-slot `-∗` wand
rebuilding `bigSep P ((xs.set i x').set j y')`. -/
theorem bigSep_focus_pair_wand {ι : Type _} (P : ι → PProp) {xs : List ι} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    bigSep P xs ⊢
      P xs[i] ∗ P xs[j] ∗
      pforall fun x' => pforall fun y' =>
        P x' ∗ P y' -∗ bigSep P ((xs.set i x').set j y') := by
  have hget : (xs.set i xs[i])[j]'(by simpa using hj) = xs[j] := by
    rw [List.getElem_set_ne (by omega)]
  have hj' : j < (xs.set i xs[i]).length := by simpa using hj
  have h1 := bigSep_focus_wand P hi
  have h2 := bigSep_focus_wand P (xs := xs.set i xs[i]) (i := j) hj'
  have hsetId : xs.set i xs[i] = xs := List.set_getElem_self hi
  -- Direct induction on `xs` avoids rebuilding with `xs[i]` first!
  clear hget hj' h1 h2 hsetId
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ kj =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ,
          List.set_cons_zero, List.set_cons_succ, bigSep_cons]
        have hkj : kj < rest.length := Nat.lt_of_succ_lt_succ hj
        refine (psep_mono_right (bigSep_focus_wand P hkj)).trans ?_
        refine psep_mono_right (psep_mono_right ?_)
        refine pforall_intro fun x' => pforall_intro fun y' => pwand_intro ?_
        calc (pforall fun w => P w -∗ bigSep P (rest.set kj w)) ∗ (P x' ∗ P y')
            ⊢ P x' ∗ ((pforall fun w => P w -∗ bigSep P (rest.set kj w)) ∗ P y') :=
                (psep_left_comm _ _ _).mp
          _ ⊢ P x' ∗ ((P y' -∗ bigSep P (rest.set kj y')) ∗ P y') :=
                psep_mono_right (psep_mono_left (pforall_elim y'))
          _ ⊢ P x' ∗ bigSep P (rest.set kj y') :=
                psep_mono_right (pwand_mp _ _)
    | succ ki =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ,
          List.set_cons_zero, List.set_cons_succ, bigSep_cons]
        have hki : ki < rest.length := Nat.lt_of_succ_lt_succ hi
        refine (psep_mono_right (bigSep_focus_wand P hki)).trans ?_
        refine (psep_left_comm _ _ _).mp.trans ?_
        refine psep_mono_right (psep_mono_right ?_)
        refine pforall_intro fun x' => pforall_intro fun y' => pwand_intro ?_
        calc (pforall fun w => P w -∗ bigSep P (rest.set ki w)) ∗ (P x' ∗ P y')
            ⊢ (pforall fun w => P w -∗ bigSep P (rest.set ki w)) ∗ (P y' ∗ P x') :=
                psep_mono_right (psep_comm _ _).mp
          _ ⊢ P y' ∗ ((pforall fun w => P w -∗ bigSep P (rest.set ki w)) ∗ P x') :=
                (psep_left_comm _ _ _).mp
          _ ⊢ P y' ∗ ((P x' -∗ bigSep P (rest.set ki x')) ∗ P x') :=
                psep_mono_right (psep_mono_left (pforall_elim x'))
          _ ⊢ P y' ∗ bigSep P (rest.set ki x') :=
                psep_mono_right (pwand_mp _ _)
      | succ kj =>
        simp only [List.getElem_cons_succ, List.set_cons_succ, bigSep_cons]
        have hki : ki < rest.length := Nat.lt_of_succ_lt_succ hi
        have hkj : kj < rest.length := Nat.lt_of_succ_lt_succ hj
        have hne' : ki ≠ kj := fun h => hne (congrArg Nat.succ h)
        refine (psep_mono_right (ih hki hkj hne')).trans ?_
        refine (psep_left_comm _ _ _).mp.trans ?_
        refine psep_mono_right ((psep_left_comm _ _ _).mp.trans ?_)
        refine psep_mono_right ?_
        refine (psep_comm _ _).mp.trans ?_
        refine pforall_intro fun x' => pforall_intro fun y' => pwand_intro ?_
        calc ((pforall fun a => pforall fun b => P a ∗ P b -∗
                bigSep P ((rest.set ki a).set kj b)) ∗ P x) ∗ (P x' ∗ P y')
            ⊢ (P x ∗ pforall fun a => pforall fun b => P a ∗ P b -∗
                bigSep P ((rest.set ki a).set kj b)) ∗ (P x' ∗ P y') :=
                psep_mono_left (psep_comm _ _).mp
          _ ⊢ P x ∗ ((pforall fun a => pforall fun b => P a ∗ P b -∗
                bigSep P ((rest.set ki a).set kj b)) ∗ (P x' ∗ P y')) :=
                (psep_assoc _ _ _).mp
          _ ⊢ P x ∗ ((P x' ∗ P y' -∗ bigSep P ((rest.set ki x').set kj y')) ∗ (P x' ∗ P y')) :=
                psep_mono_right (psep_mono_left ((pforall_elim x').trans (pforall_elim y')))
          _ ⊢ P x ∗ bigSep P ((rest.set ki x').set kj y') :=
                psep_mono_right (pwand_mp _ _)

/-- In-place swap of two elements preserves `bigSep` up to logical equivalence (`⊣⊢`). -/
theorem bigSep_swap {ι : Type _} (P : ι → PProp) {xs : List ι} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    bigSep P xs ⊣⊢ bigSep P ((xs.set i xs[j]).set j xs[i]) := by
  by_cases heq : i = j
  · subst heq
    rw [List.set_set, List.set_getElem_self hi]
    exact Equiv.refl _
  · apply Equiv.of_entails
    · refine (bigSep_focus_pair_wand P hi hj heq).trans ?_
      refine (psep_assoc _ _ _).mpr.trans ?_
      refine (psep_mono_left (psep_comm _ _).mp).trans ?_
      refine (psep_comm _ _).mp.trans ?_
      refine (psep_mono_left ((pforall_elim xs[j]).trans (pforall_elim xs[i]))).trans ?_
      exact pwand_mp _ _
    · let ys := (xs.set i xs[j]).set j xs[i]
      have hlenY : ys.length = xs.length := by simp [ys]
      have hiY : i < ys.length := hlenY ▸ hi
      have hjY : j < ys.length := hlenY ▸ hj
      have hgetI : ys[i]'hiY = xs[j] := by
        dsimp only [ys]
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      have hgetJ : ys[j]'hjY = xs[i] := by
        dsimp only [ys]
        rw [List.getElem_set_self]
      have hback : (ys.set i (ys[j]'hjY)).set j (ys[i]'hiY) = xs := by
        rw [hgetI, hgetJ]
        apply List.ext_getElem (by simp [ys])
        intro k hk1 hk2
        by_cases hkj : k = j
        · subst hkj; rw [List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hkj)]
          by_cases hki : k = i
          · subst hki; rw [List.getElem_set_self]
          · rw [List.getElem_set_ne (Ne.symm hki)]
            dsimp only [ys]
            rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
      refine (bigSep_focus_pair_wand P hiY hjY heq).trans ?_
      refine (psep_assoc _ _ _).mpr.trans ?_
      refine (psep_mono_left (psep_comm _ _).mp).trans ?_
      refine (psep_comm _ _).mp.trans ?_
      refine (psep_mono_left ((pforall_elim (ys[j]'hjY)).trans (pforall_elim (ys[i]'hiY)))).trans ?_
      rw [hback]
      exact pwand_mp _ _

theorem bigSepRange_succ (P : Nat → PProp) (n : Nat) :
    bigSepRange P (n + 1) ⊣⊢ bigSepRange P n ∗ P n := by
  unfold bigSepRange
  rw [List.range_succ]
  exact (bigSep_append P (List.range n) [n]).trans (psep_congr (Equiv.refl _) (bigSep_singleton P n))

/-- Bridge between contiguous `ArrayAt` and `bigSep` over indexed `(value, index)` pairs. -/
theorem ArrayAt_iff_bigSep_zipIdx (tags : TypeEnv) (b o : Nat) (q : Frac) (el : CTy)
    (vs : List Val) :
    ArrayAt tags b o q el vs ⊣⊢
      bigSep (fun p : Val × Nat => PointsTo tags b (o + p.2 * sizeofTy tags el) q el p.1)
        (vs.zipIdx 0) := by
  suffices ∀ (k : Nat),
      ArrayAt tags b (o + k * sizeofTy tags el) q el vs ⊣⊢
        bigSep (fun p : Val × Nat => PointsTo tags b (o + p.2 * sizeofTy tags el) q el p.1)
          (vs.zipIdx k) by
    simpa [Nat.zero_mul, Nat.add_zero] using this 0
  induction vs with
  | nil => intro k; simp [ArrayAt, List.zipIdx]; exact Equiv.refl _
  | cons v rest ih =>
    intro k
    simp only [ArrayAt_cons, List.zipIdx_cons, bigSep_cons]
    have hstep : o + k * sizeofTy tags el + sizeofTy tags el =
        o + (k + 1) * sizeofTy tags el := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hstep]
    exact psep_congr (Equiv.refl _) (ih (k + 1))

/-! ## 2. Singly-Linked List Segments & Null-Terminated Lists (`LSeg`, `LList`) -/

/-- Singly-linked list segment from pointer `hd` to pointer `tl` carrying abstract elements `xs`,
parametric over any node predicate `node : BlockId → α → Val → PProp` (supports both boxed heap
nodes and intrusive C list structs such as `nghttp3_opl`, `curl`, and `openssl`). -/
def LSeg {α : Type _} (node : BlockId → α → Val → PProp) : Val → Val → List α → PProp
  | hd, tl, [] => ⌜hd = tl⌝
  | hd, tl, x :: xs =>
    pexists fun (b : BlockId) =>
      pexists fun (nxt : Val) =>
        ⌜hd = .ptr b 0⌝ ∗ node b x nxt ∗ LSeg node nxt tl xs

/-- Null-terminated singly-linked list (`LSeg` ending at `.null`). -/
abbrev LList {α : Type _} (node : BlockId → α → Val → PProp) (hd : Val) (xs : List α) : PProp :=
  LSeg node hd .null xs

@[simp] theorem lseg_nil {α : Type _} (node : BlockId → α → Val → PProp) (hd tl : Val) :
    LSeg node hd tl [] = ⌜hd = tl⌝ := rfl

theorem lseg_nil_refl {α : Type _} (node : BlockId → α → Val → PProp) (p : Val) :
    pemp ⊢ LSeg node p p [] :=
  ppure_intro rfl

theorem lseg_cons_iff {α : Type _} (node : BlockId → α → Val → PProp)
    (hd tl : Val) (x : α) (xs : List α) :
    LSeg node hd tl (x :: xs) ⊣⊢
      pexists fun b => pexists fun nxt =>
        ⌜hd = .ptr b 0⌝ ∗ node b x nxt ∗ LSeg node nxt tl xs :=
  Equiv.refl _

theorem lseg_cons {α : Type _} (node : BlockId → α → Val → PProp)
    (b : BlockId) (x : α) (nxt tl : Val) (xs : List α) :
    node b x nxt ∗ LSeg node nxt tl xs ⊢ LSeg node (.ptr b 0) tl (x :: xs) :=
  pexists_intro b (pexists_intro nxt (psep_pure_intro_left rfl (Entails.refl _)))

/-- **Transitivity of list segments (`lseg_append`)**: concatenates `LSeg p q xs` and
`LSeg q r ys` into `LSeg p r (xs ++ ys)`! -/
theorem lseg_append {α : Type _} (node : BlockId → α → Val → PProp)
    (p q r : Val) (xs ys : List α) :
    LSeg node p q xs ∗ LSeg node q r ys ⊢ LSeg node p r (xs ++ ys) := by
  induction xs generalizing p with
  | nil =>
    simp only [lseg_nil, List.nil_append]
    exact ppure_sep_left fun hpq => by subst hpq; exact Entails.refl _
  | cons x rest ih =>
    simp only [List.cons_append]
    refine (psep_exists_left _ _).mp.trans (pexists_elim fun b => ?_)
    refine (psep_exists_left _ _).mp.trans (pexists_elim fun nxt => ?_)
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    subst hp
    refine (psep_assoc _ _ _).mp.trans ?_
    refine (psep_mono_right (ih nxt)).trans ?_
    exact lseg_cons node b x nxt r (rest ++ ys)

/-- **Exact splitting of list segments (`lseg_split`)**: splits `LSeg p r (xs ++ ys)` at the
intermediate link pointer `q`. -/
theorem lseg_split {α : Type _} (node : BlockId → α → Val → PProp)
    (p r : Val) (xs ys : List α) :
    LSeg node p r (xs ++ ys) ⊢
      pexists fun q => LSeg node p q xs ∗ LSeg node q r ys := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, lseg_nil]
    exact pexists_intro p (psep_pure_intro_left rfl (Entails.refl _))
  | cons x rest ih =>
    simp only [List.cons_append]
    refine pexists_elim fun b => pexists_elim fun nxt => ppure_sep_left fun hp => ?_
    subst hp
    refine (psep_mono_right (ih nxt)).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun q => ?_)
    refine pexists_intro q ?_
    refine (psep_assoc _ _ _).mpr.trans ?_
    exact psep_mono_left (lseg_cons node b x nxt q rest)

/-- Append a single node to the tail of a list segment (`lseg_snoc`). -/
theorem lseg_snoc {α : Type _} (node : BlockId → α → Val → PProp)
    (p tl : Val) (b : BlockId) (x : α) (xs : List α) :
    LSeg node p (.ptr b 0) xs ∗ node b x tl ⊢ LSeg node p tl (xs ++ [x]) := by
  have h1 : node b x tl ⊢ LSeg node (.ptr b 0) tl [x] :=
    (psep_emp_right _).mpr.trans <|
      (psep_mono_right (lseg_nil_refl node tl)).trans (lseg_cons node b x tl tl [])
  exact (psep_mono_right h1).trans (lseg_append node p (.ptr b 0) tl xs [x])

theorem llist_nil {α : Type _} (node : BlockId → α → Val → PProp) :
    LList node .null [] ⊣⊢ pemp := by
  apply Equiv.of_entails
  · exact fun h hp => hp.2
  · exact lseg_nil_refl node .null

theorem llist_empty_of_null {α : Type _} (node : BlockId → α → Val → PProp) (xs : List α) :
    LList node .null xs ⊢ ⌜xs = []⌝ := by
  cases xs with
  | nil => exact fun h hp => ⟨rfl, hp.2⟩
  | cons x rest =>
    refine pexists_elim fun b => pexists_elim fun nxt => ppure_sep_left fun hEq => ?_
    cases hEq

theorem llist_nonempty_of_ptr {α : Type _} (node : BlockId → α → Val → PProp)
    (b : BlockId) (o : Int64) (xs : List α) :
    LList node (.ptr b o) xs ⊢ ⌜xs ≠ []⌝ ∗ LList node (.ptr b o) xs := by
  cases xs with
  | nil =>
    intro h hp
    cases hp.1
  | cons x rest =>
    exact psep_pure_intro_left (List.cons_ne_nil x rest) (Entails.refl _)

/-- **Push onto head of `LList`** (`hd' = .ptr b 0`). -/
theorem llist_push {α : Type _} (node : BlockId → α → Val → PProp)
    (b : BlockId) (x : α) (hd : Val) (xs : List α) :
    node b x hd ∗ LList node hd xs ⊢ LList node (.ptr b 0) (x :: xs) :=
  lseg_cons node b x hd .null xs

/-- **Pop from head of non-empty `LList`**, exposing head block `b`, node resource, and tail list. -/
theorem llist_pop {α : Type _} (node : BlockId → α → Val → PProp)
    (hd : Val) (x : α) (xs : List α) :
    LList node hd (x :: xs) ⊢
      pexists fun b => pexists fun nxt =>
        ⌜hd = .ptr b 0⌝ ∗ node b x nxt ∗ LList node nxt xs :=
  Entails.refl _

/-- **Magic-wand head borrow on `LList`**: focuses the head node for in-place mutation while
keeping the tail list behind a `-∗` restoration wand! -/
theorem llist_focus_head_wand {α : Type _} (node : BlockId → α → Val → PProp)
    (b : BlockId) (x : α) (xs : List α) :
    LList node (.ptr b 0) (x :: xs) ⊢
      pexists fun nxt =>
        node b x nxt ∗
        pforall fun x' => node b x' nxt -∗ LList node (.ptr b 0) (x' :: xs) := by
  refine pexists_elim fun b' => pexists_elim fun nxt => ppure_sep_left fun hEq => ?_
  injection hEq with hb _
  subst hb
  refine pexists_intro nxt ?_
  refine psep_mono_right (pforall_intro fun x' => pwand_intro ?_)
  exact (psep_comm _ _).mp.trans (llist_push node b x' nxt xs)

/-! ## 3. Growable Byte Buffers (`GrowBuf`) & Typed Dynamic Vectors (`DynVec`) -/

/-! ### Helper Transitions: Typed Write into `Uninit` & `ArrayAt ↔ PointsToRaw` Bridge -/

private theorem align_add_mul {base o al sz k : Nat}
    (hal : (base + o) % al = 0) (hdiv : al ∣ sz) :
    (base + (o + k * sz)) % al = 0 := by
  rcases hdiv with ⟨c, rfl⟩
  have h1 : base + (o + k * (al * c)) = (base + o) + al * (k * c) := by
    rw [← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm k al, Nat.mul_assoc]
  rw [h1, Nat.add_mul_mod_self_left, hal]

/-- Concrete typed `Sem.writeVal` directly into an `Uninit` byte slice of size `sizeofTy tags ty`,
upgrading it into an initialized `PointsTo tags b o Frac.full ty v'` while framing `R` untouched! -/
theorem PCMSt.writeVal_uninit {m : Mem} {tags : TypeEnv} {b o : Nat} {bm : BlockMeta}
    {ty : CTy} {v' : Val} {bs' : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ Uninit b o (sizeofTy tags ty) ∗ R) F)
    (hrw : bm.perm = .rw)
    (hnc : ty.isConst = false)
    (henc' : encodeTyped? ty v' = some bs')
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags ty = 0)
    (hbound : o + sizeofTy tags ty ≤ bm.size) :
    ∃ m', Sem.writeVal m b (Int64.ofInt (o : Int)) ty v' = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v' ∗ R) F := by
  have ⟨hlen', hpos'⟩ := encodeTyped?_length tags henc'
  obtain ⟨m1, hwb, hs1⟩ := PCMSt.writeBytes_uninit hs hrw hlen' hpos'
  -- Wait: we need `Sem.writeVal m ... = some m1`, which equals `m.writeBytes b o bs'`
  -- once alignment and liveness are established!
  -- Extract `blk` and prove `Sem.writeVal m = some m1` cleanly by unfolding `Uninit` into
  -- `PointsToRaw b o full bs0`, reusing `PCMSt.writeVal`? Wait: `bs0` might contain `.undef`,
  -- so prove `Sem.writeVal m ... = some m1` directly using `hwb` + `hs`!
  have hUn : PCMSt m (pexists fun bs0 =>
      ⌜bs0.length = sizeofTy tags ty⌝ ∗
      BlockInfo b bm ∗ PointsToRaw b o Frac.full bs0 ∗ R) F := by
    refine hs.conseq ?_
    refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs0 => ?_)
    refine pexists_intro bs0 ?_
    refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
    exact (psep_left_comm _ _ _).mp
  obtain ⟨_, ⟨bs0, hP, hBody, _, rfl, ⟨hbs0Len, rfl⟩, hBodyVal⟩, hH⟩ := hUn
  rw [Heaplet.op_empty_left] at hH
  obtain ⟨_, hMB, hcM, rfl, rfl, hB, hR, hcBR, rfl, rfl, _⟩ := hBodyVal
  have hHB : Heaplet.Holds m (Heaplet.bytesSlice b o Frac.full bs0)
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.op hR F)) := by
    have ⟨hcMB, hcMBR⟩ := Heaplet.compat_op_right hcBR hcM
    rw [← Heaplet.op_assoc] at hH
    have h1 := hH.assoc_in hcMBR
    rw [Heaplet.op_comm hcMB] at h1
    exact h1.assoc_in hcMB.symm
  have hpos0 : 0 < bs0.length := by omega
  have hlive : ∃ blk, m.blocks b = some blk ∧ o < blk.size := by
    have e0 : (Heaplet.bytesSlice b o Frac.full bs0).bytes (b, o) =
        some (Frac.full, bs0[0]'hpos0) := by
      unfold Heaplet.bytesSlice
      simp only [Nat.le_refl, Nat.lt_add_of_pos_right hpos0, and_self, ↓reduceDIte,
        Nat.sub_self]
    obtain ⟨blk, hbl, hlt, _⟩ := hHB.byte e0
    exact ⟨blk, hbl, hlt⟩
  obtain ⟨blk, hbl, hlt⟩ := hlive
  have hoLt : o < ptrDiffLimit := Nat.lt_trans hlt blk.sizeLt
  have hoff : (Int64.ofInt (o : Int)).toInt = (o : Int) := by
    rw [ptrDiffLimit_val] at hoLt
    exact int64_ofInt_toInt (by omega) (by omega)
  have hbase : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [hoff]; omega
  have hbmEq : BlockMeta.ofBlock blk = bm :=
    (hH.drop_right hcM).meta_eq (by simp [Heaplet.metaOnly]) hbl
  have hbaEq : blk.baseAddr = bm.baseAddr := by
    have := congrArg BlockMeta.baseAddr hbmEq; simpa [BlockMeta.ofBlock] using this
  have hwrite : Sem.writeVal m b (Int64.ofInt (o : Int)) ty v' = some m1 := by
    rw [← writeVal_unqual hnc]
    have hencCopy := henc'
    unfold encodeTyped? at hencCopy
    cases hsk : scalarKind? ty with
    | none => rw [hsk] at hencCopy; cases hencCopy
    | some sk =>
      rw [hsk] at hencCopy
      simp only [Option.bind_some] at hencCopy
      have halSc := alignofTy_scalar tags hsk
      rw [halSc] at hal
      have hAlign : Mem.isAligned blk (Int64.ofInt (o : Int)) sk.bytes = true := by
        rw [isAligned_iff]
        refine ⟨by omega, ScalarKind.bytes_pos sk, ?_⟩
        rw [hbase, hbaEq]; exact hal
      unfold scalarKind? at hsk
      cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
      · subst hsk
        cases v' with
        | int k' bv =>
          simp only [encodeScalar?] at hencCopy
          split at hencCopy
          · next heqk =>
            subst heqk
            simp only [Option.some.injEq] at hencCopy; subst hencCopy
            unfold Sem.writeVal
            simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, CTy.intKind?,
              valAsInt?, bind, Option.bind]
            have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) k'.align = true := hAlign
            simp only [hAl', guard_true]
            have hbv : BitVec.ofInt k'.bits (if k'.signed then bv.toInt else (bv.toNat : Int)) = bv := by
              by_cases hsgn : k'.signed
              · simp [hsgn, BitVec.ofInt_toInt]
              · simp [hsgn]
            rw [hbv]; exact hwb
          · cases hencCopy
        | _ => cases hencCopy
      · subst hsk
        cases v' with
        | null =>
          simp only [encodeScalar?, Option.some.injEq] at hencCopy; subst hencCopy
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | ptr pb poff =>
          simp only [encodeScalar?, Option.some.injEq] at hencCopy; subst hencCopy
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | _ => cases hencCopy
      · rename_i tag u
        subst hsk
        cases u
        · simp only [Bool.false_eq_true, ↓reduceIte] at hencCopy hAlign
          cases v' with
          | int k' bv =>
            simp only [encodeScalar?] at hencCopy
            split at hencCopy
            · next heqk =>
              subst heqk
              simp only [Option.some.injEq] at hencCopy; subst hencCopy
              unfold Sem.writeVal
              simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, CTy.intKind?,
                Bool.false_eq_true, ↓reduceIte, valAsInt?, bind, Option.bind]
              have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.i32.align = true := hAlign
              simp only [hAl', guard_true]
              have hbv : BitVec.ofInt IntKind.i32.bits bv.toInt = bv := BitVec.ofInt_toInt
              simp only [IntKind.signed, ↓reduceIte, hbv]; exact hwb
            · cases hencCopy
          | _ => cases hencCopy
        · simp only [↓reduceIte] at hencCopy hAlign
          cases v' with
          | int k' bv =>
            simp only [encodeScalar?] at hencCopy
            split at hencCopy
            · next heqk =>
              subst heqk
              simp only [Option.some.injEq] at hencCopy; subst hencCopy
              unfold Sem.writeVal
              simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, CTy.intKind?,
                ↓reduceIte, valAsInt?, bind, Option.bind]
              have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) IntKind.u32.align = true := hAlign
              simp only [hAl', guard_true]
              simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hwb
            · cases hencCopy
          | _ => cases hencCopy
      · subst hsk
        cases v' with
        | null =>
          simp only [encodeScalar?, Option.some.injEq] at hencCopy; subst hencCopy
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | fnPtr sym =>
          simp only [encodeScalar?, Option.some.injEq] at hencCopy; subst hencCopy
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, guard_true, hbl, CTy.unqual, bind, Option.bind]
          have hAl' : Mem.isAligned blk (Int64.ofInt (o : Int)) 8 = true := hAlign
          simp only [hAl', guard_true]; exact hwb
        | _ => cases hencCopy
  refine ⟨m1, hwrite, hs1.conseq ?_⟩
  calc BlockInfo b bm ∗ PointsToRaw b o Frac.full bs' ∗ R
      ⊢ (BlockInfo b bm ∗ PointsToRaw b o Frac.full bs') ∗ R := (psep_assoc _ _ _).mpr
    _ ⊢ (BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v') ∗ R :=
        psep_mono_left (PointsTo_iff_raw henc' hal (by rw [hlen']; exact hbound)).mpr
    _ ⊢ BlockInfo b bm ∗ PointsTo tags b o Frac.full ty v' ∗ R := (psep_assoc _ _ _).mp

/-- Encode a list of scalar values of type `el` into their concatenated LP64 bytes. -/
def encodeArray? (el : CTy) : List Val → Option (List MemByte)
  | [] => some []
  | v :: rest => do
    let bs ← encodeTyped? el v
    let tl ← encodeArray? el rest
    return bs ++ tl

theorem encodeArray?_length (tags : TypeEnv) {el : CTy} {vs : List Val} {raw : List MemByte}
    (h : encodeArray? el vs = some raw) :
    raw.length = vs.length * sizeofTy tags el := by
  induction vs generalizing raw with
  | nil => simp [encodeArray?] at h; subst h; simp
  | cons v rest ih =>
    simp only [encodeArray?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨bs, hbs, tl, htl, rfl⟩ := h
    have h1 := (encodeTyped?_length tags hbs).1
    have h2 := ih htl
    simp only [List.length_append, List.length_cons, h1, h2]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Expose the exact concatenated raw bytes underlying `BlockInfo b bm ∗ ArrayAt tags b o q el vs`. -/
theorem ArrayAt_to_raw_with_meta {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {el : CTy} {vs : List Val} :
    BlockInfo b bm ∗ ArrayAt tags b o q el vs ⊢
      pexists fun raw =>
        ⌜encodeArray? el vs = some raw⌝ ∗ BlockInfo b bm ∗ PointsToRaw b o q raw := by
  induction vs generalizing o with
  | nil =>
    simp only [ArrayAt_nil]
    refine pexists_intro [] (psep_pure_intro_left rfl ?_)
    exact (psep_emp_right _).mp.trans ((psep_emp_right _).mpr.trans (psep_mono_right (PointsToRaw_nil b o q).mpr))
  | cons v rest ih =>
    simp only [ArrayAt_cons]
    have hhead : BlockInfo b bm ∗ PointsTo tags b o q el v ⊢
        pexists fun bs => ⌜encodeTyped? el v = some bs⌝ ∗ BlockInfo b bm ∗ PointsToRaw b o q bs := by
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
      refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
      refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
      refine (psep_assoc _ _ _).mpr.trans ?_
      refine (psep_mono_left (BlockInfo_agree b bm bm')).trans ?_
      refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun _ => ?_)
      exact pexists_intro bs (psep_pure_intro_left hp.1 (Entails.refl _))
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine (psep_mono_left hhead).trans ?_
    refine (psep_exists_left _ _).mp.trans (pexists_elim fun bs => ?_)
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hbs => ?_)
    refine (psep_assoc _ _ _).mp.trans ?_
    refine (psep_left_comm _ _ _).mp.trans ?_
    refine (psep_mono_right (ih (o := o + sizeofTy tags el))).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun tl => ?_)
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun htl => ?_)
    have hlenBs : bs.length = sizeofTy tags el := (encodeTyped?_length tags hbs).1
    have henc : encodeArray? el (v :: rest) = some (bs ++ tl) := by
      simp [encodeArray?, hbs, htl]
    refine pexists_intro (bs ++ tl) (psep_pure_intro_left henc ?_)
    refine (psep_left_comm _ _ _).mp.trans ?_
    refine psep_mono_right ?_
    rw [← hlenBs]
    exact (PointsToRaw_append b o q bs tl).mpr

/-- Reconstruct `BlockInfo b bm ∗ ArrayAt tags b o q el vs` from `BlockInfo b bm ∗ PointsToRaw b o q raw`
given matching alignment, element-size divisibility, and block bounds! -/
theorem ArrayAt_of_raw_with_meta {tags : TypeEnv} {b o : Nat} {bm : BlockMeta} {q : Frac}
    {el : CTy} {vs : List Val} {raw : List MemByte}
    (henc : encodeArray? el vs = some raw)
    (hal : (bm.baseAddr.toNat + o) % alignofTy tags el = 0)
    (hdiv : alignofTy tags el ∣ sizeofTy tags el)
    (hbound : o + vs.length * sizeofTy tags el ≤ bm.size) :
    BlockInfo b bm ∗ PointsToRaw b o q raw ⊢
      BlockInfo b bm ∗ ArrayAt tags b o q el vs := by
  induction vs generalizing o raw with
  | nil =>
    simp only [encodeArray?, Option.some.injEq] at henc; subst henc
    simp only [ArrayAt_nil]
    exact psep_mono_right (PointsToRaw_nil b o q).mp
  | cons v rest ih =>
    simp only [encodeArray?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at henc
    obtain ⟨bs, hbs, tl, htl, rfl⟩ := henc
    have hlenBs : bs.length = sizeofTy tags el := (encodeTyped?_length tags hbs).1
    have hmul : (rest.length + 1) * sizeofTy tags el =
        sizeofTy tags el + rest.length * sizeofTy tags el := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simp only [List.length_cons, hmul] at hbound
    have halNext : (bm.baseAddr.toNat + (o + sizeofTy tags el)) % alignofTy tags el = 0 := by
      simpa [Nat.one_mul] using align_add_mul (k := 1) hal hdiv
    refine (psep_mono_right (PointsToRaw_append b o q bs tl).mp).trans ?_
    rw [hlenBs]
    refine (psep_assoc _ _ _).mpr.trans ?_
    refine (psep_mono_left (PointsTo_iff_raw hbs hal (by rw [hlenBs]; omega)).mpr).trans ?_
    refine (psep_assoc _ _ _).mp.trans ?_
    refine (psep_left_comm _ _ _).mp.trans ?_
    refine (psep_mono_right (ih htl halNext (by omega))).trans ?_
    exact (psep_left_comm _ _ _).mp

/-- Downgrade `BlockInfo b bm ∗ ArrayAt tags b o Frac.full el vs` to `BlockInfo b bm ∗ Uninit b o (vs.length * sz)`. -/
theorem ArrayAt_to_Uninit_with_meta {tags : TypeEnv} {b o : Nat} {bm : BlockMeta}
    {el : CTy} {vs : List Val} :
    BlockInfo b bm ∗ ArrayAt tags b o Frac.full el vs ⊢
      BlockInfo b bm ∗ Uninit b o (vs.length * sizeofTy tags el) := by
  refine ArrayAt_to_raw_with_meta.trans (pexists_elim fun raw => ppure_sep_left fun henc => ?_)
  have hlen : raw.length = vs.length * sizeofTy tags el := encodeArray?_length tags henc
  exact psep_mono_right (pexists_intro raw (psep_pure_intro_left hlen (Entails.refl _)))

/-! ### Growable Byte Buffer (`GrowBuf`) -/

/-- Growable heap byte buffer (`curl` `dynbuf`, `libpsl`) of capacity `cap` storing initialized
prefix `bs` (`bs.length ≤ cap`) followed by `cap - bs.length` uninitialized spare bytes. -/
def GrowBuf (b : BlockId) (bm : BlockMeta) (cap : Nat) (bs : List MemByte) : PProp :=
  ⌜bm.size = cap ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ bs.length ≤ cap⌝ ∗
  Dealloc b cap .heap ∗ BlockInfo b bm ∗
  PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length)

/-- Initialize an empty `GrowBuf` directly from a freshly `malloc`'d heap block. -/
theorem GrowBuf_of_alloc {b cap : Nat} {bm : BlockMeta} {raw : List MemByte}
    (hsz : bm.size = cap) (hrw : bm.perm = .rw) (hkind : bm.kind = .heap)
    (hlen : raw.length = cap) :
    Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full raw ⊢
      GrowBuf b bm cap [] := by
  refine psep_pure_intro_left ⟨hsz, hrw, hkind, Nat.zero_le cap⟩ ?_
  refine psep_mono_right (psep_mono_right ?_)
  refine (psep_emp_left _).mpr.trans ?_
  refine psep_mono (PointsToRaw_nil b 0 Frac.full).mpr ?_
  simpa [Nat.sub_zero, hlen] using PointsToRaw_to_Uninit b 0 raw

/-- Push one byte into a `GrowBuf` with remaining capacity (`bs.length < cap`), consuming
1 byte of `Uninit` via `m.writeBytes` and extending `bs` to `bs ++ [x]`. -/
theorem PCMSt.growBuf_push_in_cap {m : Mem} {b cap : Nat} {bm : BlockMeta}
    {bs : List MemByte} {x : MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (GrowBuf b bm cap bs ∗ R) F)
    (hlt : bs.length < cap) :
    ∃ m', m.writeBytes b (Int64.ofInt (bs.length : Int)) [x] = some m' ∧
      PCMSt m' (GrowBuf b bm cap (bs ++ [x]) ∗ R) F := by
  have hs1 : PCMSt m (⌜bm.size = cap ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ bs.length ≤ cap⌝ ∗
      (BlockInfo b bm ∗ Uninit b bs.length 1 ∗
        (Dealloc b cap .heap ∗ PointsToRaw b 0 Frac.full bs ∗
          Uninit b (bs.length + 1) (cap - (bs.length + 1)) ∗ R))) F := by
    refine hs.conseq ?_
    unfold GrowBuf
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    refine psep_pure_intro_left hp ?_
    have hsplit : cap - bs.length = 1 + (cap - (bs.length + 1)) := by omega
    rw [hsplit]
    have hUn := (Uninit_add b bs.length 1 (cap - (bs.length + 1))).mp
    calc (Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
            Uninit b bs.length (1 + (cap - (bs.length + 1)))) ∗ R
        ⊢ (Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
            (Uninit b bs.length 1 ∗ Uninit b (bs.length + 1) (cap - (bs.length + 1)))) ∗ R :=
            psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_right hUn)))
      _ ⊢ BlockInfo b bm ∗ Uninit b bs.length 1 ∗
            (Dealloc b cap .heap ∗ PointsToRaw b 0 Frac.full bs ∗
              Uninit b (bs.length + 1) (cap - (bs.length + 1)) ∗ R) := by pcm_cancel
  obtain ⟨_, ⟨_, hBody, _, rfl, ⟨hp, rfl⟩, hBodyVal⟩, hH⟩ := hs1
  rw [Heaplet.op_empty_left] at hH
  obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes_uninit ⟨hBody, hBodyVal, hH⟩ hp.2.1 (bs' := [x]) rfl (by simp)
  refine ⟨m', hwb, hs'.conseq ?_⟩
  unfold GrowBuf
  have hlen' : (bs ++ [x]).length = bs.length + 1 := by simp
  have hp' : bm.size = cap ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ (bs ++ [x]).length ≤ cap :=
    ⟨hp.1, hp.2.1, hp.2.2.1, by omega⟩
  have hmerge : PointsToRaw b 0 Frac.full bs ∗ PointsToRaw b bs.length Frac.full [x] ⊢
      PointsToRaw b 0 Frac.full (bs ++ [x]) := by
    simpa [Nat.zero_add] using (PointsToRaw_append b 0 Frac.full bs [x]).mpr
  calc BlockInfo b bm ∗ PointsToRaw b bs.length Frac.full [x] ∗
        (Dealloc b cap .heap ∗ PointsToRaw b 0 Frac.full bs ∗
          Uninit b (bs.length + 1) (cap - (bs.length + 1)) ∗ R)
      ⊢ (Dealloc b cap .heap ∗ BlockInfo b bm ∗
          (PointsToRaw b 0 Frac.full bs ∗ PointsToRaw b bs.length Frac.full [x]) ∗
          Uninit b (bs.length + 1) (cap - (bs.length + 1))) ∗ R := by pcm_cancel
    _ ⊢ (Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (bs ++ [x]) ∗
          Uninit b (bs ++ [x]).length (cap - (bs ++ [x]).length)) ∗ R := by
          rw [hlen']
          exact psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_left hmerge)))
    _ ⊢ (⌜bm.size = cap ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ (bs ++ [x]).length ≤ cap⌝ ∗
          Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (bs ++ [x]) ∗
          Uninit b (bs ++ [x]).length (cap - (bs ++ [x]).length)) ∗ R :=
          psep_mono_left (psep_pure_intro_left hp' (Entails.refl _))

/-- Heap deallocation (`free`) consuming `Dealloc b sz .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 full bs`
cleanly (dropping the old block's persistent metadata alongside its bytes and dealloc token). -/
theorem PCMSt.free_with_meta {m : Mem} {b sz : Nat} {bm : BlockMeta} {bs : List MemByte}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗ R) F)
    (hlen : bs.length = sz) :
    ∃ m', m.free b = some m' ∧ PCMSt m' R F := by
  obtain ⟨_, ⟨hD, hMBR, hcD, rfl, rfl, hM, hBR, hcM, rfl, rfl, hB, hR, hcBR, rfl, rfl, hr⟩, hH⟩ := hs
  have ⟨hcMB, hcMB_R⟩ := Heaplet.compat_op_right hcBR hcM
  have hcD' : Heaplet.Compat (Heaplet.deallocOnly b sz .heap)
      (Heaplet.op (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 Frac.full bs)) hR) := by
    rw [Heaplet.op_assoc]; exact hcD
  have ⟨_, hcDMB_R⟩ := Heaplet.compat_op_right hcMB_R hcD'
  rw [← Heaplet.op_assoc (Heaplet.metaOnly b bm), ← Heaplet.op_assoc] at hH
  have hdealloc : (Heaplet.op (Heaplet.deallocOnly b sz .heap)
      (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 Frac.full bs))).dealloc b =
      some (sz, .heap) := by
    simp [Heaplet.op, Heaplet.deallocOnly]
  have hfull : ∀ o < sz, ∃ v,
      (Heaplet.op (Heaplet.deallocOnly b sz .heap)
        (Heaplet.op (Heaplet.metaOnly b bm) (Heaplet.bytesSlice b 0 Frac.full bs))).bytes (b, o) =
        some (Frac.full, v) := by
    intro o ho
    refine ⟨bs[o]'(by omega), ?_⟩
    simp only [Heaplet.op, Heaplet.deallocOnly, Heaplet.metaOnly, Heaplet.bytesSlice]
    simp only [Nat.zero_le, Nat.zero_add, show o < bs.length by omega, and_self, ↓reduceDIte,
      Nat.sub_zero]
  obtain ⟨m', hf, hH'⟩ := hH.free hcDMB_R hdealloc hfull
  exact ⟨m', hf, hR, hr, hH'⟩

/-- Heap deallocation (`free`) consuming `Dealloc b sz .heap ∗ BlockInfo b bm ∗ Uninit b 0 sz`. -/
theorem PCMSt.free_uninit_with_meta {m : Mem} {b sz : Nat} {bm : BlockMeta}
    {R : PProp} {F : Heaplet}
    (hs : PCMSt m (Dealloc b sz .heap ∗ BlockInfo b bm ∗ Uninit b 0 sz ∗ R) F) :
    ∃ m', m.free b = some m' ∧ PCMSt m' R F := by
  have hs1 : PCMSt m (pexists fun bs => ⌜bs.length = sz⌝ ∗
      (Dealloc b sz .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗ R)) F := by
    refine hs.conseq ?_
    refine (psep_mono_right (psep_mono_right (psep_exists_left _ _).mp)).trans ?_
    refine (psep_mono_right (psep_exists_right _ _).mp).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun bs => ?_)
    refine pexists_intro bs ?_
    refine (psep_mono_right (psep_mono_right (psep_assoc _ _ _).mp)).trans ?_
    refine (psep_mono_right (psep_left_comm _ _ _).mp).trans ?_
    exact (psep_left_comm _ _ _).mp
  obtain ⟨_, ⟨bs, _, hBody, _, rfl, ⟨hlen, rfl⟩, hBodyVal⟩, hH⟩ := hs1
  rw [Heaplet.op_empty_left] at hH
  exact PCMSt.free_with_meta ⟨hBody, hBodyVal, hH⟩ hlen

/-- Concrete `realloc` growth for `GrowBuf`: allocates a fresh heap block `b'` of size `newCap ≥ cap`,
copies initialized prefix `bs` (`[0, bs.length)`), frees old block `b`, and returns
`GrowBuf b' bm' newCap bs ∗ R` with fresh `Uninit [bs.length, newCap)`! -/
theorem PCMSt.growBuf_realloc_grow {m : Mem} {b cap newCap align : Nat} {bm : BlockMeta}
    {bs : List MemByte} {base : UInt64} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (GrowBuf b bm cap bs ∗ R) F)
    (hgrow : cap ≤ newCap)
    (hsz : newCap < ptrDiffLimit) (hal : 0 < align) (hba : base.toNat % align = 0) :
    let res := m.alloc newCap align .rw .heap base (fun _ => .undef) hsz hal hba
    let b' := res.1
    let m1 := res.2
    let bm' : BlockMeta := ⟨newCap, align, .rw, .heap, base⟩
    ∃ m2 m3,
      (if 0 < bs.length then m1.readBytes b 0 bs.length = some bs ∧ m1.writeBytes b' 0 bs = some m2
       else m2 = m1) ∧
      m2.free b = some m3 ∧
      PCMSt m3 (GrowBuf b' bm' newCap bs ∗ R) F := by
  intro res b' m1 bm'
  have hsPure : PCMSt m (⌜bm.size = cap ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ bs.length ≤ cap⌝ ∗
      (Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
        Uninit b bs.length (cap - bs.length) ∗ R)) F := by
    refine hs.conseq ?_
    unfold GrowBuf
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    exact psep_pure_intro_left hp (by pcm_cancel)
  obtain ⟨_, ⟨_, hBody, _, rfl, ⟨hp, rfl⟩, hBodyVal⟩, hH⟩ := hsPure
  rw [Heaplet.op_empty_left] at hH
  have hs1 : PCMSt m1 (Dealloc b' newCap .heap ∗ BlockInfo b' bm' ∗
      PointsToRaw b' 0 Frac.full ((List.range newCap).map fun _ => .undef) ∗
      Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
      Uninit b bs.length (cap - bs.length) ∗ R) F :=
    PCMSt.alloc ⟨hBody, hBodyVal, hH⟩ newCap align .rw .heap base (fun _ => .undef) hsz hal hba
  have hInitUn : PointsToRaw b' 0 Frac.full ((List.range newCap).map fun _ => .undef) ⊢
      Uninit b' 0 bs.length ∗ Uninit b' bs.length (newCap - bs.length) := by
    have h1 := PointsToRaw_to_Uninit b' 0 ((List.range newCap).map fun _ => .undef)
    have hlen : ((List.range newCap).map fun _ => MemByte.undef).length = bs.length + (newCap - bs.length) := by
      simp; omega
    rw [hlen] at h1
    simpa [Nat.zero_add] using h1.trans (Uninit_add b' 0 bs.length (newCap - bs.length)).mp
  have hs1' : PCMSt m1 (BlockInfo b' bm' ∗ Uninit b' 0 bs.length ∗
      (Dealloc b' newCap .heap ∗ Uninit b' bs.length (newCap - bs.length) ∗
       Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
       Uninit b bs.length (cap - bs.length) ∗ R)) F := by
    refine hs1.conseq ?_
    refine (psep_mono_right (psep_mono_right (psep_mono_left hInitUn))).trans ?_
    pcm_cancel
  have hOldUn : PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length) ⊢ Uninit b 0 cap := by
    have h1 : PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length) ⊢
        Uninit b 0 bs.length ∗ Uninit b (0 + bs.length) (cap - bs.length) := by
      simpa [Nat.zero_add] using psep_mono_left (PointsToRaw_to_Uninit b 0 bs)
    have hcap : bs.length + (cap - bs.length) = cap := by omega
    have h2 : Uninit b 0 bs.length ∗ Uninit b (0 + bs.length) (cap - bs.length) ⊢ Uninit b 0 cap := by
      simpa [hcap] using (Uninit_add b 0 bs.length (cap - bs.length)).mpr
    exact h1.trans h2
  have hcopy : ∃ m2,
      (if 0 < bs.length then m1.readBytes b 0 bs.length = some bs ∧ m1.writeBytes b' 0 bs = some m2
       else m2 = m1) ∧
      PCMSt m2 (Dealloc b cap .heap ∗ BlockInfo b bm ∗ Uninit b 0 cap ∗
        (GrowBuf b' bm' newCap bs ∗ R)) F := by
    have hpNew : bm'.size = newCap ∧ bm'.perm = .rw ∧ bm'.kind = .heap ∧ bs.length ≤ newCap :=
      ⟨rfl, rfl, rfl, by omega⟩
    by_cases hpos : 0 < bs.length
    · have hrb : m1.readBytes b 0 bs.length = some bs := by
        have hsR : PCMSt m1 (PointsToRaw b 0 Frac.full bs ∗
            (BlockInfo b' bm' ∗ Uninit b' 0 bs.length ∗ Dealloc b' newCap .heap ∗
             Uninit b' bs.length (newCap - bs.length) ∗ Dealloc b cap .heap ∗
             BlockInfo b bm ∗ Uninit b bs.length (cap - bs.length) ∗ R)) F :=
          hs1'.conseq (by pcm_cancel)
        exact PCMSt.readBytes hsR hpos
      obtain ⟨m2, hwb, hs2⟩ := PCMSt.writeBytes_uninit hs1' (bm := bm') rfl (bs' := bs) rfl hpos
      have hwb0 : m1.writeBytes b' 0 bs = some m2 := hwb
      refine ⟨m2, by simp [hpos, hrb, hwb0], hs2.conseq ?_⟩
      unfold GrowBuf
      calc BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full bs ∗
            (Dealloc b' newCap .heap ∗ Uninit b' bs.length (newCap - bs.length) ∗
             Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
             Uninit b bs.length (cap - bs.length) ∗ R)
          ⊢ Dealloc b cap .heap ∗ BlockInfo b bm ∗
              (PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length)) ∗
              ((Dealloc b' newCap .heap ∗ BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full bs ∗
                Uninit b' bs.length (newCap - bs.length)) ∗ R) := by pcm_cancel
        _ ⊢ Dealloc b cap .heap ∗ BlockInfo b bm ∗ Uninit b 0 cap ∗
              ((⌜bm'.size = newCap ∧ bm'.perm = .rw ∧ bm'.kind = .heap ∧ bs.length ≤ newCap⌝ ∗
                Dealloc b' newCap .heap ∗ BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full bs ∗
                Uninit b' bs.length (newCap - bs.length)) ∗ R) :=
              psep_mono_right (psep_mono_right (psep_mono hOldUn
                (psep_mono_left (psep_pure_intro_left hpNew (Entails.refl _)))))
    · have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      refine ⟨m1, by simp, hs1'.conseq ?_⟩
      unfold GrowBuf
      have hU0 : Uninit b' 0 0 ⊢ PointsToRaw b' 0 Frac.full [] :=
        (Uninit_zero b' 0).mp.trans (PointsToRaw_nil b' 0 Frac.full).mpr
      calc BlockInfo b' bm' ∗ Uninit b' 0 0 ∗
            (Dealloc b' newCap .heap ∗ Uninit b' 0 (newCap - 0) ∗
             Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full [] ∗
             Uninit b 0 (cap - 0) ∗ R)
          ⊢ BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full [] ∗
            (Dealloc b' newCap .heap ∗ Uninit b' 0 (newCap - 0) ∗
             Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full [] ∗
             Uninit b 0 (cap - 0) ∗ R) := psep_mono_right (psep_mono_left hU0)
        _ ⊢ Dealloc b cap .heap ∗ BlockInfo b bm ∗
              (PointsToRaw b 0 Frac.full [] ∗ Uninit b 0 (cap - 0)) ∗
              ((Dealloc b' newCap .heap ∗ BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full [] ∗
                Uninit b' 0 (newCap - 0)) ∗ R) := by pcm_cancel
        _ ⊢ Dealloc b cap .heap ∗ BlockInfo b bm ∗ Uninit b 0 cap ∗
              ((⌜bm'.size = newCap ∧ bm'.perm = .rw ∧ bm'.kind = .heap ∧ ([] : List MemByte).length ≤ newCap⌝ ∗
                Dealloc b' newCap .heap ∗ BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full [] ∗
                Uninit b' 0 (newCap - 0)) ∗ R) :=
              psep_mono_right (psep_mono_right (psep_mono hOldUn
                (psep_mono_left (psep_pure_intro_left hpNew (Entails.refl _)))))
  obtain ⟨m2, hcopyEq, hs2⟩ := hcopy
  obtain ⟨m3, hfree, hs3⟩ := PCMSt.free_uninit_with_meta hs2
  exact ⟨m2, m3, hcopyEq, hfree, hs3⟩

/-- Free a `GrowBuf`, returning remaining frame `R`. -/
theorem PCMSt.growBuf_free {m : Mem} {b cap : Nat} {bm : BlockMeta}
    {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (GrowBuf b bm cap bs ∗ R) F) :
    ∃ m', m.free b = some m' ∧ PCMSt m' R F := by
  have hs1 : PCMSt m (Dealloc b cap .heap ∗ BlockInfo b bm ∗ Uninit b 0 cap ∗ R) F := by
    refine hs.conseq ?_
    unfold GrowBuf
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    have hOldUn : PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length) ⊢ Uninit b 0 cap := by
      have h1 : PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length) ⊢
          Uninit b 0 bs.length ∗ Uninit b (0 + bs.length) (cap - bs.length) := by
        simpa [Nat.zero_add] using psep_mono_left (PointsToRaw_to_Uninit b 0 bs)
      have hcap : bs.length + (cap - bs.length) = cap := by omega
      have h2 : Uninit b 0 bs.length ∗ Uninit b (0 + bs.length) (cap - bs.length) ⊢ Uninit b 0 cap := by
        simpa [hcap] using (Uninit_add b 0 bs.length (cap - bs.length)).mpr
      exact h1.trans h2
    calc (Dealloc b cap .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full bs ∗
            Uninit b bs.length (cap - bs.length)) ∗ R
        ⊢ Dealloc b cap .heap ∗ BlockInfo b bm ∗
            (PointsToRaw b 0 Frac.full bs ∗ Uninit b bs.length (cap - bs.length)) ∗ R := by pcm_cancel
      _ ⊢ Dealloc b cap .heap ∗ BlockInfo b bm ∗ Uninit b 0 cap ∗ R :=
            psep_mono_right (psep_mono_right (psep_mono_left hOldUn))
  exact PCMSt.free_uninit_with_meta hs1

/-! ### Typed Dynamic Vector (`DynVec`) -/

/-- Typed heap-allocated dynamic vector (`libpsl`, `curl`) of element type `el` and capacity `cap`:
owns `Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 full el vs ∗ Uninit [len * sz, cap * sz)`. -/
def DynVec (tags : TypeEnv) (b : BlockId) (bm : BlockMeta) (el : CTy)
    (cap : Nat) (vs : List Val) : PProp :=
  let sz := sizeofTy tags el
  ⌜bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧
   bm.baseAddr.toNat % alignofTy tags el = 0 ∧
   alignofTy tags el ∣ sz ∧
   vs.length ≤ cap⌝ ∗
  Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
  ArrayAt tags b 0 Frac.full el vs ∗
  Uninit b (vs.length * sz) ((cap - vs.length) * sz)

/-- Initialize an empty `DynVec` from a freshly `malloc`'d heap block. -/
theorem DynVec_of_alloc {tags : TypeEnv} {b cap : Nat} {bm : BlockMeta} {el : CTy}
    {raw : List MemByte}
    (hsz : bm.size = cap * sizeofTy tags el)
    (hrw : bm.perm = .rw) (hkind : bm.kind = .heap)
    (hal : bm.baseAddr.toNat % alignofTy tags el = 0)
    (hdiv : alignofTy tags el ∣ sizeofTy tags el)
    (hlen : raw.length = cap * sizeofTy tags el) :
    Dealloc b (cap * sizeofTy tags el) .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full raw ⊢
      DynVec tags b bm el cap [] := by
  unfold DynVec
  refine psep_pure_intro_left ⟨hsz, hrw, hkind, hal, hdiv, Nat.zero_le cap⟩ ?_
  refine psep_mono_right (psep_mono_right ?_)
  simp only [ArrayAt_nil, List.length_nil, Nat.zero_mul, Nat.sub_zero]
  refine (psep_emp_left _).mpr.trans (psep_mono_right ?_)
  simpa [hlen] using PointsToRaw_to_Uninit b 0 raw

/-- **In-capacity push into `DynVec` (`PCMSt.dynVec_push_in_cap`)**:
consumes 1 element (`sizeofTy tags el` bytes) from the trailing `Uninit` slack, writes `v` via
`Sem.writeVal` at offset `vs.length * sizeofTy tags el`, and extends the initialized `ArrayAt`
prefix to `vs ++ [v]`! -/
theorem PCMSt.dynVec_push_in_cap {m : Mem} {tags : TypeEnv} {b cap : Nat} {bm : BlockMeta}
    {el : CTy} {vs : List Val} {v : Val} {bs : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (DynVec tags b bm el cap vs ∗ R) F)
    (hlt : vs.length < cap)
    (hnc : el.isConst = false)
    (henc : encodeTyped? el v = some bs) :
    let sz := sizeofTy tags el
    ∃ m', Sem.writeVal m b (Int64.ofInt ((vs.length * sz) : Int)) el v = some m' ∧
      PCMSt m' (DynVec tags b bm el cap (vs ++ [v]) ∗ R) F := by
  intro sz
  have hs1 : PCMSt m (⌜bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧
      bm.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧ vs.length ≤ cap⌝ ∗
      (BlockInfo b bm ∗ Uninit b (vs.length * sz) sz ∗
        (Dealloc b (cap * sz) .heap ∗ ArrayAt tags b 0 Frac.full el vs ∗
          Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) ∗ R))) F := by
    refine hs.conseq ?_
    unfold DynVec
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    refine psep_pure_intro_left hp ?_
    have hsplit : (cap - vs.length) * sz = sz + (cap - (vs.length + 1)) * sz := by
      have h1 : cap - vs.length = 1 + (cap - (vs.length + 1)) := by omega
      rw [h1, Nat.add_mul, Nat.one_mul]
    have hoff : vs.length * sz + sz = (vs.length + 1) * sz := by
      rw [Nat.add_mul, Nat.one_mul]
    have hUn : Uninit b (vs.length * sz) ((cap - vs.length) * sz) ⊢
        Uninit b (vs.length * sz) sz ∗ Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) := by
      rw [hsplit, ← hoff]
      exact (Uninit_add b (vs.length * sz) sz ((cap - (vs.length + 1)) * sz)).mp
    calc (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs ∗
            Uninit b (vs.length * sz) ((cap - vs.length) * sz)) ∗ R
        ⊢ (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs ∗
            (Uninit b (vs.length * sz) sz ∗
              Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz))) ∗ R :=
            psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_right hUn)))
      _ ⊢ BlockInfo b bm ∗ Uninit b (vs.length * sz) sz ∗
            (Dealloc b (cap * sz) .heap ∗ ArrayAt tags b 0 Frac.full el vs ∗
              Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) ∗ R) := by pcm_cancel
  obtain ⟨_, ⟨_, hBody, _, rfl, ⟨hp, rfl⟩, hBodyVal⟩, hH⟩ := hs1
  rw [Heaplet.op_empty_left] at hH
  have halEl : (bm.baseAddr.toNat + vs.length * sz) % alignofTy tags el = 0 := by
    have h0 : (bm.baseAddr.toNat + 0) % alignofTy tags el = 0 := by simpa using hp.2.2.2.1
    simpa [Nat.zero_add] using align_add_mul (k := vs.length) h0 hp.2.2.2.2.1
  have hboundEl : vs.length * sz + sz ≤ bm.size := by
    rw [hp.1]
    have : (vs.length + 1) * sz ≤ cap * sz := Nat.mul_le_mul_right sz (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  obtain ⟨m', hwr, hs'⟩ := PCMSt.writeVal_uninit ⟨hBody, hBodyVal, hH⟩ hp.2.1 hnc henc halEl hboundEl
  refine ⟨m', hwr, hs'.conseq ?_⟩
  unfold DynVec
  have hlen' : (vs ++ [v]).length = vs.length + 1 := by simp
  have hp' : bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧
      bm.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧
      (vs ++ [v]).length ≤ cap :=
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, by omega⟩
  have hArrMerge : ArrayAt tags b 0 Frac.full el vs ∗ PointsTo tags b (vs.length * sz) Frac.full el v ⊢
      ArrayAt tags b 0 Frac.full el (vs ++ [v]) := by
    have h1 := (ArrayAt_append tags b 0 Frac.full el vs [v]).mpr
    have h2 : PointsTo tags b (vs.length * sz) Frac.full el v ⊢
        ArrayAt tags b (0 + vs.length * sz) Frac.full el [v] := by
      simpa [Nat.zero_add] using (ArrayAt_singleton tags b (vs.length * sz) Frac.full el v).mpr
    exact (psep_mono_right h2).trans h1
  calc BlockInfo b bm ∗ PointsTo tags b (vs.length * sz) Frac.full el v ∗
        (Dealloc b (cap * sz) .heap ∗ ArrayAt tags b 0 Frac.full el vs ∗
          Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) ∗ R)
      ⊢ (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
          (ArrayAt tags b 0 Frac.full el vs ∗ PointsTo tags b (vs.length * sz) Frac.full el v) ∗
          Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz)) ∗ R := by pcm_cancel
    _ ⊢ (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el (vs ++ [v]) ∗
          Uninit b ((vs ++ [v]).length * sz) ((cap - (vs ++ [v]).length) * sz)) ∗ R := by
          rw [hlen']
          exact psep_mono_left (psep_mono_right (psep_mono_right (psep_mono_left hArrMerge)))
    _ ⊢ (⌜bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧
          bm.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧
          (vs ++ [v]).length ≤ cap⌝ ∗
          Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el (vs ++ [v]) ∗
          Uninit b ((vs ++ [v]).length * sz) ((cap - (vs ++ [v]).length) * sz)) ∗ R :=
          psep_mono_left (psep_pure_intro_left hp' (Entails.refl _))

/-- Pop the last element of a `DynVec`, returning its slot to the trailing `Uninit` slack. -/
theorem dynVec_pop {tags : TypeEnv} {b cap : Nat} {bm : BlockMeta} {el : CTy}
    {vs : List Val} {last : Val} :
    DynVec tags b bm el cap (vs ++ [last]) ⊢ DynVec tags b bm el cap vs := by
  unfold DynVec
  let sz := sizeofTy tags el
  dsimp only
  refine ppure_sep_left fun hp => ?_
  have hlen : (vs ++ [last]).length = vs.length + 1 := by simp
  have hle : vs.length ≤ cap := by omega
  have hp' : bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧
      bm.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧ vs.length ≤ cap :=
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hle⟩
  refine psep_pure_intro_left hp' ?_
  rw [hlen]
  have hArrSplit : ArrayAt tags b 0 Frac.full el (vs ++ [last]) ⊢
      ArrayAt tags b 0 Frac.full el vs ∗ ArrayAt tags b (vs.length * sz) Frac.full el [last] := by
    simpa [Nat.zero_add] using (ArrayAt_append tags b 0 Frac.full el vs [last]).mp
  have hLastUn : BlockInfo b bm ∗ ArrayAt tags b (vs.length * sz) Frac.full el [last] ⊢
      BlockInfo b bm ∗ Uninit b (vs.length * sz) sz := by
    simpa [List.length_singleton, Nat.one_mul] using
      (ArrayAt_to_Uninit_with_meta (tags := tags) (b := b) (o := vs.length * sz) (bm := bm) (el := el) (vs := [last]))
  have hMergeUn : Uninit b (vs.length * sz) sz ∗
      Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) ⊢
      Uninit b (vs.length * sz) ((cap - vs.length) * sz) := by
    have hoff : vs.length * sz + sz = (vs.length + 1) * sz := by rw [Nat.add_mul, Nat.one_mul]
    have htot : sz + (cap - (vs.length + 1)) * sz = (cap - vs.length) * sz := by
      have h1 : cap - vs.length = 1 + (cap - (vs.length + 1)) := by omega
      rw [h1, Nat.add_mul, Nat.one_mul]
    rw [← hoff, ← htot]
    exact (Uninit_add b (vs.length * sz) sz ((cap - (vs.length + 1)) * sz)).mpr
  calc Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el (vs ++ [last]) ∗
        Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz)
      ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
          (ArrayAt tags b 0 Frac.full el vs ∗ ArrayAt tags b (vs.length * sz) Frac.full el [last]) ∗
          Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) :=
          psep_mono_right (psep_mono_right (psep_mono_left hArrSplit))
    _ ⊢ Dealloc b (cap * sz) .heap ∗
          (BlockInfo b bm ∗ ArrayAt tags b (vs.length * sz) Frac.full el [last]) ∗
          ArrayAt tags b 0 Frac.full el vs ∗
          Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) := by pcm_cancel
    _ ⊢ Dealloc b (cap * sz) .heap ∗
          (BlockInfo b bm ∗ Uninit b (vs.length * sz) sz) ∗
          ArrayAt tags b 0 Frac.full el vs ∗
          Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz) :=
          psep_mono_right (psep_mono_left hLastUn)
    _ ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs ∗
          (Uninit b (vs.length * sz) sz ∗
            Uninit b ((vs.length + 1) * sz) ((cap - (vs.length + 1)) * sz)) := by pcm_cancel
    _ ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs ∗
          Uninit b (vs.length * sz) ((cap - vs.length) * sz) :=
          psep_mono_right (psep_mono_right (psep_mono_right hMergeUn))

/-- **Magic-wand element borrow on `DynVec`**: focuses element `i < vs.length` for read/write
while returning a `-∗` wand that restores `DynVec ... (vs.set i v')`! -/
theorem dynVec_focus_elem_wand {tags : TypeEnv} {b cap : Nat} {bm : BlockMeta} {el : CTy}
    {vs : List Val} {i : Nat} (hi : i < vs.length) :
    DynVec tags b bm el cap vs ⊢
      PointsTo tags b (i * sizeofTy tags el) Frac.full el vs[i] ∗
      pforall fun v' =>
        PointsTo tags b (i * sizeofTy tags el) Frac.full el v' -∗
        DynVec tags b bm el cap (vs.set i v') := by
  unfold DynVec
  let sz := sizeofTy tags el
  dsimp only
  refine ppure_sep_left fun hp => ?_
  have hFoc : ArrayAt tags b 0 Frac.full el vs ⊢
      PointsTo tags b (i * sz) Frac.full el vs[i] ∗
      pforall fun v' => PointsTo tags b (i * sz) Frac.full el v' -∗
        ArrayAt tags b 0 Frac.full el (vs.set i v') := by
    simpa [Nat.zero_add] using
      ArrayAt_focus_wand (tags := tags) (b := b) (o := 0) (q := Frac.full) (el := el) hi
  refine (psep_mono_right (psep_mono_right (psep_mono_left hFoc))).trans ?_
  have hRe : Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
      (PointsTo tags b (i * sz) Frac.full el vs[i] ∗
        pforall fun v' => PointsTo tags b (i * sz) Frac.full el v' -∗
          ArrayAt tags b 0 Frac.full el (vs.set i v')) ∗
      Uninit b (vs.length * sz) ((cap - vs.length) * sz) ⊢
      PointsTo tags b (i * sz) Frac.full el vs[i] ∗
      ((pforall fun v' => PointsTo tags b (i * sz) Frac.full el v' -∗
          ArrayAt tags b 0 Frac.full el (vs.set i v')) ∗
       Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
       Uninit b (vs.length * sz) ((cap - vs.length) * sz)) := by pcm_cancel
  refine hRe.trans (psep_mono_right (pforall_intro fun v' => pwand_intro ?_))
  have hlenSet : (vs.set i v').length = vs.length := List.length_set
  rw [hlenSet]
  refine psep_pure_intro_left hp ?_
  calc ((pforall fun w => PointsTo tags b (i * sz) Frac.full el w -∗
          ArrayAt tags b 0 Frac.full el (vs.set i w)) ∗
        Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
        Uninit b (vs.length * sz) ((cap - vs.length) * sz)) ∗
       PointsTo tags b (i * sz) Frac.full el v'
      ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
        ((pforall fun w => PointsTo tags b (i * sz) Frac.full el w -∗
            ArrayAt tags b 0 Frac.full el (vs.set i w)) ∗
          PointsTo tags b (i * sz) Frac.full el v') ∗
        Uninit b (vs.length * sz) ((cap - vs.length) * sz) := by pcm_cancel
    _ ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
        ((PointsTo tags b (i * sz) Frac.full el v' -∗
            ArrayAt tags b 0 Frac.full el (vs.set i v')) ∗
          PointsTo tags b (i * sz) Frac.full el v') ∗
        Uninit b (vs.length * sz) ((cap - vs.length) * sz) :=
        psep_mono_right (psep_mono_right (psep_mono_left (psep_mono_left (pforall_elim v'))))
    _ ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
        ArrayAt tags b 0 Frac.full el (vs.set i v') ∗
        Uninit b (vs.length * sz) ((cap - vs.length) * sz) :=
        psep_mono_right (psep_mono_right (psep_mono_left (pwand_mp _ _)))

/-- **Concrete `realloc` growth for `DynVec` (`PCMSt.dynVec_realloc_grow`)**:
allocates a fresh heap block `b'` of capacity `newCap ≥ cap`, copies the initialized prefix
`[0, vs.length * sz)` bytes preserving ALL initialized elements `vs`, frees old block `b`, and
yields `DynVec tags b' bm' el newCap vs ∗ R` with fresh `Uninit [vs.length * sz, newCap * sz)`! -/
theorem PCMSt.dynVec_realloc_grow {m : Mem} {tags : TypeEnv} {b cap newCap align : Nat}
    {bm : BlockMeta} {el : CTy} {vs : List Val} {base : UInt64} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (DynVec tags b bm el cap vs ∗ R) F)
    (hgrow : cap ≤ newCap)
    (hsz : newCap * sizeofTy tags el < ptrDiffLimit)
    (hal : 0 < align) (hba : base.toNat % align = 0)
    (hbaEl : base.toNat % alignofTy tags el = 0) :
    let sz := sizeofTy tags el
    let res := m.alloc (newCap * sz) align .rw .heap base (fun _ => .undef) hsz hal hba
    let b' := res.1
    let m1 := res.2
    let bm' : BlockMeta := ⟨newCap * sz, align, .rw, .heap, base⟩
    ∃ raw m2 m3,
      encodeArray? el vs = some raw ∧
      (if 0 < raw.length then m1.readBytes b 0 raw.length = some raw ∧ m1.writeBytes b' 0 raw = some m2
       else m2 = m1) ∧
      m2.free b = some m3 ∧
      PCMSt m3 (DynVec tags b' bm' el newCap vs ∗ R) F := by
  intro sz res b' m1 bm'
  have hsRaw : PCMSt m (pexists fun raw =>
      ⌜bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧
       bm.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧
       vs.length ≤ cap ∧ encodeArray? el vs = some raw⌝ ∗
      (GrowBuf b bm (cap * sz) raw ∗ R)) F := by
    refine hs.conseq ?_
    unfold DynVec GrowBuf
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    have hStep : (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
        ArrayAt tags b 0 Frac.full el vs ∗ Uninit b (vs.length * sz) ((cap - vs.length) * sz)) ∗ R ⊢
        Dealloc b (cap * sz) .heap ∗
        (BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs) ∗
        Uninit b (vs.length * sz) ((cap - vs.length) * sz) ∗ R := by pcm_cancel
    refine hStep.trans ?_
    refine (psep_mono_right (psep_mono_left ArrayAt_to_raw_with_meta)).trans ?_
    refine (psep_mono_right (psep_exists_left _ _).mp).trans ?_
    refine (psep_exists_right _ _).mp.trans (pexists_elim fun raw => ?_)
    refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun henc => ?_)
    have hrawLen : raw.length = vs.length * sz := encodeArray?_length tags henc
    have hsub : cap * sz - raw.length = (cap - vs.length) * sz := by
      rw [hrawLen, Nat.sub_mul]
    have hrawLe : raw.length ≤ cap * sz := by rw [hrawLen]; exact Nat.mul_le_mul_right sz hp.2.2.2.2.2
    refine pexists_intro raw (psep_pure_intro_left ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, henc⟩ ?_)
    rw [← hrawLen, ← hsub]
    have hgbPure : bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ raw.length ≤ cap * sz :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hrawLe⟩
    calc Dealloc b (cap * sz) .heap ∗ (BlockInfo b bm ∗ PointsToRaw b 0 Frac.full raw) ∗
          Uninit b raw.length (cap * sz - raw.length) ∗ R
        ⊢ (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full raw ∗
            Uninit b raw.length (cap * sz - raw.length)) ∗ R := by pcm_cancel
      _ ⊢ (⌜bm.size = cap * sz ∧ bm.perm = .rw ∧ bm.kind = .heap ∧ raw.length ≤ cap * sz⌝ ∗
            Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full raw ∗
            Uninit b raw.length (cap * sz - raw.length)) ∗ R :=
            psep_mono_left (psep_pure_intro_left hgbPure (Entails.refl _))
  obtain ⟨_, ⟨raw, _, hBody, _, rfl, ⟨hp, rfl⟩, hBodyVal⟩, hH⟩ := hsRaw
  rw [Heaplet.op_empty_left] at hH
  obtain ⟨hbmSz, hbmRw, hbmKd, hbmAl, hdiv, hleCap, henc⟩ := hp
  have hgrowBytes : cap * sz ≤ newCap * sz := Nat.mul_le_mul_right sz hgrow
  obtain ⟨m2, m3, hcopyEq, hfree, hs3⟩ :=
    PCMSt.growBuf_realloc_grow ⟨hBody, hBodyVal, hH⟩ hgrowBytes hsz hal hba
  refine ⟨raw, m2, m3, henc, hcopyEq, hfree, hs3.conseq ?_⟩
  unfold GrowBuf DynVec
  refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hpNew => ?_)
  have hrawLen : raw.length = vs.length * sz := encodeArray?_length tags henc
  have hsubNew : newCap * sz - raw.length = (newCap - vs.length) * sz := by
    rw [hrawLen, Nat.sub_mul]
  have halNew : (bm'.baseAddr.toNat + 0) % alignofTy tags el = 0 := by simpa [bm'] using hbaEl
  have hboundNew : 0 + vs.length * sz ≤ bm'.size := by
    dsimp only [bm']; rw [Nat.zero_add]; exact Nat.mul_le_mul_right sz (by omega)
  have hArrOf := ArrayAt_of_raw_with_meta (tags := tags) (b := b') (o := 0) (bm := bm')
    (q := Frac.full) henc halNew hdiv hboundNew
  have hdvPure : bm'.size = newCap * sz ∧ bm'.perm = .rw ∧ bm'.kind = .heap ∧
      bm'.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧
      vs.length ≤ newCap :=
    ⟨rfl, rfl, rfl, hbaEl, hdiv, by omega⟩
  rw [hrawLen, hsubNew] at *
  calc (Dealloc b' (newCap * sz) .heap ∗ BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full raw ∗
          Uninit b' (vs.length * sz) ((newCap - vs.length) * sz)) ∗ R
      ⊢ (Dealloc b' (newCap * sz) .heap ∗ (BlockInfo b' bm' ∗ PointsToRaw b' 0 Frac.full raw) ∗
          Uninit b' (vs.length * sz) ((newCap - vs.length) * sz)) ∗ R := by pcm_cancel
    _ ⊢ (Dealloc b' (newCap * sz) .heap ∗ (BlockInfo b' bm' ∗ ArrayAt tags b' 0 Frac.full el vs) ∗
          Uninit b' (vs.length * sz) ((newCap - vs.length) * sz)) ∗ R :=
          psep_mono_left (psep_mono_right (psep_mono_left hArrOf))
    _ ⊢ (Dealloc b' (newCap * sz) .heap ∗ BlockInfo b' bm' ∗ ArrayAt tags b' 0 Frac.full el vs ∗
          Uninit b' (vs.length * sz) ((newCap - vs.length) * sz)) ∗ R := by pcm_cancel
    _ ⊢ (⌜bm'.size = newCap * sz ∧ bm'.perm = .rw ∧ bm'.kind = .heap ∧
          bm'.baseAddr.toNat % alignofTy tags el = 0 ∧ alignofTy tags el ∣ sz ∧
          vs.length ≤ newCap⌝ ∗
          Dealloc b' (newCap * sz) .heap ∗ BlockInfo b' bm' ∗ ArrayAt tags b' 0 Frac.full el vs ∗
          Uninit b' (vs.length * sz) ((newCap - vs.length) * sz)) ∗ R :=
          psep_mono_left (psep_pure_intro_left hdvPure (Entails.refl _))

/-- Free a `DynVec`, returning remaining frame `R`. -/
theorem PCMSt.dynVec_free {m : Mem} {tags : TypeEnv} {b cap : Nat} {bm : BlockMeta}
    {el : CTy} {vs : List Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (DynVec tags b bm el cap vs ∗ R) F) :
    ∃ m', m.free b = some m' ∧ PCMSt m' R F := by
  let sz := sizeofTy tags el
  have hs1 : PCMSt m (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ Uninit b 0 (cap * sz) ∗ R) F := by
    refine hs.conseq ?_
    unfold DynVec
    dsimp only
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    have hUn : Uninit b 0 (vs.length * sz) ∗ Uninit b (vs.length * sz) ((cap - vs.length) * sz) ⊢
        Uninit b 0 (cap * sz) := by
      have htot : vs.length * sz + (cap - vs.length) * sz = cap * sz := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hp.2.2.2.2.2]
      have h2 : Uninit b 0 (vs.length * sz) ∗ Uninit b (0 + vs.length * sz) ((cap - vs.length) * sz) ⊢
          Uninit b 0 (cap * sz) := by
        simpa [htot] using (Uninit_add b 0 (vs.length * sz) ((cap - vs.length) * sz)).mpr
      simpa [Nat.zero_add] using h2
    calc (Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs ∗
            Uninit b (vs.length * sz) ((cap - vs.length) * sz)) ∗ R
        ⊢ Dealloc b (cap * sz) .heap ∗ (BlockInfo b bm ∗ ArrayAt tags b 0 Frac.full el vs) ∗
            Uninit b (vs.length * sz) ((cap - vs.length) * sz) ∗ R := by pcm_cancel
      _ ⊢ Dealloc b (cap * sz) .heap ∗ (BlockInfo b bm ∗ Uninit b 0 (vs.length * sz)) ∗
            Uninit b (vs.length * sz) ((cap - vs.length) * sz) ∗ R :=
            psep_mono_right (psep_mono_left ArrayAt_to_Uninit_with_meta)
      _ ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗
            (Uninit b 0 (vs.length * sz) ∗ Uninit b (vs.length * sz) ((cap - vs.length) * sz)) ∗ R := by
            pcm_cancel
      _ ⊢ Dealloc b (cap * sz) .heap ∗ BlockInfo b bm ∗ Uninit b 0 (cap * sz) ∗ R :=
            psep_mono_right (psep_mono_right (psep_mono_left hUn))
  exact PCMSt.free_uninit_with_meta hs1

/-! ## 4. Circular Sliding Ring Buffer (`RingBuf`) -/

/-- Single-byte magic-wand focus on `PointsToRaw`: borrows byte `i` at offset `o + i` and
returns a `-∗` restoration token rebuilding `PointsToRaw b o q (bs.set i y)`. -/
theorem PointsToRaw_focus_byte_wand {b o : Nat} {q : Frac} {bs : List MemByte} {i : Nat}
    (hi : i < bs.length) :
    PointsToRaw b o q bs ⊢
      PointsToRaw b (o + i) q [bs[i]] ∗
      pforall fun y =>
        PointsToRaw b (o + i) q [y] -∗ PointsToRaw b o q (bs.set i y) := by
  induction bs generalizing o i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero]
      refine (PointsToRaw_cons b o q x rest).mp.trans ?_
      refine psep_mono_right (pforall_intro fun y => pwand_intro ?_)
      exact (psep_comm _ _).mp.trans (PointsToRaw_cons b o q y rest).mpr
    | succ k =>
      simp only [List.getElem_cons_succ, List.set_cons_succ]
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hidx : o + 1 + k = o + (k + 1) := by omega
      have hsub := ih (o := o + 1) hk
      rw [hidx] at hsub
      refine (PointsToRaw_cons b o q x rest).mp.trans ?_
      refine (psep_mono_right hsub).trans ?_
      refine (psep_left_comm _ _ _).mp.trans ?_
      refine psep_mono_right ?_
      refine (psep_comm _ _).mp.trans ?_
      refine pforall_intro fun y => pwand_intro ?_
      calc ((pforall fun w => PointsToRaw b (o + (k + 1)) q [w] -∗
              PointsToRaw b (o + 1) q (rest.set k w)) ∗
            PointsToRaw b o q [x]) ∗ PointsToRaw b (o + (k + 1)) q [y]
          ⊢ PointsToRaw b o q [x] ∗
              ((pforall fun w => PointsToRaw b (o + (k + 1)) q [w] -∗
                  PointsToRaw b (o + 1) q (rest.set k w)) ∗
                PointsToRaw b (o + (k + 1)) q [y]) := by pcm_cancel
        _ ⊢ PointsToRaw b o q [x] ∗
              ((PointsToRaw b (o + (k + 1)) q [y] -∗
                  PointsToRaw b (o + 1) q (rest.set k y)) ∗
                PointsToRaw b (o + (k + 1)) q [y]) :=
              psep_mono_right (psep_mono_left (pforall_elim y))
        _ ⊢ PointsToRaw b o q [x] ∗ PointsToRaw b (o + 1) q (rest.set k y) :=
              psep_mono_right (pwand_mp _ _)
        _ ⊢ PointsToRaw b o q (x :: rest.set k y) :=
              (PointsToRaw_cons b o q x (rest.set k y)).mpr

/-- Circular sliding byte buffer (`zlib` window, `zstd`, `brotli`) occupying `[o, o + cap)` in
block `b`, parameterized by starting index `head < cap` and logical byte queue `xs` (`xs.length ≤ cap`).
Automatically partitions `[o, o + cap)` into contiguous or wrapped live/uninitialized segments! -/
def RingBuf (b : BlockId) (o cap head : Nat) (xs : List MemByte) : PProp :=
  ⌜0 < cap ∧ head < cap ∧ xs.length ≤ cap⌝ ∗
  if head + xs.length ≤ cap then
    Uninit b o head ∗
    PointsToRaw b (o + head) Frac.full xs ∗
    Uninit b (o + head + xs.length) (cap - head - xs.length)
  else
    let k1 := cap - head
    let k2 := xs.length - k1
    PointsToRaw b o Frac.full (xs.drop k1) ∗
    Uninit b (o + k2) (head - k2) ∗
    PointsToRaw b (o + head) Frac.full (xs.take k1)

/-- Construct an empty `RingBuf` at any `head < cap` from a flat `Uninit b o cap` slice. -/
theorem ringBuf_empty {b o cap head : Nat} (hcap : 0 < cap) (hhead : head < cap) :
    Uninit b o cap ⊣⊢ RingBuf b o cap head [] := by
  unfold RingBuf
  have hle : head ≤ cap := Nat.le_of_lt hhead
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, hle, ↓reduceIte]
  have hpure : 0 < cap ∧ head < cap ∧ 0 ≤ cap :=
    ⟨hcap, hhead, Nat.zero_le _⟩
  have hcapEq : head + (cap - head) = cap := by omega
  calc Uninit b o cap
      ⊣⊢ Uninit b o (head + (cap - head)) := by rw [hcapEq]; exact Equiv.refl _
    _ ⊣⊢ Uninit b o head ∗ Uninit b (o + head) (cap - head) := Uninit_add b o head (cap - head)
    _ ⊣⊢ Uninit b o head ∗ (pemp ∗ Uninit b (o + head) (cap - head)) :=
          psep_congr (Equiv.refl _) (psep_emp_left _).symm
    _ ⊣⊢ Uninit b o head ∗ (PointsToRaw b (o + head) Frac.full [] ∗ Uninit b (o + head) (cap - head)) :=
          psep_congr (Equiv.refl _) (psep_congr (PointsToRaw_nil b (o + head) Frac.full).symm (Equiv.refl _))
    _ ⊣⊢ ⌜0 < cap ∧ head < cap ∧ 0 ≤ cap⌝ ∗
          (Uninit b o head ∗ PointsToRaw b (o + head) Frac.full [] ∗ Uninit b (o + head) (cap - head)) := by
          apply Equiv.of_entails
          · exact psep_pure_intro_left hpure (Entails.refl _)
          · exact ppure_sep_left fun _ => Entails.refl _

/-- Forget the contents of any `RingBuf` (contiguous or wrapped) back to flat `Uninit b o cap`. -/
theorem ringBuf_to_uninit (b o cap head : Nat) (xs : List MemByte) :
    RingBuf b o cap head xs ⊢ Uninit b o cap := by
  unfold RingBuf
  refine ppure_sep_left fun ⟨hcap, hhead, hlen⟩ => ?_
  by_cases hcont : head + xs.length ≤ cap
  · simp only [hcont, ↓reduceIte]
    have h1 : Uninit b o head ∗ PointsToRaw b (o + head) Frac.full xs ∗
        Uninit b (o + head + xs.length) (cap - head - xs.length) ⊢
        (Uninit b o head ∗ Uninit b (o + head) xs.length) ∗
        Uninit b (o + head + xs.length) (cap - head - xs.length) := by
      refine (psep_assoc _ _ _).mpr.trans ?_
      exact psep_mono_left (psep_mono_right (PointsToRaw_to_Uninit b (o + head) xs))
    have h2 : (Uninit b o head ∗ Uninit b (o + head) xs.length) ∗
        Uninit b (o + head + xs.length) (cap - head - xs.length) ⊢
        Uninit b o (head + xs.length) ∗ Uninit b (o + (head + xs.length)) (cap - head - xs.length) := by
      rw [Nat.add_assoc]
      exact psep_mono_left (Uninit_add b o head xs.length).mpr
    have htot : head + xs.length + (cap - head - xs.length) = cap := by omega
    refine h1.trans (h2.trans ?_)
    have h3 : Uninit b o (head + xs.length) ∗ Uninit b (o + (head + xs.length)) (cap - head - xs.length) ⊢
        Uninit b o cap := by
      simpa [htot] using (Uninit_add b o (head + xs.length) (cap - head - xs.length)).mpr
    exact h3
  · simp only [hcont, ↓reduceIte]
    let k1 := cap - head
    let k2 := xs.length - k1
    have hlenDrop : (xs.drop k1).length = k2 := by simp [k1, k2]
    have hlenTake : (xs.take k1).length = k1 := by simp [k1]; omega
    have h1 : PointsToRaw b o Frac.full (xs.drop k1) ∗
        Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1) ⊢
        (Uninit b o k2 ∗ Uninit b (o + k2) (head - k2)) ∗ Uninit b (o + head) k1 := by
      refine (psep_assoc _ _ _).mpr.trans ?_
      refine psep_mono ?_ ?_
      · refine psep_mono_left ?_
        simpa [hlenDrop] using PointsToRaw_to_Uninit b o (xs.drop k1)
      · simpa [hlenTake] using PointsToRaw_to_Uninit b (o + head) (xs.take k1)
    have h2 : (Uninit b o k2 ∗ Uninit b (o + k2) (head - k2)) ∗ Uninit b (o + head) k1 ⊢
        Uninit b o head ∗ Uninit b (o + head) k1 := by
      have hk2 : k2 + (head - k2) = head := by omega
      refine psep_mono_left ?_
      simpa [hk2] using (Uninit_add b o k2 (head - k2)).mpr
    have htot : head + k1 = cap := by omega
    refine h1.trans (h2.trans ?_)
    simpa [htot] using (Uninit_add b o head k1).mpr

/-- Contiguous segment view of `RingBuf` when `head + xs.length ≤ cap`. -/
theorem ringBuf_split_contiguous {b o cap head : Nat} {xs : List MemByte}
    (hcap : 0 < cap) (hhead : head < cap) (hcont : head + xs.length ≤ cap) :
    RingBuf b o cap head xs ⊣⊢
      Uninit b o head ∗
      PointsToRaw b (o + head) Frac.full xs ∗
      Uninit b (o + head + xs.length) (cap - head - xs.length) := by
  unfold RingBuf
  simp only [hcont, ↓reduceIte]
  have hp : 0 < cap ∧ head < cap ∧ xs.length ≤ cap := ⟨hcap, hhead, by omega⟩
  apply Equiv.of_entails
  · exact ppure_sep_left fun _ => Entails.refl _
  · exact psep_pure_intro_left hp (Entails.refl _)

/-- Wrapped two-segment view of `RingBuf` when `head + xs.length > cap`. -/
theorem ringBuf_split_wrapped {b o cap head : Nat} {xs : List MemByte}
    (hcap : 0 < cap) (hhead : head < cap) (hlen : xs.length ≤ cap)
    (hwrap : cap < head + xs.length) :
    let k1 := cap - head
    let k2 := xs.length - k1
    RingBuf b o cap head xs ⊣⊢
      PointsToRaw b o Frac.full (xs.drop k1) ∗
      Uninit b (o + k2) (head - k2) ∗
      PointsToRaw b (o + head) Frac.full (xs.take k1) := by
  intro k1 k2
  unfold RingBuf
  have hnc : ¬ (head + xs.length ≤ cap) := by omega
  simp only [hnc, ↓reduceIte]
  have hp : 0 < cap ∧ head < cap ∧ xs.length ≤ cap := ⟨hcap, hhead, hlen⟩
  apply Equiv.of_entails
  · exact ppure_sep_left fun _ => Entails.refl _
  · exact psep_pure_intro_left hp (Entails.refl _)

/-- **Concrete circular push onto `RingBuf` (`PCMSt.ringBuf_push`)**:
writes byte `x` at wrapped tail index `o + (head + xs.length) % cap` via `m.writeBytes` and
transitions `RingBuf b o cap head xs` → `RingBuf b o cap head (xs ++ [x])`, handling contiguous,
exact wrap-around (`head + xs.length = cap`), and already-wrapped states seamlessly! -/
theorem PCMSt.ringBuf_push {m : Mem} {b o cap head : Nat} {bm : BlockMeta}
    {xs : List MemByte} {x : MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (BlockInfo b bm ∗ RingBuf b o cap head xs ∗ R) F)
    (hrw : bm.perm = .rw)
    (hlt : xs.length < cap) :
    let tail := (head + xs.length) % cap
    ∃ m', m.writeBytes b (Int64.ofInt ((o + tail) : Int)) [x] = some m' ∧
      PCMSt m' (BlockInfo b bm ∗ RingBuf b o cap head (xs ++ [x]) ∗ R) F := by
  intro tail
  have hsPure : PCMSt m (⌜0 < cap ∧ head < cap ∧ xs.length ≤ cap⌝ ∗
      (BlockInfo b bm ∗ RingBuf b o cap head xs ∗ R)) F := by
    refine hs.conseq ?_
    unfold RingBuf
    refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
    refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    refine psep_pure_intro_left hp ?_
    exact psep_mono_right (psep_mono_left (psep_pure_intro_left hp (Entails.refl _)))
  obtain ⟨_, ⟨_, hBody, _, rfl, ⟨⟨hcap, hhead, _⟩, rfl⟩, hBodyVal⟩, hH⟩ := hsPure
  rw [Heaplet.op_empty_left] at hH
  have hs0 : PCMSt m (BlockInfo b bm ∗ RingBuf b o cap head xs ∗ R) F := ⟨hBody, hBodyVal, hH⟩
  by_cases hltCap : head + xs.length < cap
  · -- Subcase A: stays contiguous
    have htail : tail = head + xs.length := Nat.mod_eq_of_lt hltCap
    have hcont : head + xs.length ≤ cap := by omega
    have hcont' : head + (xs ++ [x]).length ≤ cap := by simp; omega
    have hsplit : cap - head - xs.length = 1 + (cap - head - (xs.length + 1)) := by omega
    have hUn : Uninit b (o + head + xs.length) (cap - head - xs.length) ⊢
        Uninit b (o + tail) 1 ∗ Uninit b (o + head + (xs.length + 1)) (cap - head - (xs.length + 1)) := by
      rw [htail, hsplit, show o + (head + xs.length) = o + head + xs.length by omega,
        show o + head + (xs.length + 1) = (o + head + xs.length) + 1 by omega]
      exact (Uninit_add b (o + head + xs.length) 1 (cap - head - (xs.length + 1))).mp
    have hs1 : PCMSt m (BlockInfo b bm ∗ Uninit b (o + tail) 1 ∗
        (Uninit b o head ∗ PointsToRaw b (o + head) Frac.full xs ∗
          Uninit b (o + head + (xs.length + 1)) (cap - head - (xs.length + 1)) ∗ R)) F := by
      refine hs0.conseq ?_
      refine (psep_mono_right (psep_mono_left (ringBuf_split_contiguous hcap hhead hcont).mp)).trans ?_
      refine (psep_mono_right (psep_mono_left (psep_mono_right (psep_mono_right hUn)))).trans ?_
      pcm_cancel
    obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes_uninit hs1 hrw (bs' := [x]) rfl (by simp)
    refine ⟨m', hwb, hs'.conseq ?_⟩
    have hmerge : PointsToRaw b (o + head) Frac.full xs ∗ PointsToRaw b (o + tail) Frac.full [x] ⊢
        PointsToRaw b (o + head) Frac.full (xs ++ [x]) := by
      rw [htail, show o + (head + xs.length) = (o + head) + xs.length by omega]
      exact (PointsToRaw_append b (o + head) Frac.full xs [x]).mpr
    have hlen' : (xs ++ [x]).length = xs.length + 1 := by simp
    calc BlockInfo b bm ∗ PointsToRaw b (o + tail) Frac.full [x] ∗
          (Uninit b o head ∗ PointsToRaw b (o + head) Frac.full xs ∗
            Uninit b (o + head + (xs.length + 1)) (cap - head - (xs.length + 1)) ∗ R)
        ⊢ BlockInfo b bm ∗
            (Uninit b o head ∗
              (PointsToRaw b (o + head) Frac.full xs ∗ PointsToRaw b (o + tail) Frac.full [x]) ∗
              Uninit b (o + head + (xs.length + 1)) (cap - head - (xs.length + 1))) ∗ R := by pcm_cancel
      _ ⊢ BlockInfo b bm ∗
            (Uninit b o head ∗ PointsToRaw b (o + head) Frac.full (xs ++ [x]) ∗
              Uninit b (o + head + (xs ++ [x]).length) (cap - head - (xs ++ [x]).length)) ∗ R := by
            rw [hlen']
            exact psep_mono_right (psep_mono_left (psep_mono_right (psep_mono_left hmerge)))
      _ ⊢ BlockInfo b bm ∗ RingBuf b o cap head (xs ++ [x]) ∗ R :=
            psep_mono_right (psep_mono_left (ringBuf_split_contiguous hcap hhead hcont').mpr)
  · by_cases heqCap : head + xs.length = cap
    · -- Subcase B: exact wrap-around transition (`tail = 0`)!
      have htail : tail = 0 := by dsimp only [tail]; rw [heqCap, Nat.mod_self]
      have hheadPos : 0 < head := by omega
      have hcont : head + xs.length ≤ cap := by omega
      have hwrap' : cap < head + (xs ++ [x]).length := by simp; omega
      have hheadSplit : head = 1 + (head - 1) := by omega
      have hUnHead : Uninit b o head ⊢ Uninit b (o + tail) 1 ∗ Uninit b (o + 1) (head - 1) := by
        rw [htail, Nat.add_zero]
        have h1 := (Uninit_add b o 1 (head - 1)).mp
        rw [← hheadSplit] at h1
        exact h1
      have hZeroEnd : Uninit b (o + head + xs.length) (cap - head - xs.length) ⊢ pemp := by
        have hz : cap - head - xs.length = 0 := by omega
        rw [hz]; exact (Uninit_zero _ _).mp
      have hs1 : PCMSt m (BlockInfo b bm ∗ Uninit b (o + tail) 1 ∗
          (Uninit b (o + 1) (head - 1) ∗ PointsToRaw b (o + head) Frac.full xs ∗ R)) F := by
        refine hs0.conseq ?_
        refine (psep_mono_right (psep_mono_left (ringBuf_split_contiguous hcap hhead hcont).mp)).trans ?_
        refine (psep_mono_right (psep_mono_left (psep_mono hUnHead (psep_mono_right hZeroEnd)))).trans ?_
        pcm_cancel
      obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes_uninit hs1 hrw (bs' := [x]) rfl (by simp)
      refine ⟨m', hwb, hs'.conseq ?_⟩
      have hk1 : cap - head = xs.length := by omega
      have hk2 : (xs ++ [x]).length - (cap - head) = 1 := by simp [hk1]
      have hdrop : (xs ++ [x]).drop (cap - head) = [x] := by rw [hk1, List.drop_left]
      have htake : (xs ++ [x]).take (cap - head) = xs := by rw [hk1, List.take_left]
      have hRB := (ringBuf_split_wrapped (b := b) (o := o) hcap hhead (xs := xs ++ [x]) (by simp; omega) hwrap').mpr
      rw [hk2, hdrop, htake] at hRB
      rw [htail, Nat.add_zero] at hs' ⊢
      calc BlockInfo b bm ∗ PointsToRaw b o Frac.full [x] ∗
            (Uninit b (o + 1) (head - 1) ∗ PointsToRaw b (o + head) Frac.full xs ∗ R)
          ⊢ BlockInfo b bm ∗
              (PointsToRaw b o Frac.full [x] ∗ Uninit b (o + 1) (head - 1) ∗
                PointsToRaw b (o + head) Frac.full xs) ∗ R := by pcm_cancel
        _ ⊢ BlockInfo b bm ∗ RingBuf b o cap head (xs ++ [x]) ∗ R :=
              psep_mono_right (psep_mono_left hRB)
    · -- Subcase C: already wrapped (`head + xs.length > cap`)
      have hwrap : cap < head + xs.length := by omega
      have hwrap' : cap < head + (xs ++ [x]).length := by simp; omega
      let k1 := cap - head
      let k2 := xs.length - k1
      have htail : tail = k2 := by
        dsimp only [tail, k1, k2]
        have h1 : head + xs.length = (xs.length - (cap - head)) + cap := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hk2LtHead : k2 < head := by omega
      have hUnGap : Uninit b (o + k2) (head - k2) ⊢
          Uninit b (o + tail) 1 ∗ Uninit b (o + (k2 + 1)) (head - (k2 + 1)) := by
        rw [htail]
        have hsp : head - k2 = 1 + (head - (k2 + 1)) := by omega
        have hoff : o + (k2 + 1) = (o + k2) + 1 := by omega
        rw [hsp, hoff]
        exact (Uninit_add b (o + k2) 1 (head - (k2 + 1))).mp
      have hs1 : PCMSt m (BlockInfo b bm ∗ Uninit b (o + tail) 1 ∗
          (PointsToRaw b o Frac.full (xs.drop k1) ∗
            Uninit b (o + (k2 + 1)) (head - (k2 + 1)) ∗
            PointsToRaw b (o + head) Frac.full (xs.take k1) ∗ R)) F := by
        refine hs0.conseq ?_
        refine (psep_mono_right (psep_mono_left (ringBuf_split_wrapped hcap hhead (by omega) hwrap).mp)).trans ?_
        refine (psep_mono_right (psep_mono_left (psep_mono_right (psep_mono_left hUnGap)))).trans ?_
        pcm_cancel
      obtain ⟨m', hwb, hs'⟩ := PCMSt.writeBytes_uninit hs1 hrw (bs' := [x]) rfl (by simp)
      refine ⟨m', hwb, hs'.conseq ?_⟩
      have hlenDrop : (xs.drop k1).length = k2 := by simp [k1, k2]
      have hmerge : PointsToRaw b o Frac.full (xs.drop k1) ∗ PointsToRaw b (o + tail) Frac.full [x] ⊢
          PointsToRaw b o Frac.full (xs.drop k1 ++ [x]) := by
        rw [htail, ← hlenDrop]
        exact (PointsToRaw_append b o Frac.full (xs.drop k1) [x]).mpr
      have hk2' : (xs ++ [x]).length - k1 = k2 + 1 := by simp [k1, k2]; omega
      have hdrop' : (xs ++ [x]).drop k1 = xs.drop k1 ++ [x] := by
        rw [List.drop_append_of_le_length (by omega)]
      have htake' : (xs ++ [x]).take k1 = xs.take k1 := by
        rw [List.take_append_of_le_length (by omega)]
      have hRB := (ringBuf_split_wrapped (b := b) (o := o) hcap hhead (xs := xs ++ [x]) (by simp; omega) hwrap').mpr
      change PointsToRaw b o Frac.full ((xs ++ [x]).drop k1) ∗
          Uninit b (o + ((xs ++ [x]).length - k1)) (head - ((xs ++ [x]).length - k1)) ∗
          PointsToRaw b (o + head) Frac.full ((xs ++ [x]).take k1) ⊢
          RingBuf b o cap head (xs ++ [x]) at hRB
      rw [hk2', hdrop', htake'] at hRB
      calc BlockInfo b bm ∗ PointsToRaw b (o + tail) Frac.full [x] ∗
            (PointsToRaw b o Frac.full (xs.drop k1) ∗
              Uninit b (o + (k2 + 1)) (head - (k2 + 1)) ∗
              PointsToRaw b (o + head) Frac.full (xs.take k1) ∗ R)
          ⊢ BlockInfo b bm ∗
              ((PointsToRaw b o Frac.full (xs.drop k1) ∗ PointsToRaw b (o + tail) Frac.full [x]) ∗
                Uninit b (o + (k2 + 1)) (head - (k2 + 1)) ∗
                PointsToRaw b (o + head) Frac.full (xs.take k1)) ∗ R := by pcm_cancel
        _ ⊢ BlockInfo b bm ∗
              (PointsToRaw b o Frac.full (xs.drop k1 ++ [x]) ∗
                Uninit b (o + (k2 + 1)) (head - (k2 + 1)) ∗
                PointsToRaw b (o + head) Frac.full (xs.take k1)) ∗ R :=
              psep_mono_right (psep_mono_left (psep_mono_left hmerge))
        _ ⊢ BlockInfo b bm ∗ RingBuf b o cap head (xs ++ [x]) ∗ R :=
              psep_mono_right (psep_mono_left hRB)

/-- **Concrete circular pop from `RingBuf` (`PCMSt.ringBuf_pop`)**:
reads the front byte `x` at `o + head` via `m.readBytes` and advances `head' = (head + 1) % cap`,
handling contiguous, wrap-to-zero, wrapped, and unwrap transitions cleanly! -/
theorem PCMSt.ringBuf_pop {m : Mem} {b o cap head : Nat}
    {x : MemByte} {rest : List MemByte} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (RingBuf b o cap head (x :: rest) ∗ R) F) :
    let head' := (head + 1) % cap
    m.readBytes b (Int64.ofInt ((o + head) : Int)) 1 = some [x] ∧
    PCMSt m (RingBuf b o cap head' rest ∗ R) F := by
  intro head'
  have hsPure : PCMSt m (⌜0 < cap ∧ head < cap ∧ (x :: rest).length ≤ cap⌝ ∗
      (RingBuf b o cap head (x :: rest) ∗ R)) F := by
    refine hs.conseq ?_
    unfold RingBuf
    refine (psep_assoc _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
    exact psep_pure_intro_left hp (psep_mono_left (psep_pure_intro_left hp (Entails.refl _)))
  obtain ⟨_, ⟨_, hBody, _, rfl, ⟨⟨hcap, hhead, hlen⟩, rfl⟩, hBodyVal⟩, hH⟩ := hsPure
  rw [Heaplet.op_empty_left] at hH
  have hs0 : PCMSt m (RingBuf b o cap head (x :: rest) ∗ R) F := ⟨hBody, hBodyVal, hH⟩
  by_cases hcont : head + (x :: rest).length ≤ cap
  · -- Contiguous case
    have hsSplit : PCMSt m (PointsToRaw b (o + head) Frac.full [x] ∗
        (Uninit b o head ∗ PointsToRaw b (o + head + 1) Frac.full rest ∗
          Uninit b (o + head + (x :: rest).length) (cap - head - (x :: rest).length) ∗ R)) F := by
      refine hs0.conseq ?_
      refine (psep_mono_left (ringBuf_split_contiguous hcap hhead hcont).mp).trans ?_
      refine (psep_mono_left (psep_mono_right (psep_mono_left (PointsToRaw_cons b (o + head) Frac.full x rest).mp))).trans ?_
      pcm_cancel
    have hrb : m.readBytes b (Int64.ofInt ((o + head) : Int)) 1 = some [x] :=
      PCMSt.readBytes hsSplit (by simp)
    refine ⟨hrb, hsSplit.conseq ?_⟩
    have hMergeHead : Uninit b o head ∗ PointsToRaw b (o + head) Frac.full [x] ⊢
        Uninit b o (head + 1) :=
      (psep_mono_right (PointsToRaw_to_Uninit b (o + head) [x])).trans (Uninit_add b o head 1).mpr
    by_cases hltCap : head + 1 < cap
    · have hh' : head' = head + 1 := Nat.mod_eq_of_lt hltCap
      have hcont' : head' + rest.length ≤ cap := by simp [hh'] at *; omega
      have hEq1 : o + head + 1 = o + head' := by omega
      have hEq2 : o + head + (x :: rest).length = o + head' + rest.length := by simp; omega
      have hEq3 : cap - head - (x :: rest).length = cap - head' - rest.length := by simp; omega
      calc PointsToRaw b (o + head) Frac.full [x] ∗
            (Uninit b o head ∗ PointsToRaw b (o + head + 1) Frac.full rest ∗
              Uninit b (o + head + (x :: rest).length) (cap - head - (x :: rest).length) ∗ R)
          ⊢ ((Uninit b o head ∗ PointsToRaw b (o + head) Frac.full [x]) ∗
              PointsToRaw b (o + head + 1) Frac.full rest ∗
              Uninit b (o + head + (x :: rest).length) (cap - head - (x :: rest).length)) ∗ R := by
              pcm_cancel
        _ ⊢ (Uninit b o head' ∗ PointsToRaw b (o + head') Frac.full rest ∗
              Uninit b (o + head' + rest.length) (cap - head' - rest.length)) ∗ R := by
              rw [← hEq2, ← hEq1, ← hEq3, hh']
              exact psep_mono_left (psep_mono_left hMergeHead)
        _ ⊢ RingBuf b o cap head' rest ∗ R :=
              psep_mono_left (ringBuf_split_contiguous hcap (by omega) hcont').mpr
    · -- `head + 1 = cap`, so `rest = []` and `head' = 0`!
      have heqCap : head + 1 = cap := by omega
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simp at hcont; omega)
      subst hnil
      have hh' : head' = 0 := by dsimp only [head']; rw [heqCap, Nat.mod_self]
      have hz : cap - head - ([x] : List MemByte).length = 0 := by simp; omega
      calc PointsToRaw b (o + head) Frac.full [x] ∗
            (Uninit b o head ∗ PointsToRaw b (o + head + 1) Frac.full [] ∗
              Uninit b (o + head + ([x] : List MemByte).length) (cap - head - ([x] : List MemByte).length) ∗ R)
          ⊢ (Uninit b o head ∗ PointsToRaw b (o + head) Frac.full [x]) ∗
              PointsToRaw b (o + head + 1) Frac.full [] ∗
              Uninit b (o + head + 1) 0 ∗ R := by
              rw [hz]; simp only [List.length_singleton]; pcm_cancel
        _ ⊢ Uninit b o cap ∗ pemp ∗ pemp ∗ R := by
              rw [← heqCap]
              exact psep_mono hMergeHead (psep_mono (PointsToRaw_nil _ _ _).mp (psep_mono_left (Uninit_zero _ _).mp))
        _ ⊢ Uninit b o cap ∗ R := by pcm_cancel
        _ ⊢ RingBuf b o cap head' [] ∗ R := by
              rw [hh']; exact psep_mono_left (ringBuf_empty hcap hcap).mp
  · -- Wrapped case (`head + (x :: rest).length > cap`)
    have hwrap : cap < head + (x :: rest).length := by omega
    let k1 := cap - head
    let k2 := (x :: rest).length - k1
    have hk1Pos : 0 < k1 := by omega
    have htake : (x :: rest).take k1 = x :: rest.take (k1 - 1) := by
      cases hk : k1 with
      | zero => omega
      | succ m => simp
    have hsSplit : PCMSt m (PointsToRaw b (o + head) Frac.full [x] ∗
        (PointsToRaw b o Frac.full ((x :: rest).drop k1) ∗
          Uninit b (o + k2) (head - k2) ∗
          PointsToRaw b (o + head + 1) Frac.full (rest.take (k1 - 1)) ∗ R)) F := by
      refine hs0.conseq ?_
      have hSp := (ringBuf_split_wrapped (b := b) (o := o) hcap hhead hlen hwrap).mp
      change RingBuf b o cap head (x :: rest) ⊢
        PointsToRaw b o Frac.full ((x :: rest).drop k1) ∗
        Uninit b (o + k2) (head - k2) ∗
        PointsToRaw b (o + head) Frac.full ((x :: rest).take k1) at hSp
      rw [htake] at hSp
      refine (psep_mono_left hSp).trans ?_
      refine (psep_mono_left (psep_mono_right (psep_mono_right
        (PointsToRaw_cons b (o + head) Frac.full x (rest.take (k1 - 1))).mp))).trans ?_
      pcm_cancel
    have hrb : m.readBytes b (Int64.ofInt ((o + head) : Int)) 1 = some [x] :=
      PCMSt.readBytes hsSplit (by simp)
    refine ⟨hrb, hsSplit.conseq ?_⟩
    have hMergeGap : Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full [x] ⊢
        Uninit b (o + k2) (head + 1 - k2) := by
      have hk2Le : k2 ≤ head := by simp [k1, k2] at *; omega
      have h1 : o + k2 + (head - k2) = o + head := by omega
      have h2 : (head - k2) + 1 = head + 1 - k2 := by omega
      rw [← h2]
      refine (psep_mono_right ?_).trans (Uninit_add b (o + k2) (head - k2) 1).mpr
      rw [h1]
      exact PointsToRaw_to_Uninit b (o + head) [x]
    by_cases hltCap : head + 1 < cap
    · -- Stays wrapped!
      have hh' : head' = head + 1 := Nat.mod_eq_of_lt hltCap
      have hwrap' : cap < head' + rest.length := by simp [hh'] at *; omega
      have hk1' : cap - head' = k1 - 1 := by omega
      have hk2' : rest.length - (cap - head') = k2 := by simp [hh', k1, k2]; omega
      have hdrop' : rest.drop (cap - head') = (x :: rest).drop k1 := by
        rw [hk1']
        cases hk : k1 with
        | zero => omega
        | succ m => simp
      have hEq1 : o + head + 1 = o + head' := by omega
      have hRB := (ringBuf_split_wrapped (b := b) (o := o) hcap (by omega : head' < cap) (by simp at hlen; omega) hwrap').mpr
      rw [hk2', hdrop', hk1', hh'] at hRB
      calc PointsToRaw b (o + head) Frac.full [x] ∗
            (PointsToRaw b o Frac.full ((x :: rest).drop k1) ∗
              Uninit b (o + k2) (head - k2) ∗
              PointsToRaw b (o + head + 1) Frac.full (rest.take (k1 - 1)) ∗ R)
          ⊢ (PointsToRaw b o Frac.full ((x :: rest).drop k1) ∗
              (Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full [x]) ∗
              PointsToRaw b (o + head + 1) Frac.full (rest.take (k1 - 1))) ∗ R := by pcm_cancel
        _ ⊢ (PointsToRaw b o Frac.full ((x :: rest).drop k1) ∗
              Uninit b (o + k2) (head + 1 - k2) ∗
              PointsToRaw b (o + (head + 1)) Frac.full (rest.take (k1 - 1))) ∗ R := by
              rw [show o + (head + 1) = o + head + 1 by omega]
              exact psep_mono_left (psep_mono_right (psep_mono_left hMergeGap))
        _ ⊢ RingBuf b o cap head' rest ∗ R := by
              rw [hh']
              exact psep_mono_left hRB
    · -- Unwrap transition: `head + 1 = cap`, `k1 = 1`, `head' = 0`!
      have heqCap : head + 1 = cap := by omega
      have hk1Eq : k1 = 1 := by omega
      have hh' : head' = 0 := by dsimp only [head']; rw [heqCap, Nat.mod_self]
      have hk2Eq : k2 = rest.length := by simp [k2, hk1Eq]
      have hdropEq : (x :: rest).drop k1 = rest := by simp [hk1Eq]
      have htakeEq : rest.take (k1 - 1) = [] := by simp [hk1Eq]
      have hcont' : head' + rest.length ≤ cap := by rw [hh', Nat.zero_add]; simp at hlen; omega
      have hRB := (ringBuf_split_contiguous (b := b) (o := o) hcap (by omega : head' < cap) hcont').mpr
      rw [hh', Nat.add_zero, Nat.sub_zero] at hRB
      calc PointsToRaw b (o + head) Frac.full [x] ∗
            (PointsToRaw b o Frac.full ((x :: rest).drop k1) ∗
              Uninit b (o + k2) (head - k2) ∗
              PointsToRaw b (o + head + 1) Frac.full (rest.take (k1 - 1)) ∗ R)
          ⊢ (PointsToRaw b o Frac.full rest ∗
              (Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full [x]) ∗
              PointsToRaw b (o + head + 1) Frac.full []) ∗ R := by
              rw [hdropEq, htakeEq]; pcm_cancel
        _ ⊢ (PointsToRaw b o Frac.full rest ∗
              Uninit b (o + rest.length) (cap - rest.length) ∗ pemp) ∗ R := by
              rw [← hk2Eq, ← heqCap]
              exact psep_mono_left (psep_mono_right (psep_mono hMergeGap (PointsToRaw_nil _ _ _).mp))
        _ ⊢ (Uninit b o 0 ∗ PointsToRaw b o Frac.full rest ∗
              Uninit b (o + rest.length) (cap - rest.length)) ∗ R := by
              refine (psep_mono_left (psep_mono_right (psep_emp_right _).mp)).trans ?_
              refine psep_mono_left ((psep_emp_left _).mpr.trans ?_)
              exact psep_mono_left (Uninit_zero b o).mpr
        _ ⊢ RingBuf b o cap head' rest ∗ R := by
              rw [hh']; exact psep_mono_left hRB

/-- **Modulo-indexed element magic-wand focus on `RingBuf` (`ringBuf_focus_wand`)**:
borrows the `i`-th logical byte `xs[i]` at physical offset `o + (head + i) % cap` and returns a
`-∗` restoration wand rebuilding `RingBuf b o cap head (xs.set i y)`! -/
theorem ringBuf_focus_wand {b o cap head : Nat} {xs : List MemByte} {i : Nat}
    (hi : i < xs.length) :
    RingBuf b o cap head xs ⊢
      PointsToRaw b (o + (head + i) % cap) Frac.full [xs[i]] ∗
      pforall fun y =>
        PointsToRaw b (o + (head + i) % cap) Frac.full [y] -∗
        RingBuf b o cap head (xs.set i y) := by
  unfold RingBuf
  refine ppure_sep_left fun ⟨hcap, hhead, hlen⟩ => ?_
  by_cases hcont : head + xs.length ≤ cap
  · -- Contiguous case: `(head + i) % cap = head + i`
    simp only [hcont, ↓reduceIte]
    have hmod : (head + i) % cap = head + i := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hFoc := PointsToRaw_focus_byte_wand (b := b) (o := o + head) (q := Frac.full) hi
    rw [Nat.add_assoc] at hFoc
    refine (psep_mono_right (psep_mono_left hFoc)).trans ?_
    have hRe : Uninit b o head ∗
        (PointsToRaw b (o + (head + i)) Frac.full [xs[i]] ∗
          pforall fun y => PointsToRaw b (o + (head + i)) Frac.full [y] -∗
            PointsToRaw b (o + head) Frac.full (xs.set i y)) ∗
        Uninit b (o + head + xs.length) (cap - head - xs.length) ⊢
        PointsToRaw b (o + (head + i)) Frac.full [xs[i]] ∗
        ((pforall fun y => PointsToRaw b (o + (head + i)) Frac.full [y] -∗
            PointsToRaw b (o + head) Frac.full (xs.set i y)) ∗
         Uninit b o head ∗ Uninit b (o + head + xs.length) (cap - head - xs.length)) := by pcm_cancel
    refine hRe.trans (psep_mono_right (pforall_intro fun y => pwand_intro ?_))
    have hRB := (ringBuf_split_contiguous (b := b) (o := o) hcap hhead (xs := xs.set i y)
      (by simpa using hcont)).mpr
    simp only [List.length_set] at hRB
    unfold RingBuf at hRB
    refine (?_ : _ ⊢ Uninit b o head ∗ PointsToRaw b (o + head) Frac.full (xs.set i y) ∗
        Uninit b (o + head + xs.length) (cap - head - xs.length)).trans ?_
    · calc ((pforall fun w => PointsToRaw b (o + (head + i)) Frac.full [w] -∗
              PointsToRaw b (o + head) Frac.full (xs.set i w)) ∗
            Uninit b o head ∗ Uninit b (o + head + xs.length) (cap - head - xs.length)) ∗
           PointsToRaw b (o + (head + i)) Frac.full [y]
          ⊢ Uninit b o head ∗
            ((pforall fun w => PointsToRaw b (o + (head + i)) Frac.full [w] -∗
                PointsToRaw b (o + head) Frac.full (xs.set i w)) ∗
              PointsToRaw b (o + (head + i)) Frac.full [y]) ∗
            Uninit b (o + head + xs.length) (cap - head - xs.length) := by pcm_cancel
        _ ⊢ Uninit b o head ∗
            ((PointsToRaw b (o + (head + i)) Frac.full [y] -∗
                PointsToRaw b (o + head) Frac.full (xs.set i y)) ∗
              PointsToRaw b (o + (head + i)) Frac.full [y]) ∗
            Uninit b (o + head + xs.length) (cap - head - xs.length) :=
            psep_mono_right (psep_mono_left (psep_mono_left (pforall_elim y)))
        _ ⊢ Uninit b o head ∗ PointsToRaw b (o + head) Frac.full (xs.set i y) ∗
            Uninit b (o + head + xs.length) (cap - head - xs.length) :=
            psep_mono_right (psep_mono_left (pwand_mp _ _))
    · simpa [List.length_set, hcont] using hRB
  · -- Wrapped case: split on `i < k1` (in upper segment) vs `k1 ≤ i` (in lower wrapped segment)
    simp only [hcont, ↓reduceIte]
    let k1 := cap - head
    let k2 := xs.length - k1
    have hwrap : cap < head + xs.length := by omega
    by_cases hik : i < k1
    · -- In upper segment `xs.take k1` at `o + head + i`
      have hmod : (head + i) % cap = head + i := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hiTake : i < (xs.take k1).length := by simp [k1]; omega
      have hgetTake : (xs.take k1)[i]'hiTake = xs[i] := List.getElem_take
      have hFoc := PointsToRaw_focus_byte_wand (b := b) (o := o + head) (q := Frac.full) hiTake
      rw [Nat.add_assoc, hgetTake] at hFoc
      refine (psep_mono_right (psep_mono_right hFoc)).trans ?_
      have hRe : PointsToRaw b o Frac.full (xs.drop k1) ∗
          Uninit b (o + k2) (head - k2) ∗
          (PointsToRaw b (o + (head + i)) Frac.full [xs[i]] ∗
            pforall fun y => PointsToRaw b (o + (head + i)) Frac.full [y] -∗
              PointsToRaw b (o + head) Frac.full ((xs.take k1).set i y)) ⊢
          PointsToRaw b (o + (head + i)) Frac.full [xs[i]] ∗
          ((pforall fun y => PointsToRaw b (o + (head + i)) Frac.full [y] -∗
              PointsToRaw b (o + head) Frac.full ((xs.take k1).set i y)) ∗
           PointsToRaw b o Frac.full (xs.drop k1) ∗ Uninit b (o + k2) (head - k2)) := by pcm_cancel
      refine hRe.trans (psep_mono_right (pforall_intro fun y => pwand_intro ?_))
      have hdropSet : (xs.set i y).drop k1 = xs.drop k1 := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        simp only [List.getElem_drop]
        rw [List.getElem_set_ne (by omega)]
      have htakeSet : (xs.set i y).take k1 = (xs.take k1).set i y := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        simp only [List.getElem_take]
        by_cases hmi : m = i
        · subst hmi; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hmi), List.getElem_set_ne (Ne.symm hmi)]
          simp [List.getElem_take]
      have hRB := (ringBuf_split_wrapped (b := b) (o := o) hcap hhead (xs := xs.set i y)
        (by simpa using hlen) (by simpa using hwrap)).mpr
      change PointsToRaw b o Frac.full ((xs.set i y).drop k1) ∗
          Uninit b (o + ((xs.set i y).length - k1)) (head - ((xs.set i y).length - k1)) ∗
          PointsToRaw b (o + head) Frac.full ((xs.set i y).take k1) ⊢
          RingBuf b o cap head (xs.set i y) at hRB
      simp only [List.length_set, hdropSet, htakeSet] at hRB
      refine (?_ : _ ⊢ PointsToRaw b o Frac.full (xs.drop k1) ∗
          Uninit b (o + k2) (head - k2) ∗
          PointsToRaw b (o + head) Frac.full ((xs.take k1).set i y)).trans ?_
      · calc ((pforall fun w => PointsToRaw b (o + (head + i)) Frac.full [w] -∗
                PointsToRaw b (o + head) Frac.full ((xs.take k1).set i w)) ∗
              PointsToRaw b o Frac.full (xs.drop k1) ∗ Uninit b (o + k2) (head - k2)) ∗
             PointsToRaw b (o + (head + i)) Frac.full [y]
            ⊢ PointsToRaw b o Frac.full (xs.drop k1) ∗ Uninit b (o + k2) (head - k2) ∗
              ((pforall fun w => PointsToRaw b (o + (head + i)) Frac.full [w] -∗
                  PointsToRaw b (o + head) Frac.full ((xs.take k1).set i w)) ∗
                PointsToRaw b (o + (head + i)) Frac.full [y]) := by pcm_cancel
          _ ⊢ PointsToRaw b o Frac.full (xs.drop k1) ∗ Uninit b (o + k2) (head - k2) ∗
              ((PointsToRaw b (o + (head + i)) Frac.full [y] -∗
                  PointsToRaw b (o + head) Frac.full ((xs.take k1).set i y)) ∗
                PointsToRaw b (o + (head + i)) Frac.full [y]) :=
              psep_mono_right (psep_mono_right (psep_mono_left (pforall_elim y)))
          _ ⊢ PointsToRaw b o Frac.full (xs.drop k1) ∗ Uninit b (o + k2) (head - k2) ∗
              PointsToRaw b (o + head) Frac.full ((xs.take k1).set i y) :=
              psep_mono_right (psep_mono_right (pwand_mp _ _))
      · unfold RingBuf at hRB
        simpa [List.length_set, hcont] using hRB
    · -- In lower wrapped segment `xs.drop k1` at `o + (i - k1)`
      have hmod : (head + i) % cap = i - k1 := by
        have h1 : head + i = (i - k1) + cap := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hiDrop : i - k1 < (xs.drop k1).length := by simp [k1]; omega
      have hgetDrop : (xs.drop k1)[i - k1]'hiDrop = xs[i] := by
        simp only [List.getElem_drop]
        congr 1; omega
      have hFoc := PointsToRaw_focus_byte_wand (b := b) (o := o) (q := Frac.full) hiDrop
      rw [hgetDrop] at hFoc
      refine (psep_mono_left hFoc).trans ?_
      have hRe : (PointsToRaw b (o + (i - k1)) Frac.full [xs[i]] ∗
            pforall fun y => PointsToRaw b (o + (i - k1)) Frac.full [y] -∗
              PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) y)) ∗
          Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1) ⊢
          PointsToRaw b (o + (i - k1)) Frac.full [xs[i]] ∗
          ((pforall fun y => PointsToRaw b (o + (i - k1)) Frac.full [y] -∗
              PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) y)) ∗
           Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1)) := by pcm_cancel
      refine hRe.trans (psep_mono_right (pforall_intro fun y => pwand_intro ?_))
      have htakeSet : (xs.set i y).take k1 = xs.take k1 := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        simp only [List.length_take] at hm2
        simp only [List.getElem_take]
        rw [List.getElem_set_ne (by omega)]
      have hdropSet : (xs.set i y).drop k1 = (xs.drop k1).set (i - k1) y := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        simp only [List.getElem_drop]
        by_cases hmi : m = i - k1
        · subst hmi
          rw [List.getElem_set_self]
          have : k1 + (i - k1) = i := by omega
          simp [this, List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hmi)]
          simp [List.getElem_drop]
      have hRB := (ringBuf_split_wrapped (b := b) (o := o) hcap hhead (xs := xs.set i y)
        (by simpa using hlen) (by simpa using hwrap)).mpr
      change PointsToRaw b o Frac.full ((xs.set i y).drop k1) ∗
          Uninit b (o + ((xs.set i y).length - k1)) (head - ((xs.set i y).length - k1)) ∗
          PointsToRaw b (o + head) Frac.full ((xs.set i y).take k1) ⊢
          RingBuf b o cap head (xs.set i y) at hRB
      simp only [List.length_set, hdropSet, htakeSet] at hRB
      refine (?_ : _ ⊢ PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) y) ∗
          Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1)).trans ?_
      · calc ((pforall fun w => PointsToRaw b (o + (i - k1)) Frac.full [w] -∗
                PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) w)) ∗
              Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1)) ∗
             PointsToRaw b (o + (i - k1)) Frac.full [y]
            ⊢ ((pforall fun w => PointsToRaw b (o + (i - k1)) Frac.full [w] -∗
                  PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) w)) ∗
                PointsToRaw b (o + (i - k1)) Frac.full [y]) ∗
              Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1) := by pcm_cancel
          _ ⊢ ((PointsToRaw b (o + (i - k1)) Frac.full [y] -∗
                  PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) y)) ∗
                PointsToRaw b (o + (i - k1)) Frac.full [y]) ∗
              Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1) :=
              psep_mono_left (psep_mono_left (pforall_elim y))
          _ ⊢ PointsToRaw b o Frac.full ((xs.drop k1).set (i - k1) y) ∗
              Uninit b (o + k2) (head - k2) ∗ PointsToRaw b (o + head) Frac.full (xs.take k1) :=
              psep_mono_left (pwand_mp _ _)
      · unfold RingBuf at hRB
        simpa [List.length_set, hcont] using hRB

end SepLogic.PCM

