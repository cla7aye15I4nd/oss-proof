import SepLogic.Struct

/-!
# Struct Layouts by Computation (`SepLogic.Layout`)

The trusted `sizeofTy`, `alignofTy` and `fieldLayout?` are defined by a recursion the
kernel does not unfold. `szalC` computes the size and alignment of a type by structural
recursion on a fuel argument, and `membersC` the member table of a struct — scalar
members, arrays, struct members and bit-fields (with the bit each starts at) —
so that for a concrete tag environment both are found by `rfl`:

* `hasLayout_of_tags`: the member table of a struct is what `p->f` computes;
* `hasSize_of_tags`: the size and alignment of a type.

The trusted definitions bound the nesting of struct types by the number of tags; the
computation reports the nesting depth it met, and the theorems ask that it is within
that bound (`Nat.ble d (tags.length + 1) = true`, by `rfl`).
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- End bit, alignment and nesting depth of a member list. `rec` gives the size, the
alignment and the nesting depth of a member's type. -/
def fieldsSzC (rec : CTy → Option (Nat × Nat × Nat)) :
    Nat → Nat → Nat → List (String × CTy) → Option (Nat × Nat × Nat)
  | bo, al, d, [] => some (bo, al, d)
  | bo, al, d, (n, ty) :: rest =>
    match rec ty with
    | none => none
    | some (fsz, fal, fd) =>
      let fa := max 1 fal
      let start := memberBit bo (if ty.bitWidth?.isSome then fa else fsz) fa ty.bitWidth?
      fieldsSzC rec
        (start + ty.bitWidth?.getD (8 * fsz))
        (if n == "" && ty.bitWidth?.isSome then al else max al fa) (max d fd) rest

/-- Size, alignment and struct-nesting depth of a type, by structural recursion on the
fuel (one unit per array, bit-field or struct level). -/
def szalC (env : TypeEnv) : Nat → CTy → Option (Nat × Nat × Nat)
  | 0, _ => none
  | f + 1, ty =>
    match ty.unqual with
    | .int k => some (k.bytes, k.align, 0)
    | .ptr _ => some (8, 8, 0)
    | .fnPtr _ _ _ => some (8, 8, 0)
    | .enumTy _ _ => some (4, 4, 0)
    | .array el (some n) =>
      match szalC env f el with
      | some (s, a, d) => some (n * s, a, d)
      | none => none
    | .bitField t w sh =>
      match szalC env f t with
      | some (_, a, d) => some ((sh + w + 7) / 8, a, d)
      | none => none
    | .structTy tag =>
      match env.lookup tag with
      | some (.structDef flds a) =>
        match fieldsSzC (szalC env f) 0 a 0 flds with
        | some (e, al, d) => if 1 ≤ al then some (alignUp ((e + 7) / 8) al, al, d + 1) else none
        | none => none
      | _ => none
    | .anonStruct flds =>
      match fieldsSzC (szalC env f) 0 1 0 flds with
      | some (e, al, d) => if 1 ≤ al then some (alignUp ((e + 7) / 8) al, al, d) else none
      | none => none
    | _ => none

/-- The member table of the leading members whose size is known, and their nesting depth.
`bo` is the bit after the members before the list. -/
def membersC (rec : CTy → Option (Nat × Nat × Nat)) :
    Nat → List (String × CTy) → List (String × Nat × CTy) × Nat
  | _, [] => ([], 0)
  | bo, (n, ty) :: rest =>
    match rec ty with
    | none => ([], 0)
    | some (fsz, fal, fd) =>
      let fa := max 1 fal
      let start := memberBit bo (if ty.bitWidth?.isSome then fa else fsz) fa ty.bitWidth?
      let tl := membersC rec (start + ty.bitWidth?.getD (8 * fsz)) rest
      ((n, start / 8,
          match ty with
          | .bitField b w _ => .bitField b w (start % 8)
          | x => x) :: tl.1,
       max fd tl.2)

/-- `rec` reports sizes and alignments the tag environment agrees with, at every fuel
from the depth it reports. -/
def SzSound (env : TypeEnv) (rec : CTy → Option (Nat × Nat × Nat)) : Prop :=
  ∀ ty s a d, rec ty = some (s, a, d) →
    1 ≤ a ∧ ∀ n, d ≤ n → sizeofAux env n ty = s ∧ alignofAux env n ty = a

private theorem fieldsSzC_sound {env : TypeEnv} {rec : CTy → Option (Nat × Nat × Nat)}
    (hrec : SzSound env rec) :
    ∀ (flds : List (String × CTy)) (bo al d e al' d' : Nat),
      fieldsSzC rec bo al d flds = some (e, al', d') →
      d ≤ d' ∧ ∀ n, d' ≤ n →
        sizeofStructFields env n bo al flds = alignUp ((e + 7) / 8) al' ∧
        alignofFields env n flds al = al'
  | [], bo, al, d, e, al', d', h => by
    simp only [fieldsSzC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun n _ => by simp [sizeofStructFields, alignofFields]⟩
  | (nm, ty) :: rest, bo, al, d, e, al', d', h => by
    simp only [fieldsSzC] at h
    cases hr : rec ty with
    | none => rw [hr] at h; cases h
    | some r =>
      obtain ⟨fsz, fal, fd⟩ := r
      rw [hr] at h
      obtain ⟨ha1, hsound⟩ := hrec ty fsz fal fd hr
      obtain ⟨hdd, ih⟩ := fieldsSzC_sound hrec rest _ _ _ e al' d' h
      refine ⟨by omega, fun n hn => ?_⟩
      obtain ⟨hs, ha⟩ := hsound n (by omega)
      obtain ⟨ih1, ih2⟩ := ih n hn
      rw [← ih1, ← ih2]
      constructor
      · simp only [sizeofStructFields, hs, ha]
      · simp only [alignofFields, ha, Nat.max_eq_right ha1]

private theorem sizeofAux_struct {env : TypeEnv} {tag : String} {flds : List (String × CTy)} {a : Nat}
    (ht : env.lookup tag = some (.structDef flds a)) (n : Nat) :
    sizeofAux env (n + 1) (.structTy tag) = sizeofStructFields env n 0 a flds := by
  simp [sizeofAux, ht]

private theorem alignofAux_struct {env : TypeEnv} {tag : String} {flds : List (String × CTy)} {a : Nat}
    (ht : env.lookup tag = some (.structDef flds a)) (n : Nat) :
    alignofAux env (n + 1) (.structTy tag) = alignofFields env n flds a := by
  simp [alignofAux, ht]

private theorem sizeofAux_arr (env : TypeEnv) (n : Nat) (el : CTy) (k : Nat) :
    sizeofAux env n (.array el (some k)) = k * sizeofAux env n el := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_arr (env : TypeEnv) (n : Nat) (el : CTy) (k? : Option Nat) :
    alignofAux env n (.array el k?) = alignofAux env n el := by
  cases n <;> simp [alignofAux]

private theorem sizeofAux_bf (env : TypeEnv) (n : Nat) (t : CTy) (w sh : Nat) :
    sizeofAux env n (.bitField t w sh) = (sh + w + 7) / 8 := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_bf (env : TypeEnv) (n : Nat) (t : CTy) (w sh : Nat) :
    alignofAux env n (.bitField t w sh) = alignofAux env n t := by
  cases n <;> simp [alignofAux]

private theorem sizeofAux_anon (env : TypeEnv) (n : Nat) (flds : List (String × CTy)) :
    sizeofAux env n (.anonStruct flds) = sizeofStructFields env n 0 1 flds := by
  cases n <;> simp [sizeofAux]

private theorem alignofAux_anon (env : TypeEnv) (n : Nat) (flds : List (String × CTy)) :
    alignofAux env n (.anonStruct flds) = alignofFields env n flds 1 := by
  cases n <;> simp [alignofAux]

/-- The computed sizes are the trusted ones. -/
theorem szalC_sound (env : TypeEnv) : ∀ f, SzSound env (szalC env f)
  | 0 => fun ty s a d h => by simp [szalC] at h
  | f + 1 => fun ty s a d h => by
    have ih := szalC_sound env f
    suffices hmain : 1 ≤ a ∧ ∀ n, d ≤ n →
        sizeofAux env n ty.unqual = s ∧ alignofAux env n ty.unqual = a by
      refine ⟨hmain.1, fun n hn => ?_⟩
      rw [← sizeofAux_unqual, ← alignofAux_unqual]
      exact hmain.2 n hn
    rw [szalC] at h
    cases hu : ty.unqual with
    | int k =>
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by cases k <;> decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux], by cases n <;> simp [alignofAux]⟩⟩
    | ptr el =>
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux], by cases n <;> simp [alignofAux]⟩⟩
    | fnPtr r ps va =>
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux], by cases n <;> simp [alignofAux]⟩⟩
    | enumTy t u =>
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by decide,
        fun n _ => ⟨by cases n <;> simp [sizeofAux], by cases n <;> simp [alignofAux]⟩⟩
    | array el len? =>
      cases len? with
      | none => simp [hu] at h
      | some k =>
        simp only [hu] at h
        cases he : szalC env f el with
        | none => simp [he] at h
        | some r =>
          obtain ⟨s0, a0, d0⟩ := r
          simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨ha1, hsound⟩ := ih el s0 a0 d0 he
          refine ⟨ha1, fun n hn => ?_⟩
          obtain ⟨hs, ha⟩ := hsound n hn
          exact ⟨by rw [sizeofAux_arr, hs], by rw [alignofAux_arr, ha]⟩
    | bitField t w sh =>
      simp only [hu] at h
      cases ht : szalC env f t with
      | none => simp [ht] at h
      | some r =>
        obtain ⟨s0, a0, d0⟩ := r
        simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨ha1, hsound⟩ := ih t s0 a0 d0 ht
        refine ⟨ha1, fun n hn => ?_⟩
        obtain ⟨_, ha⟩ := hsound n hn
        exact ⟨sizeofAux_bf env n t w sh, by rw [alignofAux_bf, ha]⟩
    | structTy tag =>
      simp only [hu] at h
      cases hl : env.lookup tag with
      | none => simp [hl] at h
      | some td =>
        cases td with
        | structDef flds a =>
          simp only [hl] at h
          cases hf : fieldsSzC (szalC env f) 0 a 0 flds with
          | none => simp [hf] at h
          | some r =>
            obtain ⟨e, al, d'⟩ := r
            simp only [hf] at h
            by_cases hal : 1 ≤ al
            · simp only [hal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨_, hflds⟩ := fieldsSzC_sound ih flds 0 a 0 _ _ _ hf
              refine ⟨hal, fun n hn => ?_⟩
              obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              obtain ⟨h1, h2⟩ := hflds n' (by omega)
              exact ⟨(sizeofAux_struct hl n').trans h1, (alignofAux_struct hl n').trans h2⟩
            · simp [hal] at h
        | _ => simp [hl] at h
    | anonStruct flds =>
      simp only [hu] at h
      cases hf : fieldsSzC (szalC env f) 0 1 0 flds with
      | none => simp [hf] at h
      | some r =>
        obtain ⟨e, al, d'⟩ := r
        simp only [hf] at h
        by_cases hal : 1 ≤ al
        · simp only [hal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨_, hflds⟩ := fieldsSzC_sound ih flds 0 1 0 _ _ _ hf
          refine ⟨hal, fun n hn => ?_⟩
          obtain ⟨h1, h2⟩ := hflds n hn
          exact ⟨(sizeofAux_anon env n flds).trans h1, (alignofAux_anon env n flds).trans h2⟩
        · simp [hal] at h
    | _ => simp [hu] at h

private theorem membersC_find
    {find : TypeEnv → Nat → String → List (String × CTy) → Option (Nat × CTy)}
    (hcons : ∀ env bo t n ty rest, find env bo t ((n, ty) :: rest) =
      (let fsz := sizeofTy env ty
       let fa := max 1 (alignofTy env ty)
       let start := memberBit bo (if ty.bitWidth?.isSome then fa else fsz) fa ty.bitWidth?
       if n == t then
         some (start / 8, match ty with | .bitField b w _ => .bitField b w (start % 8) | x => x)
       else find env (start + ty.bitWidth?.getD (8 * fsz)) t rest))
    {env : TypeEnv} {rec : CTy → Option (Nat × Nat × Nat)} (hrec : SzSound env rec)
    (f : String) (o : Nat) (ty : CTy) :
    ∀ (flds : List (String × CTy)) (bo : Nat),
      (membersC rec bo flds).2 ≤ env.length + 1 →
      (membersC rec bo flds).1.lookup f = some (o, ty) → find env bo f flds = some (o, ty)
  | [], _, _, h => by simp [membersC] at h
  | (n, fty) :: rest, bo, hd, h => by
    simp only [membersC] at h hd
    cases hr : rec fty with
    | none => rw [hr] at h; simp at h
    | some r =>
      obtain ⟨fsz, fal, fd⟩ := r
      rw [hr] at h hd
      dsimp only at h hd
      obtain ⟨_, hsound⟩ := hrec fty fsz fal fd hr
      obtain ⟨hs, ha⟩ := hsound (env.length + 1) (by omega)
      have hs' : sizeofTy env fty = fsz := hs
      have ha' : alignofTy env fty = fal := ha
      rw [hcons]
      simp only [hs', ha']
      by_cases hn : n = f
      · subst hn
        simpa [List.lookup] using h
      · have h1 : (n == f) = false := beq_false_of_ne hn
        have h2 : (f == n) = false := beq_false_of_ne (fun e => hn e.symm)
        simp only [List.lookup, h2] at h
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact membersC_find hcons hrec f o ty rest _ (by omega) h

private theorem lookup_append_some {α : Type} {l t : List (String × α)} {f : String} {v : α}
    (h : l.lookup f = some v) : (l ++ t).lookup f = some v := by
  induction l with
  | nil => cases h
  | cons c rest ih =>
    obtain ⟨k, x⟩ := c
    cases hk : (f == k) with
    | true => simp only [List.cons_append, List.lookup, hk] at h ⊢; exact h
    | false => simp only [List.cons_append, List.lookup, hk] at h ⊢; exact ih h

/-- **Member layout by computation**, for any struct: the cells of `L` are an initial
part of the member table computed with fuel `F`. All three hypotheses are closed by
`rfl` for a concrete struct. -/
theorem hasLayout_of_tags {tags : TypeEnv} {tag : String} {flds : List (String × CTy)}
    {L : SLayout} (F : Nat)
    (ht : tags.lookup tag = some (.structDef flds))
    (hcells : ∃ t, L.cells ++ t = (membersC (szalC tags F) 0 flds).1)
    (hd : Nat.ble (membersC (szalC tags F) 0 flds).2 (tags.length + 1) = true) :
    HasLayout tags (.structTy tag) L := by
  obtain ⟨find, hfl, _, hcons⟩ := findField_spec
  obtain ⟨t, ht'⟩ := hcells
  refine ⟨fun f o ty hf => ?_⟩
  rw [hfl tags tag flds f ht]
  refine membersC_find hcons (szalC_sound tags F) f o ty flds 0 (Nat.le_of_ble_eq_true hd) ?_
  rw [← ht']
  exact lookup_append_some hf

/-- **Size and alignment by computation**, for any type `szalC` covers. -/
theorem hasSize_of_tags {tags : TypeEnv} {sty : CTy} {s a d : Nat} {L : SLayout} (F : Nat)
    (h : szalC tags F sty = some (s, a, d))
    (hd : Nat.ble d (tags.length + 1) = true)
    (hsize : L.size = s) (halign : L.align = a) : HasSize tags sty L := by
  obtain ⟨_, hsound⟩ := szalC_sound tags F sty s a d h
  obtain ⟨hs, ha⟩ := hsound (tags.length + 1) (Nat.le_of_ble_eq_true hd)
  exact ⟨hs.trans hsize.symm, ha.trans halign.symm⟩

end C99.Logic
