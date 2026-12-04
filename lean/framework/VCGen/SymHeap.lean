import Lean
import VCGen.Auto

/-!
# Multi-Struct Symbolic Heap, Auto-Join Combinators, and Buffer Readers (`C99.Proof.SymHeap`)

100% domain-agnostic symbolic execution layer over `VCGen`:
1. `StructSchemaComplete`: total field-coverage certificate turning `unchanged` field sets into
   one-shot `fieldLayout?` / `readVal` frame equalities without manual byte-offset case splits.
2. `SymHeap1` & `SymHeap2`: bundled single-struct and disjoint two-struct symbolic heap contexts
   combining `LocalEffect`, `StructAt`, modified-field upper bounds (`written`), and heap-free
   sets into a single context hypothesis (preventing `m1, m2, ..., mN` explosion).
3. Chained-assignment VCGen lemmas (`vcExprR_assign_arrow_var_structAt`) and automated tactics
   (`symheap_read`, `symheap_write`) that discharge `mh` sequence-point disjointness and update
   the active `SymHeap` hypothesis in place.
4. Sequential `if` auto-join combinators (`vcStmtListGen_if_join`, `vcStmtListGen_if_reg_none`,
   `vcStmtListGen_if_reg_some`) so post-`if` continuations are proved once.
5. Deterministic `ROByteBuf` byte-read helpers (`memByteAt`, `ROByteBuf.vcExprR_index_var_u8`,
   `ROByteBuf.vcExprR_deref_postInc_var_u8`, `ROByteBuf.vcExprDiscard_addEq_var_u8`).
-/

namespace VCGen

open C99 Machine C99.Sem C99.Proof

/-! ## 1. Schema Completeness & `RegEnv` Identity Helpers -/

/-- Certificate that `schema.fields` covers every field resolved by `fieldLayout?` on `schema.ty`. -/
def StructSchemaComplete (tags : TypeEnv) (schema : StructSchema) : Prop :=
  ∀ fld foff fty,
    fieldLayout? tags schema.ty fld = some (foff, fty) →
    ∃ fd ∈ schema.fields, fd.name = fld ∧ fd.off = foff ∧ fd.ty = fty

theorem RegEnv.set_self_of_lookup {r : RegEnv} {x : String} {v : Val} {ty : CTy}
    (hl : r.lookup x = some (v, ty)) :
    r.set x v ty = r := by
  induction r with
  | nil => cases hl
  | cons hd tl ih =>
    rcases hd with ⟨y, ov, oty⟩
    by_cases hy : (y == x) = true
    · simp only [lookup_cons, hy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      simp [set_cons, hy]
    · have hyf : (y == x) = false := Bool.eq_false_iff.mpr hy
      simp only [lookup_cons, hyf, Bool.false_eq_true, ↓reduceIte] at hl
      simp [set_cons, hyf, ih hl]

private theorem readVal_eq_of_blocks_eq_sym (tags : TypeEnv) {m1 m2 : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} (heq : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes
  simp only [heq]

private theorem readVal_eq_of_memMut_other_field {tags : TypeEnv} {m m' : Mem}
    {b : BlockId} {off : Int64} {schema : StructSchema} {vals : FieldVals}
    {fd f : FieldDesc}
    (hs : StructAt tags m b off schema true vals)
    (hmem_fd : fd ∈ schema.fields) (hmem_f : f ∈ schema.fields)
    (hne : f.name ≠ fd.name)
    (hmut : MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz)) :
    Sem.readVal tags m' b (Int64.ofInt (off.toInt + f.off)) f.ty =
      Sem.readVal tags m b (Int64.ofInt (off.toInt + f.off)) f.ty := by
  rcases hs.cell with ⟨blk, hb, _, hin, _⟩
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hdisj := hs.layoutOK.pairwise_disjoint hmem_fd hmem_f (Ne.symm hne)
  obtain ⟨_, hle_fd, _, _⟩ := hs.layoutOK.fieldMeta hmem_fd
  obtain ⟨_, hle_f, _, _⟩ := hs.layoutOK.fieldMeta hmem_f
  obtain ⟨hsz_f, _⟩ := hs.layoutOK.fieldSizesAligns f hmem_f
  have hlt63_f : off.toInt + (f.off : Int) < 2 ^ 63 := by omega
  have hoff_f : (Int64.ofInt (off.toInt + f.off)).toInt = off.toInt + f.off :=
    int64_ofInt_toInt (by omega) hlt63_f
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hp0 : 0 ≤ (Int64.ofInt (off.toInt + f.off)).toInt := by omega
  have hp_sz : (Int64.ofInt (off.toInt + f.off)).toInt.toNat + sizeofTy tags f.ty ≤ blk.size := by
    rw [hoff_f, hsz_f]; omega
  have hdisj_f : off.toInt.toNat + fd.off + fd.sz ≤ (Int64.ofInt (off.toInt + f.off)).toInt.toNat ∨
      (Int64.ofInt (off.toInt + f.off)).toInt.toNat + sizeofTy tags f.ty ≤ off.toInt.toNat + fd.off := by
    rw [hoff_f, hsz_f]; omega
  have hrb : ∀ len, len ≤ sizeofTy tags f.ty →
      m'.readBytes b (Int64.ofInt (off.toInt + f.off)) len =
      m.readBytes b (Int64.ofInt (off.toInt + f.off)) len := by
    intro len hlen
    have hin_f : Mem.inBounds blk (Int64.ofInt (off.toInt + f.off)) len = true :=
      inBounds_iff.mpr ⟨hp0, by omega⟩
    have hin_f' : Mem.inBounds blk' (Int64.ofInt (off.toInt + f.off)) len = true := by
      simpa [Mem.inBounds, hmeta.1] using hin_f
    rw [readBytes_of_bounds hb' hin_f', readBytes_of_bounds hb hin_f]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes ((Int64.ofInt (off.toInt + f.off)).toInt.toNat + i) (by omega)
  have hal_eq : ∀ al,
      Mem.isAligned blk' (Int64.ofInt (off.toInt + f.off)) al =
      Mem.isAligned blk (Int64.ofInt (off.toInt + f.off)) al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  cases hu : f.ty.unqual with
  | int k =>
    have hsz : k.bytes ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | ptr _ =>
    have hsz : 8 ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | array _ _ => rfl
  | enumTy _ isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsz : k.bytes ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu]
      cases isU <;> unfold sizeofTy sizeofAux <;> decide
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | fnPtr _ _ _ =>
    have hsz : 8 ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | bitField base w sh =>
    have hsz : (sh + w + 7) / 8 ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [hrb _ hsz]
  | vaList =>
    have hsz : 24 ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]
    rw [hrb 24 hsz]
  | bool =>
    have hsz : 1 ≤ sizeofTy tags f.ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hrb 1 hsz]
  | flt fk =>
    cases fk with
    | f80 => rfl
    | f32 =>
      have hsz : 4 ≤ sizeofTy tags f.ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux FloatKind.bytes; decide
      simp only [Sem.fltIntKind?, hb, hb', hal_eq, IntKind.bytes, IntKind.bits, bind, Option.bind]
      congr 2; funext _; rw [hrb 4 hsz]
    | f64 =>
      have hsz : 8 ≤ sizeofTy tags f.ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux FloatKind.bytes; decide
      simp only [Sem.fltIntKind?, hb, hb', hal_eq, IntKind.bytes, IntKind.bits, bind, Option.bind]
      congr 2; funext _; rw [hrb 8 hsz]
  | void | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

theorem StructAt.int64_field_off_toInt {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    (hs : StructAt tags m b off schema reqRW vals) (hmem : fd ∈ schema.fields) :
    0 ≤ off.toInt ∧
    (Int64.ofInt (off.toInt + fd.off)).toInt = off.toInt + fd.off := by
  rcases hs.cell with ⟨blk, _, _, hin, _⟩
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  obtain ⟨_, hle_fd, _, _⟩ := hs.layoutOK.fieldMeta hmem
  exact ⟨hblk_in.1, int64_ofInt_toInt (by omega) (by omega)⟩

/-! ## 2. `LocalEffect` Heap-Free & Range-to-Block Weakening Helpers -/

theorem LocalEffect.step_freeHeap {mInit m m' : Mem} {osInit os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {wb : BlockId} {wblkInit wblk : Block}
    (heff : LocalEffect mInit m osInit os mr mb alloced freed)
    (hwb_init : mInit.blocks wb = some wblkInit)
    (hk_init : wblkInit.kind = .heap)
    (hwb_cur : m.blocks wb = some wblk)
    (hnext : m.nextBlock ≤ m'.nextBlock)
    (hnone : m'.blocks wb = none)
    (hother : ∀ x, x ≠ wb → m'.blocks x = m.blocks x) :
    LocalEffect mInit m' osInit os mr mb
      (fun x => alloced x ∧ x ≠ wb)
      (fun x => freed x ∨ x = wb) := by
  rcases heff with ⟨hn0, hos, hp, hm, hfr, hal⟩
  have _ := hwb_cur
  refine ⟨Nat.le_trans hn0 hnext, hos, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt hnm hnf
    have hnf1 : ¬ freed b := fun h => hnf (Or.inl h)
    have hne : b ≠ wb := fun h => hnf (Or.inr h)
    rw [hother b hne]
    exact hp b hs hnt hnm hnf1
  · intro b blk hb htm hnf
    have hnf1 : ¬ freed b := fun h => hnf (Or.inl h)
    have hne : b ≠ wb := fun h => hnf (Or.inr h)
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b blk hb htm hnf1
    exact ⟨blk', (hother b hne).trans hb', hmeta, hbytes⟩
  · intro b hf
    rcases hf with hf1 | rfl
    · obtain ⟨blk, hb, hk, hn_m⟩ := hfr b hf1
      by_cases hbw : b = wb
      · subst hbw; exact ⟨wblkInit, hwb_init, hk_init, hnone⟩
      · exact ⟨blk, hb, hk, (hother b hbw).trans hn_m⟩
    · exact ⟨wblkInit, hwb_init, hk_init, hnone⟩
  · intro b blk hn_init hs_m'
    have hne : b ≠ wb := by
      intro heq; subst heq; rw [hnone] at hs_m'; cases hs_m'
    rw [hother b hne] at hs_m'
    obtain ⟨hg1, hlt1, hdisj⟩ := hal b blk hn_init hs_m'
    refine ⟨hg1, Nat.lt_of_lt_of_le hlt1 hnext, ?_⟩
    exact hdisj.imp id fun ⟨ha, hk, hperm⟩ => ⟨⟨ha, hne⟩, hk, hperm⟩

theorem LocalEffect.range_to_block1 {m m' : Mem} {os os' : OSState}
    {b : BlockId} {lo hi : Nat} {alloced freed : BlockId → Prop}
    (h : LocalEffect m m' os os' [(b, lo, hi)] (fun _ => False) alloced freed) :
    LocalEffect m m' os os' [] (fun x => x = b) alloced freed := by
  rcases h with ⟨hn, hos, hp, hm, hfr, hal⟩
  refine ⟨hn, hos, ?_, ?_, hfr, hal⟩
  · intro x hs _ hnm hnf
    have hnt : ¬ TouchesBlock [(b, lo, hi)] x := by
      rintro ⟨r, hr, hrb⟩
      simp only [List.mem_singleton] at hr; subst hr
      exact hnm hrb.symm
    exact hp x hs hnt id hnf
  · intro x blk hb htm hnf
    rcases htm with ht | rfl
    · exact False.elim (touchesBlock_nil x ht)
    · obtain ⟨blk', hb', hmeta, _⟩ := hm x blk hb
        (Or.inl ⟨(x, lo, hi), .head _, rfl⟩) hnf
      exact ⟨blk', hb', hmeta, fun hne => False.elim (hne rfl)⟩

theorem LocalEffect.range2_to_range1_block2 {m m' : Mem} {os os' : OSState}
    {b1 b2 : BlockId} {lo1 hi1 lo2 hi2 : Nat} {alloced freed : BlockId → Prop}
    (hne : b1 ≠ b2)
    (h : LocalEffect m m' os os' [(b1, lo1, hi1), (b2, lo2, hi2)] (fun _ => False) alloced freed) :
    LocalEffect m m' os os' [(b1, lo1, hi1)] (fun x => x = b2) alloced freed := by
  rcases h with ⟨hn, hos, hp, hm, hfr, hal⟩
  refine ⟨hn, hos, ?_, ?_, hfr, hal⟩
  · intro x hs hnt1 hnm2 hnf
    have hnt12 : ¬ TouchesBlock [(b1, lo1, hi1), (b2, lo2, hi2)] x := by
      rintro ⟨r, hr, hrb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hnt1 ⟨(b1, lo1, hi1), .head _, hrb⟩
      · exact hnm2 hrb.symm
    exact hp x hs hnt12 id hnf
  · intro x blk hb htm hnf
    by_cases hx2 : x = b2
    · subst hx2
      obtain ⟨blk', hb', hmeta, _⟩ := hm x blk hb
        (Or.inl ⟨(x, lo2, hi2), .tail _ (.head _), rfl⟩) hnf
      exact ⟨blk', hb', hmeta, fun hne' => False.elim (hne' rfl)⟩
    · rcases htm with ⟨r, hr, hrb⟩ | rfl
      · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb
        obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b1 blk hb
          (Or.inl ⟨(b1, lo1, hi1), .head _, rfl⟩) hnf
        refine ⟨blk', hb', hmeta, fun _ i hni1 => hbytes id i ?_⟩
        rintro ⟨r, hr, hrb, hlo, hhi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hni1 ⟨(b1, lo1, hi1), .head _, rfl, hlo, hhi⟩
        · exact hne hrb.symm
      · exact False.elim (hx2 rfl)

theorem LocalEffect.trans_range1_block2 {m1 m2 m3 : Mem} {os1 os2 os3 : OSState}
    {b1 b2 : BlockId} {lo1 hi1 : Nat} {freed1 : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os1 os2 [(b1, lo1, hi1)] (fun x => x = b2) (fun _ => False) freed1)
    (h23 : LocalEffect m2 m3 os2 os3 [(b1, lo1, hi1)] (fun x => x = b2) (fun _ => False) (fun _ => False)) :
    LocalEffect m1 m3 os1 os3 [(b1, lo1, hi1)] (fun x => x = b2) (fun _ => False) freed1 := by
  have hc := h12.trans h23
  rcases hc with ⟨hn, hos, hp, hm, hfr, hal⟩
  have hfr_iff : ∀ x, (freed1 x ∨ (False ∧ (m1.blocks x).isSome = true)) ↔ freed1 x := by simp
  refine ⟨hn, hos, ?_, ?_, ?_, ?_⟩
  · intro x hs hnt hnm hnf
    have hnt' : ¬ TouchesBlock ([(b1, lo1, hi1)] ++ [(b1, lo1, hi1)]) x := by
      rw [touchesBlock_append]; rintro (h | h) <;> exact hnt h
    refine hp x hs hnt' ?_ (fun hf => hnf ((hfr_iff x).mp hf))
    rintro (h | h | ⟨_, hf⟩)
    · exact hnm h
    · exact hnm h
    · exact hf
  · intro x blk hb htm hnf
    have htm' : TouchesBlock ([(b1, lo1, hi1)] ++ [(b1, lo1, hi1)]) x ∨
        (x = b2 ∨ x = b2 ∨ ((m1.blocks x).isNone = true ∧ False)) := by
      rcases htm with ht | hm'
      · exact Or.inl (touchesBlock_append.mpr (Or.inl ht))
      · exact Or.inr (Or.inl hm')
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hm x blk hb htm' (fun hf => hnf ((hfr_iff x).mp hf))
    refine ⟨blk', hb', hmeta, fun hnm i hni => hbytes ?_ i ?_⟩
    · rintro (h | h | ⟨_, hf⟩)
      · exact hnm h
      · exact hnm h
      · exact hf
    · rw [inMutRanges_append]; rintro (h | h) <;> exact hni h
  · intro x hf
    exact hfr x (Or.inl hf)
  · intro x blk hn0 hs3
    obtain ⟨hg, hlt, hdisj⟩ := hal x blk hn0 hs3
    refine ⟨hg, hlt, ?_⟩
    rcases hdisj with hro | ⟨hfa, _⟩
    · exact Or.inl hro
    · rcases hfa with ⟨hf, _⟩ | hf <;> exact False.elim hf

/-! ## 3. Single-Struct Symbolic Heap (`SymHeap1`) -/

/-- Bundled symbolic heap state for a single writable struct `(b, off, schema)` relative to
entry state `(mInit, osInit)`. Tracks `LocalEffect`, active `StructAt`, and an over-approximate
list `written` of modified field names so untouched fields preserve `Sem.readVal` in `O(1)`. -/
structure SymHeap1 (tags : TypeEnv) (mInit : Mem) (osInit : OSState)
    (m : Mem) (os : OSState)
    (b : BlockId) (off : Int64) (schema : StructSchema)
    (vals : FieldVals) (written : List String)
    (freed : BlockId → Prop := fun _ => False) : Prop where
  eff : LocalEffect mInit m osInit os
    [(b, off.toInt.toNat, off.toInt.toNat + schema.size)]
    (fun _ => False) (fun _ => False) freed
  notFreed : ¬ freed b
  sAt : StructAt tags m b off schema true vals
  unchanged : ∀ f ∈ schema.fields, f.name ∉ written →
    Sem.readVal tags m b (Int64.ofInt (off.toInt + f.off)) f.ty =
      Sem.readVal tags mInit b (Int64.ofInt (off.toInt + f.off)) f.ty

theorem SymHeap1.init {tags : TypeEnv} {m : Mem} {os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema} {vals : FieldVals}
    (hs : StructAt tags m b off schema true vals) :
    SymHeap1 tags m os m os b off schema vals [] (fun _ => False) where
  eff := (LocalEffect.refl m os).mono
    (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
    (fun _ h => False.elim (touchesBlock_nil _ h))
    (fun _ h => h) (fun _ h => h)
  notFreed := id
  sAt := hs
  unchanged := fun _ _ _ => rfl

theorem SymHeap1.withField {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fld : String} {fd : FieldDesc} {v : Val}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hf : schema.field? fld = some fd)
    (hrd : Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some v) :
    SymHeap1 tags mInit osInit m os b off schema (vals.set fld v) written freed :=
  ⟨sh.eff, sh.notFreed, sh.sAt.withField hf hrd, sh.unchanged⟩

theorem SymHeap1.widen_written {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {w1 w2 : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals w1 freed)
    (hsub : ∀ k ∈ w1, k ∈ w2) :
    SymHeap1 tags mInit osInit m os b off schema vals w2 freed :=
  ⟨sh.eff, sh.notFreed, sh.sAt, fun f hf hnw2 => sh.unchanged f hf (fun hw1 => hnw2 (hsub _ hw1))⟩

theorem SymHeap1.congr_vals {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals1 vals2 : FieldVals} {written : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals1 written freed)
    (hsub : ∀ f v, f ∈ schema.fields → vals2 f.name = some v → vals1 f.name = some v) :
    SymHeap1 tags mInit osInit m os b off schema vals2 written freed :=
  ⟨sh.eff, sh.notFreed, sh.sAt.congr_vals hsub, sh.unchanged⟩

theorem SymHeap1.step_writeField {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fld : String} {fd : FieldDesc} {cv : Val}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hf : schema.field? fld = some fd)
    (hs' : StructAt tags m' b off schema true (vals.set fld cv))
    (hmut : MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz)) :
    SymHeap1 tags mInit osInit m' os b off schema (vals.set fld cv) (fld :: written) freed := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  obtain ⟨_, hle_sz, _, _⟩ := sh.sAt.layoutOK.fieldMeta hmem_fd
  rcases sh.sAt.blk_some with ⟨blk, hblk⟩
  refine ⟨?_, sh.notFreed, hs', ?_⟩
  · refine sh.eff.step_memMutRange_gen hmut (by simp [hblk]) (Or.inr ⟨?_, ?_⟩)
    · exact ⟨(b, off.toInt.toNat, off.toInt.toNat + schema.size), .head _, rfl⟩
    · intro i hlo hhi
      exact ⟨(b, off.toInt.toNat, off.toInt.toNat + schema.size), .head _, rfl,
        by dsimp only; omega, by dsimp only; omega⟩
  · intro f hf_mem hnot_mem
    simp only [List.mem_cons, not_or] at hnot_mem
    have hne : f.name ≠ fd.name := by rw [hname_fd]; exact hnot_mem.1
    rw [readVal_eq_of_memMut_other_field sh.sAt hmem_fd hf_mem hne hmut]
    exact sh.unchanged f hf_mem hnot_mem.2

theorem SymHeap1.eff_block {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed) :
    LocalEffect mInit m osInit os [] (fun x => x = b) (fun _ => False) freed :=
  sh.eff.range_to_block1

theorem SymHeap1.ro_block_eq_of_not_freed {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b rb : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop} {rblk : Block}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hrb : mInit.blocks rb = some rblk) (hro : rblk.perm = .ro) (hnf : ¬ freed rb) :
    m.blocks rb = some rblk := by
  have hne : rb ≠ b := by
    intro heq
    subst heq
    rcases sh.sAt.cell with ⟨sblk, hsblk, hrw, _⟩
    obtain ⟨blk', hb', hmeta, _⟩ := sh.eff.2.2.2.1 rb rblk hrb
      (Or.inl ⟨(rb, off.toInt.toNat, off.toInt.toNat + schema.size), .head _, rfl⟩)
      sh.notFreed
    rw [hsblk] at hb'; cases hb'
    have hp1 := hrw rfl
    have hp2 := hmeta.2.2.1
    rw [hp1, hro] at hp2; cases hp2
  have hnt : ¬ TouchesBlock [(b, off.toInt.toNat, off.toInt.toNat + schema.size)] rb := by
    rintro ⟨r, hr, hrb'⟩
    simp only [List.mem_singleton] at hr; subst hr
    exact hne hrb'.symm
  exact (sh.eff.2.2.1 rb (by simp [hrb]) hnt id hnf).trans hrb

theorem SymHeap1.global_ro_block_eq {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b rb : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop} {rblk : Block}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hrb : mInit.blocks rb = some rblk) (hgl : rblk.kind = .global) (hro : rblk.perm = .ro) :
    m.blocks rb = some rblk := by
  refine sh.ro_block_eq_of_not_freed hrb hro (fun hf => ?_)
  obtain ⟨blk0, hb0, hk0, _⟩ := sh.eff.2.2.2.2.1 rb hf
  rw [hrb] at hb0; cases hb0; rw [hgl] at hk0; cases hk0

theorem SymHeap1.readVal_unchanged {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b : BlockId} {off : Int64} {schema : StructSchema}
    {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fld : String} {foff : Nat} {fty : CTy}
    (sh : SymHeap1 tags mInit osInit m os b off schema vals written freed)
    (hcomp : StructSchemaComplete tags schema)
    (hfl : fieldLayout? tags schema.ty fld = some (foff, fty))
    (hnw : fld ∉ written) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty =
      Sem.readVal tags mInit b (Int64.ofInt (off.toInt + foff)) fty := by
  obtain ⟨fd, hmem, hname, hoff_eq, hty_eq⟩ := hcomp fld foff fty hfl
  subst hname hoff_eq hty_eq
  exact sh.unchanged fd hmem hnw

/-! ## 4. Disjoint Two-Struct Symbolic Heap (`SymHeap2`) -/

/-- Bundled symbolic heap state for two disjoint writable structs `(b1, off1, schema1)` and
`(b2, off2, schema2)` (`b1 ≠ b2`) relative to `(mInit, osInit)`. Automatically frames each
struct across writes to the other in `O(1)` and tracks separate `written1` / `written2` sets. -/
structure SymHeap2 (tags : TypeEnv) (mInit : Mem) (osInit : OSState)
    (m : Mem) (os : OSState)
    (b1 : BlockId) (off1 : Int64) (schema1 : StructSchema) (vals1 : FieldVals) (written1 : List String)
    (b2 : BlockId) (off2 : Int64) (schema2 : StructSchema) (vals2 : FieldVals) (written2 : List String)
    (freed : BlockId → Prop := fun _ => False) : Prop where
  hne : b1 ≠ b2
  eff : LocalEffect mInit m osInit os
    [(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size),
     (b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size)]
    (fun _ => False) (fun _ => False) freed
  notFreed1 : ¬ freed b1
  notFreed2 : ¬ freed b2
  s1 : StructAt tags m b1 off1 schema1 true vals1
  s2 : StructAt tags m b2 off2 schema2 true vals2
  unchanged1 : ∀ f ∈ schema1.fields, f.name ∉ written1 →
    Sem.readVal tags m b1 (Int64.ofInt (off1.toInt + f.off)) f.ty =
      Sem.readVal tags mInit b1 (Int64.ofInt (off1.toInt + f.off)) f.ty
  unchanged2 : ∀ f ∈ schema2.fields, f.name ∉ written2 →
    Sem.readVal tags m b2 (Int64.ofInt (off2.toInt + f.off)) f.ty =
      Sem.readVal tags mInit b2 (Int64.ofInt (off2.toInt + f.off)) f.ty

theorem SymHeap2.init {tags : TypeEnv} {m : Mem} {os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals}
    (hne : b1 ≠ b2)
    (hs1 : StructAt tags m b1 off1 schema1 true vals1)
    (hs2 : StructAt tags m b2 off2 schema2 true vals2) :
    SymHeap2 tags m os m os b1 off1 schema1 vals1 [] b2 off2 schema2 vals2 [] (fun _ => False) where
  hne := hne
  eff := (LocalEffect.refl m os).mono
    (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
    (fun _ h => False.elim (touchesBlock_nil _ h))
    (fun _ h => h) (fun _ h => h)
  notFreed1 := id
  notFreed2 := id
  s1 := hs1
  s2 := hs2
  unchanged1 := fun _ _ _ => rfl
  unchanged2 := fun _ _ _ => rfl

theorem SymHeap2.withField1 {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fld : String} {fd : FieldDesc} {v : Val}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hf : schema1.field? fld = some fd)
    (hrd : Sem.readVal tags m b1 (Int64.ofInt (off1.toInt + fd.off)) fd.ty = some v) :
    SymHeap2 tags mInit osInit m os b1 off1 schema1 (vals1.set fld v) w1 b2 off2 schema2 vals2 w2 freed :=
  ⟨sh.hne, sh.eff, sh.notFreed1, sh.notFreed2, sh.s1.withField hf hrd, sh.s2,
   sh.unchanged1, sh.unchanged2⟩

theorem SymHeap2.withField2 {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fld : String} {fd : FieldDesc} {v : Val}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hf : schema2.field? fld = some fd)
    (hrd : Sem.readVal tags m b2 (Int64.ofInt (off2.toInt + fd.off)) fd.ty = some v) :
    SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 (vals2.set fld v) w2 freed :=
  ⟨sh.hne, sh.eff, sh.notFreed1, sh.notFreed2, sh.s1, sh.s2.withField hf hrd,
   sh.unchanged1, sh.unchanged2⟩

theorem SymHeap2.widen_written {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 w1' : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 w2' : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hsub1 : ∀ k ∈ w1, k ∈ w1') (hsub2 : ∀ k ∈ w2, k ∈ w2') :
    SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1' b2 off2 schema2 vals2 w2' freed :=
  ⟨sh.hne, sh.eff, sh.notFreed1, sh.notFreed2, sh.s1, sh.s2,
   fun f hf hnw => sh.unchanged1 f hf (fun hw => hnw (hsub1 _ hw)),
   fun f hf hnw => sh.unchanged2 f hf (fun hw => hnw (hsub2 _ hw))⟩

theorem SymHeap2.congr_vals {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 vals1' : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 vals2' : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hsub1 : ∀ f v, f ∈ schema1.fields → vals1' f.name = some v → vals1 f.name = some v)
    (hsub2 : ∀ f v, f ∈ schema2.fields → vals2' f.name = some v → vals2 f.name = some v) :
    SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1' w1 b2 off2 schema2 vals2' w2 freed :=
  ⟨sh.hne, sh.eff, sh.notFreed1, sh.notFreed2, sh.s1.congr_vals hsub1, sh.s2.congr_vals hsub2,
   sh.unchanged1, sh.unchanged2⟩

theorem SymHeap2.step_writeField1 {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fld : String} {fd : FieldDesc} {cv : Val}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hf : schema1.field? fld = some fd)
    (hs1' : StructAt tags m' b1 off1 schema1 true (vals1.set fld cv))
    (hmut : MemMutRange m m' b1 (off1.toInt.toNat + fd.off) (off1.toInt.toNat + fd.off + fd.sz)) :
    SymHeap2 tags mInit osInit m' os b1 off1 schema1 (vals1.set fld cv) (fld :: w1)
      b2 off2 schema2 vals2 w2 freed := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  obtain ⟨_, hle_sz, _, _⟩ := sh.s1.layoutOK.fieldMeta hmem_fd
  rcases sh.s1.blk_some with ⟨blk1, hblk1⟩
  have hb2_eq : m'.blocks b2 = m.blocks b2 := hmut.2.1 b2 sh.hne.symm
  refine ⟨sh.hne, ?_, sh.notFreed1, sh.notFreed2, hs1', sh.s2.of_blocks_eq hb2_eq, ?_, ?_⟩
  · refine sh.eff.step_memMutRange_gen hmut (by simp [hblk1]) (Or.inr ⟨?_, ?_⟩)
    · exact ⟨(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size), .head _, rfl⟩
    · intro i hlo hhi
      exact ⟨(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size), .head _, rfl,
        by dsimp only; omega, by dsimp only; omega⟩
  · intro f hf_mem hnot_mem
    simp only [List.mem_cons, not_or] at hnot_mem
    have hne_f : f.name ≠ fd.name := by rw [hname_fd]; exact hnot_mem.1
    rw [readVal_eq_of_memMut_other_field sh.s1 hmem_fd hf_mem hne_f hmut]
    exact sh.unchanged1 f hf_mem hnot_mem.2
  · intro f hf_mem hnw2
    rw [readVal_eq_of_blocks_eq_sym tags hb2_eq]
    exact sh.unchanged2 f hf_mem hnw2

theorem SymHeap2.step_writeField2 {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fld : String} {fd : FieldDesc} {cv : Val}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hf : schema2.field? fld = some fd)
    (hs2' : StructAt tags m' b2 off2 schema2 true (vals2.set fld cv))
    (hmut : MemMutRange m m' b2 (off2.toInt.toNat + fd.off) (off2.toInt.toNat + fd.off + fd.sz)) :
    SymHeap2 tags mInit osInit m' os b1 off1 schema1 vals1 w1
      b2 off2 schema2 (vals2.set fld cv) (fld :: w2) freed := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  obtain ⟨_, hle_sz, _, _⟩ := sh.s2.layoutOK.fieldMeta hmem_fd
  rcases sh.s2.blk_some with ⟨blk2, hblk2⟩
  have hb1_eq : m'.blocks b1 = m.blocks b1 := hmut.2.1 b1 sh.hne
  refine ⟨sh.hne, ?_, sh.notFreed1, sh.notFreed2, sh.s1.of_blocks_eq hb1_eq, hs2', ?_, ?_⟩
  · refine sh.eff.step_memMutRange_gen hmut (by simp [hblk2]) (Or.inr ⟨?_, ?_⟩)
    · exact ⟨(b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size),
        .tail _ (.head _), rfl⟩
    · intro i hlo hhi
      exact ⟨(b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size),
        .tail _ (.head _), rfl, by dsimp only; omega, by dsimp only; omega⟩
  · intro f hf_mem hnw1
    rw [readVal_eq_of_blocks_eq_sym tags hb1_eq]
    exact sh.unchanged1 f hf_mem hnw1
  · intro f hf_mem hnot_mem
    simp only [List.mem_cons, not_or] at hnot_mem
    have hne_f : f.name ≠ fd.name := by rw [hname_fd]; exact hnot_mem.1
    rw [readVal_eq_of_memMut_other_field sh.s2 hmem_fd hf_mem hne_f hmut]
    exact sh.unchanged2 f hf_mem hnot_mem.2

theorem SymHeap2.step_roExt {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hro : ROExt m m') :
    SymHeap2 tags mInit osInit m' os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed := by
  have hb1 : m'.blocks b1 = m.blocks b1 := hro.2.1 b1 sh.s1.lt_nextBlock
  have hb2 : m'.blocks b2 = m.blocks b2 := hro.2.1 b2 sh.s2.lt_nextBlock
  refine ⟨sh.hne, sh.eff.step_roExt_gen hro, sh.notFreed1, sh.notFreed2,
    sh.s1.of_blocks_eq hb1, sh.s2.of_blocks_eq hb2, ?_, ?_⟩
  · intro f hf hnw
    rw [readVal_eq_of_blocks_eq_sym tags hb1]
    exact sh.unchanged1 f hf hnw
  · intro f hf hnw
    rw [readVal_eq_of_blocks_eq_sym tags hb2]
    exact sh.unchanged2 f hf hnw

theorem SymHeap2.step_freeHeap {tags : TypeEnv} {mInit m m' : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {wb : BlockId} {wblkInit wblk : Block}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hne1 : b1 ≠ wb) (hne2 : b2 ≠ wb)
    (hwb_init : mInit.blocks wb = some wblkInit) (hk_init : wblkInit.kind = .heap)
    (hwb_cur : m.blocks wb = some wblk)
    (hnext : m.nextBlock ≤ m'.nextBlock)
    (hnone : m'.blocks wb = none)
    (hother : ∀ x, x ≠ wb → m'.blocks x = m.blocks x) :
    SymHeap2 tags mInit osInit m' os b1 off1 schema1 vals1 w1
      b2 off2 schema2 vals2 w2 (fun x => freed x ∨ x = wb) := by
  have heff' := (sh.eff.step_freeHeap hwb_init hk_init hwb_cur hnext hnone hother).mono
    (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ ⟨hf, _⟩ => hf)
  have hb1 : m'.blocks b1 = m.blocks b1 := hother b1 hne1
  have hb2 : m'.blocks b2 = m.blocks b2 := hother b2 hne2
  refine ⟨sh.hne, heff', ?_, ?_, sh.s1.of_blocks_eq hb1, sh.s2.of_blocks_eq hb2, ?_, ?_⟩
  · rintro (hf | rfl)
    · exact sh.notFreed1 hf
    · exact hne1 rfl
  · rintro (hf | rfl)
    · exact sh.notFreed2 hf
    · exact hne2 rfl
  · intro f hf hnw
    rw [readVal_eq_of_blocks_eq_sym tags hb1]
    exact sh.unchanged1 f hf hnw
  · intro f hf hnw
    rw [readVal_eq_of_blocks_eq_sym tags hb2]
    exact sh.unchanged2 f hf hnw

theorem SymHeap2.eff_range1_block2 {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed) :
    LocalEffect mInit m osInit os
      [(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size)]
      (fun x => x = b2) (fun _ => False) freed :=
  sh.eff.range2_to_range1_block2 sh.hne

theorem SymHeap2.global_ro_block_eq {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {rb : BlockId} {rblk : Block}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hrb : mInit.blocks rb = some rblk) (hgl : rblk.kind = .global) (hro : rblk.perm = .ro) :
    m.blocks rb = some rblk := by
  have hnf : ¬ freed rb := by
    intro hf
    obtain ⟨blk0, hb0, hk0, _⟩ := sh.eff.2.2.2.2.1 rb hf
    rw [hrb] at hb0; cases hb0; rw [hgl] at hk0; cases hk0
  have hne1 : rb ≠ b1 := by
    intro heq; subst heq
    rcases sh.s1.cell with ⟨sblk, hsblk, hrw, _⟩
    obtain ⟨blk', hb', hmeta, _⟩ := sh.eff.2.2.2.1 rb rblk hrb
      (Or.inl ⟨(rb, off1.toInt.toNat, off1.toInt.toNat + schema1.size), .head _, rfl⟩)
      sh.notFreed1
    rw [hsblk] at hb'; cases hb'
    have hp := hmeta.2.2.1; rw [hrw rfl, hro] at hp; cases hp
  have hne2 : rb ≠ b2 := by
    intro heq; subst heq
    rcases sh.s2.cell with ⟨sblk, hsblk, hrw, _⟩
    obtain ⟨blk', hb', hmeta, _⟩ := sh.eff.2.2.2.1 rb rblk hrb
      (Or.inl ⟨(rb, off2.toInt.toNat, off2.toInt.toNat + schema2.size),
        .tail _ (.head _), rfl⟩)
      sh.notFreed2
    rw [hsblk] at hb'; cases hb'
    have hp := hmeta.2.2.1; rw [hrw rfl, hro] at hp; cases hp
  have hnt : ¬ TouchesBlock
      [(b1, off1.toInt.toNat, off1.toInt.toNat + schema1.size),
       (b2, off2.toInt.toNat, off2.toInt.toNat + schema2.size)] rb := by
    rintro ⟨r, hr, hrb'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hne1 hrb'.symm
    · exact hne2 hrb'.symm
  exact (sh.eff.2.2.1 rb (by simp [hrb]) hnt id hnf).trans hrb

theorem SymHeap2.readVal_unchanged1 {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fld : String} {foff : Nat} {fty : CTy}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hcomp : StructSchemaComplete tags schema1)
    (hfl : fieldLayout? tags schema1.ty fld = some (foff, fty))
    (hnw : fld ∉ w1) :
    Sem.readVal tags m b1 (Int64.ofInt (off1.toInt + foff)) fty =
      Sem.readVal tags mInit b1 (Int64.ofInt (off1.toInt + foff)) fty := by
  obtain ⟨fd, hmem, hname, hoff_eq, hty_eq⟩ := hcomp fld foff fty hfl
  subst hname hoff_eq hty_eq
  exact sh.unchanged1 fd hmem hnw

theorem SymHeap2.readVal_unchanged2 {tags : TypeEnv} {mInit m : Mem} {osInit os : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop} {fld : String} {foff : Nat} {fty : CTy}
    (sh : SymHeap2 tags mInit osInit m os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hcomp : StructSchemaComplete tags schema2)
    (hfl : fieldLayout? tags schema2.ty fld = some (foff, fty))
    (hnw : fld ∉ w2) :
    Sem.readVal tags m b2 (Int64.ofInt (off2.toInt + foff)) fty =
      Sem.readVal tags mInit b2 (Int64.ofInt (off2.toInt + foff)) fty := by
  obtain ⟨fd, hmem, hname, hoff_eq, hty_eq⟩ := hcomp fld foff fty hfl
  subst hname hoff_eq hty_eq
  exact sh.unchanged2 fd hmem hnw

/-! ## 5. Chained-Assignment & `SymHeap` VCGen Stepping Lemmas and Tactics -/

private theorem decay_unqual_of_ptr_sym {pty sty : CTy} (h : pty.unqual = .ptr sty) :
    pty.decay.unqual = .ptr sty := by
  match pty with
  | .const_ t => exact decay_unqual_of_ptr_sym (pty := t) h
  | .typedef _ t => exact decay_unqual_of_ptr_sym (pty := t) h
  | .ptr _ => simpa [CTy.decay, CTy.unqual] using h
  | .void | .int _ | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at h
termination_by sizeOf pty

private theorem vcExprR_arrow_var_structAt_sym_ord
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hv : vals fld = some v)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hk : K v fd.ty.decay s mv mh)
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K :=
  vcExprR_arrow_var_structAt hx hpty hnmv hptr hu hs hf hnonAgg hmh hv hk hcover

private theorem vcExprR_arrow_var_arrayField_sym_ord
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty elemTy : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {cnt? : Option Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (harr : fd.ty.unqual = .array elemTy cnt?)
    (hk : ∀ child, Sem.selectionOrigin prog.tags s.mem .rval false b (Int64.ofInt (off.toInt + fd.off))
        fd.ty parent (some fld) = some child →
      K (.ptr b (Int64.ofInt (off.toInt + fd.off)) child) fd.ty.decay s mv mh)
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K :=
  vcExprR_arrow_var_arrayField hx hpty hnmv hptr hu hs hf harr hk hcover

private theorem vcExprDiscard_assign_arrow_var_structAt_sym_ord
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {op : AssignOp} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {rhs : CExpr} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3))
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign op (.arrow (.var x) fld) rhs) K :=
  vcExprDiscard_assign_arrow_var_structAt hx hpty hnmv hptr hu hs hf hnotAgg hrhs hcover

/-- Rvalue counterpart of `vcExprDiscard_assign_arrow_var_structAt` for nested/chained C
assignments such as `a->f1 = b->f2 = c->f3 = rhs`. -/
theorem vcExprR_assign_arrow_var_structAt
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {op : AssignOp} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {rhs : CExpr} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hrhs : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + fd.off)) fd.ty rval rty K)
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.assign op (.arrow (.var x) fld) rhs) K := by
  unfold vcExprR
  unfold vcExprLOrigin
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  rw [decay_unqual_of_ptr_sym hptr]
  dsimp only
  refine ⟨hcover, ?_⟩
  rw [← sizeofTy_unqual, hu, sizeofTy_unqual, hs.layoutOK.sizeEq] at hcover
  rw [hs.layoutOK.fieldLayout?_some hu hf]
  exact hs.vc_select_field hf hcover fun _ _ => hrhs

theorem SymHeap1.vc_assign_eq_by_mem
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {written : List String} {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap1 prog.tags mInit osInit s.mem s.os b off schema vals written freed)
    (hmem : fd ∈ schema.fields)
    (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv)
    (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m',
      SymHeap1 prog.tags mInit osInit m' s.os b off schema (vals.set fd.name cv) (fd.name :: written) freed →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fty rval rty K := by
  subst htyeq
  have hf := sh.sAt.layoutOK.field?_of_mem hmem
  refine sh.sAt.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast
  rw [hcast]
  refine ⟨ht, fun m' _ hs' hmut => ?_⟩
  exact hk m' (sh.step_writeField hf hs' hmut)

theorem SymHeap2.vc_assign_eq1_by_mem
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState}
    {b1 : BlockId} {addr off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hmem : fd ∈ schema1.fields)
    (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off1.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b1 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off1.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off1.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv)
    (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m',
      SymHeap2 prog.tags mInit osInit m' s.os
        b1 off1 schema1 (vals1.set fd.name cv) (fd.name :: w1)
        b2 off2 schema2 vals2 w2 freed →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b1, Int64.ofInt (off1.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b1 addr fty rval rty K := by
  subst htyeq
  have hf := sh.s1.layoutOK.field?_of_mem hmem
  refine sh.s1.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast
  rw [hcast]
  refine ⟨ht, fun m' _ hs1' hmut => ?_⟩
  exact hk m' (sh.step_writeField1 hf hs1' hmut)

theorem SymHeap2.vc_assign_eq2_by_mem
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)}
    {mInit : Mem} {osInit : OSState}
    {b1 : BlockId} {off1 : Int64} {schema1 : StructSchema} {vals1 : FieldVals} {w1 : List String}
    {b2 : BlockId} {addr off2 : Int64} {schema2 : StructSchema} {vals2 : FieldVals} {w2 : List String}
    {freed : BlockId → Prop}
    {fd : FieldDesc} {fty : CTy} {rval cv : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (sh : SymHeap2 prog.tags mInit osInit s.mem s.os b1 off1 schema1 vals1 w1 b2 off2 schema2 vals2 w2 freed)
    (hmem : fd ∈ schema2.fields)
    (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off2.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b2 ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off2.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off2.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcPureCast? fd.ty rval = some cv)
    (ht : ValScalarTyped fd.ty cv)
    (hk : ∀ m',
      SymHeap2 prog.tags mInit osInit m' s.os
        b1 off1 schema1 vals1 w1
        b2 off2 schema2 (vals2.set fd.name cv) (fd.name :: w2) freed →
      K cv fty { regs := s.regs, stack := s.stack, mem := m', os := s.os } mv
        ((b2, Int64.ofInt (off2.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b2 addr fty rval rty K := by
  subst htyeq
  have hf := sh.s2.layoutOK.field?_of_mem hmem
  refine sh.s2.vc_write_match_at hf haddr hnc hmh ?_
  unfold vcCast
  rw [hcast]
  refine ⟨ht, fun m' _ hs2' hmut => ?_⟩
  exact hk m' (sh.step_writeField2 hf hs2' hmut)

section SymHeapElab

open Lean Meta Elab Tactic

private def tagEndsWithSym (tag : Name) (s : String) : Bool :=
  match tag with
  | .str _ tail => tail == s
  | _ => false

private def assignGoalDefEqSym (g : MVarId) (e : Expr) : TacticM Unit := do
  let gTy ← g.getType
  let eTy ← inferType e
  if !(← isDefEq gTy eTy) then
    throwError "assignGoalDefEqSym: type mismatch\n  {gTy}\nvs\n  {eTy}"
  g.assign e

private def closeGoalWithSym (g : MVarId) (t : TSyntax `tactic) : TacticM Unit := do
  setGoals [g]
  evalTactic t
  if !(← getGoals).isEmpty then
    throwError "closeGoalWithSym: unsolved subgoals"

/-- Extract all available `(StructAt_proof_expr, mem, b, off, schema, reqRW)` views from local
hypotheses, projecting `SymHeap1.sAt`, `SymHeap2.s1`, `SymHeap2.s2`, and standalone `StructAt`s. -/
private def collectStructAtViews : TacticM (Array (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let lctx ← getLCtx
  let mut out := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    if ty.isAppOfArity ``SymHeap1 11 then
      let args := ty.getAppArgs
      let hs ← mkAppM ``SymHeap1.sAt #[ldecl.toExpr]
      out := out.push (hs, args[3]!, args[5]!, args[6]!, args[7]!, mkConst ``Bool.true)
    else if ty.isAppOfArity ``SymHeap2 16 then
      let args := ty.getAppArgs
      let hs1 ← mkAppM ``SymHeap2.s1 #[ldecl.toExpr]
      let hs2 ← mkAppM ``SymHeap2.s2 #[ldecl.toExpr]
      out := out.push (hs1, args[3]!, args[5]!, args[6]!, args[7]!, mkConst ``Bool.true)
      out := out.push (hs2, args[3]!, args[10]!, args[11]!, args[12]!, mkConst ``Bool.true)
    else if ty.isAppOfArity ``StructAt 7 then
      let args := ty.getAppArgs
      out := out.push (ldecl.toExpr, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!)
  return out

private def walkSchemaField (off' schema' addrGoal ftyGoal : Expr) :
    TacticM (Option (Expr × Expr)) := do
  let fieldsExpr ← mkProjection schema' `fields
  let rec go (fuel : Nat) (curr : Expr) : TacticM (Option (Expr × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let cw ← whnf curr
      match cw.getAppFnArgs with
      | (``List.cons, #[_, hd, tl]) =>
        let matched? ← withoutModifyingState do
          let fdTy ← mkProjection hd `ty
          if !(← isDefEq fdTy ftyGoal) then return false
          let fdOff ← mkProjection hd `off
          let offToInt ← mkAppM ``Int64.toInt #[off']
          let fdOffInt := mkApp (mkConst ``Int.ofNat) fdOff
          let sumExpr ← mkAppM ``HAdd.hAdd #[offToInt, fdOffInt]
          let rhsAddr := mkApp (mkConst ``Int64.ofInt) sumExpr
          let addrEqTy ← mkEq addrGoal rhsAddr
          let addrMVar ← mkFreshExprSyntheticOpaqueMVar addrEqTy
          let savedGoals ← getGoals
          setGoals [addrMVar.mvarId!]
          let addrClosed ← try
            evalTactic (← `(tactic|
              first
              | rfl
              | (simp only [bv_toInt_zero, Int.zero_add]; rfl)
              | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero,
                   Int.add_assoc, Int.reduceAdd, Nat.reduceAdd]; rfl)))
            pure (← getGoals).isEmpty
          catch _ => pure false
          setGoals savedGoals
          return addrClosed
        if matched? then
          let hmem ← mkAppOptM ``List.Mem.head #[some (mkConst ``FieldDesc), some hd, some tl]
          return some (hd, hmem)
        else
          match ← go fuel tl with
          | some (fd, hmemTail) =>
            let hmem ← mkAppOptM ``List.Mem.tail #[some (mkConst ``FieldDesc), some fd, some hd, none, some hmemTail]
            return some (fd, hmem)
          | none => return none
      | _ => return none
  go 512 fieldsExpr

/-- Discharge `∀ p ∈ mh, ...` sequence-point disjointness goals for empty or concrete `mh` lists. -/
macro "symheap_mh_tac" : tactic => `(tactic| (
  intro _p _hp
  first
  | (cases _hp; done)
  | (try simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp
     repeat (
       rcases _hp with rfl | _hp
       · try dsimp only
         first
         | (left; first | assumption | (symm; assumption))
         | (right; repeat (rw [int64_ofInt_toInt] <;> try omega); try (simp only [bv_toInt_zero, Int.zero_add]; omega); done))
     try (
       subst _hp
       try dsimp only
       first
       | (left; first | assumption | (symm; assumption))
       | (right; repeat (rw [int64_ofInt_toInt] <;> try omega); try (simp only [bv_toInt_zero, Int.zero_add]; omega); done))
     try cases _hp)))

private def applyWithSymStructAt
    (lemName : Name)
    (preTags : List (String × TacticM (TSyntax `tactic)))
    (postTags : List (String × TacticM (TSyntax `tactic)))
    (tryTags : List (String × TacticM (TSyntax `tactic))) : TacticM Unit := withMainContext do
  let views ← collectStructAtViews
  let mvarId ← getMainGoal
  let lem ← mkConstWithFreshMVarLevels lemName
  let goals ← mvarId.apply lem
  let mut hsGoal? : Option MVarId := none
  let mut remGoals : List MVarId := []
  for g in goals do
    let tag ← g.getTag
    if tagEndsWithSym tag "hs" then
      hsGoal? := some g
    else if let some (_, mkTac) := preTags.find? (fun (s, _) => tagEndsWithSym tag s) then
      closeGoalWithSym g (← mkTac)
    else
      remGoals := remGoals ++ [g]
  let some hsGoal := hsGoal? | throwError "applyWithSymStructAt: missing hs subgoal"
  for (hsExpr, _, _, _, _, _) in views do
    let saved ← saveState
    try
      assignGoalDefEqSym hsGoal hsExpr
      let mut outGoals : List MVarId := []
      for g in remGoals do
        let tag ← g.getTag
        if let some (_, mkTac) := postTags.find? (fun (s, _) => tagEndsWithSym tag s) then
          closeGoalWithSym g (← mkTac)
        else if let some (_, mkTac) := tryTags.find? (fun (s, _) => tagEndsWithSym tag s) then
          setGoals [g]
          evalTactic (← mkTac)
          outGoals := outGoals ++ (← getGoals)
        else
          outGoals := outGoals ++ [g]
      setGoals outGoals
      return
    catch _ =>
      restoreState saved
  throwError "applyWithSymStructAt: no matching SymHeap/StructAt hypothesis found"

elab "symheap_arrow_read_scalar" : tactic =>
  applyWithSymStructAt ``vcExprR_arrow_var_structAt_sym_ord
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("hnonAgg", `(tactic| decide)),
     ("hv", `(tactic| vc_field_vals_tac))]
    [("hmh", `(tactic| try symheap_mh_tac)), ("hcover", `(tactic| first | rfl | assumption))]

elab "symheap_arrow_read_array" : tactic =>
  applyWithSymStructAt ``vcExprR_arrow_var_arrayField_sym_ord
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("harr", `(tactic| rfl))]
    [("hcover", `(tactic| first | rfl | assumption))]

elab "symheap_read_heap_place" : tactic => withMainContext do
  let tgt ← getMainTarget
  if !tgt.isAppOfArity ``vcReadHeapPlace 8 then
    throwError "symheap_read_heap_place: expected vcReadHeapPlace goal"
  let args := tgt.getAppArgs
  let sExpr := args[1]!
  let bExpr := args[4]!
  let addrExpr := args[5]!
  let ftyExpr := args[6]!
  let memExpr ← mkProjection sExpr `mem
  let views ← collectStructAtViews
  for (hsExpr, m', b', off', schema', _) in views do
    let ok? ← withoutModifyingState do
      return (← isDefEq m' memExpr) && (← isDefEq b' bExpr)
    if !ok? then continue
    if let some (_fd, hmemExpr) ← walkSchemaField off' schema' addrExpr ftyExpr then
      let mvarId ← getMainGoal
      let lem ← mkConstWithFreshMVarLevels ``StructAt.vc_read_match_by_mem
      let goals ← mvarId.apply lem
      for g in goals do
        let tag ← g.getTag
        if tagEndsWithSym tag "hs" then assignGoalDefEqSym g hsExpr
        else if tagEndsWithSym tag "hmem" then assignGoalDefEqSym g hmemExpr
      let remGoals ← goals.filterM (fun g => return !(← g.isAssigned))
      setGoals remGoals
      evalTactic (← `(tactic| (
        · rfl
        · first
          | rfl
          | (simp only [bv_toInt_zero, Int.zero_add]; rfl)
          | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero,
               Int.add_assoc, Int.reduceAdd, Nat.reduceAdd]; rfl)
          | bv_omega
        · decide
        · try symheap_mh_tac
        · vc_field_vals_tac)))
      return
  throwError "symheap_read_heap_place: no matching SymHeap/StructAt field found"

elab "symheap_arrow_lhs_discard" : tactic =>
  applyWithSymStructAt ``vcExprDiscard_assign_arrow_var_structAt_sym_ord
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("hnotAgg", `(tactic| decide))]
    [("hcover", `(tactic| first | rfl | assumption))]

elab "symheap_arrow_lhs_rval" : tactic =>
  applyWithSymStructAt ``vcExprR_assign_arrow_var_structAt
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac))]
    [("hcover", `(tactic| first | rfl | assumption))]

/-- Step a `vcAssignPlaceFinish .eq` goal against an active `SymHeap1` or `SymHeap2` hypothesis,
automatically discharging `vcPureCast?`, `ValScalarTyped`, and `hmh`, and replacing the old
`SymHeap` hypothesis in place so no `m1..mN` or `hs1..hsN` hypotheses accumulate! -/
elab "symheap_assign_place" : tactic => withMainContext do
  let tgt ← getMainTarget
  if !tgt.isAppOfArity ``vcAssignPlaceFinish 12 then
    throwError "symheap_assign_place: expected vcAssignPlaceFinish goal"
  let args := tgt.getAppArgs
  let opWhnf ← whnf args[2]!
  if !opWhnf.isConstOf ``AssignOp.eq then
    throwError "symheap_assign_place: expected .eq assignment"
  let sExpr := args[3]!
  let bExpr := args[6]!
  let addrExpr := args[7]!
  let ftyExpr := args[8]!
  let memExpr ← mkProjection sExpr `mem
  let osExpr ← mkProjection sExpr `os
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    if ty.isAppOfArity ``SymHeap1 11 then
      let shArgs := ty.getAppArgs
      let shMem := shArgs[3]!
      let shOs := shArgs[4]!
      let b' := shArgs[5]!
      let off' := shArgs[6]!
      let schema' := shArgs[7]!
      let ok? ← withoutModifyingState do
        return (← isDefEq shMem memExpr) && (← isDefEq shOs osExpr) && (← isDefEq b' bExpr)
      if !ok? then continue
      if let some (_, hmemExpr) ← walkSchemaField off' schema' addrExpr ftyExpr then
        let shName := ldecl.userName
        let oldMemFVar? := if shMem.isFVar then some shMem.fvarId! else none
        let mInitFVar? := if shArgs[1]!.isFVar then some shArgs[1]!.fvarId! else none
        let mvarId ← getMainGoal
        let lem ← mkConstWithFreshMVarLevels ``SymHeap1.vc_assign_eq_by_mem
        let goals ← mvarId.apply lem
        for g in goals do
          let tag ← g.getTag
          if tagEndsWithSym tag "sh" then assignGoalDefEqSym g ldecl.toExpr
          else if tagEndsWithSym tag "hmem" then assignGoalDefEqSym g hmemExpr
        let remGoals ← goals.filterM (fun g => return !(← g.isAssigned))
        let hboundsTac ← `(tactic| (
          have _hoff_bd := StructAt.inBounds ($(mkIdent shName)).sAt
          rcases _hoff_bd with ⟨_h0, _blk, _hblk, _hsz⟩
          have _hsz_le := Nat.le_trans (Nat.le_add_right _ _) _hsz
          have _hlim := _blk.sizeLt; rw [ptrDiffLimit_val] at _hlim))
        for g in remGoals do
          if ← g.isAssigned then continue
          let tag ← g.getTag
          if tagEndsWithSym tag "htyeq" then
            closeGoalWithSym g (← `(tactic| rfl))
          else if tagEndsWithSym tag "haddr" then
            closeGoalWithSym g (← `(tactic| first
              | rfl
              | (simp only [bv_toInt_zero, Int.zero_add]; rfl)
              | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero,
                   Int.add_assoc, Int.reduceAdd, Nat.reduceAdd]; rfl)
              | bv_omega))
          else if tagEndsWithSym tag "hnc" then
            closeGoalWithSym g (← `(tactic| decide))
          else if tagEndsWithSym tag "hmh" then
            closeGoalWithSym g (← `(tactic| ($hboundsTac; symheap_mh_tac)))
          else if tagEndsWithSym tag "hcast" then
            closeGoalWithSym g (← `(tactic| first
              | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid,
                   isVoid_void, isVoid_int, isVoid_typedef, isVoid_const, isVoid_ptr, isVoid_enum, isVoid_fnPtr,
                   intKind?_int, intKind?_typedef, intKind?_const, intKind?_enum,
                   intKind?_ptr, intKind?_fnPtr, intKind?_void,
                   ofIntCast_valIntNum, valIntNum, Sem.ofIntCast, IntKind.signed, IntKind.bits,
                   BitVec.ofInt_ofNat, bv_ofInt_zero, bv_toNat_zero, bv_toInt_zero,
                   Nat.reducePow, Nat.reduceMod, Nat.reduceLT, Nat.reduceMul,
                   Int.reducePow, Int.reduceMod, Int.reduceLT, Int.reduceSub, Int.reduceNeg,
                   beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                 rfl)
              | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
              | rfl))
          else if tagEndsWithSym tag "ht" then
            closeGoalWithSym g (← `(tactic| (
              simp only [ValScalarTyped, CTy.unqual]
              first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)))
        let finalGoals ← remGoals.filterM (fun g => return !(← g.isAssigned))
        setGoals finalGoals
        if (← getGoals).length == 1 then
          let hkGoal ← getMainGoal
          let hkGoal ← hkGoal.tryClearMany #[ldecl.fvarId]
          let hkGoal ← match oldMemFVar?, mInitFVar? with
            | some mf, some m0f =>
              if mf != m0f then hkGoal.tryClearMany #[mf] else pure hkGoal
            | some mf, none => hkGoal.tryClearMany #[mf]
            | _, _ => pure hkGoal
          let memName := match oldMemFVar? with
            | some mf =>
              if mInitFVar? != some mf then
                match lctx.find? mf with | some d => d.userName | none => `m_cur
              else `m_cur
            | none => `m_cur
          let (_, hkGoal') ← hkGoal.introN 2 [memName, shName]
          setGoals [hkGoal']
          evalTactic (← `(tactic| try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))
        return
    else if ty.isAppOfArity ``SymHeap2 16 then
      let shArgs := ty.getAppArgs
      let shMem := shArgs[3]!
      let shOs := shArgs[4]!
      let b1' := shArgs[5]!
      let off1' := shArgs[6]!
      let schema1' := shArgs[7]!
      let b2' := shArgs[10]!
      let off2' := shArgs[11]!
      let schema2' := shArgs[12]!
      let memOk? ← withoutModifyingState do
        return (← isDefEq shMem memExpr) && (← isDefEq shOs osExpr)
      if !memOk? then continue
      let slot? ← do
        let is1 ← withoutModifyingState (isDefEq b1' bExpr)
        if is1 then
          if let some (_, hm) ← walkSchemaField off1' schema1' addrExpr ftyExpr then
            pure (some (true, hm))
          else pure none
        else
          let is2 ← withoutModifyingState (isDefEq b2' bExpr)
          if is2 then
            if let some (_, hm) ← walkSchemaField off2' schema2' addrExpr ftyExpr then
              pure (some (false, hm))
            else pure none
          else pure none
      if let some (isSlot1, hmemExpr) := slot? then
        let shName := ldecl.userName
        let oldMemFVar? := if shMem.isFVar then some shMem.fvarId! else none
        let mInitFVar? := if shArgs[1]!.isFVar then some shArgs[1]!.fvarId! else none
        let lemName := if isSlot1 then ``SymHeap2.vc_assign_eq1_by_mem else ``SymHeap2.vc_assign_eq2_by_mem
        let mvarId ← getMainGoal
        let lem ← mkConstWithFreshMVarLevels lemName
        let goals ← mvarId.apply lem
        for g in goals do
          let tag ← g.getTag
          if tagEndsWithSym tag "sh" then assignGoalDefEqSym g ldecl.toExpr
          else if tagEndsWithSym tag "hmem" then assignGoalDefEqSym g hmemExpr
        let remGoals ← goals.filterM (fun g => return !(← g.isAssigned))
        let hboundsTac ← `(tactic| (
          have _hne_sh := ($(mkIdent shName)).hne
          have _hoff1_bd := StructAt.inBounds ($(mkIdent shName)).s1
          have _hoff2_bd := StructAt.inBounds ($(mkIdent shName)).s2
          rcases _hoff1_bd with ⟨_h01, _blk1, _hblk1, _hsz1⟩
          rcases _hoff2_bd with ⟨_h02, _blk2, _hblk2, _hsz2⟩
          have _hsz1_le := Nat.le_trans (Nat.le_add_right _ _) _hsz1
          have _hsz2_le := Nat.le_trans (Nat.le_add_right _ _) _hsz2
          have _hlim1 := _blk1.sizeLt; rw [ptrDiffLimit_val] at _hlim1
          have _hlim2 := _blk2.sizeLt; rw [ptrDiffLimit_val] at _hlim2))
        for g in remGoals do
          if ← g.isAssigned then continue
          let tag ← g.getTag
          if tagEndsWithSym tag "htyeq" then
            closeGoalWithSym g (← `(tactic| rfl))
          else if tagEndsWithSym tag "haddr" then
            closeGoalWithSym g (← `(tactic| first
              | rfl
              | (simp only [bv_toInt_zero, Int.zero_add]; rfl)
              | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero,
                   Int.add_assoc, Int.reduceAdd, Nat.reduceAdd]; rfl)
              | bv_omega))
          else if tagEndsWithSym tag "hnc" then
            closeGoalWithSym g (← `(tactic| decide))
          else if tagEndsWithSym tag "hmh" then
            closeGoalWithSym g (← `(tactic| ($hboundsTac; symheap_mh_tac)))
          else if tagEndsWithSym tag "hcast" then
            closeGoalWithSym g (← `(tactic| first
              | (simp only [vcPureCast?, CTy.unqual, CTy.isVoid,
                   isVoid_void, isVoid_int, isVoid_typedef, isVoid_const, isVoid_ptr, isVoid_enum, isVoid_fnPtr,
                   intKind?_int, intKind?_typedef, intKind?_const, intKind?_enum,
                   intKind?_ptr, intKind?_fnPtr, intKind?_void,
                   ofIntCast_valIntNum, valIntNum, Sem.ofIntCast, IntKind.signed, IntKind.bits,
                   BitVec.ofInt_ofNat, bv_ofInt_zero, bv_toNat_zero, bv_toInt_zero,
                   Nat.reducePow, Nat.reduceMod, Nat.reduceLT, Nat.reduceMul,
                   Int.reducePow, Int.reduceMod, Int.reduceLT, Int.reduceSub, Int.reduceNeg,
                   beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                 rfl)
              | (simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast])
              | rfl))
          else if tagEndsWithSym tag "ht" then
            closeGoalWithSym g (← `(tactic| (
              simp only [ValScalarTyped, CTy.unqual]
              first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)))
        let finalGoals ← remGoals.filterM (fun g => return !(← g.isAssigned))
        setGoals finalGoals
        if (← getGoals).length == 1 then
          let hkGoal ← getMainGoal
          let hkGoal ← hkGoal.tryClearMany #[ldecl.fvarId]
          let hkGoal ← match oldMemFVar?, mInitFVar? with
            | some mf, some m0f =>
              if mf != m0f then hkGoal.tryClearMany #[mf] else pure hkGoal
            | some mf, none => hkGoal.tryClearMany #[mf]
            | _, _ => pure hkGoal
          let memName := match oldMemFVar? with
            | some mf =>
              if mInitFVar? != some mf then
                match lctx.find? mf with | some d => d.userName | none => `m_cur
              else `m_cur
            | none => `m_cur
          let (_, hkGoal') ← hkGoal.introN 2 [memName, shName]
          setGoals [hkGoal']
          evalTactic (← `(tactic| try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))
        return
  throwError "symheap_assign_place: no matching SymHeap1/SymHeap2 field found"

end SymHeapElab

macro "symheap_read" : tactic => `(tactic|
  first
  | focus symheap_arrow_read_scalar
  | focus symheap_arrow_read_array
  | focus symheap_read_heap_place)

macro "symheap_write" : tactic => `(tactic|
  first
  | focus symheap_assign_place
  | focus symheap_arrow_lhs_discard
  | focus symheap_arrow_lhs_rval)

macro "symheap_step" : tactic => `(tactic|
  first
  | symheap_read
  | symheap_write
  | vc_unfold_to_loop)

/-! ## 6. Sequential `if` Auto-Join Combinators (`vcStmtListGen_if_join`, `vc_if_reg`) -/

/-- Continuation used inside branches of a joined `if` statement. -/
def kJoinOf (k : ContPost) (J : SymState → Prop) : ContPost :=
  { normal := J
    onBreak := k.onBreak
    onContinue := k.onContinue
    onReturn := k.onReturn
    onGoto := fun _ _ => False }

/-- Generic CPS join combinator for `(.ifStmt c t f?) :: rest` (for any `rest`, empty or non-empty,
with zero label side conditions): prove both branches establish `J`, then prove `rest` ONCE from `J`. -/
theorem vcStmtListGen_if_join {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {c : CExpr} {t : AnnStmt} {f? : Option AnnStmt} {rest : List AnnStmt}
    (J : SymState → Prop)
    (hbranch : vcExprR prog cfg contracts baseEnv s [] [] c fun vc _ s1 _ _ =>
      vcBranch vc
        (vcStmtGen strict prog cfg contracts baseEnv retTy (kJoinOf k J) s1 t)
        (match f? with
         | some f => vcStmtGen strict prog cfg contracts baseEnv retTy (kJoinOf k J) s1 f
         | none => J s1))
    (hcont : ∀ s', J s' → vcStmtListGen strict prog cfg contracts baseEnv retTy k s' rest) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.ifStmt c t f? :: rest) := by
  cases s with
  | mk r stk m os =>
    cases rest with
    | nil =>
      rw [vcStmtListGen_singleton_mk]
      refine vcStmtGen_mono (k1 := kJoinOf k J) ?_ ?_
      · exact ⟨fun s' hj => by cases s'; simpa [vcStmtListGen_nil_mk] using hcont _ hj,
          fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩
      · cases f? with
        | none => rw [vcStmtGen_ifStmt_none_mk]; exact hbranch
        | some f => rw [vcStmtGen_ifStmt_some_mk]; exact hbranch
    | cons hd2 tl =>
      rw [vcStmtListGen_cons_mk]
      refine vcStmtGen_mono (k1 := kJoinOf k J) ?_ ?_
      · exact ⟨hcont, fun _ h => h, fun _ h => h, fun _ _ _ h => h, fun _ _ h => False.elim h⟩
      · cases f? with
        | none => rw [vcStmtGen_ifStmt_none_mk]; exact hbranch
        | some f => rw [vcStmtGen_ifStmt_some_mk]; exact hbranch

/-- One-armed register-merging `if` combinator (`if (c) t; rest`):
merges `x` from `vt` (on `P`) and `vf` (on `¬ P`, when `s.regs.lookup x = some (vf, ty)`)
directly into `{ s with regs := s.regs.set x (if P then vt else vf) ty }` with zero existentials! -/
theorem vcStmtListGen_if_reg_none {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {c : CExpr} {t : AnnStmt} {rest : List AnnStmt}
    (x : String) (P : Prop) [Decidable P] {vt vf : Val} {ty : CTy}
    (hlk : s.regs.lookup x = some (vf, ty))
    (hc : vcExprR prog cfg contracts baseEnv s [] [] c fun vc _ s1 _ _ =>
      s1 = s ∧ vcTruthy vc = some P)
    (ht : P → vcStmtGen strict prog cfg contracts baseEnv retTy
      (kJoinOf k (fun s' => s' = { s with regs := s.regs.set x vt ty })) s t)
    (hcont : vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { s with regs := s.regs.set x (if P then vt else vf) ty } rest) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.ifStmt c t none :: rest) := by
  refine vcStmtListGen_if_join
    (fun s' => s' = { s with regs := s.regs.set x (if P then vt else vf) ty }) ?_ ?_
  · refine vcExprR_mono (fun vc _ s1 _ _ ⟨hs1, htr⟩ => ?_) hc
    subst hs1
    unfold vcBranch
    rw [htr]
    refine ⟨fun hp => ?_, fun hnp => ?_⟩
    · simp only [hp, ↓reduceIte]
      exact ht hp
    · simp only [hnp, ↓reduceIte, RegEnv.set_self_of_lookup hlk]
  · intro s' hs'
    subst hs'
    exact hcont

/-- Two-armed register-merging `if` combinator (`if (c) t; else f; rest`). -/
theorem vcStmtListGen_if_reg_some {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {c : CExpr} {t f : AnnStmt} {rest : List AnnStmt}
    (x : String) (P : Prop) [Decidable P] {vt vf : Val} {ty : CTy}
    (hc : vcExprR prog cfg contracts baseEnv s [] [] c fun vc _ s1 _ _ =>
      s1 = s ∧ vcTruthy vc = some P)
    (ht : P → vcStmtGen strict prog cfg contracts baseEnv retTy
      (kJoinOf k (fun s' => s' = { s with regs := s.regs.set x vt ty })) s t)
    (hf : ¬ P → vcStmtGen strict prog cfg contracts baseEnv retTy
      (kJoinOf k (fun s' => s' = { s with regs := s.regs.set x vf ty })) s f)
    (hcont : vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { s with regs := s.regs.set x (if P then vt else vf) ty } rest) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.ifStmt c t (some f) :: rest) := by
  refine vcStmtListGen_if_join
    (fun s' => s' = { s with regs := s.regs.set x (if P then vt else vf) ty }) ?_ ?_
  · refine vcExprR_mono (fun vc _ s1 _ _ ⟨hs1, htr⟩ => ?_) hc
    subst hs1
    unfold vcBranch
    rw [htr]
    refine ⟨fun hp => ?_, fun hnp => ?_⟩
    · simp only [hp, ↓reduceIte]; exact ht hp
    · simp only [hnp, ↓reduceIte]; exact hf hnp
  · intro s' hs'
    subst hs'
    exact hcont

/-! ## 7. Deterministic `ROByteBuf` Indexing & Post-Increment Deref Helpers -/

/-- Deterministic concrete byte lookup at offset `pos` of block `b` in `m` (`0` if absent/undef). -/
def memByteAt (m : Mem) (b : BlockId) (pos : Nat) : BitVec IntKind.u8.bits :=
  match m.blocks b with
  | some blk => match blk.bytes pos with | .byte u => u.toBitVec | _ => 0
  | none => 0

theorem ROByteBuf.readVal_memByteAt {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {lo hi pos : Nat} {el : CTy}
    (h : ROByteBuf m b lo hi) (hoff : off.toInt = (pos : Int))
    (hlo : lo ≤ pos) (hhi : pos < hi) (hel : el.unqual = .int .u8) :
    Sem.readVal tags m b off el = some (.int .u8 (memByteAt m b pos)) := by
  rcases h with ⟨blk, hb, _, h2, hconcr⟩
  obtain ⟨u, hu⟩ := hconcr pos hlo hhi
  have hmb : memByteAt m b pos = u.toBitVec := by
    unfold memByteAt; rw [hb]; dsimp only; rw [hu]
  rw [hmb]
  have h0 : 0 ≤ off.toInt := by omega
  have hal : Mem.isAligned blk off 1 = true := isAligned_one h0
  have hin : Mem.inBounds blk off 1 = true :=
    inBounds_iff.mpr ⟨h0, by rw [hoff]; exact Nat.le_trans (by omega) h2⟩
  have hrd : m.readBytes b off 1 = some [.byte u] := by
    rw [readBytes_of_bounds hb hin]
    have hnat : off.toInt.toNat = pos := by omega
    simp [hnat, hu]
  unfold Sem.readVal
  rw [← cty_unqual_idem el, hel]
  change (do let blk ← m.blocks b
             let _ ← guard (Mem.isAligned blk off 1 = true)
             let bs ← m.readBytes b off 1
             let v ← Mem.decodeInt .u8 bs
             pure (Val.int .u8 v)) = _
  simp only [hb, hal, guard_true, hrd, decodeInt_u8_byte, bind, Option.bind, pure, Pure.pure]

theorem ROByteBuf.int64_add_toInt {m : Mem} {b : BlockId} {off : Int64}
    {lo hi pos k : Nat}
    (h : ROByteBuf m b lo hi) (hoff : off.toInt = (pos : Int)) (hle : pos + k ≤ hi) :
    (Int64.ofInt (off.toInt + k)).toInt = ((pos + k : Nat) : Int) := by
  rcases h with ⟨blk, _, _, hsz, _⟩
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  rw [hoff]
  exact int64_ofInt_toInt (by omega) (by omega)

/-- Step `buf[idx]` (`u8` element) on a `ROByteBuf` deterministically to `memByteAt s.mem b (pos + k)`. -/
theorem ROByteBuf.vcExprR_index_var_u8
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {idx : CExpr} {b : BlockId} {off : Int64} {pty el : CTy}
    {lo hi pos k : Nat} {ik : IntKind}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hbuf : ROByteBuf s.mem b lo hi)
    {origin : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off origin, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr el)
    (hel : el.unqual = .int .u8)
    (hoff : off.toInt = (pos : Int))
    (hlo : lo ≤ pos + k) (hhi : pos + k < hi)
    (hmh : mh = [])
    (hidx : vcExprR prog cfg contracts baseEnv s mv [] idx fun iv _ s2 mv2 mh2 =>
      s2 = s ∧ mv2 = mv ∧ mh2 = [] ∧ Sem.valAsInt? iv = some (ik, (k : Int)))
    (hk : K (.int .u8 (memByteAt s.mem b (pos + k))) el.decay s mv [])
    (hstart : PtrOrigin.covers origin off.toInt 0 = true := by rfl)
    (hbyte : PtrOrigin.covers origin (off.toInt + k) 1 = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.index (.var x) idx) K := by
  subst hmh
  unfold vcExprR
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  refine vcExprR_mono (fun iv _ s2 mv2 mh2 ⟨hs2, hmv2, hmh2, hiv⟩ => ?_) hidx
  subst hs2 hmv2 hmh2
  rw [decay_unqual_of_ptr_sym hptr, hiv]
  dsimp only
  simp only [Sem.subscriptBound, Sem.needsSubscriptBound, Bool.false_eq_true, ↓reduceIte, Sem.evalSubscript]
  rw [hbuf.evalPtrAdd_nat hoff (by omega) hel origin hstart (covers_address_of_value hbyte)]
  dsimp only
  have hnonAgg : isNonAggRvalTy el = true := by simp [isNonAggRvalTy, hel]
  have hoff_k := hbuf.int64_add_toInt (k := k) hoff (by omega)
  have hrd := hbuf.readVal_memByteAt (tags := prog.tags) hoff_k hlo hhi hel
  have hsel : Sem.selectionOrigin prog.tags s2.mem .rval false b (Int64.ofInt (off.toInt + k)) el origin none = some origin := by
    have hsz : sizeofTy prog.tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
    have hval : PtrOrigin.covers origin (Int64.ofInt (off.toInt + k)).toInt 1 = true := by
      rw [hoff_k, Int.natCast_add, ← hoff]
      exact hbyte
    simp only [Sem.selectionOrigin, Bool.false_eq_true, ↓reduceIte, hsz, hval, guard_true, bind, Option.bind, CTy.isArray, hel]
    rfl
  rcases hbuf with ⟨blk, hblk, _⟩
  simp only [vcSelect, hsel, vcReadHeapPlace, vcSelectedValue, CTy.isArray, hel, hnonAgg, hrd, true_and, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨blk, hblk⟩, (fun _ hp => by cases hp), hk⟩

/-- Step `*buf++` (`u8` element) on a `ROByteBuf`, advancing `buf` to `off + 1` and yielding
`memByteAt s.mem b pos`. -/
theorem ROByteBuf.vcExprR_deref_postInc_var_u8
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {b : BlockId} {off : Int64} {pty el : CTy}
    {lo hi pos : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hbuf : ROByteBuf s.mem b lo hi)
    {origin : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off origin, pty))
    (hnc : pty.isConst = false)
    (hptr : pty.unqual = .ptr el)
    (hel : el.unqual = .int .u8)
    (hnmv : x ∉ mv)
    (hmh : mh = [])
    (hoff : off.toInt = (pos : Int))
    (hlo : lo ≤ pos) (hhi : pos < hi)
    (hk : K (.int .u8 (memByteAt s.mem b pos)) el.decay
      { s with regs := s.regs.set x (.ptr b (Int64.ofInt (off.toInt + 1)) origin) pty } (x :: mv) [])
    (hbyte : PtrOrigin.covers origin off.toInt 1 = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.deref (.incDec .postInc (.var x))) K := by
  subst hmh
  have hstart := covers_address_of_value hbyte
  have hend : PtrOrigin.covers origin (off.toInt + 1) 0 = true := by
    cases origin with
    | none => rfl
    | some o => simp [PtrOrigin.covers] at hbyte ⊢; omega
  have hptr_b : pty.isPtr = true := by unfold CTy.isPtr; rw [hptr]
  have hab : Sem.applyBinary cfg prog.tags s.mem .add (.ptr b off origin) pty
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr b (Int64.ofInt (off.toInt + 1)) origin, pty.unqual) := by
    have hadv : Sem.evalPtrAdd cfg prog.tags s.mem (.ptr b off origin) el 1 =
        some (.ptr b (Int64.ofInt (off.toInt + 1)) origin) := by
      simpa using hbuf.evalPtrAdd_nat (cfg := cfg) (tags := prog.tags) (el := el) (k := 1) hoff (by omega) hel origin hstart hend
    have hi2 : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) = some (.i32, 1) := rfl
    unfold Sem.applyBinary
    simp only [hptr_b, Bool.true_or, ↓reduceIte, hptr, hi2, hadv, Option.map_some]
  have hpc : vcPureCast? pty (.ptr b (Int64.ofInt (off.toInt + 1)) origin) =
      some (.ptr b (Int64.ofInt (off.toInt + 1)) origin) := by
    unfold vcPureCast?; rw [hptr]; rfl
  have hvt : ValScalarTyped pty (.ptr b (Int64.ofInt (off.toInt + 1)) origin) := by
    unfold ValScalarTyped; rw [hptr]; exact Or.inr ⟨_, _, rfl⟩
  have hrd := hbuf.readVal_memByteAt (tags := prog.tags) hoff hlo hhi hel
  have hnonAgg : isNonAggRvalTy el = true := by simp [isNonAggRvalTy, hel]
  rcases hbuf with ⟨blk, hblk, _⟩
  unfold vcExprR
  unfold vcExprR
  rw [hx]
  refine ⟨hnmv, Val.noConfusion, hnc, ?_⟩
  unfold vcBinary
  simp only [hptr_b, Bool.true_or, show (BinOp.add == .eq) = false from rfl,
    show (BinOp.add == .ne) = false from rfl, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hab]
  unfold vcCast
  rw [hpc]
  refine ⟨hvt, fun off' hoff' => ?_⟩
  subst hoff'
  rw [hptr]
  dsimp only
  have hsz : sizeofTy prog.tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hsel : Sem.selectionOrigin prog.tags s.mem .rval false b off el origin none = some origin := by
    simp only [Sem.selectionOrigin, Bool.false_eq_true, ↓reduceIte, hsz, hbyte, guard_true, bind, Option.bind, CTy.isArray, hel]
    rfl
  simp only [vcSelect, hsel, vcReadDerefPlace, vcSelectedValue, CTy.isArray, hel, hnonAgg, hrd, true_and, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨blk, hblk⟩, (fun _ hp => by cases hp), hk⟩

/-- Step `buf += k` (`0 ≤ k < 2^31`, `u8` element) on a `ROByteBuf`. -/
theorem ROByteBuf.vcExprDiscard_addEq_var_u8
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x : String} {b : BlockId} {off : Int64} {pty el : CTy}
    {lo hi pos k : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hbuf : ROByteBuf s.mem b lo hi)
    {origin : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off origin, pty))
    (hnc : pty.isConst = false)
    (hptr : pty.unqual = .ptr el)
    (hel : el.unqual = .int .u8)
    (hnmv : x ∉ mv)
    (hoff : off.toInt = (pos : Int))
    (hle : pos + k ≤ hi) (hk31 : k < 2 ^ 31)
    (hk : K { s with regs := s.regs.set x (.ptr b (Int64.ofInt (off.toInt + k)) origin) pty } (x :: mv) mh)
    (hstart : PtrOrigin.covers origin off.toInt 0 = true := by rfl)
    (hend : PtrOrigin.covers origin (off.toInt + k) 0 = true := by rfl) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh
      (.assign .addEq (.var x) (.lit k .i32 .none .dec none)) K := by
  have hptr_b : pty.isPtr = true := by unfold CTy.isPtr; rw [hptr]
  have hab : Sem.applyBinary cfg prog.tags s.mem .add (.ptr b off origin) pty
      (Sem.ofIntCast .i32 k) (.int .i32) =
      some (.ptr b (Int64.ofInt (off.toInt + k)) origin, pty.unqual) := by
    have hadv := hbuf.evalPtrAdd_nat (cfg := cfg) (tags := prog.tags) (el := el) (k := k) hoff hle hel origin hstart hend
    have hi2 : Sem.valAsInt? (Sem.ofIntCast .i32 (k : Int)) = some (.i32, (k : Int)) := by
      unfold Sem.ofIntCast
      change some (IntKind.i32, (BitVec.ofInt 32 (k : Int)).toInt) = some (IntKind.i32, (k : Int))
      congr 2
      rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    unfold Sem.applyBinary
    simp only [hptr_b, Bool.true_or, ↓reduceIte, hptr, hi2, hadv, Option.map_some]
  have hpc : vcPureCast? pty (.ptr b (Int64.ofInt (off.toInt + k)) origin) =
      some (.ptr b (Int64.ofInt (off.toInt + k)) origin) := by
    unfold vcPureCast?; rw [hptr]; rfl
  have hvt : ValScalarTyped pty (.ptr b (Int64.ofInt (off.toInt + k)) origin) := by
    unfold ValScalarTyped; rw [hptr]; exact Or.inr ⟨_, _, rfl⟩
  unfold vcExprDiscard
  rw [hx]
  unfold vcExprR
  refine ⟨hnmv, hnc, ?_⟩
  rw [hx]
  refine ⟨rfl, ?_⟩
  simp only [Sem.assignOpToBin?]
  refine ⟨Val.noConfusion, ?_⟩
  unfold vcBinary
  cases hc_val : Sem.ofIntCast .i32 (k : Int) with
  | int ik bv =>
    simp only [hptr_b, Bool.true_or, show (BinOp.add == .eq) = false from rfl,
      show (BinOp.add == .ne) = false from rfl, Bool.or_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hc_val]
    simp only [hab]
    unfold vcCast
    rw [hpc]
    exact ⟨hvt, fun off' hoff' => hoff' ▸ hk⟩
  | _ => cases hc_val

end VCGen
