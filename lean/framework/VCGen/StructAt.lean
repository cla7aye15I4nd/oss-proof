import Lean
import VCGen.LocalBuf

/-!
# Generic Struct Lens, Precomputed Disjointness, Array Slices, and VCGen Tactics (`C99.Proof.StructAt`)

100% zlib-agnostic abstractions for C struct/union/array field reasoning over `VCGen`:
- `FieldDesc`, `StructSchema`, `StructLayoutOK`: precomputed linear-time (`O(F)`) interval
  disjointness and alignment/size metadata keyed by `CTy` (`ty.unqual`), deriving pairwise field
  disjointness generically once.
- `FieldVals`, `StructAt`: bundled field-value map (`String → Option Val`) with O(1) bulk frame
  (`StructAt.writeField_some`) emitting tight `MemMutRange`, plus `.member` embedded struct and
  union helpers (`StructAt.member_empty`, `writeVal_unionField_some`).
- `ArraySlice` & `StructAt.arrayField`: typed array-slice view bridging to `ROByteBuf`,
  `CursorBuf`, pointer arithmetic (`evalPtrAdd`, `evalPtrDiff`), and element `StructAt`.
- Dual-mode VCGen arrow/member lemmas and tactics (`vc_field_layout`, `vc_arrow_read`,
  `vc_arrow_write`).
-/

namespace VCGen

open C99 Machine C99.Sem C99.Proof

/-! ## 1. Schema Metadata & Precomputed Disjointness (`StructSchema`, `StructLayoutOK`) -/

/-- Static layout descriptor for one field of a C struct. -/
structure FieldDesc where
  name : String
  off : Nat
  ty : CTy
  sz : Nat
  align : Nat
  deriving BEq

/-- Static layout schema for a C struct or typedef-struct (`ty` is matched up to `CTy.unqual`). -/
structure StructSchema where
  ty : CTy
  size : Nat
  align : Nat
  fields : List FieldDesc

/-- Lookup a field descriptor by name in `s.fields`. -/
def StructSchema.field? (s : StructSchema) (fld : String) : Option FieldDesc :=
  s.fields.find? (·.name == fld)

/-- Decidable check that all field names in a list are pairwise distinct. -/
def fieldsAllDistinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && fieldsAllDistinct xs

/-- Decidable linear check that fields appear in monotonically non-overlapping byte spans `[cur, ...)`. -/
def fieldsDisjointSorted (cur : Nat) : List FieldDesc → Bool
  | [] => true
  | f :: rest => cur ≤ f.off && fieldsDisjointSorted (f.off + f.sz) rest

/-- Decidable check that every field's alignment and offset fits cleanly inside `(totalSz, totalAl)`. -/
def fieldsArithOK (totalSz totalAl : Nat) : List FieldDesc → Bool
  | [] => true
  | f :: rest =>
    (0 < f.align) && (f.off + f.sz ≤ totalSz) &&
    (totalAl % f.align == 0) && (f.off % f.align == 0) &&
    fieldsArithOK totalSz totalAl rest

/-- Verified layout certificate linking a `StructSchema` to `tags : TypeEnv`. -/
structure StructLayoutOK (tags : TypeEnv) (s : StructSchema) : Prop where
  sizeEq : sizeofTy tags s.ty = s.size
  alignEq : alignofTy tags s.ty = s.align
  alignPos : 0 < s.align
  namesNodup : (s.fields.map (·.name)).Nodup
  disjointSorted : fieldsDisjointSorted 0 s.fields = true
  arithOK : fieldsArithOK s.size s.align s.fields = true
  fieldLayoutSome : ∀ f ∈ s.fields, fieldLayout? tags s.ty f.name = some (f.off, f.ty)
  fieldSizesAligns : ∀ f ∈ s.fields, sizeofTy tags f.ty = f.sz ∧ alignofTy tags f.ty = f.align

theorem fieldLayout?_unqual (tags : TypeEnv) (ty : CTy) (fld : String) :
    fieldLayout? tags ty.unqual fld = fieldLayout? tags ty fld := by
  unfold fieldLayout?
  rw [cty_unqual_idem]

theorem nodup_of_fieldsAllDistinct : ∀ {xs : List String}, fieldsAllDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [fieldsAllDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hx : x ∉ xs := by
      intro hm
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
      rw [hc] at h
      cases h.1
    exact List.nodup_cons.mpr ⟨hx, nodup_of_fieldsAllDistinct h.2⟩

theorem StructSchema.field?_mem {s : StructSchema}
    {fld : String} {fd : FieldDesc} (hf : s.field? fld = some fd) :
    fd ∈ s.fields ∧ fd.name = fld := by
  unfold StructSchema.field? at hf
  exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

private theorem find?_field_of_mem :
    ∀ {fs : List FieldDesc} {f : FieldDesc},
      (fs.map (·.name)).Nodup → f ∈ fs → fs.find? (·.name == f.name) = some f
  | [], _, _, hf => by cases hf
  | g :: gs, f, hnodup, hf => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases hnodup with ⟨hg_not, hgs_nodup⟩
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | hmem
    · simp
    · have hne : (g.name == f.name) = false := by
        refine beq_false_of_ne ?_
        intro heq
        exact hg_not ⟨f, hmem, heq.symm⟩
      simp only [hne]
      exact find?_field_of_mem hgs_nodup hmem

theorem StructLayoutOK.field?_of_mem {tags : TypeEnv} {s : StructSchema}
    (hok : StructLayoutOK tags s) {f : FieldDesc} (hf : f ∈ s.fields) :
    s.field? f.name = some f :=
  find?_field_of_mem hok.namesNodup hf

private theorem fieldsArithOK_mem {totalSz totalAl : Nat} :
    ∀ {fs : List FieldDesc} {f : FieldDesc},
      fieldsArithOK totalSz totalAl fs = true → f ∈ fs →
      0 < f.align ∧ f.off + f.sz ≤ totalSz ∧ f.align ∣ totalAl ∧ f.align ∣ f.off
  | [], _, _, hf => by cases hf
  | g :: gs, f, h, hf => by
    simp only [fieldsArithOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨h.1.1.1.1, h.1.1.1.2, Nat.dvd_of_mod_eq_zero h.1.1.2, Nat.dvd_of_mod_eq_zero h.1.2⟩
    · exact fieldsArithOK_mem h.2 hm

theorem StructLayoutOK.fieldMeta {tags : TypeEnv} {s : StructSchema}
    (hok : StructLayoutOK tags s) {f : FieldDesc} (hf : f ∈ s.fields) :
    0 < f.align ∧ f.off + f.sz ≤ s.size ∧ f.align ∣ s.align ∧ f.align ∣ f.off :=
  fieldsArithOK_mem hok.arithOK hf

private theorem fieldsDisjointSorted_le :
    ∀ {cur : Nat} {fs : List FieldDesc} {f : FieldDesc},
      fieldsDisjointSorted cur fs = true → f ∈ fs → cur ≤ f.off
  | _, [], _, _, hf => by cases hf
  | cur, g :: gs, f, h, hf => by
    simp only [fieldsDisjointSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hf with rfl | hm
    · exact h.1
    · have hle := fieldsDisjointSorted_le h.2 hm
      omega

private theorem fieldsDisjointSorted_pairwise :
    ∀ {cur : Nat} {fs : List FieldDesc} {f1 f2 : FieldDesc},
      fieldsDisjointSorted cur fs = true →
      f1 ∈ fs → f2 ∈ fs → f1.name ≠ f2.name →
      f1.off + f1.sz ≤ f2.off ∨ f2.off + f2.sz ≤ f1.off
  | _, [], _, _, _, hf1, _, _ => by cases hf1
  | _, g :: gs, f1, f2, h, hf1, hf2, hne => by
    simp only [fieldsDisjointSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hf1 with rfl | hm1
    · rcases List.mem_cons.mp hf2 with rfl | hm2
      · exact absurd rfl hne
      · exact Or.inl (fieldsDisjointSorted_le h.2 hm2)
    · rcases List.mem_cons.mp hf2 with rfl | hm2
      · exact Or.inr (fieldsDisjointSorted_le h.2 hm1)
      · exact fieldsDisjointSorted_pairwise h.2 hm1 hm2 hne

theorem StructLayoutOK.pairwise_disjoint {tags : TypeEnv} {s : StructSchema}
    (hok : StructLayoutOK tags s) {f1 f2 : FieldDesc}
    (hf1 : f1 ∈ s.fields) (hf2 : f2 ∈ s.fields) (hne : f1.name ≠ f2.name) :
    f1.off + f1.sz ≤ f2.off ∨ f2.off + f2.sz ≤ f1.off :=
  fieldsDisjointSorted_pairwise hok.disjointSorted hf1 hf2 hne

theorem StructLayoutOK.fieldLayout?_some {tags : TypeEnv} {s : StructSchema}
    (hok : StructLayoutOK tags s) {sty : CTy} {fld : String} {fd : FieldDesc}
    (hu : sty.unqual = s.ty.unqual) (hf : s.field? fld = some fd) :
    fieldLayout? tags sty fld = some (fd.off, fd.ty) := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  rw [← fieldLayout?_unqual, hu, fieldLayout?_unqual, ← hname]
  exact hok.fieldLayoutSome fd hmem

/-- A symbolic register and a fixed array field determine the checked element count. -/
theorem StructLayoutOK.containsIndex_reg_arrow
    {tags : TypeEnv} {schema : StructSchema} {s : SymState} {baseEnv : Env} {protos : String → Option FnSig}
    {x fld : String} {v : Val} {pty sty el : CTy} {fd : FieldDesc} {n idx : Nat}
    (hok : StructLayoutOK tags schema) (hreg : s.regs.lookup x = some (v, pty))
    (hptr : pty.decay.unqual = .ptr sty) (hty : sty.unqual = schema.ty.unqual)
    (hfd : schema.field? fld = some fd) (harr : fd.ty = .array el (some n)) (hi : idx < n) :
    (Sem.subscriptBound tags (s.typeEnv baseEnv) protos (.arrow (.var x) fld)).containsIndex idx := by
  have hfield := hok.fieldLayout?_some hty hfd
  rw [harr] at hfield
  have hm := s.exprType_reg_arrow baseEnv protos hreg hptr hfield
  simpa [Sem.subscriptBound, Sem.needsSubscriptBound, hm, CTy.unqual, Sem.SubscriptBound.containsIndex] using hi

/-! ## 2. Partial Field Map & Bundled Struct Predicate (`FieldVals`, `StructAt`) -/

/-- Partial valuation mapping tracked struct field names to their `Val`s. -/
abbrev FieldVals := String → Option Val

def FieldVals.empty : FieldVals := fun _ => none

def FieldVals.set (vals : FieldVals) (fld : String) (v : Val) : FieldVals :=
  fun k => if k == fld then some v else vals k

def FieldVals.clear (vals : FieldVals) (fld : String) : FieldVals :=
  fun k => if k == fld then none else vals k

def FieldVals.ofList (xs : List (String × Val)) : FieldVals :=
  fun k => xs.lookup k

@[simp] theorem FieldVals.empty_apply (k : String) : FieldVals.empty k = none := rfl

@[simp] theorem FieldVals.set_self (vals : FieldVals) (fld : String) (v : Val) :
    (vals.set fld v) fld = some v := by
  simp [FieldVals.set]

@[simp] theorem FieldVals.set_ne (vals : FieldVals) {fld k : String} (v : Val) (hne : k ≠ fld) :
    (vals.set fld v) k = vals k := by
  simp [FieldVals.set, hne]

@[simp] theorem FieldVals.clear_self (vals : FieldVals) (fld : String) :
    (vals.clear fld) fld = none := by
  simp [FieldVals.clear]

@[simp] theorem FieldVals.clear_ne (vals : FieldVals) {fld k : String} (hne : k ≠ fld) :
    (vals.clear fld) k = vals k := by
  simp [FieldVals.clear, hne]

private theorem readVal_eq_of_blocks_eq (tags : TypeEnv) {m1 m2 : Mem} {b : BlockId}
    {off : Int64} {ty : CTy} (heq : m2.blocks b = m1.blocks b) :
    Sem.readVal tags m2 b off ty = Sem.readVal tags m1 b off ty := by
  unfold Sem.readVal Mem.readBytes
  simp only [heq]

private theorem writeBytes_blockWrittenAt {m m' : Mem} {b : BlockId} {o : Int64}
    {bs : List MemByte} {blk : Block}
    (hb : m.blocks b = some blk) (hwb : m.writeBytes b o bs = some m') :
    ∃ blk', m'.blocks b = some blk' ∧ BlockWrittenAt blk blk' o bs :=
  ⟨_, writeBytes_blocks_eq hb hwb, ⟨BlockMetaEq.refl blk, fun _ => rfl⟩⟩

/-- Bundled struct cell predicate: `(b, off)` holds a valid, aligned struct matching `schema`,
and every tracked field in `vals` reads back its value via `Sem.readVal`. -/
structure StructAt (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64)
    (schema : StructSchema) (reqRW : Bool) (vals : FieldVals) : Prop where
  layoutOK : StructLayoutOK tags schema
  cell : ∃ blk, m.blocks b = some blk ∧
    (reqRW = true → blk.perm = .rw) ∧
    Mem.inBounds blk off schema.size = true ∧
    Mem.isAligned blk off schema.align = true
  fields : ∀ (f : FieldDesc) (v : Val),
    f ∈ schema.fields → vals f.name = some v →
    Sem.readVal tags m b (Int64.ofInt (off.toInt + f.off)) f.ty = some v

theorem StructAt.weaken_ro {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {vals : FieldVals}
    (hs : StructAt tags m b off schema true vals) :
    StructAt tags m b off schema false vals :=
  ⟨hs.layoutOK,
   let ⟨blk, hb, _, hin, hal⟩ := hs.cell
   ⟨blk, hb, fun hf => False.elim (Bool.false_ne_true hf), hin, hal⟩,
   hs.fields⟩

theorem StructAt.lt_nextBlock {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals) :
    b < m.nextBlock := by
  rcases hs.cell with ⟨blk, hb, _⟩
  exact lt_nextBlock_of_some hb

theorem StructAt.blk_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals) :
    ∃ blk, m.blocks b = some blk :=
  let ⟨blk, hb, _⟩ := hs.cell; ⟨blk, hb⟩

theorem StructAt.inBounds {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals) :
    0 ≤ off.toInt ∧ ∃ blk, m.blocks b = some blk ∧ off.toInt.toNat + schema.size ≤ blk.size := by
  rcases hs.cell with ⟨blk, hb, _, hin, _⟩
  have h := inBounds_iff.mp hin
  exact ⟨h.1, blk, hb, h.2⟩

theorem StructAt.to_structCell {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {tag : String}
    (hs : StructAt tags m b off schema reqRW vals) (hty : schema.ty = .structTy tag) :
    StructCell tags m b off tag reqRW := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  have hsz := hs.layoutOK.sizeEq
  have hal_eq := hs.layoutOK.alignEq
  rw [hty] at hsz hal_eq
  refine ⟨blk, hb, hrw, ?_, ?_⟩
  · rw [hsz]; exact hin
  · rw [hal_eq]; exact hal

theorem StructAt.congr_vals {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals1 vals2 : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals1)
    (hsub : ∀ f v, f ∈ schema.fields → vals2 f.name = some v → vals1 f.name = some v) :
    StructAt tags m b off schema reqRW vals2 :=
  ⟨hs.layoutOK, hs.cell, fun f v hf hv => hs.fields f v hf (hsub f v hf hv)⟩

theorem StructAt.weaken_vals {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals) :
    StructAt tags m b off schema reqRW FieldVals.empty :=
  hs.congr_vals (fun _ _ _ hv => by simp at hv)

theorem StructAt.of_off_eq {tags : TypeEnv} {m : Mem} {b : BlockId} {off₁ off₂ : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off₁ schema reqRW vals) (heq : off₁ = off₂) :
    StructAt tags m b off₂ schema reqRW vals :=
  heq ▸ hs

theorem int64_ofInt_add_left (a b : Int) :
    Int64.ofInt ((Int64.ofInt a).toInt + b) = Int64.ofInt (a + b) := by
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 ((BitVec.ofInt 64 a).toInt + b)⟩ =
    Int64.ofUInt64 ⟨BitVec.ofInt 64 (a + b)⟩
  congr 2
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]

theorem int64_ofInt_add_assoc (a b c : Int) :
    Int64.ofInt ((Int64.ofInt (a + b)).toInt + c) = Int64.ofInt (a + b + c) :=
  int64_ofInt_add_left (a + b) c

theorem StructAt.withField {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (hrd : Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some v) :
    StructAt tags m b off schema reqRW (vals.set fld v) := by
  refine ⟨hs.layoutOK, hs.cell, fun f v' hmem hv' => ?_⟩
  obtain ⟨_, hname_fd⟩ := StructSchema.field?_mem hf
  by_cases heq : f.name = fld
  · simp only [FieldVals.set, heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv'
    subst hv'
    have h1 : schema.field? f.name = some f := hs.layoutOK.field?_of_mem hmem
    have h2 : schema.field? f.name = some fd := by simpa [heq, hname_fd] using hf
    rw [h1] at h2
    cases h2
    exact hrd
  · rw [FieldVals.set_ne vals v heq] at hv'
    exact hs.fields f v' hmem hv'

theorem StructAt.readField {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some v := by
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  exact hs.fields fd v hmem (hname ▸ hv)

theorem MemMutRange.widen {m m' : Mem} {b : BlockId} {lo hi lo' hi' : Nat}
    (h : MemMutRange m m' b lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemMutRange m m' b lo' hi' := by
  refine ⟨h.1, h.2.1, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hm, hbytes⟩ := h.2.2 blk hb
  exact ⟨blk', hb', hm, fun i hi_out => hbytes i (by omega)⟩

/-- Bulk frame theorem: writing scalar/pointer/fnPtr field `fld` of a `.rw` `StructAt` succeeds,
updates `vals` to `vals.set fld v`, preserves all other tracked fields in `O(1)`, and produces
a tight `MemMutRange` on `[off + fd.off, off + fd.off + fd.sz)`. -/
theorem StructAt.writeField_some
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema true vals)
    (hf : schema.field? fld = some fd)
    (hnc : fd.ty.isConst = false)
    (ht : ValScalarTyped fd.ty v) :
    ∃ m',
      Sem.writeVal m b (Int64.ofInt (off.toInt + fd.off)) fd.ty v = some m' ∧
      StructAt tags m' b off schema true (vals.set fld v) ∧
      MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  obtain ⟨hsz_fd, hal_fd⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
  obtain ⟨hal_pos, hle_sz, hdiv_al, hdiv_off⟩ := hs.layoutOK.fieldMeta hmem_fd
  rcases hs.cell with ⟨blk, hblk, hrw, hin, hsal⟩
  have hperm := hrw rfl
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hlt63 : off.toInt + (fd.off : Int) < 2 ^ 63 := by omega
  have hin_fld : Mem.inBounds blk (Int64.ofInt (off.toInt + fd.off)) (sizeofTy tags fd.ty) = true :=
    inBounds_add hin (by rw [hsz_fd]; exact hle_sz)
  have hal_base : Mem.isAligned blk off (alignofTy tags fd.ty) = true := by
    rw [isAligned_iff] at hsal ⊢
    rw [hal_fd]
    exact ⟨hsal.1, hal_pos, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv_al (Nat.dvd_of_mod_eq_zero hsal.2.2))⟩
  have hal_fld : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off)) (alignofTy tags fd.ty) = true :=
    isAligned_add hal_base (by rw [hal_fd]; exact hdiv_off) hlt63
  obtain ⟨m', hm', ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some hnc hblk hperm hin_fld hal_fld ht
  have hblk' := writeBytes_blocks_eq hblk hwb
  have hoff_fd : (Int64.ofInt (off.toInt + fd.off)).toInt = ((off.toInt.toNat + fd.off : Nat) : Int) := by
    have h1 := int64_ofInt_toInt (x := off.toInt + fd.off) (by omega) hlt63
    omega
  have hbs_sz : bs.length = fd.sz := hbs_len.trans hsz_fd
  have hmut : MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff_fd (Nat.le_refl _) (by rw [hbs_sz]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [hblk, Option.some.injEq] at hb0; subst blk0; exact writeBytes_blockWrittenAt hblk hwb)
  refine ⟨m', hm', ⟨hs.layoutOK, ⟨_, hblk', fun _ => hperm, ?_, ?_⟩, ?_⟩, hmut⟩
  · simpa [Mem.inBounds] using hin
  · simpa [Mem.isAligned] using hsal
  · intro f v' hmem_f hv'
    by_cases hfn : f.name = fld
    · simp only [FieldVals.set, hfn, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv'
      subst hv'
      have h1 := hs.layoutOK.field?_of_mem hmem_f
      have h2 : schema.field? f.name = some fd := by simpa [hfn, hname_fd] using hf
      rw [h1] at h2
      cases h2
      exact hrd
    · rw [FieldVals.set_ne vals v hfn] at hv'
      have hdisj := hs.layoutOK.pairwise_disjoint hmem_fd hmem_f (by rw [hname_fd]; exact Ne.symm hfn)
      obtain ⟨_, hle_f, _, _⟩ := hs.layoutOK.fieldMeta hmem_f
      obtain ⟨hsz_f, _⟩ := hs.layoutOK.fieldSizesAligns f hmem_f
      have hlt63_f : off.toInt + (f.off : Int) < 2 ^ 63 := by omega
      have hoff_f : (Int64.ofInt (off.toInt + f.off)).toInt = off.toInt + f.off :=
        int64_ofInt_toInt (by omega) hlt63_f
      have hdisj_int : (Int64.ofInt (off.toInt + fd.off)).toInt + bs.length ≤
            (Int64.ofInt (off.toInt + f.off)).toInt ∨
          (Int64.ofInt (off.toInt + f.off)).toInt + sizeofTy tags f.ty ≤
            (Int64.ofInt (off.toInt + fd.off)).toInt := by
        rw [hoff_fd, hoff_f, hbs_sz, hsz_f]
        omega
      rw [readVal_writeBytes_disjoint hblk hwb (by omega) (by omega) hdisj_int]
      exact hs.fields f v' hmem_f hv'

/-! ## 3. Framing & Preservation Lemmas -/

private theorem readVal_eq_of_memMutRange_disjoint {tags : TypeEnv} {m m' : Mem}
    {b : BlockId} {lo hi : Nat} {blk : Block} {pOff : Int64} {ty : CTy}
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk)
    (hp0 : 0 ≤ pOff.toInt) (hp_sz : pOff.toInt.toNat + sizeofTy tags ty ≤ blk.size)
    (hdisj : hi ≤ pOff.toInt.toNat ∨ pOff.toInt.toNat + sizeofTy tags ty ≤ lo) :
    Sem.readVal tags m' b pOff ty = Sem.readVal tags m b pOff ty := by
  obtain ⟨blk', hb', hmeta, hbytes⟩ := hmut.2.2 blk hb
  have hrb : ∀ len, len ≤ sizeofTy tags ty → m'.readBytes b pOff len = m.readBytes b pOff len := by
    intro len hlen
    have hin : Mem.inBounds blk pOff len = true := inBounds_iff.mpr ⟨hp0, by omega⟩
    have hin' : Mem.inBounds blk' pOff len = true := by
      simpa [Mem.inBounds, hmeta.1] using hin
    rw [readBytes_of_bounds hb' hin', readBytes_of_bounds hb hin]
    apply congrArg some
    apply List.map_congr_left
    intro i hi_mem
    have hlt := List.mem_range.mp hi_mem
    exact hbytes (pOff.toInt.toNat + i) (by omega)
  have hal_eq : ∀ al, Mem.isAligned blk' pOff al = Mem.isAligned blk pOff al := fun al => by
    simp [Mem.isAligned, hmeta.2.2.2.2]
  unfold Sem.readVal
  cases hu : ty.unqual with
  | int k =>
    have hsz : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | ptr _ =>
    have hsz : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | array _ _ => rfl
  | enumTy tag isU =>
    let k := if isU then IntKind.u32 else IntKind.i32
    have hsz : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]
      cases isU <;> unfold sizeofTy sizeofAux <;> decide
    simp only [CTy.unqual, CTy.intKind?, hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hsz]
  | fnPtr r ps var =>
    have hsz : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hb, hb', hal_eq, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hsz]
  | bitField base w sh =>
    have hsz : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [hrb _ hsz]
  | vaList =>
    have hsz : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have hsz24 : sizeofTy tags .vaList = 24 := by unfold sizeofTy sizeofAux; rfl
    simp only [hsz24, bind, Option.bind]
    rw [hrb 24 hsz]
  | bool =>
    have hsz : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [hrb 1 hsz]
  | flt fk =>
    cases fk with
    | f80 => rfl
    | f32 =>
      have hsz : 4 ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux FloatKind.bytes; decide
      simp only [Sem.fltIntKind?, hb, hb', hal_eq, IntKind.bytes, IntKind.bits, bind, Option.bind]
      congr 2; funext _; rw [hrb 4 hsz]
    | f64 =>
      have hsz : 8 ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux FloatKind.bytes; decide
      simp only [Sem.fltIntKind?, hb, hb', hal_eq, IntKind.bytes, IntKind.bits, bind, Option.bind]
      congr 2; funext _; rw [hrb 8 hsz]
  | void | const_ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | typedef _ _
  | aligned _ _ | atomic _ | int128 _ | vector _ _ => rfl

theorem StructAt.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m1 b off schema reqRW vals) (heq : m2.blocks b = m1.blocks b) :
    StructAt tags m2 b off schema reqRW vals := by
  refine ⟨hs.layoutOK, ?_, fun f v hf hv => ?_⟩
  · rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
    exact ⟨blk, heq ▸ hb, hrw, hin, hal⟩
  · rw [readVal_eq_of_blocks_eq tags heq]
    exact hs.fields f v hf hv

theorem StructAt.of_roExt {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m1 b off schema reqRW vals) (hro : ROExt m1 m2) :
    StructAt tags m2 b off schema reqRW vals :=
  hs.of_blocks_eq (hro.2.1 b hs.lt_nextBlock)

theorem StructAt.of_regSlotExt {tags : TypeEnv} {m_clean m : Mem} {bs : List BlockId}
    {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hagree : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x)
    (hs : StructAt tags m_clean b off schema reqRW vals) :
    StructAt tags m b off schema reqRW vals := by
  rcases hs.blk_some with ⟨blk, hb⟩
  have hnb : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
  exact hs.of_blocks_eq (hagree b hnb)

theorem StructAt.of_freeStack_ne {tags : TypeEnv} {m : Mem} {bids : List BlockId}
    {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals) (hnot : b ∉ bids) :
    StructAt tags (m.freeStack bids) b off schema reqRW vals :=
  hs.of_blocks_eq (freeStack_blocks_not_mem m bids hnot)

theorem StructAt.of_dropBlks_ne {tags : TypeEnv} {m : Mem} {bs : List BlockId}
    {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals) (hnot : b ∉ bs) :
    StructAt tags (dropBlks m bs) b off schema reqRW vals :=
  hs.of_blocks_eq (dropBlks_blocks_not_mem m bs hnot)

theorem StructAt.of_memMut_ne {tags : TypeEnv} {m m' : Mem} {b b2 : BlockId}
    {off : Int64} {lo hi : Nat} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals)
    (hmut : MemMutRange m m' b2 lo hi) (hne : b ≠ b2) :
    StructAt tags m' b off schema reqRW vals :=
  hs.of_blocks_eq (hmut.2.1 b hne)

theorem StructAt.of_memMut_disjoint {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    {off : Int64} {lo hi : Nat} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off schema reqRW vals)
    (hmut : MemMutRange m m' b lo hi)
    (hdisj : hi ≤ off.toInt.toNat ∨ off.toInt.toNat + schema.size ≤ lo) :
    StructAt tags m' b off schema reqRW vals := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  refine ⟨hs.layoutOK, ⟨blk', hb', fun h => hmeta.2.2.1.symm ▸ hrw h, ?_, ?_⟩, fun f v hf hv => ?_⟩
  · simpa [Mem.inBounds, hmeta.1] using hin
  · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · obtain ⟨_, hle_f, _, _⟩ := hs.layoutOK.fieldMeta hf
    obtain ⟨hsz_f, _⟩ := hs.layoutOK.fieldSizesAligns f hf
    have hlt63_f : off.toInt + (f.off : Int) < 2 ^ 63 := by omega
    have hoff_f : (Int64.ofInt (off.toInt + f.off)).toInt = off.toInt + f.off :=
      int64_ofInt_toInt (by omega) hlt63_f
    have hp0 : 0 ≤ (Int64.ofInt (off.toInt + f.off)).toInt := by omega
    have hp_sz : (Int64.ofInt (off.toInt + f.off)).toInt.toNat + sizeofTy tags f.ty ≤ blk.size := by
      rw [hoff_f, hsz_f]; omega
    have hdisj_f : hi ≤ (Int64.ofInt (off.toInt + f.off)).toInt.toNat ∨
        (Int64.ofInt (off.toInt + f.off)).toInt.toNat + sizeofTy tags f.ty ≤ lo := by
      rw [hoff_f, hsz_f]; omega
    rw [readVal_eq_of_memMutRange_disjoint hmut hb hp0 hp_sz hdisj_f]
    exact hs.fields f v hf hv

theorem StructAt.of_memMut_field {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    {off : Int64} {lo hi : Nat} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc}
    (hs : StructAt tags m b off schema reqRW vals)
    (hmut : MemMutRange m m' b lo hi) (hf : schema.field? fld = some fd)
    (hlo : off.toInt.toNat + fd.off ≤ lo) (hhi : hi ≤ off.toInt.toNat + fd.off + fd.sz) :
    StructAt tags m' b off schema reqRW (vals.clear fld) := by
  obtain ⟨hmem_fd, hname_fd⟩ := StructSchema.field?_mem hf
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  refine ⟨hs.layoutOK, ⟨blk', hb', fun h => hmeta.2.2.1.symm ▸ hrw h, ?_, ?_⟩, fun f v hmem_f hv => ?_⟩
  · simpa [Mem.inBounds, hmeta.1] using hin
  · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal
  · have hne : f.name ≠ fld := by
      intro heq
      rw [heq, FieldVals.clear_self] at hv
      cases hv
    rw [FieldVals.clear_ne vals hne] at hv
    have hdisj := hs.layoutOK.pairwise_disjoint hmem_fd hmem_f (by rw [hname_fd]; exact Ne.symm hne)
    obtain ⟨_, hle_f, _, _⟩ := hs.layoutOK.fieldMeta hmem_f
    obtain ⟨hsz_f, _⟩ := hs.layoutOK.fieldSizesAligns f hmem_f
    have hlt63_f : off.toInt + (f.off : Int) < 2 ^ 63 := by omega
    have hoff_f : (Int64.ofInt (off.toInt + f.off)).toInt = off.toInt + f.off :=
      int64_ofInt_toInt (by omega) hlt63_f
    have hp0 : 0 ≤ (Int64.ofInt (off.toInt + f.off)).toInt := by omega
    have hp_sz : (Int64.ofInt (off.toInt + f.off)).toInt.toNat + sizeofTy tags f.ty ≤ blk.size := by
      rw [hoff_f, hsz_f]; omega
    have hdisj_f : hi ≤ (Int64.ofInt (off.toInt + f.off)).toInt.toNat ∨
        (Int64.ofInt (off.toInt + f.off)).toInt.toNat + sizeofTy tags f.ty ≤ lo := by
      rw [hoff_f, hsz_f]; omega
    rw [readVal_eq_of_memMutRange_disjoint hmut hb hp0 hp_sz hdisj_f]
    exact hs.fields f v hmem_f hv

/-! ## 4. Embedded Struct Lens (`.member`), Stack Locals, and Unions -/

theorem StructAt.member_of_vals {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {parentSchema childSchema : StructSchema} {reqRW : Bool} {vals childVals : FieldVals}
    {fld : String} {fd : FieldDesc}
    (hs : StructAt tags m b off parentSchema reqRW vals)
    (hf : parentSchema.field? fld = some fd)
    (hokChild : StructLayoutOK tags childSchema)
    (hty : fd.ty.unqual = childSchema.ty.unqual)
    (hvals : ∀ (cf : FieldDesc) (v : Val),
      cf ∈ childSchema.fields → childVals cf.name = some v →
      Sem.readVal tags m b (Int64.ofInt ((Int64.ofInt (off.toInt + fd.off)).toInt + cf.off)) cf.ty = some v) :
    StructAt tags m b (Int64.ofInt (off.toInt + fd.off)) childSchema reqRW childVals := by
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
  obtain ⟨hsz_fd, hal_fd⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
  obtain ⟨hal_pos, hle_sz, hdiv_al, hdiv_off⟩ := hs.layoutOK.fieldMeta hmem_fd
  have hsz_eq : fd.sz = childSchema.size := by
    rw [← hsz_fd, ← sizeofTy_unqual, hty, sizeofTy_unqual, hokChild.sizeEq]
  have hal_eq : fd.align = childSchema.align := by
    rw [← hal_fd, ← alignofTy_unqual, hty, alignofTy_unqual, hokChild.alignEq]
  rcases hs.cell with ⟨blk, hblk, hrw, hin, hsal⟩
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hlt63 : off.toInt + (fd.off : Int) < 2 ^ 63 := by omega
  have hin_child : Mem.inBounds blk (Int64.ofInt (off.toInt + fd.off)) childSchema.size = true :=
    inBounds_add hin (by rw [← hsz_eq]; exact hle_sz)
  have hal_base : Mem.isAligned blk off childSchema.align = true := by
    rw [isAligned_iff] at hsal ⊢
    rw [← hal_eq]
    exact ⟨hsal.1, hal_pos, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv_al (Nat.dvd_of_mod_eq_zero hsal.2.2))⟩
  have hal_child : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off)) childSchema.align = true :=
    isAligned_add hal_base (by rw [← hal_eq]; exact hdiv_off) hlt63
  exact ⟨hokChild, ⟨blk, hblk, hrw, hin_child, hal_child⟩, hvals⟩

theorem StructAt.member_empty {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {parentSchema childSchema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc}
    (hs : StructAt tags m b off parentSchema reqRW vals)
    (hf : parentSchema.field? fld = some fd)
    (hokChild : StructLayoutOK tags childSchema)
    (hty : fd.ty.unqual = childSchema.ty.unqual) :
    StructAt tags m b (Int64.ofInt (off.toInt + fd.off)) childSchema reqRW FieldVals.empty :=
  hs.member_of_vals hf hokChild hty (fun _ _ _ hv => by simp at hv)

theorem StructAt.of_allocAt {tags : TypeEnv} {m : Mem} {bid : BlockId}
    (hle : m.nextBlock ≤ bid) {base : UInt64} {kind : AllocKind} {init : Nat → MemByte}
    {schema : StructSchema} (hok : StructLayoutOK tags schema)
    (hsz : max 1 (sizeofTy tags schema.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy tags schema.ty))
    (hba : base.toNat % max 1 (alignofTy tags schema.ty) = 0) :
    let m' := allocAt m bid hle (max 1 (sizeofTy tags schema.ty))
      (max 1 (alignofTy tags schema.ty)) .rw kind base init hsz hal hba
    StructAt tags m' bid 0 schema true FieldVals.empty := by
  intro m'
  have hm' := allocAt_blocks_eq m bid hle (max 1 (sizeofTy tags schema.ty))
    (max 1 (alignofTy tags schema.ty)) .rw kind base init hsz hal hba
  have h0 : (0 : Int64).toInt = 0 := rfl
  refine ⟨hok, ⟨_, hm', fun _ => rfl, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · rw [inBounds_iff]
    refine ⟨by omega, ?_⟩
    rw [h0, Int.toNat_zero, Nat.zero_add]
    change schema.size ≤ max 1 (sizeofTy tags schema.ty)
    rw [hok.sizeEq]
    exact Nat.le_max_right 1 schema.size
  · rw [isAligned_iff]
    refine ⟨by omega, hok.alignPos, ?_⟩
    rw [h0, Int.toNat_zero, Nat.add_zero]
    change base.toNat % schema.align = 0
    have hmax : max 1 (alignofTy tags schema.ty) = schema.align := by
      rw [hok.alignEq]; exact Nat.max_eq_right hok.alignPos
    simpa [hmax] using hba

/-- Writes a scalar/pointer member inside a union-typed field `fd` of a `StructAt`, preserving all
other struct fields via `vals.clear fld` and yielding a `MemMutRange` covering `fd`. -/
theorem writeVal_unionField_some
    {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {vals : FieldVals} {fld ufld : String} {fd : FieldDesc}
    {uoff : Nat} {uty : CTy} {v : Val}
    (hs : StructAt tags m b off schema true vals)
    (hf : schema.field? fld = some fd)
    (hfl : fieldLayout? tags fd.ty ufld = some (uoff, uty))
    (hnc : uty.isConst = false)
    (hle : uoff + sizeofTy tags uty ≤ fd.sz)
    (hdvd_al : alignofTy tags uty ∣ alignofTy tags fd.ty)
    (hdvd_off : alignofTy tags uty ∣ uoff)
    (ht : ValScalarTyped uty v) :
    ∃ m',
      Sem.writeVal m b (Int64.ofInt (off.toInt + fd.off + uoff)) uty v = some m' ∧
      StructAt tags m' b off schema true (vals.clear fld) ∧
      MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) ∧
      Sem.readVal tags m' b (Int64.ofInt (off.toInt + fd.off + uoff)) uty = some v := by
  have _ := hfl
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
  obtain ⟨hsz_fd, hal_fd⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
  obtain ⟨_, hle_sz, hdiv_al, hdiv_off⟩ := hs.layoutOK.fieldMeta hmem_fd
  obtain ⟨hal_u_pos, _⟩ := ht.align_eq_sizeof
  rcases hs.cell with ⟨blk, hblk, hrw, hin, hsal⟩
  have hperm := hrw rfl
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsum_eq : off.toInt + (fd.off : Int) + (uoff : Int) = off.toInt + ((fd.off + uoff : Nat) : Int) := by
    omega
  have hlt63 : off.toInt + ((fd.off + uoff : Nat) : Int) < 2 ^ 63 := by omega
  have hin_u : Mem.inBounds blk (Int64.ofInt (off.toInt + fd.off + uoff)) (sizeofTy tags uty) = true := by
    rw [hsum_eq]
    exact inBounds_add hin (by omega)
  have hal_base : Mem.isAligned blk off (alignofTy tags uty) = true := by
    rw [isAligned_iff] at hsal ⊢
    have hdvd_s : alignofTy tags uty ∣ schema.align :=
      Nat.dvd_trans hdvd_al (hal_fd.symm ▸ hdiv_al)
    exact ⟨hsal.1, hal_u_pos, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd_s (Nat.dvd_of_mod_eq_zero hsal.2.2))⟩
  have hal_u : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off + uoff)) (alignofTy tags uty) = true := by
    rw [hsum_eq]
    have hdvd_tot : alignofTy tags uty ∣ fd.off + uoff :=
      Nat.dvd_add (Nat.dvd_trans hdvd_al (hal_fd.symm ▸ hdiv_off)) hdvd_off
    exact isAligned_add hal_base hdvd_tot hlt63
  obtain ⟨m', hm', ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some hnc hblk hperm hin_u hal_u ht
  have hblk' := writeBytes_blocks_eq hblk hwb
  have hoff_u : (Int64.ofInt (off.toInt + fd.off + uoff)).toInt =
      ((off.toInt.toNat + fd.off + uoff : Nat) : Int) := by
    have h1 : (Int64.ofInt (off.toInt + fd.off + uoff)).toInt = off.toInt + fd.off + uoff := by
      rw [hsum_eq]; exact int64_ofInt_toInt (by omega) hlt63
    omega
  have hmut : MemMutRange m m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff_u (by omega) (by rw [hbs_len]; omega)
      (fun blk0 hb0 => by rw [hblk, Option.some.injEq] at hb0; subst blk0; exact writeBytes_blockWrittenAt hblk hwb)
  exact ⟨m', hm', hs.of_memMut_field hmut hf (Nat.le_refl _) (Nat.le_refl _), hmut, hrd⟩

/-! ## 5. Typed Array Slice (`ArraySlice`) & `StructAt.arrayField` -/

/-- Valid, aligned, bounded storage for `count` contiguous elements of type `elemTy` at `(b, off)`. -/
structure ArraySlice (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64)
    (elemTy : CTy) (count : Nat) (reqRW : Bool) : Prop where
  elemSzPos : 0 < sizeofTy tags elemTy
  elemAlPos : 0 < alignofTy tags elemTy
  elemAlDvd : alignofTy tags elemTy ∣ sizeofTy tags elemTy
  blkProps : ∃ blk, m.blocks b = some blk ∧
    (reqRW = true → blk.perm = .rw) ∧
    Mem.inBounds blk off (count * sizeofTy tags elemTy) = true ∧
    Mem.isAligned blk off (alignofTy tags elemTy) = true

theorem ArraySlice.weaken_ro {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count : Nat}
    (ha : ArraySlice tags m b off elemTy count true) :
    ArraySlice tags m b off elemTy count false :=
  ⟨ha.elemSzPos, ha.elemAlPos, ha.elemAlDvd,
   let ⟨blk, hb, _, hin, hal⟩ := ha.blkProps
   ⟨blk, hb, fun hf => False.elim (Bool.false_ne_true hf), hin, hal⟩⟩

theorem ArraySlice.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m1 b off elemTy count reqRW) (heq : m2.blocks b = m1.blocks b) :
    ArraySlice tags m2 b off elemTy count reqRW :=
  ⟨ha.elemSzPos, ha.elemAlPos, ha.elemAlDvd,
   let ⟨blk, hb, hrw, hin, hal⟩ := ha.blkProps
   ⟨blk, heq ▸ hb, hrw, hin, hal⟩⟩

theorem ArraySlice.of_off_eq {tags : TypeEnv} {m : Mem} {b : BlockId} {off₁ off₂ : Int64}
    {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off₁ elemTy count reqRW) (heq : off₁ = off₂) :
    ArraySlice tags m b off₂ elemTy count reqRW :=
  heq ▸ ha

theorem ArraySlice.of_roExt {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m1 b off elemTy count reqRW) (hro : ROExt m1 m2) :
    ArraySlice tags m2 b off elemTy count reqRW := by
  rcases ha.blkProps with ⟨blk, hb, _⟩
  exact ha.of_blocks_eq (hro.2.1 b (lt_nextBlock_of_some hb))

theorem ArraySlice.of_regSlotExt {tags : TypeEnv} {m_clean m : Mem} {bs : List BlockId}
    {b : BlockId} {off : Int64} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (habs : ∀ x ∈ bs, m_clean.blocks x = none)
    (hagree : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x)
    (ha : ArraySlice tags m_clean b off elemTy count reqRW) :
    ArraySlice tags m b off elemTy count reqRW := by
  rcases ha.blkProps with ⟨blk, hb, _⟩
  have hnb : b ∉ bs := fun hm => by rw [habs b hm] at hb; cases hb
  exact ha.of_blocks_eq (hagree b hnb)

theorem ArraySlice.of_freeStack_ne {tags : TypeEnv} {m : Mem} {bids : List BlockId}
    {b : BlockId} {off : Int64} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW) (hnot : b ∉ bids) :
    ArraySlice tags (m.freeStack bids) b off elemTy count reqRW :=
  ha.of_blocks_eq (freeStack_blocks_not_mem m bids hnot)

theorem ArraySlice.of_dropBlks_ne {tags : TypeEnv} {m : Mem} {bs : List BlockId}
    {b : BlockId} {off : Int64} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW) (hnot : b ∉ bs) :
    ArraySlice tags (dropBlks m bs) b off elemTy count reqRW :=
  ha.of_blocks_eq (dropBlks_blocks_not_mem m bs hnot)

theorem ArraySlice.of_memMut_ne {tags : TypeEnv} {m m' : Mem} {b b2 : BlockId}
    {off : Int64} {lo hi : Nat} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW)
    (hmut : MemMutRange m m' b2 lo hi) (hne : b ≠ b2) :
    ArraySlice tags m' b off elemTy count reqRW :=
  ha.of_blocks_eq (hmut.2.1 b hne)

theorem ArraySlice.of_memMut_disjoint {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    {off : Int64} {lo hi : Nat} {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW)
    (hmut : MemMutRange m m' b lo hi) :
    ArraySlice tags m' b off elemTy count reqRW := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, hal⟩
  obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb
  refine ⟨ha.elemSzPos, ha.elemAlPos, ha.elemAlDvd,
    ⟨blk', hb', fun h => hmeta.2.2.1.symm ▸ hrw h, ?_, ?_⟩⟩
  · simpa [Mem.inBounds, hmeta.1] using hin
  · simpa [Mem.isAligned, hmeta.2.2.2.2] using hal

theorem ArraySlice.subslice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count start : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW) (hle : start ≤ count) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + start * sizeofTy tags elemTy))
      elemTy (count - start) reqRW := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, hal⟩
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmul : start * sizeofTy tags elemTy + (count - start) * sizeofTy tags elemTy =
      count * sizeofTy tags elemTy := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  have hlt63 : off.toInt + ((start * sizeofTy tags elemTy : Nat) : Int) < 2 ^ 63 := by omega
  refine ⟨ha.elemSzPos, ha.elemAlPos, ha.elemAlDvd, ⟨blk, hb, hrw, ?_, ?_⟩⟩
  · exact inBounds_add hin (by omega)
  · exact isAligned_add hal (Nat.dvd_mul_left_of_dvd ha.elemAlDvd start) hlt63

theorem ArraySlice.evalPtrAdd_nat {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {elemTy el : CTy} {count idx : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW)
    (hel : el.unqual = elemTy.unqual) (hle : idx ≤ count) (origin : Option PtrOrigin := none)
    (hstart : PtrOrigin.covers origin off.toInt 0 = true := by rfl)
    (hend : PtrOrigin.covers origin (off.toInt + idx * sizeofTy tags elemTy) 0 = true := by rfl) :
    Sem.evalPtrAdd cfg tags m (.ptr b off origin) el idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx * sizeofTy tags elemTy)) origin) := by
  rcases ha.blkProps with ⟨blk, hb, _, hin, _⟩
  have hblk_in := inBounds_iff.mp hin
  have hsz_eq : sizeofTy tags el = sizeofTy tags elemTy := by
    rw [← sizeofTy_unqual, hel, sizeofTy_unqual]
  have hmax : (max 1 (sizeofTy tags el) : Int) = sizeofTy tags elemTy := by
    rw [hsz_eq]
    have hpos := ha.elemSzPos
    omega
  have hmul_le : idx * sizeofTy tags elemTy ≤ count * sizeofTy tags elemTy :=
    Nat.mul_le_mul_right _ hle
  by_cases hkz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
  · have hidx0 : idx = 0 := by simp at hkz; exact hkz.1
    have haa : cfg.allowAddZeroAny = true := by simp at hkz; exact hkz.2
    subst hidx0
    simp [Sem.evalPtrAdd, haa, Int64.ofInt_toInt]
  · have hkz_f : ((idx : Int) == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
    unfold Sem.evalPtrAdd
    simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hb, hmax, bind, Option.bind, guard, Pure.pure]
    have h0 : (0 : Int) ≤ off.toInt + (idx : Int) * (sizeofTy tags elemTy : Int) := by omega
    have h1 : off.toInt + (idx : Int) * (sizeofTy tags elemTy : Int) ≤ (blk.size : Int) := by omega
    simp [h0, h1, hstart, hend]

theorem ArraySlice.evalPtrAdd_int {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {elemTy el : CTy} {count : Nat} {idx : Int} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW)
    (hel : el.unqual = elemTy.unqual) (h0 : 0 ≤ idx) (hle : idx ≤ count) (origin : Option PtrOrigin := none)
    (hstart : PtrOrigin.covers origin off.toInt 0 = true := by rfl)
    (hend : PtrOrigin.covers origin (off.toInt + idx * sizeofTy tags elemTy) 0 = true := by rfl) :
    Sem.evalPtrAdd cfg tags m (.ptr b off origin) el idx =
      some (.ptr b (Int64.ofInt (off.toInt + idx * sizeofTy tags elemTy)) origin) := by
  have hnat : (idx.toNat : Int) = idx := Int.toNat_of_nonneg h0
  simpa [hnat] using ha.evalPtrAdd_nat (cfg := cfg) hel (idx := idx.toNat) (by omega) origin hstart (by simpa only [hnat] using hend)

theorem ArraySlice.evalPtrDiff {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {elemTy el : CTy} {count i j : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW)
    (hel : el.unqual = elemTy.unqual) (hi : i ≤ count) (hj : j ≤ count) (origin : Option PtrOrigin := none)
    (hstart : PtrOrigin.covers origin (off.toInt + i * sizeofTy tags elemTy) 0 = true := by rfl)
    (hend : PtrOrigin.covers origin (off.toInt + j * sizeofTy tags elemTy) 0 = true := by rfl) :
    Sem.evalPtrDiff cfg tags m
        (.ptr b (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)) origin)
        (.ptr b (Int64.ofInt (off.toInt + j * sizeofTy tags elemTy)) origin) el =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((i : Int) - (j : Int)))) := by
  rcases ha.blkProps with ⟨blk, hb, _, hin, _⟩
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_pos := ha.elemSzPos
  have hi_mul : i * sizeofTy tags elemTy ≤ count * sizeofTy tags elemTy := Nat.mul_le_mul_right _ hi
  have hj_mul : j * sizeofTy tags elemTy ≤ count * sizeofTy tags elemTy := Nat.mul_le_mul_right _ hj
  have hlt_i : off.toInt + ((i * sizeofTy tags elemTy : Nat) : Int) < 2 ^ 63 := by omega
  have hlt_j : off.toInt + ((j * sizeofTy tags elemTy : Nat) : Int) < 2 ^ 63 := by omega
  have ho_i : (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)).toInt =
      off.toInt + i * sizeofTy tags elemTy := int64_ofInt_toInt (by omega) hlt_i
  have ho_j : (Int64.ofInt (off.toInt + j * sizeofTy tags elemTy)).toInt =
      off.toInt + j * sizeofTy tags elemTy := int64_ofInt_toInt (by omega) hlt_j
  have hsz_eq : sizeofTy tags el = sizeofTy tags elemTy := by
    rw [← sizeofTy_unqual, hel, sizeofTy_unqual]
  have hmax : (max 1 (sizeofTy tags el) : Int) = sizeofTy tags elemTy := by
    rw [hsz_eq]; omega
  have hmod : (((i : Int) - (j : Int)) * (sizeofTy tags elemTy : Int)) %
      (sizeofTy tags elemTy : Int) = 0 := Int.mul_emod_left _ _
  have hdiv : (((i : Int) - (j : Int)) * (sizeofTy tags elemTy : Int)) /
      (sizeofTy tags elemTy : Int) = (i : Int) - (j : Int) :=
    Int.mul_ediv_cancel _ (by omega)
  have hi_le_blk : i ≤ blk.size :=
    Nat.le_trans (Nat.le_mul_of_pos_right i hsz_pos) (Nat.le_trans hi_mul (by omega))
  have hj_le_blk : j ≤ blk.size :=
    Nat.le_trans (Nat.le_mul_of_pos_right j hsz_pos) (Nat.le_trans hj_mul (by omega))
  have hbound : IntKind.i64.inRange ((i : Int) - (j : Int)) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold Sem.evalPtrDiff
  simp only [beq_self_eq_true, ho_i, ho_j, hstart, hend, Bool.and_self, guard_true, hb, bind, Option.bind, hmax]
  have hb1 : (0 : Int) ≤ off.toInt + ↑i * ↑(sizeofTy tags elemTy) := by
    simp only [← Int.natCast_mul]; omega
  have hb2 : off.toInt + ↑i * ↑(sizeofTy tags elemTy) ≤ ↑blk.size := by
    simp only [← Int.natCast_mul]; omega
  have hb3 : (0 : Int) ≤ off.toInt + ↑j * ↑(sizeofTy tags elemTy) := by
    simp only [← Int.natCast_mul]; omega
  have hb4 : off.toInt + ↑j * ↑(sizeofTy tags elemTy) ≤ ↑blk.size := by
    simp only [← Int.natCast_mul]; omega
  simp only [hb1, hb2, hb3, hb4, decide_true, Bool.and_self, guard_true]
  have hdiff' : off.toInt + ↑i * ↑(sizeofTy tags elemTy) - (off.toInt + ↑j * ↑(sizeofTy tags elemTy)) =
      ((i : Int) - (j : Int)) * ↑(sizeofTy tags elemTy) := by
    rw [Int.sub_mul]; omega
  rw [hdiff', hmod, beq_self_eq_true, hdiv]
  simp only [guard, Pure.pure, ↓reduceIte]
  unfold Sem.ofIntExact
  simp only [hbound, ↓reduceIte, IntKind.signed]

theorem ArraySlice.elemStructAt {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count i : Nat} {reqRW : Bool} {elemSchema : StructSchema}
    (ha : ArraySlice tags m b off elemTy count reqRW)
    (hok : StructLayoutOK tags elemSchema)
    (hty : elemTy.unqual = elemSchema.ty.unqual) (hi : i < count) :
    StructAt tags m b (Int64.ofInt (off.toInt + i * elemSchema.size)) elemSchema reqRW FieldVals.empty := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, hal⟩
  have hsz_eq : sizeofTy tags elemTy = elemSchema.size := by
    rw [← sizeofTy_unqual, hty, sizeofTy_unqual, hok.sizeEq]
  have hal_eq : alignofTy tags elemTy = elemSchema.align := by
    rw [← alignofTy_unqual, hty, alignofTy_unqual, hok.alignEq]
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmul_le : i * elemSchema.size + elemSchema.size ≤ count * sizeofTy tags elemTy := by
    rw [hsz_eq]
    have h1 : (i + 1) * elemSchema.size ≤ count * elemSchema.size :=
      Nat.mul_le_mul_right _ hi
    simpa [Nat.add_mul, Nat.one_mul] using h1
  have hlt63 : off.toInt + ((i * elemSchema.size : Nat) : Int) < 2 ^ 63 := by omega
  refine ⟨hok, ⟨blk, hb, hrw, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · exact inBounds_add hin hmul_le
  · have hdvd : elemSchema.align ∣ elemSchema.size := by
      rw [← hal_eq, ← hsz_eq]; exact ha.elemAlDvd
    exact isAligned_add (hal_eq ▸ hal) (Nat.dvd_mul_left_of_dvd hdvd i) hlt63

theorem ArraySlice.writeElem_scalar {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count i : Nat} {v : Val}
    (ha : ArraySlice tags m b off elemTy count true)
    (hi : i < count) (hnc : elemTy.isConst = false) (ht : ValScalarTyped elemTy v) :
    ∃ m',
      Sem.writeVal m b (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)) elemTy v = some m' ∧
      ArraySlice tags m' b off elemTy count true ∧
      MemMutRange m m' b
        (off.toInt.toNat + i * sizeofTy tags elemTy)
        (off.toInt.toNat + (i + 1) * sizeofTy tags elemTy) ∧
      Sem.readVal tags m' b (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)) elemTy = some v := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, hal⟩
  have hperm := hrw rfl
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmul_le : i * sizeofTy tags elemTy + sizeofTy tags elemTy ≤ count * sizeofTy tags elemTy := by
    have h1 : (i + 1) * sizeofTy tags elemTy ≤ count * sizeofTy tags elemTy :=
      Nat.mul_le_mul_right _ hi
    simpa [Nat.add_mul, Nat.one_mul] using h1
  have hlt63 : off.toInt + ((i * sizeofTy tags elemTy : Nat) : Int) < 2 ^ 63 := by omega
  have hin_el : Mem.inBounds blk (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)) (sizeofTy tags elemTy) = true :=
    inBounds_add hin hmul_le
  have hal_el : Mem.isAligned blk (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)) (alignofTy tags elemTy) = true :=
    isAligned_add hal (Nat.dvd_mul_left_of_dvd ha.elemAlDvd i) hlt63
  obtain ⟨m', hm', ⟨bs, hbs_len, hwb⟩, hrd⟩ :=
    writeVal_scalar_some hnc hb hperm hin_el hal_el ht
  have hoff_el : (Int64.ofInt (off.toInt + i * sizeofTy tags elemTy)).toInt =
      ((off.toInt.toNat + i * sizeofTy tags elemTy : Nat) : Int) := by
    have hmul : (i : Int) * (sizeofTy tags elemTy : Int) =
        ((i * sizeofTy tags elemTy : Nat) : Int) := (Int.natCast_mul _ _).symm
    have h1 := int64_ofInt_toInt (x := off.toInt + i * sizeofTy tags elemTy)
      (by rw [hmul]; omega) (by rw [hmul]; exact hlt63)
    rw [hmul] at h1 ⊢
    omega
  have hadd_sz : off.toInt.toNat + i * sizeofTy tags elemTy + bs.length =
      off.toInt.toNat + (i + 1) * sizeofTy tags elemTy := by
    rw [hbs_len, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hmut : MemMutRange m m' b
      (off.toInt.toNat + i * sizeofTy tags elemTy)
      (off.toInt.toNat + (i + 1) * sizeofTy tags elemTy) :=
    MemMutRange.of_blockWrittenAt (bs := bs) (writeBytes_nextBlock hwb ▸ Nat.le_refl _)
      (fun x hne => writeBytes_blocks_ne hwb hne) hoff_el (Nat.le_refl _) (by rw [hadd_sz]; exact Nat.le_refl _)
      (fun blk0 hb0 => by rw [hb, Option.some.injEq] at hb0; subst blk0; exact writeBytes_blockWrittenAt hb hwb)
  exact ⟨m', hm', ha.of_memMut_disjoint hmut, hmut, hrd⟩

theorem ArraySlice.to_roByteBuf {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off elemTy count reqRW) (hel : elemTy.unqual = .int .u8)
    (hconcr : ∀ i < count, ∃ blk : Block, ∃ u : UInt8, m.blocks b = some blk ∧
      blk.bytes (off.toInt.toNat + i) = .byte u) :
    ROByteBuf m b off.toInt.toNat (off.toInt.toNat + count) := by
  rcases ha.blkProps with ⟨blk, hb, _, hin, _⟩
  have hsz : sizeofTy tags elemTy = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hblk_in := inBounds_iff.mp hin
  rw [hsz, Nat.mul_one] at hblk_in
  refine ⟨blk, hb, Nat.le_add_right _ _, hblk_in.2, fun i hi1 hi2 => ?_⟩
  obtain ⟨blk1, u, hb1, hu⟩ := hconcr (i - off.toInt.toNat) (by omega)
  rw [hb, Option.some.injEq] at hb1
  subst blk1
  have hidx : off.toInt.toNat + (i - off.toInt.toNat) = i := by omega
  rw [hidx] at hu
  exact ⟨u, hu⟩

theorem ArraySlice.to_cursorBuf {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {elemTy : CTy} {count cur : Nat}
    (ha : ArraySlice tags m b off elemTy count true) (hel : elemTy.unqual = .int .u8)
    (hcur : cur ≤ count)
    (hconcr : ∀ i < cur, ∃ blk : Block, ∃ u : UInt8, m.blocks b = some blk ∧
      blk.bytes (off.toInt.toNat + i) = .byte u) :
    CursorBuf m b off.toInt.toNat (off.toInt.toNat + cur) (off.toInt.toNat + count) := by
  rcases ha.blkProps with ⟨blk, hb, hrw, hin, _⟩
  have hsz : sizeofTy tags elemTy = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hblk_in := inBounds_iff.mp hin
  rw [hsz, Nat.mul_one] at hblk_in
  refine ⟨blk, hb, hrw rfl, Nat.le_add_right _ _, by omega, hblk_in.2, fun i hi1 hi2 => ?_⟩
  obtain ⟨blk1, u, hb1, hu⟩ := hconcr (i - off.toInt.toNat) (by omega)
  rw [hb, Option.some.injEq] at hb1
  subst blk1
  have hidx : off.toInt.toNat + (i - off.toInt.toNat) = i := by omega
  rw [hidx] at hu
  exact ⟨u, hu⟩

theorem StructAt.arrayField {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {elemTy : CTy} {count : Nat}
    (hs : StructAt tags m b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (harr : fd.ty.unqual = .array elemTy (some count))
    (hszPos : 0 < sizeofTy tags elemTy)
    (halPos : 0 < alignofTy tags elemTy)
    (halDvd : alignofTy tags elemTy ∣ sizeofTy tags elemTy) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + fd.off)) elemTy count reqRW := by
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
  obtain ⟨hsz_fd, hal_fd⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
  obtain ⟨hal_pos, hle_sz, hdiv_al, hdiv_off⟩ := hs.layoutOK.fieldMeta hmem_fd
  have hsz_eq : fd.sz = count * sizeofTy tags elemTy := by
    rw [← hsz_fd, ← sizeofTy_unqual, harr]
    simp only [sizeofTy, sizeofAux]
  have hal_eq : fd.align = alignofTy tags elemTy := by
    rw [← hal_fd, ← alignofTy_unqual, harr]
    simp only [alignofTy, alignofAux]
  rcases hs.cell with ⟨blk, hblk, hrw, hin, hsal⟩
  have hblk_in := inBounds_iff.mp hin
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hlt63 : off.toInt + (fd.off : Int) < 2 ^ 63 := by omega
  have hin_arr : Mem.inBounds blk (Int64.ofInt (off.toInt + fd.off)) (count * sizeofTy tags elemTy) = true :=
    inBounds_add hin (by rw [← hsz_eq]; exact hle_sz)
  have hal_base : Mem.isAligned blk off (alignofTy tags elemTy) = true := by
    rw [isAligned_iff] at hsal ⊢
    rw [← hal_eq]
    exact ⟨hsal.1, hal_pos, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv_al (Nat.dvd_of_mod_eq_zero hsal.2.2))⟩
  have hal_arr : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off)) (alignofTy tags elemTy) = true :=
    isAligned_add hal_base (by rw [← hal_eq]; exact hdiv_off) hlt63
  exact ⟨hszPos, halPos, halDvd, ⟨blk, hblk, hrw, hin_arr, hal_arr⟩⟩

/-! ## 6. Dual-Mode VCGen Lemmas & Tactics (`vc_arrow_read`, `vc_arrow_write`) -/

private theorem decay_unqual_of_ptr {pty sty : CTy} (h : pty.unqual = .ptr sty) :
    pty.decay.unqual = .ptr sty := by
  match pty with
  | .const_ t => exact decay_unqual_of_ptr (pty := t) h
  | .typedef _ t => exact decay_unqual_of_ptr (pty := t) h
  | .ptr _ => simpa [CTy.decay, CTy.unqual] using h
  | .void | .int _ | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _
  | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => simp [CTy.unqual] at h
termination_by sizeOf pty

theorem StructAt.vc_read_match
    {prog : Prog} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcReadHeapPlace prog s mv mh b (Int64.ofInt (off.toInt + fd.off)) fd.ty K := by
  unfold vcReadHeapPlace
  cases hu : fd.ty.unqual with
  | array _ _ =>
    exfalso
    simp [isNonAggRvalTy, hu] at hnonAgg
  | _ =>
    obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
    obtain ⟨hsz_fd, _⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
    rcases hs.blk_some with ⟨blk, hblk⟩
    have hdisj : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
        (Int64.ofInt (off.toInt + fd.off)).toInt + (sizeofTy prog.tags fd.ty : Int) ≤ p.2.1.toInt := by
      simpa [hsz_fd] using hmh
    have hrd : Sem.readVal prog.tags s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty = some v :=
      hs.readField hf hv
    have hbody : isNonAggRvalTy fd.ty = true ∧ (∃ blk, s.mem.blocks b = some blk) ∧
        (∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
          (Int64.ofInt (off.toInt + fd.off)).toInt + (sizeofTy prog.tags fd.ty : Int) ≤ p.2.1.toInt) ∧
        match Sem.readVal prog.tags s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty with
        | some rv => K rv fd.ty.decay s mv mh
        | none => False := by
      refine ⟨hnonAgg, ⟨blk, hblk⟩, hdisj, ?_⟩
      rw [hrd]
      exact hk
    cases hty : fd.ty.unqual <;> simp only [hty] at hu <;> try cases hu
    all_goals exact hbody

theorem StructAt.vc_write_match
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {off : Int64}
    {schema : StructSchema} {vals : FieldVals} {fld : String} {fd : FieldDesc}
    {rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema true vals)
    (hf : schema.field? fld = some fd)
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcCast s.mem fd.ty rval fun cv _ =>
      ValScalarTyped fd.ty cv ∧
      ∀ m',
        Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty cv = some m' →
        StructAt prog.tags m' b off schema true (vals.set fld cv) →
        MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
        K cv fd.ty { s with mem := m' } mv ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b (Int64.ofInt (off.toInt + fd.off)) fd.ty rval rty K := by
  unfold vcAssignPlaceFinish
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
  obtain ⟨hsz_fd, _⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
  rcases hs.blk_some with ⟨blk, hblk⟩
  refine ⟨⟨blk, hblk⟩, ?_, ?_⟩
  · simpa [hsz_fd] using hmh
  · simp only [Sem.assignOpToBin?]
    refine vcCast_mono hcast fun cv _ ⟨ht, hk⟩ => ⟨ht, ?_⟩
    obtain ⟨m', hwr, hs', hmut⟩ := hs.writeField_some hf hnc ht
    rw [hwr, hsz_fd]
    exact hk m' hwr hs' hmut

theorem StructAt.vc_compound_write_match
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {off : Int64} {schema : StructSchema} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hbop : Sem.assignOpToBin? op = some bop)
    (hs : StructAt prog.tags s.mem b off schema true vals)
    (hf : schema.field? fld = some fd)
    (hnc : fd.ty.isConst = false)
    (hv : vals fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty cv = some m' →
          StructAt prog.tags m' b off schema true (vals.set fld cv) →
          MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
          K cv fd.ty { s with mem := m' } mv ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b (Int64.ofInt (off.toInt + fd.off)) fd.ty rval rty K := by
  unfold vcAssignPlaceFinish
  obtain ⟨hmem_fd, _⟩ := StructSchema.field?_mem hf
  obtain ⟨hsz_fd, _⟩ := hs.layoutOK.fieldSizesAligns fd hmem_fd
  rcases hs.blk_some with ⟨blk, hblk⟩
  refine ⟨⟨blk, hblk⟩, ?_, ?_⟩
  · simpa [hsz_fd] using hmh
  · rw [hbop, hs.readField hf hv]
    dsimp only
    refine vcBinary_mono hbin fun rawV _ hc => vcCast_mono hc fun cv _ ⟨ht, hk⟩ => ⟨ht, ?_⟩
    obtain ⟨m', hwr, hs', hmut⟩ := hs.writeField_some hf hnc ht
    rw [hwr, hsz_fd]
    exact hk m' hwr hs' hmut

private theorem StructAt.selectionOrigin_field {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {fld : String}
    {parent : Option PtrOrigin} (hs : StructAt tags m b off schema reqRW vals)
    (hf : schema.field? fld = some fd) (hc : PtrOrigin.covers parent off.toInt schema.size = true) (w : Want) :
    ∃ child, Sem.selectionOrigin tags m w false b (Int64.ofInt (off.toInt + fd.off)) fd.ty parent (some fld) =
      some child := by
  obtain ⟨hlo, blk, hb, hsize⟩ := hs.inBounds
  have hmem := (StructSchema.field?_mem hf).1
  have hfit := (hs.layoutOK.fieldMeta hmem).2.1
  have hlen := (hs.layoutOK.fieldSizesAligns fd hmem).1
  have hlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  have hoff : (Int64.ofInt (off.toInt + fd.off)).toInt = off.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  cases parent with
  | none =>
    unfold Sem.selectionOrigin
    cases hu : fd.ty.unqual <;> simp [PtrOrigin.covers, hb]
    rename_i el n
    cases n <;> simp
  | some o =>
    simp [PtrOrigin.covers] at hc
    have hfirst : o.first ≤ off.toInt + fd.off := by omega
    have hpast : off.toInt + fd.off + sizeofTy tags fd.ty ≤ o.past := by omega
    unfold Sem.selectionOrigin
    dsimp only
    rw [hoff]
    have hcancel : off.toInt + fd.off + sizeofTy tags fd.ty - (off.toInt + fd.off) =
        (sizeofTy tags fd.ty : Int) := by omega
    cases hu : fd.ty.unqual <;> simp [PtrOrigin.covers, hfirst, hpast, hcancel]
    rename_i el n
    cases n <;> simp [hb]
    have hflex : off.toInt + fd.off + max (o.past - (off.toInt + fd.off)) 0 ≤ o.past := by omega
    simp [hflex]

theorem StructAt.vc_select_field {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {fld : String}
    {parent : Option PtrOrigin} (hs : StructAt tags m b off schema reqRW vals)
    (hf : schema.field? fld = some fd) (hc : PtrOrigin.covers parent off.toInt schema.size = true)
    {w : Want} {K : Option PtrOrigin → Prop}
    (hk : ∀ child, Sem.selectionOrigin tags m w false b (Int64.ofInt (off.toInt + fd.off)) fd.ty parent (some fld) =
      some child → K child) :
    vcSelect tags m w false b (Int64.ofInt (off.toInt + fd.off)) fd.ty parent (some fld) K := by
  obtain ⟨child, hsel⟩ := hs.selectionOrigin_field hf hc w
  simpa only [vcSelect, hsel] using hk child hsel

theorem vcExprR_arrow_var_structAt
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh)
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K := by
  unfold vcExprR
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  rw [decay_unqual_of_ptr hptr]
  dsimp only
  refine ⟨hcover, ?_⟩
  rw [← sizeofTy_unqual, hu, sizeofTy_unqual, hs.layoutOK.sizeEq] at hcover
  rw [hs.layoutOK.fieldLayout?_some hu hf]
  refine hs.vc_select_field hf hcover (fun child hsel => ?_)
  have harray : fd.ty.isArray = false := by
    cases ht : fd.ty.unqual <;> simp_all [CTy.isArray, isNonAggRvalTy]
  exact hs.vc_read_match hf hnonAgg hmh hv (by simpa only [vcSelectedValue, harray, Bool.false_eq_true, ↓reduceIte] using hk)

theorem vcExprR_arrow_var_arrayField
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {off : Int64} {pty sty elemTy : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {cnt? : Option Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (harr : fd.ty.unqual = .array elemTy cnt?)
    (hk : ∀ child, Sem.selectionOrigin prog.tags s.mem .rval false b (Int64.ofInt (off.toInt + fd.off))
        fd.ty parent (some fld) = some child →
      K (.ptr b (Int64.ofInt (off.toInt + fd.off)) child) fd.ty.decay s mv mh)
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprR prog cfg contracts baseEnv s mv mh (.arrow (.var x) fld) K := by
  unfold vcExprR
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  rw [decay_unqual_of_ptr hptr]
  dsimp only
  refine ⟨hcover, ?_⟩
  rw [← sizeofTy_unqual, hu, sizeofTy_unqual, hs.layoutOK.sizeEq] at hcover
  rw [hs.layoutOK.fieldLayout?_some hu hf]
  refine hs.vc_select_field hf hcover (fun child hsel => ?_)
  unfold vcReadHeapPlace
  rw [harr]
  simpa only [vcSelectedValue, CTy.isArray, harr, ↓reduceIte] using hk child hsel

theorem vcExprDiscard_assign_arrow_var_structAt
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {op : AssignOp} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {rhs : CExpr} {b : BlockId} {off : Int64} {pty sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    {parent : Option PtrOrigin} (hx : s.regs.lookup x = some (.ptr b off parent, pty))
    (hpty : isScalarPlaceTy pty = true)
    (hnmv : x ∉ mv)
    (hptr : pty.unqual = .ptr sty)
    (hu : sty.unqual = schema.ty.unqual)
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt (off.toInt + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3))
    (hcover : PtrOrigin.covers parent off.toInt (sizeofTy prog.tags sty) = true := by rfl) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign op (.arrow (.var x) fld) rhs) K := by
  unfold vcExprDiscard
  unfold vcExprLOrigin
  unfold vcExprR
  rw [hx]
  refine ⟨hpty, hnmv, Val.noConfusion, ?_⟩
  dsimp only
  rw [decay_unqual_of_ptr hptr]
  dsimp only
  refine ⟨hcover, ?_⟩
  rw [← sizeofTy_unqual, hu, sizeofTy_unqual, hs.layoutOK.sizeEq] at hcover
  rw [hs.layoutOK.fieldLayout?_some hu hf]
  refine hs.vc_select_field hf hcover (fun child hsel => ?_)
  simp only [hnotAgg, Bool.false_eq_true, ↓reduceIte]
  exact hrhs

theorem vcExprR_member_var_structAt
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = some (b, sty))
    (hu : sty.unqual = schema.ty.unqual)
    (hs : StructAt prog.tags s.mem b 0 schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.member (.var x) fld) K := by
  unfold vcExprR
  unfold vcExprLOrigin
  rw [hreg, hstk]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [hs.layoutOK.fieldLayout?_some hu hf]
  refine hs.vc_select_field hf rfl (fun child hsel => ?_)
  have harray : fd.ty.isArray = false := by
    cases ht : fd.ty.unqual <;> simp_all [CTy.isArray, isNonAggRvalTy]
  exact hs.vc_read_match hf hnonAgg hmh hv (by simpa only [vcSelectedValue, harray, Bool.false_eq_true, ↓reduceIte] using hk)

theorem vcExprDiscard_assign_member_var_structAt
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {op : AssignOp} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {rhs : CExpr} {b : BlockId} {sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = some (b, sty))
    (hu : sty.unqual = schema.ty.unqual)
    (hs : StructAt prog.tags s.mem b 0 schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt ((0 : Int64).toInt + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign op (.member (.var x) fld) rhs) K := by
  unfold vcExprDiscard
  unfold vcExprLOrigin
  unfold vcExprLOrigin
  rw [hreg, hstk]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [hs.layoutOK.fieldLayout?_some hu hf]
  refine hs.vc_select_field hf rfl (fun child hsel => ?_)
  simp only [hnotAgg, Bool.false_eq_true, ↓reduceIte]
  exact hrhs

theorem StructAt.vc_read_match_at
    {prog : Prog} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {addr off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hf : schema.field? fld = some fd)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fld = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcReadHeapPlace prog s mv mh b addr fd.ty K := by
  subst haddr
  exact hs.vc_read_match hf hnonAgg hmh hv hk

theorem StructAt.vc_read_match_by_mem
    {prog : Prog} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {addr off : Int64} {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {fd : FieldDesc} {fty : CTy} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema reqRW vals)
    (hmem : fd ∈ schema.fields)
    (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hv : vals fd.name = some v)
    (hk : K v fd.ty.decay s mv mh) :
    vcReadHeapPlace prog s mv mh b addr fty K := by
  subst htyeq
  exact hs.vc_read_match_at (hs.layoutOK.field?_of_mem hmem) haddr hnonAgg hmh hv hk

theorem StructAt.vc_write_match_at
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {fld : String} {fd : FieldDesc}
    {rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema true vals)
    (hf : schema.field? fld = some fd)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcCast s.mem fd.ty rval fun cv _ =>
      ValScalarTyped fd.ty cv ∧
      ∀ m',
        Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty cv = some m' →
        StructAt prog.tags m' b off schema true (vals.set fld cv) →
        MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
        K cv fd.ty { s with mem := m' } mv ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fd.ty rval rty K := by
  subst haddr
  exact hs.vc_write_match hf hnc hmh hcast

theorem StructAt.vc_write_match_by_mem
    {prog : Prog} {cfg : PointerConfig} {s : SymState} {mv : List String}
    {mh : List (BlockId × Int64 × Nat)} {b : BlockId} {addr off : Int64}
    {schema : StructSchema} {vals : FieldVals} {fd : FieldDesc} {fty : CTy}
    {rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : StructAt prog.tags s.mem b off schema true vals)
    (hmem : fd ∈ schema.fields)
    (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hcast : vcCast s.mem fd.ty rval fun cv _ =>
      ValScalarTyped fd.ty cv ∧
      ∀ m',
        Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty cv = some m' →
        StructAt prog.tags m' b off schema true (vals.set fd.name cv) →
        MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
        K cv fd.ty { s with mem := m' } mv ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg .eq s mv mh b addr fty rval rty K := by
  subst htyeq
  exact hs.vc_write_match_at (hs.layoutOK.field?_of_mem hmem) haddr hnc hmh hcast

theorem StructAt.vc_compound_write_match_at
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {addr off : Int64} {schema : StructSchema} {vals : FieldVals}
    {fld : String} {fd : FieldDesc} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hbop : Sem.assignOpToBin? op = some bop)
    (hs : StructAt prog.tags s.mem b off schema true vals)
    (hf : schema.field? fld = some fd)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hv : vals fld = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty cv = some m' →
          StructAt prog.tags m' b off schema true (vals.set fld cv) →
          MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
          K cv fd.ty { s with mem := m' } mv ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fd.ty rval rty K := by
  subst haddr
  exact hs.vc_compound_write_match hbop hf hnc hv hmh hbin

theorem StructAt.vc_compound_write_match_by_mem
    {prog : Prog} {cfg : PointerConfig} {op : AssignOp} {bop : BinOp}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {b : BlockId} {addr off : Int64} {schema : StructSchema} {vals : FieldVals}
    {fd : FieldDesc} {fty : CTy} {oldV rval : Val} {rty : CTy}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hbop : Sem.assignOpToBin? op = some bop)
    (hs : StructAt prog.tags s.mem b off schema true vals)
    (hmem : fd ∈ schema.fields)
    (htyeq : fd.ty = fty)
    (haddr : addr = Int64.ofInt (off.toInt + fd.off))
    (hnc : fd.ty.isConst = false)
    (hv : vals fd.name = some oldV)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt (off.toInt + fd.off)).toInt ∨
      (Int64.ofInt (off.toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hbin : vcBinary cfg prog.tags s.mem bop oldV fd.ty rval rty fun rawV _ =>
      vcCast s.mem fd.ty rawV fun cv _ =>
        ValScalarTyped fd.ty cv ∧
        ∀ m',
          Sem.writeVal s.mem b (Int64.ofInt (off.toInt + fd.off)) fd.ty cv = some m' →
          StructAt prog.tags m' b off schema true (vals.set fd.name cv) →
          MemMutRange s.mem m' b (off.toInt.toNat + fd.off) (off.toInt.toNat + fd.off + fd.sz) →
          K cv fd.ty { s with mem := m' } mv ((b, Int64.ofInt (off.toInt + fd.off), fd.sz) :: mh)) :
    vcAssignPlaceFinish prog cfg op s mv mh b addr fty rval rty K := by
  subst htyeq
  exact hs.vc_compound_write_match_at hbop (hs.layoutOK.field?_of_mem hmem) haddr hnc hv hmh hbin

macro "vc_lookup_reg_tac" : tactic => `(tactic|
  first
  | assumption
  | (try simp only [symState_regs_mk, RegEnv.lookup_cons, RegEnv.lookup_nil,
       string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
       not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
     all_goals (
       repeat (rw [RegEnv.lookup_set_ne _ _ _ (by decide)])
       first | rfl | assumption)))

macro "vc_lookup_reg_none_tac" : tactic => `(tactic|
  first
  | assumption
  | (try simp only [symState_regs_mk, RegEnv.lookup_cons, RegEnv.lookup_nil,
       string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
       not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
     all_goals (
       repeat (apply RegEnv.lookup_set_none)
       first | rfl | assumption)))

macro "vc_lookup_stk_tac" : tactic => `(tactic|
  first
  | assumption
  | (try simp only [symState_stack_mk, list_lookup_cons, list_lookup_nil,
       string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
       not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
     all_goals (first | rfl | assumption)))

macro "vc_schema_field_tac" : tactic => `(tactic|
  (try simp only [StructSchema.field?, List.find?,
     string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
     not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
   all_goals rfl))

macro "vc_field_vals_tac" : tactic => `(tactic|
  ((try simp only [FieldVals.set, FieldVals.clear, FieldVals.ofList, FieldVals.empty,
      string_beq_eq_decide, String.reduceEq, beq_self_eq_true,
      list_lookup_cons, list_lookup_nil,
      decide_true, decide_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte])
   <;> first | rfl | assumption))

section MatchElab

open Lean Meta Elab Tactic

private def tryFindFieldMatch (memGoal bGoal addrGoal ftyGoal : Expr) (requireRW : Bool) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    if !ty.isAppOfArity ``StructAt 7 then continue
    let args := ty.getAppArgs
    let m' := args[1]!
    let b' := args[2]!
    let off' := args[3]!
    let schema' := args[4]!
    let reqRW' := args[5]!
    let ok? ← withoutModifyingState do
      if !(← isDefEq m' memGoal) then return false
      if !(← isDefEq b' bGoal) then return false
      if requireRW then
        if !(← isDefEq reqRW' (mkConst ``Bool.true)) then return false
      return true
    if !ok? then continue
    let fieldsExpr ← mkProjection schema' `fields
    let rec walkMem (fuel : Nat) (curr : Expr) : TacticM (Option (Expr × Expr)) := do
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
              evalTactic (← `(tactic| first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl) | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero]; rfl) | decide | bv_omega))
              pure (← getGoals).isEmpty
            catch _ => pure false
            setGoals savedGoals
            return addrClosed
          if matched? then
            let hmem ← mkAppOptM ``List.Mem.head #[some (mkConst ``FieldDesc), some hd, some tl]
            return some (hd, hmem)
          else
            match ← walkMem fuel tl with
            | some (fd, hmemTail) =>
              let hmem ← mkAppOptM ``List.Mem.tail #[some (mkConst ``FieldDesc), some fd, some hd, none, some hmemTail]
              return some (fd, hmem)
            | none => return none
        | _ => return none
    if let some (fd, hmem) ← walkMem 512 fieldsExpr then
      return some (ldecl.toExpr, fd, hmem)
  return none

private def tagEndsWith (tag : Name) (s : String) : Bool :=
  match tag with
  | .str _ tail => tail == s
  | _ => false

private def assignGoalWithDefEq (g : MVarId) (e : Expr) : TacticM Unit := do
  let gTy ← g.getType
  let eTy ← inferType e
  if !(← isDefEq gTy eTy) then
    throwError "assignGoalWithDefEq: type mismatch\n  {gTy}\nvs\n  {eTy}"
  g.assign e

elab "vc_read_heap_place_struct" : tactic => withMainContext do
  let tgt ← getMainTarget
  if !tgt.isAppOfArity ``vcReadHeapPlace 8 then
    throwError "vc_read_heap_place_struct: expected vcReadHeapPlace goal"
  let args := tgt.getAppArgs
  let sExpr := args[1]!
  let bExpr := args[4]!
  let addrExpr := args[5]!
  let ftyExpr := args[6]!
  let memExpr ← mkProjection sExpr `mem
  let some (hsExpr, _fdExpr, hmemExpr) ←
      tryFindFieldMatch memExpr bExpr addrExpr ftyExpr false
    | throwError "vc_read_heap_place_struct: no matching StructAt field found"
  let mvarId ← getMainGoal
  let lem ← mkConstWithFreshMVarLevels ``StructAt.vc_read_match_by_mem
  let goals ← mvarId.apply lem
  for g in goals do
    let tag ← g.getTag
    if tagEndsWith tag "hs" then assignGoalWithDefEq g hsExpr
    else if tagEndsWith tag "hmem" then assignGoalWithDefEq g hmemExpr
  let remGoals ← goals.filterM (fun g => return !(← g.isAssigned))
  setGoals remGoals
  evalTactic (← `(tactic| (
    · rfl
    · first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl) | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero]; rfl) | decide | bv_omega
    · decide
    · try (intro _ h; cases h)
    · vc_field_vals_tac)))

elab "vc_assign_place_struct" : tactic => withMainContext do
  let tgt ← getMainTarget
  if !tgt.isAppOfArity ``vcAssignPlaceFinish 12 then
    throwError "vc_assign_place_struct: expected vcAssignPlaceFinish goal"
  let args := tgt.getAppArgs
  let opExpr := args[2]!
  let sExpr := args[3]!
  let bExpr := args[6]!
  let addrExpr := args[7]!
  let ftyExpr := args[8]!
  let memExpr ← mkProjection sExpr `mem
  let some (hsExpr, _fdExpr, hmemExpr) ←
      tryFindFieldMatch memExpr bExpr addrExpr ftyExpr true
    | throwError "vc_assign_place_struct: no matching rw StructAt field found"
  let opWhnf ← whnf opExpr
  let mvarId ← getMainGoal
  if opWhnf.isConstOf ``AssignOp.eq then
    let lem ← mkConstWithFreshMVarLevels ``StructAt.vc_write_match_by_mem
    let goals ← mvarId.apply lem
    for g in goals do
      let tag ← g.getTag
      if tagEndsWith tag "hs" then assignGoalWithDefEq g hsExpr
      else if tagEndsWith tag "hmem" then assignGoalWithDefEq g hmemExpr
    let remGoals ← goals.filterM (fun g => return !(← g.isAssigned))
    setGoals remGoals
    evalTactic (← `(tactic| (
      · rfl
      · first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl) | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero]; rfl) | decide | bv_omega
      · decide
      · try (intro _ h; cases h))))
  else
    let lem ← mkConstWithFreshMVarLevels ``StructAt.vc_compound_write_match_by_mem
    let goals ← mvarId.apply lem
    for g in goals do
      let tag ← g.getTag
      if tagEndsWith tag "hs" then assignGoalWithDefEq g hsExpr
      else if tagEndsWith tag "hmem" then assignGoalWithDefEq g hmemExpr
    let remGoals ← goals.filterM (fun g => return !(← g.isAssigned))
    setGoals remGoals
    evalTactic (← `(tactic| (
      · rfl
      · rfl
      · first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl) | (simp only [int64_ofInt_add_left, bv_toInt_zero, Int.zero_add, Int.add_zero]; rfl) | decide | bv_omega
      · decide
      · vc_field_vals_tac
      · try (intro _ h; cases h))))

private def closeGoalWith (g : MVarId) (t : TSyntax `tactic) : TacticM Unit := do
  setGoals [g]
  evalTactic t
  if !(← getGoals).isEmpty then
    throwError "closeGoalWith: tactic left unsolved subgoals"

private def applyWithEachStructAt
    (lemName : Name)
    (preTags : List (String × TacticM (TSyntax `tactic)))
    (postTags : List (String × TacticM (TSyntax `tactic)))
    (tryTags : List (String × TacticM (TSyntax `tactic))) : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let lem ← mkConstWithFreshMVarLevels lemName
  let goals ← mvarId.apply lem
  let mut hsGoal? : Option MVarId := none
  let mut remGoals : List MVarId := []
  for g in goals do
    let tag ← g.getTag
    if tagEndsWith tag "hs" then
      hsGoal? := some g
    else if let some (_, mkTac) := preTags.find? (fun (s, _) => tagEndsWith tag s) then
      closeGoalWith g (← mkTac)
    else
      remGoals := remGoals ++ [g]
  let some hsGoal := hsGoal? | throwError "applyWithEachStructAt: missing hs subgoal"
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    if !ty.isAppOfArity ``StructAt 7 then continue
    let saved ← saveState
    try
      assignGoalWithDefEq hsGoal ldecl.toExpr
      let mut outGoals : List MVarId := []
      for g in remGoals do
        let tag ← g.getTag
        if let some (_, mkTac) := postTags.find? (fun (s, _) => tagEndsWith tag s) then
          closeGoalWith g (← mkTac)
        else if let some (_, mkTac) := tryTags.find? (fun (s, _) => tagEndsWith tag s) then
          setGoals [g]
          evalTactic (← mkTac)
          outGoals := outGoals ++ (← getGoals)
        else
          outGoals := outGoals ++ [g]
      setGoals outGoals
      return
    catch _ =>
      restoreState saved
  throwError "applyWithEachStructAt: no matching StructAt hypothesis found"

end MatchElab

private theorem vcExprR_arrow_var_structAt_ord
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

private theorem vcExprR_arrow_var_arrayField_ord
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

private theorem vcExprDiscard_assign_arrow_var_structAt_ord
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

private theorem vcExprR_member_var_structAt_ord
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {b : BlockId} {sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = some (b, sty))
    (hs : StructAt prog.tags s.mem b 0 schema reqRW vals)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hv : vals fld = some v)
    (hmh : ∀ p ∈ mh, p.1 ≠ b ∨ p.2.1.toInt + (p.2.2 : Int) ≤ (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt ∨
      (Int64.ofInt ((0 : Int64).toInt + fd.off)).toInt + (fd.sz : Int) ≤ p.2.1.toInt)
    (hk : K v fd.ty.decay s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.member (.var x) fld) K :=
  vcExprR_member_var_structAt hreg hstk hu hs hf hnonAgg hmh hv hk

private theorem vcExprDiscard_assign_member_var_structAt_ord
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {op : AssignOp} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {x fld : String} {rhs : CExpr} {b : BlockId} {sty : CTy}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals} {fd : FieldDesc}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : s.regs.lookup x = none)
    (hstk : s.stack.lookup x = some (b, sty))
    (hs : StructAt prog.tags s.mem b 0 schema reqRW vals)
    (hu : sty.unqual = schema.ty.unqual)
    (hf : schema.field? fld = some fd)
    (hnotAgg : isAggTy fd.ty = false)
    (hrhs : vcExprR prog cfg contracts baseEnv s mv mh rhs fun rval rty s2 mv2 mh2 =>
      vcAssignPlaceFinish prog cfg op s2 mv2 mh2 b (Int64.ofInt ((0 : Int64).toInt + fd.off)) fd.ty rval rty
        (fun _ _ s3 mv3 mh3 => K s3 mv3 mh3)) :
    vcExprDiscard prog cfg contracts baseEnv s mv mh (.assign op (.member (.var x) fld) rhs) K :=
  vcExprDiscard_assign_member_var_structAt hreg hstk hu hs hf hnotAgg hrhs

section StructAtTactics

open Lean Meta Elab Tactic

elab "vc_arrow_read_struct_at" : tactic =>
  applyWithEachStructAt ``vcExprR_arrow_var_structAt_ord
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("hnonAgg", `(tactic| decide)),
     ("hv", `(tactic| vc_field_vals_tac))]
    [("hmh", `(tactic| try (intro _ h; cases h))), ("hcover", `(tactic| first | rfl | assumption))]

elab "vc_arrow_read_array_at" : tactic =>
  applyWithEachStructAt ``vcExprR_arrow_var_arrayField_ord
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("harr", `(tactic| rfl))]
    [("hcover", `(tactic| first | rfl | assumption))]

elab "vc_arrow_write_struct_at" : tactic =>
  applyWithEachStructAt ``vcExprDiscard_assign_arrow_var_structAt_ord
    [("hx", `(tactic| vc_lookup_reg_tac)),
     ("hpty", `(tactic| decide)),
     ("hnmv", `(tactic| first | assumption | decide)),
     ("hptr", `(tactic| rfl))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("hnotAgg", `(tactic| decide))]
    [("hcover", `(tactic| first | rfl | assumption))]

elab "vc_member_read_struct_at" : tactic =>
  applyWithEachStructAt ``vcExprR_member_var_structAt_ord
    [("hreg", `(tactic| vc_lookup_reg_none_tac)),
     ("hstk", `(tactic| vc_lookup_stk_tac))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("hnonAgg", `(tactic| decide)),
     ("hv", `(tactic| vc_field_vals_tac))]
    [("hmh", `(tactic| try (intro _ h; cases h)))]

elab "vc_member_write_struct_at" : tactic =>
  applyWithEachStructAt ``vcExprDiscard_assign_member_var_structAt_ord
    [("hreg", `(tactic| vc_lookup_reg_none_tac)),
     ("hstk", `(tactic| vc_lookup_stk_tac))]
    [("hu", `(tactic| rfl)),
     ("hf", `(tactic| vc_schema_field_tac)),
     ("hnotAgg", `(tactic| decide))]
    []

end StructAtTactics

macro "vc_field_layout" : tactic => `(tactic|
  rw [StructLayoutOK.fieldLayout?_some (by assumption) (by rfl) vc_schema_field_tac])

macro "vc_arrow_read" : tactic => `(tactic|
  first
  | focus vc_arrow_read_struct_at
  | focus vc_arrow_read_array_at
  | focus vc_read_heap_place_struct)

macro "vc_arrow_write" : tactic => `(tactic|
  first
  | focus vc_arrow_write_struct_at
  | focus vc_assign_place_struct)

macro "vc_member_read" : tactic => `(tactic|
  first
  | focus vc_member_read_struct_at
  | focus vc_read_heap_place_struct)

macro "vc_member_write" : tactic => `(tactic|
  first
  | focus vc_member_write_struct_at
  | focus vc_assign_place_struct)

section SmokeTests

private def toySchema : StructSchema where
  ty := .structTy "toy_s"
  size := 8
  align := 4
  fields := [
    ⟨"a", 0, .int .u32, 4, 4⟩,
    ⟨"b", 4, .int .u32, 4, 4⟩
  ]

private theorem smoke_arrow_read_write_chain
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {b : BlockId} {va vb : BitVec IntKind.u32.bits}
    {origin : Option PtrOrigin}
    (hcover : PtrOrigin.covers origin 0 (sizeofTy prog.tags (.structTy "toy_s")) = true)
    (hs : StructAt prog.tags m b 0 toySchema true
      ((FieldVals.empty.set "a" (.int .u32 va)).set "b" (.int .u32 vb))) :
    vcExprR prog cfg contracts baseEnv
      { regs := [("p", .ptr b 0 origin, .ptr (.structTy "toy_s"))], stack := [], mem := m, os := os }
      [] [] (.arrow (.var "p") "a") (fun v _ _ _ _ => v = .int .u32 va) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("p", .ptr b 0 origin, .ptr (.structTy "toy_s"))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "p") "b") (.lit 7 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' b 0 toySchema true
          (((FieldVals.empty.set "a" (.int .u32 va)).set "b" (.int .u32 vb)).set "b" (.int .u32 7))) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("p", .ptr b 0 origin, .ptr (.structTy "toy_s"))], stack := [], mem := m, os := os }
      [] [] (.assign .subEq (.arrow (.var "p") "a") (.lit 1 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' b 0 toySchema true
          (((FieldVals.empty.set "a" (.int .u32 va)).set "b" (.int .u32 vb)).set "a" (.int .u32 (va - 1)))) ∧
    vcExprR prog cfg contracts baseEnv
      { regs := [], stack := [("q", b, .structTy "toy_s")], mem := m, os := os }
      [] [] (.member (.var "q") "a") (fun v _ _ _ _ => v = .int .u32 va) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [], stack := [("q", b, .structTy "toy_s")], mem := m, os := os }
      [] [] (.assign .addEq (.member (.var "q") "b") (.lit 2 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' b 0 toySchema true
          (((FieldVals.empty.set "a" (.int .u32 va)).set "b" (.int .u32 vb)).set "b" (.int .u32 (vb + 2)))) ∧
    vcReadHeapPlace prog { regs := [], stack := [], mem := m, os := os } [] [] b 4 (.int .u32)
      (fun v _ _ _ _ => v = .int .u32 vb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨7, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨va - 1, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · vc_member_read
    rfl
  · vc_member_write
    vc_unfold_to_loop
    vc_member_write
    vc_unfold_to_loop
    refine ⟨⟨vb + 2, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · vc_arrow_read
    rfl

private def toyOuterSchema : StructSchema where
  ty := .structTy "toy_outer_s"
  size := 16
  align := 8
  fields := [
    ⟨"inner", 0, .structTy "toy_s", 8, 4⟩,
    ⟨"mode", 8, .int .i32, 4, 4⟩
  ]

private theorem smoke_coexisting_offset0
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {m : Mem} {os : OSState} {b : BlockId}
    {va : BitVec IntKind.u32.bits} {vm : BitVec IntKind.i32.bits}
    (hs_inner : StructAt prog.tags m b 0 toySchema true (FieldVals.empty.set "a" (.int .u32 va)))
    (hs_outer : StructAt prog.tags m b 0 toyOuterSchema true (FieldVals.empty.set "mode" (.int .i32 vm))) :
    vcExprR prog cfg contracts baseEnv
      { regs := [("po", .ptr b 0, .ptr (.structTy "toy_outer_s"))], stack := [], mem := m, os := os }
      [] [] (.arrow (.var "po") "mode") (fun v _ _ _ _ => v = .int .i32 vm) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("po", .ptr b 0, .ptr (.structTy "toy_outer_s"))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "po") "mode") (.lit 1 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' b 0 toyOuterSchema true
          ((FieldVals.empty.set "mode" (.int .i32 vm)).set "mode" (.int .i32 1))) ∧
    vcExprR prog cfg contracts baseEnv
      { regs := [], stack := [("qo", b, .structTy "toy_outer_s")], mem := m, os := os }
      [] [] (.member (.var "qo") "mode") (fun v _ _ _ _ => v = .int .i32 vm) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [], stack := [("qi", b, .structTy "toy_s")], mem := m, os := os }
      [] [] (.assign .addEq (.member (.var "qi") "a") (.lit 3 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' b 0 toySchema true
          ((FieldVals.empty.set "a" (.int .u32 va)).set "a" (.int .u32 (va + 3)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨1, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · vc_member_read
    rfl
  · vc_member_write
    vc_unfold_to_loop
    vc_member_write
    vc_unfold_to_loop
    refine ⟨⟨va + 3, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩

end SmokeTests

end VCGen
