import SepLogic.Heap

/-!
# Scalar Read / Write Facts (`SepLogic.Scalar`)

One uniform statement of "write a scalar, read it back" for every scalar C type
(integers, object pointers, function pointers, through any `typedef` / `const`),
phrased so that later layers never case-split on the type again.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

inductive ScalarKind where
  | int (k : IntKind)
  | ptr
  | fn
  deriving DecidableEq, Repr

/-- The scalar kind of a C type, if it is one this layer handles. An object of an
enumeration type is stored exactly like an `unsigned` (or an `int` when one of its
constants is negative), which is how the semantics reads and writes it. -/
def scalarKind? (ty : CTy) : Option ScalarKind :=
  match ty.unqual with
  | .int k => some (.int k)
  | .ptr _ => some .ptr
  | .enumTy _ isU => some (.int (if isU then .u32 else .i32))
  | .fnPtr _ _ _ => some .fn
  | _ => none

theorem isArray_of_scalar {ty sk} (h : scalarKind? ty = some sk) : ty.isArray = false := by
  cases hu : ty.unqual <;> simp_all [scalarKind?, CTy.isArray]

def ScalarKind.bytes : ScalarKind → Nat
  | .int k => k.bytes
  | .ptr | .fn => 8

/-- What a slot of kind `sk` contains after storing `v` into it. -/
def canonVal : ScalarKind → Val → Val
  | .int k, .int k' bv => .int k (BitVec.ofInt k.bits (if k'.signed then bv.toInt else (bv.toNat : Int)))
  | .ptr, v@(.ptr ..) => v
  | .ptr, _ => .null
  | .fn, .fnPtr s => .fnPtr s
  | .fn, _ => .null
  | _, v => v

/-- Values `writeVal` accepts for a slot of kind `sk`. -/
def Storable : ScalarKind → Val → Prop
  | .int _, .int _ _ => True
  | .ptr, .null => True
  | .ptr, .ptr .. => True
  | .ptr, .int _ bv => bv.toNat = 0
  | .fn, .null => True
  | .fn, .fnPtr _ => True
  | .fn, .int _ bv => bv.toNat = 0
  | _, _ => False

/-- Values that are stored unchanged. -/
def Canon : ScalarKind → Val → Prop
  | .int k, .int k' _ => k' = k
  | .ptr, .null => True
  | .ptr, .ptr .. => True
  | .fn, .null => True
  | .fn, .fnPtr _ => True
  | _, _ => False

theorem Canon.storable {sk : ScalarKind} {v : Val} (h : Canon sk v) : Storable sk v := by
  cases sk <;> cases v <;> simp_all [Canon, Storable]

theorem canonVal_of_canon {sk : ScalarKind} {v : Val} (h : Canon sk v) : canonVal sk v = v := by
  cases sk with
  | int k =>
    cases v with
    | int k' bv =>
      have hk : k' = k := h
      subst hk
      simp only [canonVal]
      by_cases hs : k'.signed <;> simp [hs, BitVec.ofInt_toInt]
    | _ => exact False.elim h
  | ptr => cases v <;> first | rfl | exact False.elim h
  | fn => cases v <;> first | rfl | exact False.elim h

theorem ScalarKind.bytes_pos (sk : ScalarKind) : 0 < sk.bytes := by
  cases sk with
  | int k => cases k <;> decide
  | ptr => decide
  | fn => decide

theorem ScalarKind.bytes_lt (sk : ScalarKind) : sk.bytes < ptrDiffLimit := by
  cases sk with
  | int k => cases k <;> decide
  | ptr => decide
  | fn => decide

theorem unqual_idemp : ∀ ty : CTy, ty.unqual.unqual = ty.unqual
  | .const_ t => by simp [CTy.unqual, unqual_idemp t]
  | .typedef _ t => by simp [CTy.unqual, unqual_idemp t]
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem unqual_isConst : ∀ ty : CTy, ty.unqual.isConst = false
  | .const_ t => by simp [CTy.unqual, unqual_isConst t]
  | .typedef _ t => by simp [CTy.unqual, unqual_isConst t]
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _
  | .anonStruct _ | .anonUnion _ | .enumTy _ _ | .fnPtr _ _ _ | .vaList | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem scalarKind?_unqual (ty : CTy) : scalarKind? ty.unqual = scalarKind? ty := by
  simp [scalarKind?, unqual_idemp]

theorem scalarKind?_stripConst (ty : CTy) : scalarKind? ty.stripConst = scalarKind? ty := by
  simp [scalarKind?]

theorem sizeofTy_stripConst (tags : TypeEnv) (ty : CTy) :
    sizeofTy tags ty.stripConst = sizeofTy tags ty := by
  rw [← sizeofTy_unqual, stripConst_unqual, sizeofTy_unqual]

theorem alignofTy_stripConst (tags : TypeEnv) (ty : CTy) :
    alignofTy tags ty.stripConst = alignofTy tags ty := by
  rw [← alignofTy_unqual, stripConst_unqual, alignofTy_unqual]

theorem sizeofTy_fnPtr (tags : TypeEnv) (r : CTy) (ps : List CTy) (v : Bool) :
    sizeofTy tags (.fnPtr r ps v) = 8 := by
  unfold sizeofTy sizeofAux; rfl

theorem alignofTy_fnPtr (tags : TypeEnv) (r : CTy) (ps : List CTy) (v : Bool) :
    alignofTy tags (.fnPtr r ps v) = 8 := by
  unfold alignofTy alignofAux; rfl

theorem sizeofTy_enum (tags : TypeEnv) (t : String) (u : Bool) :
    sizeofTy tags (.enumTy t u) = 4 := by
  unfold sizeofTy sizeofAux; rfl

theorem alignofTy_enum (tags : TypeEnv) (t : String) (u : Bool) :
    alignofTy tags (.enumTy t u) = 4 := by
  unfold alignofTy alignofAux; rfl

/-- An enumeration object is read as the integer kind that represents it. -/
theorem readVal_enumTy (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (t : String) (u : Bool) :
    readVal tags m b off (.enumTy t u) = readVal tags m b off (.int (if u then .u32 else .i32)) := by
  cases u <;> rfl

/-- An enumeration object is written as the integer kind that represents it. -/
theorem writeVal_enumTy (m : Mem) (b : BlockId) (off : Int64) (t : String) (u : Bool) (v : Val) :
    writeVal m b off (.enumTy t u) v = writeVal m b off (.int (if u then .u32 else .i32)) v := by
  cases u <;> rfl

theorem sizeofTy_scalar (tags : TypeEnv) {ty : CTy} {sk : ScalarKind}
    (h : scalarKind? ty = some sk) : sizeofTy tags ty = sk.bytes := by
  rw [← sizeofTy_unqual]
  unfold scalarKind? at h
  cases hu : ty.unqual <;> rw [hu] at h <;> simp at h
  · subst h; simp [ScalarKind.bytes]
  · subst h; simp [ScalarKind.bytes]
  · rename_i t u
    subst h
    cases u <;> simp [ScalarKind.bytes, sizeofTy_enum, IntKind.bytes, IntKind.bits]
  · subst h; simp [ScalarKind.bytes, sizeofTy_fnPtr]

theorem alignofTy_scalar (tags : TypeEnv) {ty : CTy} {sk : ScalarKind}
    (h : scalarKind? ty = some sk) : alignofTy tags ty = sk.bytes := by
  rw [← alignofTy_unqual]
  unfold scalarKind? at h
  cases hu : ty.unqual <;> rw [hu] at h <;> simp at h
  · subst h; simp [ScalarKind.bytes, IntKind.align]
  · subst h; simp [ScalarKind.bytes]
  · rename_i t u
    subst h
    cases u <;> simp [ScalarKind.bytes, alignofTy_enum, IntKind.bytes, IntKind.bits]
  · subst h; simp [ScalarKind.bytes, alignofTy_fnPtr]

theorem readVal_unqual (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64) (ty : CTy) :
    readVal tags m b off ty.unqual = readVal tags m b off ty := by
  simp only [readVal, unqual_idemp]

theorem writeVal_unqual {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
    (hnc : ty.isConst = false) :
    writeVal m b off ty.unqual v = writeVal m b off ty v := by
  unfold writeVal
  simp only [unqual_idemp, unqual_isConst, hnc]

theorem readVal_congr_blocks (tags : TypeEnv) {m1 m2 : Mem} {b : BlockId}
    (hb : m1.blocks b = m2.blocks b) (off : Int64) (ty : CTy) :
    readVal tags m1 b off ty = readVal tags m2 b off ty := by
  unfold readVal Mem.readBytes
  simp [hb]

/-! ## Write-then-read on the three base shapes -/

private theorem isAligned_writeBytes {blk : Block} {off : Int64} {al : Nat} (f : Nat → MemByte)
    (h : Mem.isAligned blk off al = true) :
    Mem.isAligned { blk with bytes := f } off al = true := by
  simpa [Mem.isAligned] using h

theorem readVal_writeVal_ptr (tags : TypeEnv) {m m' : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {el : CTy} {v : Val}
    (hb : m.blocks b = some blk) (hst : Storable .ptr v)
    (hwr : writeVal m b off (.ptr el) v = some m') :
    readVal tags m' b off (.ptr el) = some (canonVal .ptr v) := by
  unfold writeVal at hwr
  simp only [CTy.isConst, hb, CTy.unqual, bind, Option.bind, guard, Pure.pure] at hwr
  dsimp at hwr
  have hal : Mem.isAligned blk off 8 = true := by
    cases hg : Mem.isAligned blk off 8
    · simp [hg] at hwr
    · rfl
  simp only [hal, ↓reduceIte] at hwr
  have key : ∀ bs : List MemByte, bs.length = 8 → m.writeBytes b off bs = some m' →
      ∀ d, Mem.decodePtr bs = some d →
      readVal tags m' b off (.ptr el) =
        (match d with | .null => some .null | .ptr pb poff origin => some (.ptr pb poff origin) | .fnPtr _ => none) := by
    intro bs hlen hwb d hdec
    have hrd := readBytes_writeBytes_same hb hwb
    have hblk' := writeBytes_blocks_eq hb hwb
    unfold readVal
    simp only [CTy.unqual, hblk', isAligned_writeBytes _ hal, guard_true, bind, Option.bind]
    rw [← hlen, hrd]
    dsimp [pure]
    rw [hdec]
    cases d <;> rfl
  cases v with
  | null => exact key _ (by simp) hwr _ decodePtr_encodeNull
  | ptr pb poff origin => exact key _ (by simp [Mem.encodePtr]) hwr _ (decodePtr_encodePtr pb poff origin)
  | int k bv =>
    have h0 : bv.toNat = 0 := hst
    simp only [h0, beq_self_eq_true, ↓reduceIte] at hwr
    exact key _ (by simp) hwr _ decodePtr_encodeNull
  | undef | void | fnPtr _ | vaList _ => exact False.elim hst

theorem readVal_writeVal_fn (tags : TypeEnv) {m m' : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {r : CTy} {ps : List CTy} {va : Bool} {v : Val}
    (hb : m.blocks b = some blk) (hst : Storable .fn v)
    (hwr : writeVal m b off (.fnPtr r ps va) v = some m') :
    readVal tags m' b off (.fnPtr r ps va) = some (canonVal .fn v) := by
  unfold writeVal at hwr
  simp only [CTy.isConst, hb, CTy.unqual, bind, Option.bind, guard, Pure.pure] at hwr
  dsimp at hwr
  have hal : Mem.isAligned blk off 8 = true := by
    cases hg : Mem.isAligned blk off 8
    · simp [hg] at hwr
    · rfl
  simp only [hal, ↓reduceIte] at hwr
  have key : ∀ bs : List MemByte, bs.length = 8 → m.writeBytes b off bs = some m' →
      ∀ d, Mem.decodePtr bs = some d →
      readVal tags m' b off (.fnPtr r ps va) =
        (match d with | .null => some .null | .fnPtr s => some (.fnPtr s) | .ptr .. => none) := by
    intro bs hlen hwb d hdec
    have hrd := readBytes_writeBytes_same hb hwb
    have hblk' := writeBytes_blocks_eq hb hwb
    unfold readVal
    simp only [CTy.unqual, hblk', isAligned_writeBytes _ hal, guard_true, bind, Option.bind]
    rw [← hlen, hrd]
    dsimp [pure]
    rw [hdec]
    cases d <;> rfl
  cases v with
  | null => exact key _ (by simp) hwr _ decodePtr_encodeNull
  | fnPtr s => exact key _ (by simp) hwr _ (decodePtr_encodeFnPtr s)
  | int k bv =>
    have h0 : bv.toNat = 0 := hst
    simp only [h0, beq_self_eq_true, ↓reduceIte] at hwr
    exact key _ (by simp) hwr _ decodePtr_encodeNull
  | undef | void | ptr _ _ | vaList _ => exact False.elim hst

theorem readVal_writeVal_int (tags : TypeEnv) {m m' : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {k : IntKind} {v : Val}
    (hb : m.blocks b = some blk) (hst : Storable (.int k) v)
    (hwr : writeVal m b off (.int k) v = some m') :
    readVal tags m' b off (.int k) = some (canonVal (.int k) v) := by
  cases v with
  | int k' bv =>
    unfold writeVal at hwr
    simp only [CTy.isConst, hb, CTy.unqual, CTy.intKind?, valAsInt?, bind, Option.bind,
      guard, Pure.pure] at hwr
    dsimp at hwr
    have hal : Mem.isAligned blk off k.align = true := by
      cases hg : Mem.isAligned blk off k.align
      · simp [hg] at hwr
      · rfl
    simp only [hal, ↓reduceIte] at hwr
    have hrd := readBytes_writeBytes_same hb hwr
    have hblk' := writeBytes_blocks_eq hb hwr
    unfold readVal
    simp only [CTy.unqual, CTy.intKind?, hblk', isAligned_writeBytes _ hal, guard_true, bind,
      Option.bind]
    rw [← encodeInt_length k (BitVec.ofInt k.bits (if k'.signed then bv.toInt else (bv.toNat : Int))),
      hrd]
    dsimp [pure]
    rw [decodeInt_encodeInt]
    rfl
  | undef | void | ptr _ _ | null | fnPtr _ | vaList _ => exact False.elim hst

/-- Whatever is read from a scalar object is canonical for its type. -/
theorem readVal_canon {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hrd : readVal tags m b off ty = some v) : Canon sk v := by
  rw [← readVal_unqual] at hrd
  unfold scalarKind? at hsk
  cases hu : ty.unqual <;> rw [hu] at hsk hrd <;> simp at hsk
  · subst hsk
    simp only [readVal, CTy.intKind?, CTy.unqual, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hrd
    obtain ⟨_, rfl, _, _, _, _, _, _, _, _, rfl⟩ := hrd
    rfl
  · subst hsk
    simp only [readVal, CTy.unqual, bind, Option.bind_eq_some_iff] at hrd
    obtain ⟨_, _, _, _, _, _, d, _, hd⟩ := hrd
    cases d <;> simp [pure] at hd <;> subst hd <;> trivial
  · subst hsk
    simp only [readVal, CTy.intKind?, CTy.unqual, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hrd
    obtain ⟨_, rfl, _, _, _, _, _, _, _, _, rfl⟩ := hrd
    rfl
  · subst hsk
    simp only [readVal, CTy.unqual, bind, Option.bind_eq_some_iff] at hrd
    obtain ⟨_, _, _, _, _, _, d, _, hd⟩ := hrd
    cases d <;> simp [pure] at hd <;> subst hd <;> trivial

theorem Canon.ptr_cases {v : Val} (h : Canon .ptr v) : v = .null ∨ ∃ b o origin, v = .ptr b o origin := by
  cases v <;> first | exact .inl rfl | exact .inr ⟨_, _, _, rfl⟩ | exact False.elim h

theorem Canon.fn_cases {v : Val} (h : Canon .fn v) : v = .null ∨ ∃ s, v = .fnPtr s := by
  cases v <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact False.elim h

theorem Canon.int_cases {k : IntKind} {v : Val} (h : Canon (.int k) v) : ∃ bv, v = .int k bv := by
  cases v with
  | int k' bv => have hk : k' = k := h; subst hk; exact ⟨bv, rfl⟩
  | _ => exact False.elim h

end C99.Logic
