import C99.Spec

/-!
# libpsl public contract vocabulary

The context predicate below describes the memory reachable from a live, dynamically loaded
`psl_ctx_t`. The built-in context is handled explicitly at each API boundary because it is a
read-only global rather than a heap allocation. This predicate is about caller-provided memory;
it does not assume any behavior of libpsl functions.
-/

namespace Libpsl.Contract

open C99 Machine C99.Sem C99.Spec

/-- Per-program state: the built-in context identity and the live FILE-token relation. -/
structure ApiView where
  builtin : BlockSet
  openStreams : Mem → BlockId → Prop
  errnoBlock : BlockId

def builtinContext (view : ApiView) (p : Val) : Prop :=
  ∃ b, p = .ptr b 0 ∧ view.builtin b

def streamValid (view : ApiView) (m : Mem) (p : Val) : Prop :=
  ∃ b, p = .ptr b 0 ∧ view.openStreams m b

def entryTy : CTy := .typedef "psl_entry_t" (.anonStruct [
  ("label_buf", .array (.int .i8) (some 128)),
  ("label", .ptr (.const_ (.int .i8))),
  ("length", .int .u16),
  ("nlabels", .int .u8),
  ("flags", .int .u8)])

def entryPtrTy : CTy := .ptr entryTy

def vectorTy : CTy := .typedef "psl_vector_t" (.anonStruct [
  ("cmp", .fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void)]),
  ("entry", .ptr entryPtrTy),
  ("max", .int .i32),
  ("cur", .int .i32)])

def ctxTy : CTy := .typedef "psl_ctx_t" (.structTy "psl_ctx_st")

def field? (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) (name : String) : Option Val := do
  let .ptr b off := p | none
  let (foff, fty) ← fieldLayout? tags ty name
  Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty

def natField? (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) (name : String) : Option Nat := do
  match ← field? tags m p ty name with
  | .int k bv =>
    if !k.signed then some bv.toNat
    else if 0 ≤ bv.toInt then some bv.toInt.toNat else none
  | _ => none

def blockAtZero? : Val → Option BlockId
  | .ptr b off => if off == 0 then some b else none
  | _ => none

def heapObjectBounds (tags : TypeEnv) (m : Mem) (p : Val) (ty : CTy) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧
    Mem.inBounds blk 0 (sizeofTy tags ty) = true ∧
    Mem.isAligned blk 0 (alignofTy tags ty) = true

/-- A live suffix entry has readable fields and label bytes. The label may alias
any readable region; the library reads it but does not free it separately. -/
def entryReadable (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  heapObjectBounds tags m p entryTy ∧
  ∃ label len nlabels flags, field? tags m p entryTy "label" = some label ∧
    natField? tags m p entryTy "length" = some len ∧ Readable m label (len + 1) ∧
    field? tags m p entryTy "nlabels" = some nlabels ∧
    field? tags m p entryTy "flags" = some flags

def vectorSlot? (tags : TypeEnv) (m : Mem) (entries : Val) (i : Nat) : Option Val := do
  let .ptr b off := entries | none
  let stride := sizeofTy tags entryPtrTy
  Sem.readVal tags m b (Int64.ofInt (off.toInt + (i * stride : Nat))) entryPtrTy

/-- Live rule blocks are distinct from the vector, its pointer array, and one
another because `vector_free` releases each allocation separately. -/
def vectorReadable (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  heapObjectBounds tags m p vectorTy ∧
  ∃ cap count entries vb ab,
    p = .ptr vb 0 ∧ entries = .ptr ab 0 ∧ vb ≠ ab ∧
    field? tags m p vectorTy "cmp" = some (.fnPtr "suffix_compare_array") ∧
    natField? tags m p vectorTy "max" = some cap ∧
    natField? tags m p vectorTy "cur" = some count ∧
    count ≤ cap ∧ field? tags m p vectorTy "entry" = some entries ∧
    (∃ blk, m.blocks ab = some blk ∧ blk.kind = .heap ∧
      Mem.inBounds blk 0 (cap * sizeofTy tags entryPtrTy) = true ∧
      Mem.isAligned blk 0 (alignofTy tags entryPtrTy) = true) ∧
    ∀ i, i < count → ∃ rule, vectorSlot? tags m entries i = some rule ∧
      entryReadable tags m rule ∧
      blockAtZero? rule ≠ some vb ∧ blockAtZero? rule ≠ some ab ∧
      (∀ j, j < i → ∀ prev, vectorSlot? tags m entries j = some prev → prev ≠ rule)

def loadedContextValid (tags : TypeEnv) (m : Mem) (p : Val) : Prop :=
  heapObjectBounds tags m p ctxTy ∧
  ∃ cb, p = .ptr cb 0 ∧
  ∃ dafsa suffixes,
    field? tags m p ctxTy "dafsa" = some dafsa ∧
    field? tags m p ctxTy "suffixes" = some suffixes ∧
    (∃ n, natField? tags m p ctxTy "nsuffixes" = some n) ∧
    (∃ n, natField? tags m p ctxTy "nexceptions" = some n) ∧
    (∃ n, natField? tags m p ctxTy "nwildcards" = some n) ∧
    ((dafsa = .null ∧ (suffixes = .null ∨ vectorReadable tags m suffixes ∧
       ∀ v vb, suffixes = v ∧ blockAtZero? v = some vb → vb ≠ cb) ∧
       (∀ v entries eb, suffixes = v ∧
         field? tags m v vectorTy "entry" = some entries ∧ blockAtZero? entries = some eb → eb ≠ cb) ∧
       (∀ v entries count i rule rb, suffixes = v ∧
         natField? tags m v vectorTy "cur" = some count ∧
         field? tags m v vectorTy "entry" = some entries ∧ i < count ∧
         vectorSlot? tags m entries i = some rule ∧ blockAtZero? rule = some rb → rb ≠ cb)) ∨
      (suffixes = .null ∧ dafsa ≠ .null ∧ ∃ n,
        natField? tags m p ctxTy "dafsa_size" = some n ∧
        (∃ b blk, dafsa = .ptr b 0 ∧ b ≠ cb ∧ m.blocks b = some blk ∧ blk.kind = .heap) ∧
        Readable m dafsa n))

def contextValid (tags : TypeEnv) (view : ApiView) (m : Mem) (p : Val) : Prop :=
  builtinContext view p ∨ loadedContextValid tags m p

/-- Blocks released by `psl_free` for a loaded context. -/
def contextBlock (tags : TypeEnv) (m : Mem) (p : Val) (b : BlockId) : Prop :=
  p = .ptr b 0 ∨
  (∃ v, field? tags m p ctxTy "suffixes" = some v ∧ v = .ptr b 0) ∨
  (∃ v cap count entries, field? tags m p ctxTy "suffixes" = some v ∧
    natField? tags m v vectorTy "max" = some cap ∧
    natField? tags m v vectorTy "cur" = some count ∧
    field? tags m v vectorTy "entry" = some entries ∧ entries = .ptr b 0) ∨
  (∃ v count entries i rule, field? tags m p ctxTy "suffixes" = some v ∧
    natField? tags m v vectorTy "cur" = some count ∧
    field? tags m v vectorTy "entry" = some entries ∧ i < count ∧
    vectorSlot? tags m entries i = some rule ∧ rule = .ptr b 0) ∨
  (∃ data n, field? tags m p ctxTy "dafsa" = some data ∧
    natField? tags m p ctxTy "dafsa_size" = some n ∧ data = .ptr b 0)

def contextBlockSet (tags : TypeEnv) (m : Mem) (p : Val) : BlockSet :=
  fun b => contextBlock tags m p b ∧
    ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap

/-- Every heap block that `psl_free` owns for the pre-state context is released. -/
def contextFreed (tags : TypeEnv) (m m' : Mem) (p : Val) : Prop :=
  ∀ b, contextBlockSet tags m p b → m'.blocks b = none

/-- Only fresh blocks and the initialized errno cell are ambient effects of an API call. -/
def freshErrno (view : ApiView) (m : Mem) : BlockSet := fun b =>
  (m.blocks b).isNone ∨ b = view.errnoBlock

/-- An output argument may modify its existing writable block. -/
def ptrFreshErrno (view : ApiView) (m : Mem) (p : Val) : BlockSet := fun b =>
  freshErrno view m b ∨ (PtrBlock p = some b ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw)

def errnoOnly (view : ApiView) : BlockSet := fun b => b = view.errnoBlock

def ownedString (m : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b off blk, p = .ptr b off ∧ off = 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap

/-- A newly returned lowercased string: a NUL-terminated string at the base of
one live heap allocation, owned by the caller and releasable with
`psl_free_string`. -/
def ownedCString (m : Mem) (p : Val) : Prop :=
  ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧ CString m p

/-- A typed `char **` result cell contains a caller-owned C string. -/
def ownedCStringCell (tags : TypeEnv) (m : Mem) (cell : Val) : Prop :=
  ∃ b off p, cell = .ptr b off ∧
    Sem.readVal tags m b off (.ptr (.int .i8)) = some p ∧ ownedCString m p

/-- A non-null `psl_free_string` argument's allocated block is released on return. -/
def ownedStringFreed (m m' : Mem) (p : Val) : Prop :=
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap ∧ m'.blocks b = none

end Libpsl.Contract
