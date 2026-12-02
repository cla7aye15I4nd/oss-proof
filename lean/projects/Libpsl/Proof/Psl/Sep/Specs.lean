import Libpsl.Code.src.«psl.c»
import Libpsl.Safety
import Libpsl.Proof.Psl.Sep.Slice
import SepLogic.Tactic
import SepLogic.HeapArr
import SepLogic.Unit
import SepLogic.IntOps
import SepLogic.Members
import SepLogic.Buf
import SepLogic.ObjPtr
import SepLogic.Alloc
import SepLogic.Lit
import SepLogic.Global
import SepLogic.ArrOff
import SepLogic.Perm
import SepLogic.Run

/-!
# `psl.c` Separation-Logic Specifications & Linking Conditions (`Libpsl.PslSafety`)

Ported from `origin/dev:Libpsl.Code.src.Psl` onto `main`'s `SepLogic` and
`Libpsl.Code.src.«psl.c»`. Parameterized by `eBlk? : Option BlockId` via `NoGlobalAt eBlk? F`
on the `malloc`-reaching call chain so the single unified `psl_safety` proof applies both to:
- pure `Machine.Libc.ExtStep` (`eBlk? = none`, exact `modifies nothing`), and
- `Libpsl.External.RuntimeContracts` (`eBlk? = some view.errnoBlock`, where `malloc` NULL
  failure may write `errno = ENOMEM`).
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

abbrev strictC17 : PointerConfig := Libpsl.Spec.strictPointerConfig

def mkProg (tus : List TU) (gEnv : Env) (st : String → Env) : Prog :=
  { progOfTUs tus with globalEnv := gEnv, fnStatics := st }

/-- Frame condition excluding any global block at `eBlk` (vacuous when `eBlk? = none`). -/
def NoGlobalAt (eBlk? : Option BlockId) (F : PMem) : Prop :=
  match eBlk? with
  | none => True
  | some e => ∀ blk, F e = some blk → blk.kind ≠ .global

/-- An atom whose owned block(s) are never `.global` (true for all `.stack` / `.heap` atoms). -/
def NonGlobalAtom (A : HProp) : Prop :=
  ∀ h, A h → ∀ b blk, h b = some blk → blk.kind ≠ .global

theorem slot_nonGlobal {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {ty : CTy}
    {v : Option Val} (hk : kd ≠ .global) :
    NonGlobalAtom (slot tags kd b ty v) := by
  intro h hs b' blk hb
  simp only [slot] at hs
  obtain ⟨blk0, rfl, _, _, hkind, _, _⟩ := hs
  by_cases heq : b' = b
  · subst heq
    rw [PMem.single_self] at hb
    cases hb
    exact hkind ▸ hk
  · simp [PMem.single, heq] at hb

theorem arr_nonGlobal {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {el : CTy}
    {len : Nat} {vals : Nat → Option Val} (hk : kd ≠ .global) :
    NonGlobalAtom (arr tags kd b el len vals) := by
  intro h ha b' blk hb
  simp only [arr] at ha
  obtain ⟨blk0, rfl, _, _, hkind, _, _⟩ := ha
  by_cases heq : b' = b
  · subst heq
    rw [PMem.single_self] at hb
    cases hb
    exact hkind ▸ hk
  · simp [PMem.single, heq] at hb

/-- Structural predicate: every atom in a symbolic heap list owns only non-global blocks. -/
def AllNonGlobal : List HProp → Prop
  | [] => True
  | A :: rest => NonGlobalAtom A ∧ AllNonGlobal rest

theorem sepList_nonGlobal {atoms : List HProp} {h : PMem}
    (ha : AllNonGlobal atoms) (hl : sepList atoms h) :
    ∀ b blk, h b = some blk → blk.kind ≠ .global := by
  induction atoms generalizing h with
  | nil =>
    have rfl' : h = PMem.empty := hl
    subst rfl'
    intro b blk hb
    cases hb
  | cons A rest ih =>
    obtain ⟨h1, h2, _, rfl, hA, hrest⟩ := hl
    intro b blk hb
    rcases PMem.union_some.mp hb with hb1 | ⟨_, hb2⟩
    · exact ha.1 h1 hA b blk hb1
    · exact ih ha.2 hrest b blk hb2

theorem noGlobalAt_of_sepList {eBlk? : Option BlockId} {atoms : List HProp} {h F : PMem}
    (hl : sepList atoms h) (ha : AllNonGlobal atoms) (hF : NoGlobalAt eBlk? F) :
    NoGlobalAt eBlk? (PMem.union h F) := by
  cases eBlk? with
  | none => trivial
  | some e =>
    intro blk hb
    rcases PMem.union_some.mp hb with hb1 | ⟨_, hb2⟩
    · exact sepList_nonGlobal ha hl e blk hb1
    · exact hF blk hb2

/-- Discharge `AllNonGlobal rest` when `rest` consists of `.stack` / `.heap`
`slot` and `arr` atoms (or a slot with an explicit `skd ≠ .global` hypothesis in context). -/
macro "c_nonglob" : tactic =>
  `(tactic| (
    dsimp only [AllNonGlobal]
    repeat (any_goals apply And.intro)
    all_goals first
      | exact True.intro
      | (apply slot_nonGlobal; first | decide | assumption)
      | (apply arr_nonGlobal; first | decide | assumption)))

/-- `malloc(size_t)` parameterized by optional pinned global `errno` block. -/
def mallocSpecOpt (eBlk? : Option BlockId) : FnSpec where
  paramTys := [.typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  pre := mallocSpec.pre
  ro := fun _ _ F => NoGlobalAt eBlk? F
  post := mallocSpec.post

abbrev strP : CTy := .ptr (.const_ (.int .i8))
abbrev pslP : CTy := .ptr (.const_ (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))

/-! ## Specs -/

/-- What the functions that take a `psl_ctx_t *` need from the context it points to, as
a condition on the caller's frame (the context is only read). It is a parameter of the
specs until `is_public_suffix` is verified, which is where its definition comes from. -/
structure CtxInv where
  ok : BlockId → Int64 → PMem → Prop
  mono : ∀ {b : BlockId} {o : Int64} {F F' : PMem}, ok b o F → PMem.Sub F F' → ok b o F'
  /-- The block of the global `builtin_psl`, whose address stands for the built-in list. -/
  builtin : BlockId

/-- Logical variables of the functions below: where the context is, and the string. -/
structure PslG where
  pb : BlockId
  po : Int64
  b : BlockId
  o : Int
  n : Nat

/-- `is_public_suffix(psl, domain, type)`: `psl` points to a context, `domain` to a
string; both are only read, and the result is an `int`. -/
def isPublicSuffixSpec (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, .int .i32]
  retTy := .int .i32
  ghost := PslG
  pre := fun g args h => (∃ ty : BitVec 32,
      args = [.ptr g.pb g.po, .ptr g.b (Int64.ofInt g.o), .int .i32 ty]) ∧ sepList [] h
  ro := fun g _ F => I.ok g.pb g.po F ∧ PslCStr tags F g.b (.int .i8) g.o g.n ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `psl_unregistrable_domain(psl, domain)`: each argument may be null; otherwise `psl`
points to a context and `domain` to a string. The result is null or points into that
string. -/
def unregistrableDomainSpec (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP]
  retTy := strP
  ghost := PslG
  pre := fun g args h => (∃ pv dv : Val, args = [pv, dv] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧ (dv = .null ∨ dv = .ptr g.b (Int64.ofInt g.o))) ∧
    sepList [] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null →
    I.ok g.pb g.po F ∧ PslCStr tags F g.b (.int .i8) g.o g.n ∧ NoGlobalAt eBlk? F
  post := fun g _ rv h =>
    (rv = .null ∨ ∃ j : Nat, rv = .ptr g.b (Int64.ofInt (g.o + j)) ∧ j ≤ g.n) ∧ sepList [] h

/-- `psl_registrable_domain(psl, domain)`: the same contract as its sibling. Each argument
may be null; otherwise `psl` points to a context and `domain` to a string. The result is
null or points into that string. -/
def registrableDomainSpec (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec :=
  unregistrableDomainSpec I eBlk? tags

/-- A function that reads one string and returns an `int`: `s` points to a string of the
caller's frame. -/
def strPredSpec (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .int .i32
  ghost := StrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [] h
  ro := fun g _ F => PslCStr tags F g.b (.int .i8) g.o g.n
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `isspace_ascii(c)`: a `char` in, an `int` out; the result is zero for the NUL
character (a caller that skips white space cannot run past the end of a string). -/
def isspaceAsciiSpec : FnSpec where
  paramTys := [.const_ (.int .i8)]
  retTy := .int .i32
  ghost := BitVec 8
  pre := fun c args h => args = [.int .i8 c] ∧ sepList [] h
  post := fun c _ rv h => (∃ r : BitVec 32, rv = .int .i32 r ∧ (c = 0 → r = 0)) ∧ sepList [] h

/-- `str_is_ascii(s)`: `s` points to a string, which is only read. -/
def strIsAsciiSpec (tags : TypeEnv) : FnSpec := strPredSpec tags

/-- Logical variables of a pointer into a read-only byte buffer: the block, the byte
offset the pointer is at, and the number of readable bytes of the block. -/
structure BufG where
  b : BlockId
  o : Int
  len : Nat

/-- `mem_is_ascii(s, n)`: `s` points into a readable buffer with at least `n` bytes from
`s` on. -/
def memIsAsciiSpec (_tags : TypeEnv) : FnSpec where
  paramTys := [strP, .typedef "size_t" (.int .u64)]
  retTy := .int .i32
  ghost := BufG
  pre := fun g args h => (∃ n : BitVec 64, args = [.ptr g.b (Int64.ofInt g.o), .int .u64 n] ∧
      0 ≤ g.o ∧ g.o + n.toNat ≤ g.len) ∧ sepList [] h
  ro := fun g _ F => FSlice F g.b g.o g.len
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `hexval(c)`: an `unsigned` in; the result is `-1` or a hexadecimal digit value, and
it is `-1` when `c` is zero (so a caller that scans hexadecimal digits stops at the end
of a string). -/
def hexvalSpec : FnSpec where
  paramTys := [.int .u32]
  retTy := .int .i32
  ghost := BitVec 32
  pre := fun c args h => args = [.int .u32 c] ∧ sepList [] h
  post := fun c _ rv h => (∃ r : BitVec 32, rv = .int .i32 r ∧ -1 ≤ r.toInt ∧ r.toInt ≤ 15 ∧
      (c = 0 → r.toInt = -1)) ∧ sepList [] h

/-- `is_ip4(s)`: `s` points to a string, which is only read. -/
def isIp4Spec (tags : TypeEnv) : FnSpec := strPredSpec tags

/-- `is_ip6(s)`: `s` points to a string of any length, which is only read.

Upstream's `is_ip6` needs the string to be shorter than `INT_MAX` bytes: the group counter
`i` is an `int` incremented once per group, and the test `if (i == 7) return 0` was skipped
on the path that records a `::` at the eighth position (`brk = i; … continue;`), after
which `i` grew with the input until `i++` overflowed (C17 6.5p5).
The same omission makes a string of more than eight groups pass for an IP address; both are
reachable through `psl_is_cookie_domain_acceptable`.
`patches/libpsl.patch` adds the test on that path, so `i` is at most 7 at the top
of every iteration and the contract has no length condition. -/
def isIp6Spec (tags : TypeEnv) : FnSpec := strPredSpec tags

/-- `isip(hostname)`: `hostname` points to a string of any length, which is only read. -/
def isipSpec (tags : TypeEnv) : FnSpec := strPredSpec tags

/-- Logical variables of `memcpy` into an owned `char` array from a read-only buffer:
the array (its block, kind, capacity and contents), the offset the destination pointer is
at, the buffer (its block, the offset the source pointer is at, its length) and the number
of bytes. -/
structure MemcpyG where
  bd : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  od : Int
  bs : BlockId
  os : Int
  len : Nat
  n : BitVec 64

/-- `memcpy(dest, src, n)` for `dest` a pointer into an owned `char` array with room for
`n` bytes from `dest` on, and `src` a pointer into a readable buffer of the frame with `n`
bytes from `src` on: afterwards those `n` elements of the array are initialised and the
others are as before. (The two regions cannot overlap: one is owned, the other is in the
frame.)

The trusted libc model has a transition for `memcpy`; this spec has not been proven
against it yet, so a theorem that uses it takes its validity as a hypothesis. -/
def memcpySpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  ghost := MemcpyG
  pre := fun g args h =>
    (args = [.ptr g.bd (Int64.ofInt g.od), .ptr g.bs (Int64.ofInt g.os), .int .u64 g.n] ∧
      0 ≤ g.od ∧ g.od + g.n.toNat ≤ g.cap ∧ 0 ≤ g.os ∧ g.os + g.n.toNat ≤ g.len) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap g.vals] h
  ro := fun g _ F => FSlice F g.bs g.os g.len
  post := fun g _ rv h => ∃ vals' : Nat → Option Val,
    (rv = .ptr g.bd (Int64.ofInt g.od) ∧
      (∀ i : Nat, g.od ≤ i → (i : Int) < g.od + g.n.toNat →
        ∃ x : BitVec 8, vals' i = some (.int .i8 x)) ∧
      ∀ i : Nat, ((i : Int) < g.od ∨ g.od + g.n.toNat ≤ i) → vals' i = g.vals i) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap vals'] h

/-- `encode_digit(d)`: an `unsigned` in, a `char` out. -/
def encodeDigitSpec : FnSpec where
  paramTys := [.typedef "punycode_uint" (.int .u32)]
  retTy := .int .i8
  pre := fun _ args h => (∃ d : BitVec 32, args = [.int .u32 d]) ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 8, rv = .int .i8 r) ∧ sepList [] h

/-- `adapt(delta, numpoints, firsttime)`: `numpoints` is not zero (it is a divisor). -/
def adaptSpec : FnSpec where
  paramTys := [.typedef "punycode_uint" (.int .u32), .typedef "punycode_uint" (.int .u32), .int .i32]
  retTy := .typedef "punycode_uint" (.int .u32)
  pre := fun _ args h => (∃ delta numpoints : BitVec 32, ∃ firsttime : BitVec 32,
      args = [.int .u32 delta, .int .u32 numpoints, .int .i32 firsttime] ∧ numpoints.toNat ≠ 0) ∧
    sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .u32 r) ∧ sepList [] h

/-- Logical variables of `utf8_to_utf32`: the input buffer (its block, the offset `in` is
at, its length) and the output array (its block, kind, capacity and contents). -/
structure Utf8G where
  bi : BlockId
  oi : Int
  len : Nat
  bo : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val

/-- `utf8_to_utf32(in, inlen, out, outlen)`: `in` points into a readable buffer with at
least `inlen` bytes from `in` on, and `out` is the start of an owned array of
`punycode_uint` with room for `outlen` elements. The result is `-1` or the number of
elements written, which is at most the capacity; that many elements of the array are
initialised afterwards. -/
def utf8ToUtf32Spec (tags : TypeEnv) : FnSpec where
  paramTys := [strP, .typedef "size_t" (.int .u64),
    .ptr (.typedef "punycode_uint" (.int .u32)), .typedef "size_t" (.int .u64)]
  retTy := .typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))
  ghost := Utf8G
  pre := fun g args h => (∃ inlen outlen : BitVec 64,
      args = [.ptr g.bi (Int64.ofInt g.oi), .int .u64 inlen, .ptr g.bo 0, .int .u64 outlen] ∧
      0 ≤ g.oi ∧ g.oi + inlen.toNat ≤ g.len ∧ outlen.toNat ≤ g.cap) ∧
    sepList [arr tags g.kd g.bo (.int .u32) g.cap g.vals] h
  ro := fun g _ F => FSlice F g.bi g.oi g.len
  post := fun g _ rv h => ∃ vals' : Nat → Option Val,
    (∃ r : BitVec 64, rv = .int .i64 r ∧ r.toInt ≤ g.cap ∧
      ∀ j : Nat, (j : Int) < r.toInt → ∃ x : BitVec 32, vals' j = some (.int .u32 x)) ∧
    sepList [arr tags g.kd g.bo (.int .u32) g.cap vals'] h

/-- Logical variables of `memchr`: the buffer (its block, the offset the pointer is at, its
length) and the number of bytes to search. -/
structure MemchrG where
  b : BlockId
  o : Int
  len : Nat
  n : BitVec 64

/-- `memchr(s, c, n)` for `s` a pointer into a readable buffer of the frame with `n` bytes
from `s` on: the result is null or points to one of those `n` bytes.

The trusted libc model has a transition for `memchr`; this spec has not been proven
against it yet, so a theorem that uses it takes its validity as a hypothesis. -/
def memchrSpec (_tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ .void), .int .i32, .typedef "size_t" (.int .u64)]
  retTy := .ptr .void
  ghost := MemchrG
  pre := fun g args h => (∃ c : BitVec 32,
      args = [.ptr g.b (Int64.ofInt g.o), .int .i32 c, .int .u64 g.n] ∧
      0 ≤ g.o ∧ g.o + g.n.toNat ≤ g.len) ∧ sepList [] h
  ro := fun g _ F => FSlice F g.b g.o g.len
  post := fun g _ rv h =>
    (rv = .null ∨ ∃ j : Nat, rv = .ptr g.b (Int64.ofInt (g.o + j)) ∧ j < g.n.toNat) ∧ sepList [] h

/-- Logical variables of `lookup_suffix`: where the context is, and the buffer the label
lies in (its block, the offset `label` is at, its length). -/
structure LsG where
  pb : BlockId
  po : Int64
  b : BlockId
  o : Int
  len : Nat

/-- `lookup_suffix(psl, label, length, type)`: `psl` points to a context and `label` into a
readable buffer with at least `length` bytes from `label` on (it need not be terminated).
Both are only read. -/
def lookupSuffixSpec (I : CtxInv) (_tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, .typedef "size_t" (.int .u64), .int .i32]
  retTy := .int .i32
  ghost := LsG
  pre := fun g args h => (∃ (n : BitVec 64) (ty : BitVec 32),
      args = [.ptr g.pb g.po, .ptr g.b (Int64.ofInt g.o), .int .u64 n, .int .i32 ty] ∧
      0 ≤ g.o ∧ g.o + n.toNat ≤ g.len) ∧ sepList [] h
  ro := fun g _ F => I.ok g.pb g.po F ∧ FSlice F g.b g.o g.len
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

abbrev idnaP : CTy := .ptr (.typedef "psl_idna_t" (.ptr .void))

/-- `psl_idna_open()`: without a run-time IDNA library there is nothing to open; the result
is null. -/
def idnaOpenSpec : FnSpec where
  paramTys := []
  retTy := idnaP
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => rv = .null ∧ sepList [] h

/-- `psl_idna_close(idna)`: any pointer value in, nothing done. -/
def idnaCloseSpec : FnSpec where
  paramTys := [idnaP]
  retTy := .void
  pre := fun _ args h => (∃ v : Val, args = [v]) ∧ sepList [] h
  post := fun _ _ _ h => sepList [] h

/-- The first `n` elements of a `char` array are non-zero characters and element `n` is
zero: the array holds a string of length `n`. -/
def IsStr (vals : Nat → Option Val) (n : Nat) : Prop :=
  (∃ x : BitVec 8, vals n = some (.int .i8 x) ∧ x.toNat = 0) ∧
  ∀ j, j < n → ∃ x : BitVec 8, vals j = some (.int .i8 x) ∧ x.toNat ≠ 0

/-- Logical variables of `psl_idna_toASCII`: the input string, and the object `ascii`
points to (its block, kind and content). -/
structure ToAsciiG where
  b : BlockId
  o : Int
  n : Nat
  sb : BlockId
  skd : AllocKind
  sv : Option Val

/-- `psl_idna_toASCII(idna, utf8, ascii)`: `utf8` points to a string, which is only read,
and `ascii` to a `char *` object the caller owns. When the result is zero, that object
points to a new heap array that holds a string, and the caller owns the array too;
otherwise no array is handed over. -/
def idnaToASCIISpec (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [idnaP, strP, .ptr (.ptr (.int .i8))]
  retTy := .int .i32
  ghost := ToAsciiG
  pre := fun g args h => (∃ iv : Val, args = [iv, .ptr g.b (Int64.ofInt g.o), .ptr g.sb 0]) ∧
    g.skd ≠ .global ∧ sepList [slot tags g.skd g.sb (.ptr (.int .i8)) g.sv] h
  ro := fun g _ F => PslCStr tags F g.b (.int .i8) g.o g.n ∧ NoGlobalAt eBlk? F
  post := fun g _ rv h => ∃ r : BitVec 32, rv = .int .i32 r ∧
    ((r = 0 ∧ ∃ (hb : BlockId) (cap : Nat) (vals : Nat → Option Val) (n : Nat),
        n < cap ∧ IsStr vals n ∧
        sepList [slot tags g.skd g.sb (.ptr (.int .i8)) (some (.ptr hb 0)),
          arr tags .heap hb (.int .i8) cap vals] h) ∨
     (r ≠ 0 ∧ ∃ sv' : Option Val, sepList [slot tags g.skd g.sb (.ptr (.int .i8)) sv'] h))

/-- Logical variables of `strcpy` into an owned `char` array from a string of the frame. -/
structure StrcpyG where
  bd : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  bs : BlockId
  os : Int
  n : Nat

/-- `strcpy(dest, src)` for `dest` the start of an owned `char` array with room for the
string `src` points to and its terminator: afterwards the array holds that string, and
the elements after the terminator are as before. (The two cannot overlap: one is owned,
the other is in the frame.)

The trusted libc model has no `strcpy`; a theorem that uses this spec takes its validity
as a hypothesis. -/
def strcpySpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .i8), .ptr (.const_ (.int .i8))]
  retTy := .ptr (.int .i8)
  ghost := StrcpyG
  pre := fun g args h => (args = [.ptr g.bd 0, .ptr g.bs (Int64.ofInt g.os)] ∧ g.n < g.cap) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap g.vals] h
  ro := fun g _ F => FStr F g.bs g.os g.n
  post := fun g _ rv h => ∃ vals' : Nat → Option Val,
    (rv = .ptr g.bd 0 ∧ IsStr vals' g.n ∧ ∀ i, g.n < i → vals' i = g.vals i) ∧
    sepList [arr tags g.kd g.bd (.int .i8) g.cap vals'] h

/-- `psl_strdup(s)`: `s` points to a string, which is only read. The result is null, or
a new heap array that holds a string and now belongs to the caller. -/
def strdupSpec (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [strP]
  retTy := .ptr (.int .i8)
  ghost := StrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [] h
  ro := fun g _ F => PslCStr tags F g.b (.int .i8) g.o g.n ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h => (rv = .null ∧ sepList [] h) ∨
    ∃ (hb : BlockId) (cap : Nat) (vals : Nat → Option Val) (n : Nat),
      (rv = .ptr hb 0 ∧ n < cap ∧ IsStr vals n) ∧ sepList [arr tags .heap hb (.int .i8) cap vals] h

/-- Logical variables of `domain_to_punycode`: the domain string, and the output array
(its block, kind, capacity and contents). -/
structure PunyG where
  b : BlockId
  o : Int
  n : Nat
  bo : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val

/-- `domain_to_punycode(domain, out, outsize)`: `domain` points to a string, which is only
read, and `out` is the start of an owned `char` array with room for `outsize` characters.
When the result is zero the array holds a string.

The room check of the non-ASCII branch computes `outlen + labellen + 1 + 4` in `size_t`
before comparing it with `outsize`. The spec asks that this sum cannot wrap:
`outsize + strlen(domain) + 5 < 2^64`. Two objects of one address space cannot violate it
(their sizes add up to less than `2^64`), but the memory model lets every object be almost
`2^63` bytes long on its own, so the condition is stated. The one caller passes 128. -/
def domainToPunycodeSpec (tags : TypeEnv) : FnSpec where
  paramTys := [strP, .ptr (.int .i8), .typedef "size_t" (.int .u64)]
  retTy := .int .i32
  ghost := PunyG
  pre := fun g args h => (∃ outsize : BitVec 64,
      args = [.ptr g.b (Int64.ofInt g.o), .ptr g.bo 0, .int .u64 outsize] ∧
      outsize.toNat ≤ g.cap ∧ outsize.toNat + g.n + 5 < 18446744073709551616) ∧
    sepList [arr tags g.kd g.bo (.int .i8) g.cap g.vals] h
  ro := fun g _ F => PslCStr tags F g.b (.int .i8) g.o g.n
  post := fun g _ rv h => ∃ (r : BitVec 32) (vals' : Nat → Option Val),
    (rv = .int .i32 r ∧ (r = 0 → ∃ n', n' < g.cap ∧ IsStr vals' n')) ∧
    sepList [arr tags g.kd g.bo (.int .i8) g.cap vals'] h

abbrev sizeT : CTy := .typedef "size_t" (.int .u64)
abbrev pcUint : CTy := .typedef "punycode_uint" (.int .u32)

/-- Logical variables of `punycode_encode`: the input buffer (block and length), the object
`output_length` points to (block, kind, and the value it holds on entry), and the output
array (block, kind, capacity, contents, and the offset `output` is at). -/
structure EncG where
  bi : BlockId
  ilen : Nat
  sb : BlockId
  skd : AllocKind
  mo : BitVec 64
  bo : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  oo : Int

/-- `punycode_encode(input_length, input, output_length, output)`: `input` is the start of
a readable buffer of at least `input_length` code points, `output_length` points to a
`size_t` the caller owns that holds the room at `output`, and `output` points into an owned
`char` array with that much room. Afterwards `*output_length` is at most what it was, the
array is unchanged before `output`, and when the result is `punycode_success` (zero) the
`*output_length` characters from `output` on are initialised.

The spec asks for `input_length < 2^31`. The function is safe for every length that fits
the buffer, but showing that its counter `h` stays below `input_length` inside a pass over
the input needs the meaning of `h` (the number of code points below `n`); with the bound,
`h + 1` cannot wrap for the simpler reason that a pass adds at most `input_length` to it.
The one caller passes at most 255. -/
def punycodeEncodeSpec (tags : TypeEnv) : FnSpec where
  paramTys := [sizeT, .ptr (.const_ pcUint), .ptr sizeT, .ptr (.int .i8)]
  retTy := .enumTy "punycode_status"
  ghost := EncG
  pre := fun g args h => (∃ il : BitVec 64,
      args = [.int .u64 il, .ptr g.bi 0, .ptr g.sb 0, .ptr g.bo (Int64.ofInt g.oo)] ∧
      il.toNat ≤ g.ilen ∧ il.toNat < 2147483648 ∧ 0 ≤ g.oo ∧ g.oo + g.mo.toNat ≤ g.cap) ∧
    sepList [slot tags g.skd g.sb sizeT (some (.int .u64 g.mo)),
      arr tags g.kd g.bo (.int .i8) g.cap g.vals] h
  ro := fun g _ F => FArr tags F g.bi (.const_ pcUint) g.ilen
  post := fun g _ rv h => ∃ (r : BitVec 32) (ol : BitVec 64) (vals' : Nat → Option Val),
    (rv = .int .u32 r ∧ ol.toNat ≤ g.mo.toNat ∧
      (∀ i : Nat, (i : Int) < g.oo → vals' i = g.vals i) ∧
      (r = 0 → ∀ i : Nat, g.oo ≤ i → (i : Int) < g.oo + ol.toNat →
        ∃ x : BitVec 8, vals' i = some (.int .i8 x))) ∧
    sepList [slot tags g.skd g.sb sizeT (some (.int .u64 ol)),
      arr tags g.kd g.bo (.int .i8) g.cap vals'] h

/-- `psl_is_public_suffix(psl, domain)`: each argument may be null; otherwise `psl` points
to a context and `domain` to a string. -/
def publicSuffixSpec (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP]
  retTy := .int .i32
  ghost := PslG
  pre := fun g args h => (∃ pv dv : Val, args = [pv, dv] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧ (dv = .null ∨ dv = .ptr g.b (Int64.ofInt g.o))) ∧
    sepList [] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null →
    I.ok g.pb g.po F ∧ PslCStr tags F g.b (.int .i8) g.o g.n ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `psl_is_public_suffix2(psl, domain, type)`: as `psl_is_public_suffix`, with any `type`. -/
def publicSuffix2Spec (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, .int .i32]
  retTy := .int .i32
  ghost := PslG
  pre := fun g args h => (∃ (pv dv : Val) (ty : BitVec 32), args = [pv, dv, .int .i32 ty] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧ (dv = .null ∨ dv = .ptr g.b (Int64.ofInt g.o))) ∧
    sepList [] h
  ro := fun g args F => args.head? ≠ some .null → args[1]? ≠ some .null →
    I.ok g.pb g.po F ∧ PslCStr tags F g.b (.int .i8) g.o g.n ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-! ### The context object and the accessors -/

/-- `psl_entry_t`. -/
abbrev entryT : CTy := .typedef "psl_entry_t" (.anonStruct
  [("label_buf", .array (.int .i8) (some 128)), ("label", .ptr (.const_ (.int .i8))),
   ("length", .int .u16), ("nlabels", .int .u8), ("flags", .int .u8)])

/-- The comparison callback of a vector. -/
abbrev cmpT : CTy := .fnPtr (.int .i32) [.ptr (.const_ .void), .ptr (.const_ .void)]

/-- `psl_vector_t`. -/
abbrev vectorT : CTy := .typedef "psl_vector_t" (.anonStruct
  [("cmp", cmpT), ("entry", .ptr (.ptr entryT)), ("max", .int .i32), ("cur", .int .i32)])

/-- The scalar members of `struct psl_ctx_st` before its bit-field. -/
def ctxL : SLayout where
  size := 40
  align := 8
  cells := [("suffixes", 0, .ptr vectorT), ("dafsa", 8, .ptr (.int .u8)), ("dafsa_size", 16, sizeT),
    ("nsuffixes", 24, .int .i32), ("nexceptions", 28, .int .i32), ("nwildcards", 32, .int .i32)]

/-- What the counting accessors need from the invariant of a context: the pointer is to
the start of an object, and the object is the built-in one or a readable `struct
psl_ctx_st` whose `dafsa` pointer and three counters are initialised. -/
structure CtxReads (I : CtxInv) (tags : TypeEnv) : Prop where
  read : ∀ pb po F, I.ok pb po F → po = 0 ∧
    (pb = I.builtin ∨ ∃ vals : String → Option Val, FObj tags F pb ctxL vals ∧
      (∃ dv, vals "dafsa" = some dv ∧ Canon .ptr dv) ∧
      (∃ x : BitVec 32, vals "nsuffixes" = some (.int .i32 x)) ∧
      (∃ x : BitVec 32, vals "nexceptions" = some (.int .i32 x)) ∧
      (∃ x : BitVec 32, vals "nwildcards" = some (.int .i32 x)))

/-- `psl_builtin()`: the address of the built-in context. -/
def builtinSpec (I : CtxInv) : FnSpec where
  paramTys := []
  retTy := pslP
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => rv = .ptr I.builtin 0 ∧ sepList [] h

/-- `psl_suffix_count(psl)` and its two siblings: `psl` is null or points to a context. -/
def countSpec (I : CtxInv) : FnSpec where
  paramTys := [pslP]
  retTy := .int .i32
  ghost := BlockId × Int64
  pre := fun g args h => (args = [.null] ∨ args = [.ptr g.1 g.2]) ∧ sepList [] h
  ro := fun g args F => args ≠ [.null] → I.ok g.1 g.2 F
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

abbrev timeT : CTy := .typedef "time_t" (.typedef "__time_t" (.int .i64))

/-- `psl_builtin_file_time()`: reads a global. -/
def fileTimeSpec : FnSpec where
  paramTys := []
  retTy := timeT
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 64, rv = .int .i64 r) ∧ sepList [] h

/-- An accessor that returns the address of a global string (`psl_builtin_sha1sum`,
`psl_builtin_filename`, `psl_dist_filename`) or of a string literal (`psl_get_version`). -/
def strAccessorSpec : FnSpec where
  paramTys := []
  retTy := strP
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ b, rv = .ptr b 0) ∧ sepList [] h

/-- `psl_free_string(str)`: `str` is null or a heap block the caller owns; it is freed. -/
def freeStringSpec : FnSpec where
  paramTys := [.ptr (.int .i8)]
  retTy := .void
  pre := fun _ args h =>
    (args = [.null] ∧ sepList [] h) ∨ ∃ b sz, args = [.ptr b 0] ∧ sepList [heapBlock b sz] h
  post := fun _ _ _ h => sepList [] h

/-- Logical variables of `strcmp`: the two strings. -/
structure StrCmpG where
  b1 : BlockId
  o1 : Int
  n1 : Nat
  b2 : BlockId
  o2 : Int
  n2 : Nat

/-- `strcmp(s1, s2)`: both point to strings of the frame, which are only read.

The trusted libc model has no `strcmp`; a theorem that uses this spec takes its validity as
a hypothesis. -/
def strcmpSpec : FnSpec where
  paramTys := [strP, strP]
  retTy := .int .i32
  ghost := StrCmpG
  pre := fun g args h =>
    args = [.ptr g.b1 (Int64.ofInt g.o1), .ptr g.b2 (Int64.ofInt g.o2)] ∧ sepList [] h
  ro := fun g _ F => FStr F g.b1 g.o1 g.n1 ∧ FStr F g.b2 g.o2 g.n2
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Logical variables of `psl_is_cookie_domain_acceptable`: the context and the two
strings. -/
structure CookieG where
  pb : BlockId
  po : Int64
  bh : BlockId
  oh : Int
  nh : Nat
  bc : BlockId
  oc : Int
  nc : Nat

/-- `psl_is_cookie_domain_acceptable(psl, hostname, cookie_domain)`: each argument may be
null; otherwise `psl` points to a context and the other two to strings. Everything is only
read. -/
def cookieSpec (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : FnSpec where
  paramTys := [pslP, strP, strP]
  retTy := .int .i32
  ghost := CookieG
  pre := fun g args h => (∃ pv hv cv : Val, args = [pv, hv, cv] ∧
      (pv = .null ∨ pv = .ptr g.pb g.po) ∧ (hv = .null ∨ hv = .ptr g.bh (Int64.ofInt g.oh)) ∧
      (cv = .null ∨ cv = .ptr g.bc (Int64.ofInt g.oc))) ∧ sepList [] h
  ro := fun g args F => args[0]? ≠ some .null → args[1]? ≠ some .null → args[2]? ≠ some .null →
    I.ok g.pb g.po F ∧ PslCStr tags F g.bh (.int .i8) g.oh g.nh ∧ PslCStr tags F g.bc (.int .i8) g.oc g.nc ∧ NoGlobalAt eBlk? F
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h


/-- The functions specified so far, with the libc functions they call. -/
def specs (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : List (String × FnSpec) := [
  ("strlen", strlenSpec),
  ("strchr", strchrSpec),
  ("memcpy", memcpySpec tags),
  ("memchr", memchrSpec tags),
  ("free", freeSpec),
  ("malloc", mallocSpecOpt eBlk?),
  ("strcpy", strcpySpec tags),
  ("strcmp", strcmpSpec),
  ("punycode_encode", punycodeEncodeSpec tags),
  ("domain_to_punycode", domainToPunycodeSpec tags),
  ("psl_strdup", strdupSpec eBlk? tags),
  ("lookup_suffix", lookupSuffixSpec I tags),
  ("is_public_suffix", isPublicSuffixSpec I eBlk? tags),
  ("psl_idna_toASCII", idnaToASCIISpec eBlk? tags),
  ("psl_idna_open", idnaOpenSpec),
  ("psl_idna_close", idnaCloseSpec),
  ("psl_is_public_suffix", publicSuffixSpec I eBlk? tags),
  ("psl_is_public_suffix2", publicSuffix2Spec I eBlk? tags),
  ("psl_builtin", builtinSpec I),
  ("psl_suffix_count", countSpec I),
  ("psl_suffix_exception_count", countSpec I),
  ("psl_suffix_wildcard_count", countSpec I),
  ("psl_builtin_file_time", fileTimeSpec),
  ("psl_builtin_sha1sum", strAccessorSpec),
  ("psl_builtin_filename", strAccessorSpec),
  ("psl_dist_filename", strAccessorSpec),
  ("psl_get_version", strAccessorSpec),
  ("psl_free_string", freeStringSpec),
  ("psl_is_cookie_domain_acceptable", cookieSpec I eBlk? tags),
  ("psl_unregistrable_domain", unregistrableDomainSpec I eBlk? tags),
  ("psl_registrable_domain", registrableDomainSpec I eBlk? tags),
  ("isspace_ascii", isspaceAsciiSpec),
  ("str_is_ascii", strIsAsciiSpec tags),
  ("mem_is_ascii", memIsAsciiSpec tags),
  ("hexval", hexvalSpec),
  ("is_ip4", isIp4Spec tags),
  ("is_ip6", isIp6Spec tags),
  ("isip", isipSpec tags),
  ("encode_digit", encodeDigitSpec),
  ("adapt", adaptSpec),
  ("utf8_to_utf32", utf8ToUtf32Spec tags)
]

/-- The spec table. -/
def Γ (I : CtxInv) (eBlk? : Option BlockId) (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs I eBlk? tags)

/-- Functions of the table whose bodies are not verified yet. -/
def unproven : List String := ["lookup_suffix"]

/-- The Punycode parameters of `psl.c` that `adapt` uses, constants of an unnamed `enum`,
with the values the file gives them. -/
def punycodeConsts : List (String × Int) :=
  [("base", 36), ("tmin", 1), ("tmax", 26), ("skew", 38), ("damp", 700)]

/-- In `prog`, inside function `f`, the Punycode parameters denote their values: they are
enumeration constants and no variable hides them. For the program that consists of
`psl.c` this is computed from the translation (`linked_mkProg`): the type environment
keeps the constants of an `enum` that has neither a tag nor a typedef name. -/
structure PunycodeConsts (prog : Prog) (f : String) : Prop where
  value : ∀ x v, (x, v) ∈ punycodeConsts → enumConst? prog.tags x = some v
  unbound : ∀ x, x ∈ punycodeConsts.map (·.1) →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none

/-- The enumeration constants `punycode_encode` uses: the Punycode parameters and the
status codes. -/
def encodeConsts : List (String × Int) :=
  [("base", 36), ("tmin", 1), ("tmax", 26), ("initial_bias", 72), ("initial_n", 128),
   ("delimiter", 45), ("punycode_success", 0), ("punycode_big_output", 2), ("punycode_overflow", 3)]

/-- In `prog`, inside function `f`, the constants of `l` denote their values: they are
enumeration constants and no variable hides them. -/
structure EnumConsts (prog : Prog) (f : String) (l : List (String × Int)) : Prop where
  value : ∀ x v, (x, v) ∈ l → enumConst? prog.tags x = some v
  unbound : ∀ x, x ∈ l.map (·.1) → (prog.fnStatics f ++ prog.globalEnv).lookup x = none

/-- The type of the global `maxint`. -/
abbrev maxintTy : CTy := .const_ pcUint

/-- The type of the global `builtin_psl`. -/
abbrev builtinTy : CTy := .const_ (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))

/-- The functions that mention `builtin_psl`. -/
def builtinUsers : List String :=
  ["psl_builtin", "psl_suffix_count", "psl_suffix_exception_count", "psl_suffix_wildcard_count"]

/-- What program initialisation establishes about the globals of the file that the verified
functions use. None of them is written by any function of the file (they are `static`, so
by no other function either): each is bound in the functions that mention it and, when its
content is read, lives in the persistent part of the frame.

* `maxint`, a `const punycode_uint` holding `-1`, read by `punycode_encode`;
* `builtin_psl`, whose address is `I.builtin` (its content is never read);
* the counters `_psl_nsuffixes`, `_psl_nexceptions`, `_psl_nwildcards` and the time stamp
  `_psl_file_time`, each holding some value;
* the strings `_psl_sha1_checksum`, `_psl_filename`, `_psl_dist_filename`, of which only
  the address is taken. -/
structure Globals (prog : Prog) (G : PMem) (I : CtxInv) : Prop where
  maxint : ∃ b,
    (prog.fnStatics "punycode_encode" ++ prog.globalEnv).lookup "maxint" = some (b, maxintTy) ∧
    FVal prog.tags G b maxintTy (.int .u32 (BitVec.ofInt 32 (-1)))
  builtin : ∀ f, f ∈ builtinUsers →
    (prog.fnStatics f ++ prog.globalEnv).lookup "builtin_psl" = some (I.builtin, builtinTy)
  nsuffixes : ∃ (b : BlockId) (x : BitVec 32),
    (prog.fnStatics "psl_suffix_count" ++ prog.globalEnv).lookup "_psl_nsuffixes" =
      some (b, .int .i32) ∧ FVal prog.tags G b (.int .i32) (.int .i32 x)
  nexceptions : ∃ (b : BlockId) (x : BitVec 32),
    (prog.fnStatics "psl_suffix_exception_count" ++ prog.globalEnv).lookup "_psl_nexceptions" =
      some (b, .int .i32) ∧ FVal prog.tags G b (.int .i32) (.int .i32 x)
  nwildcards : ∃ (b : BlockId) (x : BitVec 32),
    (prog.fnStatics "psl_suffix_wildcard_count" ++ prog.globalEnv).lookup "_psl_nwildcards" =
      some (b, .int .i32) ∧ FVal prog.tags G b (.int .i32) (.int .i32 x)
  file_time : ∃ (b : BlockId) (x : BitVec 64),
    (prog.fnStatics "psl_builtin_file_time" ++ prog.globalEnv).lookup "_psl_file_time" =
      some (b, timeT) ∧ FVal prog.tags G b timeT (.int .i64 x)
  sha1 : ∃ b, (prog.fnStatics "psl_builtin_sha1sum" ++ prog.globalEnv).lookup "_psl_sha1_checksum" =
    some (b, .array (.const_ (.int .i8)) (some 41))
  filename : ∃ b, (prog.fnStatics "psl_builtin_filename" ++ prog.globalEnv).lookup "_psl_filename" =
    some (b, .array (.const_ (.int .i8)) (some 23))
  dist_filename : ∃ b,
    (prog.fnStatics "psl_dist_filename" ++ prog.globalEnv).lookup "_psl_dist_filename" =
      some (b, .array (.const_ (.int .i8)) (some 1))

/-- The functions of the file verified here that call other functions. -/
def callers : List String :=
  ["psl_unregistrable_domain", "psl_registrable_domain", "is_ip6", "isip", "is_public_suffix",
   "psl_is_public_suffix", "psl_is_public_suffix2", "psl_strdup", "psl_idna_toASCII",
   "punycode_encode", "domain_to_punycode", "psl_free_string",
   "psl_is_cookie_domain_acceptable"]

/-- The functions they call. -/
def callees : List String :=
  ["strlen", "strchr", "memcpy", "is_public_suffix", "hexval", "is_ip4", "is_ip6", "memchr", "free",
   "lookup_suffix", "str_is_ascii", "psl_idna_open", "psl_idna_toASCII", "psl_idna_close",
   "malloc", "strcpy", "psl_strdup", "domain_to_punycode", "encode_digit", "adapt",
   "utf8_to_utf32", "mem_is_ascii", "punycode_encode", "strcmp", "isip",
   "psl_unregistrable_domain"]

/-- `prog` links the file, as far as the verified functions are concerned: their bodies
are the translated ones, the functions they call have the prototypes of the file, those
names denote functions (they are neither enumeration constants nor variables), and the
Punycode parameters denote their values. -/
structure Linked (prog : Prog) : Prop where
  psl_unregistrable_domain :
    prog.fns "psl_unregistrable_domain" = some pslTU_fn_psl_unregistrable_domain
  psl_registrable_domain :
    prog.fns "psl_registrable_domain" = some pslTU_fn_psl_registrable_domain
  isspace_ascii : prog.fns "isspace_ascii" = some pslTU_fn_isspace_ascii
  str_is_ascii : prog.fns "str_is_ascii" = some pslTU_fn_str_is_ascii
  mem_is_ascii : prog.fns "mem_is_ascii" = some pslTU_fn_mem_is_ascii
  hexval : prog.fns "hexval" = some pslTU_fn_hexval
  is_ip4 : prog.fns "is_ip4" = some pslTU_fn_is_ip4
  is_ip6 : prog.fns "is_ip6" = some pslTU_fn_is_ip6
  isip : prog.fns "isip" = some pslTU_fn_isip
  encode_digit : prog.fns "encode_digit" = some pslTU_fn_encode_digit
  adapt : prog.fns "adapt" = some pslTU_fn_adapt
  utf8_to_utf32 : prog.fns "utf8_to_utf32" = some pslTU_fn_utf8_to_utf32
  punycode : PunycodeConsts prog "adapt"
  is_public_suffix : prog.fns "is_public_suffix" = some pslTU_fn_is_public_suffix
  psl_idna_open : prog.fns "psl_idna_open" = some pslTU_fn_psl_idna_open
  psl_idna_close : prog.fns "psl_idna_close" = some pslTU_fn_psl_idna_close
  psl_is_public_suffix : prog.fns "psl_is_public_suffix" = some pslTU_fn_psl_is_public_suffix
  psl_is_public_suffix2 : prog.fns "psl_is_public_suffix2" = some pslTU_fn_psl_is_public_suffix2
  psl_strdup : prog.fns "psl_strdup" = some pslTU_fn_psl_strdup
  psl_idna_toASCII : prog.fns "psl_idna_toASCII" = some pslTU_fn_psl_idna_toASCII
  punycode_encode : prog.fns "punycode_encode" = some pslTU_fn_punycode_encode
  domain_to_punycode : prog.fns "domain_to_punycode" = some pslTU_fn_domain_to_punycode
  encode_consts : EnumConsts prog "punycode_encode" encodeConsts
  proto_encode_digit : prog.fnProtos "encode_digit" = some (.int .i8, [pcUint], false)
  proto_adapt : prog.fnProtos "adapt" = some (pcUint, [pcUint, pcUint, .int .i32], false)
  proto_utf8_to_utf32 : prog.fnProtos "utf8_to_utf32" =
    some (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64)),
      [strP, sizeT, .ptr pcUint, sizeT], false)
  proto_mem_is_ascii : prog.fnProtos "mem_is_ascii" = some (.int .i32, [strP, sizeT], false)
  proto_punycode_encode : prog.fnProtos "punycode_encode" =
    some (.enumTy "punycode_status", [sizeT, .ptr (.const_ pcUint), .ptr sizeT, .ptr (.int .i8)],
      false)
  psl_builtin : prog.fns "psl_builtin" = some pslTU_fn_psl_builtin
  psl_suffix_count : prog.fns "psl_suffix_count" = some pslTU_fn_psl_suffix_count
  psl_suffix_exception_count :
    prog.fns "psl_suffix_exception_count" = some pslTU_fn_psl_suffix_exception_count
  psl_suffix_wildcard_count :
    prog.fns "psl_suffix_wildcard_count" = some pslTU_fn_psl_suffix_wildcard_count
  psl_builtin_file_time : prog.fns "psl_builtin_file_time" = some pslTU_fn_psl_builtin_file_time
  psl_builtin_sha1sum : prog.fns "psl_builtin_sha1sum" = some pslTU_fn_psl_builtin_sha1sum
  psl_builtin_filename : prog.fns "psl_builtin_filename" = some pslTU_fn_psl_builtin_filename
  psl_dist_filename : prog.fns "psl_dist_filename" = some pslTU_fn_psl_dist_filename
  psl_get_version : prog.fns "psl_get_version" = some pslTU_fn_psl_get_version
  psl_free_string : prog.fns "psl_free_string" = some pslTU_fn_psl_free_string
  ctx_layout : HasLayout prog.tags (.structTy "psl_ctx_st") ctxL
  psl_is_cookie_domain_acceptable :
    prog.fns "psl_is_cookie_domain_acceptable" = some pslTU_fn_psl_is_cookie_domain_acceptable
  proto_strcmp : prog.fnProtos "strcmp" = some (.int .i32, [strP, strP], false)
  proto_isip : prog.fnProtos "isip" = some (.int .i32, [strP], false)
  proto_psl_unregistrable_domain :
    prog.fnProtos "psl_unregistrable_domain" = some (strP, [pslP, strP], false)
  proto_malloc : prog.fnProtos "malloc" = some (.ptr .void, [.typedef "size_t" (.int .u64)], false)
  proto_strcpy : prog.fnProtos "strcpy" =
    some (.ptr (.int .i8), [.ptr (.int .i8), .ptr (.const_ (.int .i8))], false)
  proto_psl_strdup : prog.fnProtos "psl_strdup" = some (.ptr (.int .i8), [strP], false)
  proto_domain_to_punycode : prog.fnProtos "domain_to_punycode" =
    some (.int .i32, [strP, .ptr (.int .i8), .typedef "size_t" (.int .u64)], false)
  proto_memchr : prog.fnProtos "memchr" =
    some (.ptr .void, [.ptr (.const_ .void), .int .i32, .typedef "size_t" (.int .u64)], false)
  proto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false)
  proto_lookup_suffix : prog.fnProtos "lookup_suffix" =
    some (.int .i32, [pslP, strP, .typedef "size_t" (.int .u64), .int .i32], false)
  proto_str_is_ascii : prog.fnProtos "str_is_ascii" = some (.int .i32, [strP], false)
  proto_psl_idna_open : prog.fnProtos "psl_idna_open" = some (idnaP, [], false)
  proto_psl_idna_close : prog.fnProtos "psl_idna_close" = some (.void, [idnaP], false)
  proto_psl_idna_toASCII : prog.fnProtos "psl_idna_toASCII" =
    some (.int .i32, [idnaP, strP, .ptr (.ptr (.int .i8))], false)
  proto_strlen : prog.fnProtos "strlen" = some (.int .u64, [strP], false)
  proto_strchr : prog.fnProtos "strchr" = some (.ptr (.int .i8), [strP, .int .i32], false)
  proto_is_public_suffix :
    prog.fnProtos "is_public_suffix" = some (.int .i32, [pslP, strP, .int .i32], false)
  proto_hexval : prog.fnProtos "hexval" = some (.int .i32, [.int .u32], false)
  proto_is_ip4 : prog.fnProtos "is_ip4" = some (.int .i32, [strP], false)
  proto_is_ip6 : prog.fnProtos "is_ip6" = some (.int .i32, [strP], false)
  proto_memcpy : prog.fnProtos "memcpy" =
    some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .typedef "size_t" (.int .u64)], false)
  no_enum : ∀ x, x ∈ callees → enumConst? prog.tags x = none
  unbound : ∀ f x, f ∈ callers → x ∈ callees →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none

/-- The backwards scan: where `p` points, inside the string, and the label count. -/
structure ScanV (o : Int) (sn : Nat) where
  op : Int
  nl : BitVec 32
  hop : o ≤ op ∧ op ≤ o + sn
  hnl : 0 ≤ nl.toInt ∧ nl.toInt ≤ 8

/-- After the scan, and at the head of the second loop: where `domain` points, inside
the string. `p` and `nlabels` are no longer used. -/
structure DomV (o : Int) (sn : Nat) where
  od : Int
  vp : Option Val
  nl : BitVec 32
  hod : o ≤ od ∧ od ≤ o + sn

/-- After the scan of `psl_registrable_domain`, and at the head of its second loop: where
`domain` points, inside the string, and what `regdom` holds (null, or a pointer into the
string). `p` and `nlabels` are no longer read. -/
structure RegV (b : BlockId) (o : Int) (sn : Nat) where
  od : Int
  vp : Option Val
  nl : BitVec 32
  rd : Val
  hod : o ≤ od ∧ od ≤ o + sn
  hrd : rd = .null ∨ ∃ j : Nat, rd = .ptr b (Int64.ofInt (o + j)) ∧ j ≤ sn


end Libpsl.PslSafety
