import Libpsl.Code.src.«lookup_string_in_fixed_set.c»
import Libpsl.Safety
import Libpsl.Proof.Psl.Sep.Slice
import SepLogic.Tactic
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
# `lookup_string_in_fixed_set.c` in Separation Logic (`Libpsl.LookupSafety`)

Ported directly from `origin/dev:Libpsl.Proofs.Lookup.Ownership` onto `main`'s `SepLogic`
and `Libpsl.Code.src.«lookup_string_in_fixed_set.c»`. Proves `lookup_safety` for all 10
functions of `lookup_string_in_fixed_set.c` under arbitrary `ext : ExtHandler`.
-/

namespace Libpsl.LookupSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Lookup Libpsl.PslSafety
open scoped SepLogic.Stepper

abbrev strictC17 : PointerConfig := Libpsl.Spec.strictPointerConfig

def mkProg (tus : List TU) (gEnv : Env) (st : String → Env) : Prog :=
  { progOfTUs tus with globalEnv := gEnv, fnStatics := st }

abbrev u8p : CTy := .ptr (.const_ (.int .u8))
abbrev i8p : CTy := .ptr (.const_ (.int .i8))
abbrev sizeT : CTy := .typedef "size_t" (.int .u64)

/-- A pointer `multibyte_start`: null, or into the key buffer at an offset in `[lo, hi]`. -/
def Mbs (bk : BlockId) (lo hi : Int) (v : Val) : Prop :=
  v = .null ∨ ∃ om : Int, v = .ptr bk (Int64.ofInt om) ∧ lo ≤ om ∧ om ≤ hi

/-! ## Specs -/

/-- `GetMultibyteLength(c)`: reads the read-only table; owns nothing. -/
def getMultibyteLengthSpec : FnSpec where
  paramTys := [.int .i8]
  retTy := .int .i32
  pre := fun _ args h => (∃ c : BitVec 8, args = [.int .i8 c]) ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Logical variables of `IsEOL`: the graph buffer and two offsets into it. -/
structure EolG where
  bg : BlockId
  glen : Nat
  oo : Int
  oe : Int

/-- `IsEOL(offset, end)`. -/
def isEOLSpec (tags : TypeEnv) : FnSpec where
  paramTys := [u8p, u8p]
  retTy := .int .i32
  ghost := EolG
  pre := fun g args h => args = [.ptr g.bg (Int64.ofInt g.oo), .ptr g.bg (Int64.ofInt g.oe)] ∧
    0 ≤ g.oo ∧ g.oo ≤ g.glen ∧ 0 ≤ g.oe ∧ g.oe ≤ g.glen ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Logical variables of `IsMatchUnchecked`: the key buffer, an offset into it, and the
value of `multibyte_start`. -/
structure KeyG where
  bk : BlockId
  lo : Int
  klen : Nat
  ok : Int
  vm : Val

/-- `IsMatchUnchecked(matcher, key, multibyte_start)`: `key` points to a readable byte. -/
def isMatchUncheckedSpec (_tags : TypeEnv) : FnSpec where
  paramTys := [.const_ (.int .u8), i8p, i8p]
  retTy := .int .i32
  ghost := KeyG
  pre := fun g args h => (∃ mt : BitVec 8, args = [.int .u8 mt, .ptr g.bk (Int64.ofInt g.ok), g.vm]) ∧
    g.lo ≤ g.ok ∧ g.ok < g.klen ∧ Mbs g.bk g.lo g.klen g.vm ∧ sepList [] h
  ro := fun g _ F => FSlice F g.bk g.lo g.klen
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Logical variables of `IsMatch` / `IsEndCharMatch`. -/
structure MatchG where
  bg : BlockId
  glen : Nat
  bk : BlockId
  lo : Int
  klen : Nat
  oo : Int
  oe : Int
  ok : Int
  vm : Val

/-- `IsMatch(offset, end, key, multibyte_start)` and `IsEndCharMatch`: a non-zero
result implies that `offset` was strictly before `end`. -/
def isMatchSpec (tags : TypeEnv) : FnSpec where
  paramTys := [u8p, u8p, i8p, i8p]
  retTy := .int .i32
  ghost := MatchG
  pre := fun g args h =>
    args = [.ptr g.bg (Int64.ofInt g.oo), .ptr g.bg (Int64.ofInt g.oe),
      .ptr g.bk (Int64.ofInt g.ok), g.vm] ∧
    0 ≤ g.oo ∧ g.oo ≤ g.glen ∧ 0 ≤ g.oe ∧ g.oe ≤ g.glen ∧
    g.lo ≤ g.ok ∧ g.ok < g.klen ∧ Mbs g.bk g.lo g.klen g.vm ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen ∧ FSlice F g.bk g.lo g.klen
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r ∧ (r.toNat = 0 ∨ g.oo < g.oe)) ∧
    sepList [] h

/-- Logical variables of `GetReturnValue`. -/
structure RetG where
  bg : BlockId
  glen : Nat
  oo : Int
  oe : Int
  vm : Val
  br : BlockId
  kr : AllocKind
  v0 : Option Val

/-- `GetReturnValue(offset, end, multibyte_start, return_value)`: borrows the `int`
object `return_value` points to, and initialises it when the result is non-zero. -/
def getReturnValueSpec (tags : TypeEnv) : FnSpec where
  paramTys := [u8p, u8p, i8p, .ptr (.int .i32)]
  retTy := .int .i32
  ghost := RetG
  pre := fun g args h =>
    args = [.ptr g.bg (Int64.ofInt g.oo), .ptr g.bg (Int64.ofInt g.oe), g.vm, .ptr g.br 0] ∧
    0 ≤ g.oo ∧ g.oo ≤ g.glen ∧ 0 ≤ g.oe ∧ g.oe ≤ g.glen ∧ Canon .ptr g.vm ∧
    sepList [slot tags g.kr g.br (.int .i32) g.v0] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen
  post := fun g _ rv h => ∃ (r : BitVec 32) (v' : Option Val), rv = .int .i32 r ∧
    (r.toNat = 0 ∨ ∃ x : BitVec 32, v' = some (.int .i32 x)) ∧
    sepList [slot tags g.kr g.br (.int .i32) v'] h

/-- Logical variables of `NextPos`: the two buffers, the three pointer objects it
updates, and their current contents. -/
structure NextG where
  bg : BlockId
  glen : Nat
  bk : BlockId
  lo : Int
  klen : Nat
  bp : BlockId
  kp : AllocKind
  bkk : BlockId
  kk : AllocKind
  bm : BlockId
  km : AllocKind
  op : Int
  ok : Int
  vm : Val

/-- `NextPos(pos, key, multibyte_start)`: both `*pos` and `*key` point to a readable
byte; afterwards `*pos` has advanced by one and `*key` by at most one. -/
def nextPosSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr u8p, .ptr i8p, .ptr i8p]
  retTy := .void
  ghost := NextG
  pre := fun g args h => args = [.ptr g.bp 0, .ptr g.bkk 0, .ptr g.bm 0] ∧
    0 ≤ g.op ∧ g.op < g.glen ∧ g.lo ≤ g.ok ∧ g.ok < g.klen ∧ Mbs g.bk g.lo g.ok g.vm ∧
    sepList [slot tags g.kp g.bp u8p (some (.ptr g.bg (Int64.ofInt g.op))),
      slot tags g.kk g.bkk i8p (some (.ptr g.bk (Int64.ofInt g.ok))),
      slot tags g.km g.bm i8p (some g.vm)] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen ∧ FSlice F g.bk g.lo g.klen
  post := fun g _ _ h => ∃ (ok' : Int) (vm' : Val), g.ok ≤ ok' ∧ ok' ≤ g.ok + 1 ∧
    Mbs g.bk g.lo g.ok vm' ∧
    sepList [slot tags g.kp g.bp u8p (some (.ptr g.bg (Int64.ofInt (g.op + 1)))),
      slot tags g.kk g.bkk i8p (some (.ptr g.bk (Int64.ofInt ok'))),
      slot tags g.km g.bm i8p (some vm')] h

/-- Logical variables of `GetNextOffset`. -/
structure OffG where
  bg : BlockId
  glen : Nat
  bp : BlockId
  kp : AllocKind
  bo : BlockId
  ko : AllocKind
  op : Int
  oo : Int
  oe : Int

/-- `GetNextOffset(pos, end, offset)`: `*pos` and `*offset` lie between the start of the
buffer and `end`, and still do afterwards. -/
def getNextOffsetSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr u8p, u8p, .ptr u8p]
  retTy := .int .i32
  ghost := OffG
  pre := fun g args h => args = [.ptr g.bp 0, .ptr g.bg (Int64.ofInt g.oe), .ptr g.bo 0] ∧
    0 ≤ g.op ∧ g.op ≤ g.oe ∧ 0 ≤ g.oo ∧ g.oo ≤ g.oe ∧ g.oe ≤ g.glen ∧
    sepList [slot tags g.kp g.bp u8p (some (.ptr g.bg (Int64.ofInt g.op))),
      slot tags g.ko g.bo u8p (some (.ptr g.bg (Int64.ofInt g.oo)))] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen
  post := fun g _ rv h => ∃ (r : BitVec 32) (op' oo' : Int), rv = .int .i32 r ∧
    g.op ≤ op' ∧ op' ≤ g.oe ∧ g.oo ≤ oo' ∧ oo' ≤ g.oe ∧
    sepList [slot tags g.kp g.bp u8p (some (.ptr g.bg (Int64.ofInt op'))),
      slot tags g.ko g.bo u8p (some (.ptr g.bg (Int64.ofInt oo')))] h

/-- Logical variables of the two entry points: where the graph and the key are. -/
structure LookupG where
  bg : BlockId
  glen : Nat
  og : Int
  bk : BlockId
  klen : Nat
  ok : Int

/-- `LookupStringInFixedSet(graph, length, key, key_length)`: each of `graph` and `key`
is null or points to a readable buffer of at least the stated length. -/
def lookupSpec (tags : TypeEnv) : FnSpec where
  paramTys := [u8p, sizeT, i8p, sizeT]
  retTy := .int .i32
  ghost := LookupG
  pre := fun g args h => (∃ (gv kv : Val) (L KL : BitVec 64),
      args = [gv, .int .u64 L, kv, .int .u64 KL] ∧
      (gv = .null ∨ gv = .ptr g.bg (Int64.ofInt g.og) ∧ 0 ≤ g.og ∧ g.og + L.toNat ≤ g.glen) ∧
      (kv = .null ∨ kv = .ptr g.bk (Int64.ofInt g.ok) ∧ 0 ≤ g.ok ∧ g.ok + KL.toNat ≤ g.klen)) ∧
    sepList [] h
  ro := fun g args F => args.head? ≠ some .null → args[2]? ≠ some .null →
    FArr tags F g.bg (.int .u8) g.glen ∧ FSlice F g.bk g.ok g.klen
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `GetUtfMode(graph, length)`: `graph` points to a readable buffer of `length` bytes. -/
def getUtfModeSpec (tags : TypeEnv) : FnSpec where
  paramTys := [u8p, sizeT]
  retTy := .int .i32
  ghost := LookupG
  pre := fun g args h => (∃ L : BitVec 64, args = [.ptr g.bg (Int64.ofInt g.og), .int .u64 L] ∧
    0 ≤ g.og ∧ g.og + L.toNat ≤ g.glen) ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h


/-- The functions of the file with their specs. -/
def specs (tags : TypeEnv) : List (String × FnSpec) := [
  ("GetMultibyteLength", getMultibyteLengthSpec),
  ("NextPos", nextPosSpec tags),
  ("GetNextOffset", getNextOffsetSpec tags),
  ("IsEOL", isEOLSpec tags),
  ("IsMatchUnchecked", isMatchUncheckedSpec tags),
  ("IsMatch", isMatchSpec tags),
  ("IsEndCharMatch", isMatchSpec tags),
  ("GetReturnValue", getReturnValueSpec tags),
  ("LookupStringInFixedSet", lookupSpec tags),
  ("GetUtfMode", getUtfModeSpec tags)
]

/-- The spec table. -/
def Γ (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs tags)

/-- Functions of the table whose bodies are not verified yet: none. -/
def unproven : List String := []

/-- `prog` links the file: its ten functions are the translated ones, and the names of
the functions it calls resolve to them. -/
structure Linked (prog : Prog) : Prop where
  GetMultibyteLength : prog.fns "GetMultibyteLength" = some lookupTU_fn_GetMultibyteLength
  NextPos : prog.fns "NextPos" = some lookupTU_fn_NextPos
  GetNextOffset : prog.fns "GetNextOffset" = some lookupTU_fn_GetNextOffset
  IsEOL : prog.fns "IsEOL" = some lookupTU_fn_IsEOL
  IsMatchUnchecked : prog.fns "IsMatchUnchecked" = some lookupTU_fn_IsMatchUnchecked
  IsMatch : prog.fns "IsMatch" = some lookupTU_fn_IsMatch
  IsEndCharMatch : prog.fns "IsEndCharMatch" = some lookupTU_fn_IsEndCharMatch
  GetReturnValue : prog.fns "GetReturnValue" = some lookupTU_fn_GetReturnValue
  LookupStringInFixedSet :
    prog.fns "LookupStringInFixedSet" = some lookupTU_fn_LookupStringInFixedSet
  GetUtfMode : prog.fns "GetUtfMode" = some lookupTU_fn_GetUtfMode
  proto_GetMultibyteLength :
    prog.fnProtos "GetMultibyteLength" = some (.int .i32, [.int .i8], false)
  proto_NextPos : prog.fnProtos "NextPos" = some (.void, [.ptr u8p, .ptr i8p, .ptr i8p], false)
  proto_GetNextOffset :
    prog.fnProtos "GetNextOffset" = some (.int .i32, [.ptr u8p, u8p, .ptr u8p], false)
  proto_IsEOL : prog.fnProtos "IsEOL" = some (.int .i32, [u8p, u8p], false)
  proto_IsMatchUnchecked :
    prog.fnProtos "IsMatchUnchecked" = some (.int .i32, [.const_ (.int .u8), i8p, i8p], false)
  proto_IsMatch : prog.fnProtos "IsMatch" = some (.int .i32, [u8p, u8p, i8p, i8p], false)
  proto_IsEndCharMatch :
    prog.fnProtos "IsEndCharMatch" = some (.int .i32, [u8p, u8p, i8p, i8p], false)
  proto_GetReturnValue :
    prog.fnProtos "GetReturnValue" = some (.int .i32, [u8p, u8p, i8p, .ptr (.int .i32)], false)
  no_enum : ∀ x, x ∈ ["GetMultibyteLength", "NextPos", "GetNextOffset", "IsEOL", "IsMatchUnchecked",
    "IsMatch", "IsEndCharMatch", "GetReturnValue"] → enumConst? prog.tags x = none
  unbound : ∀ f x, f ∈ ["NextPos", "IsMatchUnchecked", "IsMatch", "IsEndCharMatch",
      "LookupStringInFixedSet"] →
    x ∈ ["GetMultibyteLength", "NextPos", "GetNextOffset", "IsEOL", "IsMatchUnchecked",
      "IsMatch", "IsEndCharMatch", "GetReturnValue"] →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none


section
variable {prog : Prog} {ext : ExtHandler} {G : PMem}

/-! ## Function bodies -/

theorem IsEOL_body (n : Nat) :
    BodyValid prog strictC17 ext G n "IsEOL" lookupTU_fn_IsEOL (isEOLSpec prog.tags) := by
  c_intro
  obtain ⟨bg, glen, oo, oe⟩ := g
  obtain ⟨rfl, h0, h1, h2, h3, hl⟩ := hpre
  have harr : FArr prog.tags F bg (.int .u8) glen := hro
  dsimp only at h0 h1 h2 h3
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- What program initialisation establishes about the one global of the file: the table
`multibyte_length_table` is in scope in `GetMultibyteLength`, lives in the persistent
part of the frame, and holds sixteen readable `char`s. -/
structure Globals (prog : Prog) (G : PMem) : Prop where
  table : ∃ b blk,
    (prog.fnStatics "GetMultibyteLength" ++ prog.globalEnv).lookup "multibyte_length_table" =
      some (b, .array (.const_ (.int .i8)) (some 16)) ∧
    G b = some blk ∧ ArrBlk prog.tags (.const_ (.int .i8)) 16 blk

theorem GetMultibyteLength_body (hGl : Globals prog G) (n : Nat) :
    BodyValid prog strictC17 ext G n "GetMultibyteLength" lookupTU_fn_GetMultibyteLength
      getMultibyteLengthSpec := by
  obtain ⟨bt, tblk, hlook, hGb, htab⟩ := hGl.table
  c_intro
  obtain ⟨⟨c, rfl⟩, hl⟩ := hpre
  have hFb := hG bt tblk hGb
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_index_frame hFb htab
  · c_arith
  · c_arith
  intro v hcan
  obtain ⟨x, rfl⟩ := hcan.int_cases
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem IsMatchUnchecked_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ prog.tags) n) :
    BodyValid prog strictC17 ext G n "IsMatchUnchecked" lookupTU_fn_IsMatchUnchecked
      (isMatchUncheckedSpec prog.tags) := by
  have hproto := hL.proto_GetMultibyteLength
  have henum := hL.no_enum "GetMultibyteLength" (by simp)
  have hunbound := hL.unbound "IsMatchUnchecked" "GetMultibyteLength" (by simp) (by simp)
  c_intro
  obtain ⟨bk, lo, klen, ok, vm⟩ := g
  obtain ⟨⟨mt, rfl⟩, h0, h1, hm, hl⟩ := hpre
  have harr : FSlice F bk lo klen := hro
  have hlo := harr.nonneg
  dsimp only at h0 h1 hm
  rcases hm with rfl | ⟨om, rfl, hm0, hm1⟩
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_fn_name []
    c_steps
    c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_open ⟨⟨r, rfl⟩, hl⟩
    c_steps
    · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `IsMatch` and `IsEndCharMatch` have the same shape: a bounds check, then one read
of `*offset` passed on to `IsMatchUnchecked`. -/
theorem IsMatch_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ prog.tags) n) :
    BodyValid prog strictC17 ext G n "IsMatch" lookupTU_fn_IsMatch
      (isMatchSpec prog.tags) := by
  have hproto := hL.proto_IsMatchUnchecked
  have henum := hL.no_enum "IsMatchUnchecked" (by simp)
  have hunbound := hL.unbound "IsMatch" "IsMatchUnchecked" (by simp) (by simp)
  c_intro
  obtain ⟨bg, glen, bk, lo, klen, oo, oe, ok, vm⟩ := g
  obtain ⟨rfl, h0, h1, h2, h3, h4, h5, hm, hl⟩ := hpre
  obtain ⟨harr, hkarr⟩ : FArr prog.tags F bg (.int .u8) glen ∧ FSlice F bk lo klen := hro
  dsimp only at h0 h1 h2 h3 h4 h5 hm
  have hvm : Canon .ptr vm := by rcases hm with rfl | ⟨om, rfl, _, _⟩ <;> trivial
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · c_exit (fun _ hl => ⟨⟨_, rfl, .inl rfl⟩, hl⟩)
  · c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bk, lo, klen, ok, vm⟩ : KeyG) (fun _ hl => ⟨⟨_, rfl⟩, h4, h5, hm, hl⟩) (fun _ hs => hkarr.mono hs)
    c_open ⟨⟨r, rfl⟩, hl⟩
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl, .inr hc⟩, hl⟩)

theorem IsEndCharMatch_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ prog.tags) n) :
    BodyValid prog strictC17 ext G n "IsEndCharMatch" lookupTU_fn_IsEndCharMatch
      (isMatchSpec prog.tags) := by
  have hproto := hL.proto_IsMatchUnchecked
  have henum := hL.no_enum "IsMatchUnchecked" (by simp)
  have hunbound := hL.unbound "IsEndCharMatch" "IsMatchUnchecked" (by simp) (by simp)
  c_intro
  obtain ⟨bg, glen, bk, lo, klen, oo, oe, ok, vm⟩ := g
  obtain ⟨rfl, h0, h1, h2, h3, h4, h5, hm, hl⟩ := hpre
  obtain ⟨harr, hkarr⟩ : FArr prog.tags F bg (.int .u8) glen ∧ FSlice F bk lo klen := hro
  dsimp only at h0 h1 h2 h3 h4 h5 hm
  have hvm : Canon .ptr vm := by rcases hm with rfl | ⟨om, rfl, _, _⟩ <;> trivial
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · c_exit (fun _ hl => ⟨⟨_, rfl, .inl rfl⟩, hl⟩)
  · c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bk, lo, klen, ok, vm⟩ : KeyG) (fun _ hl => ⟨⟨_, rfl⟩, h4, h5, hm, hl⟩) (fun _ hs => hkarr.mono hs)
    c_open ⟨⟨r, rfl⟩, hl⟩
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl, .inr hc⟩, hl⟩)

theorem GetReturnValue_body (n : Nat) :
    BodyValid prog strictC17 ext G n "GetReturnValue" lookupTU_fn_GetReturnValue
      (getReturnValueSpec prog.tags) := by
  c_intro
  obtain ⟨bg, glen, oo, oe, vm, br, kr, v0⟩ := g
  obtain ⟨rfl, h0, h1, h2, h3, hvm, hl⟩ := hpre
  have harr : FArr prog.tags F bg (.int .u8) glen := hro
  dsimp only at h0 h1 h2 h3 hvm hl
  rcases hvm.ptr_cases with rfl | ⟨b, o, origin, rfl⟩
  · refine body_enter (atoms0 := [slot prog.tags kr br (.int .i32) v0]) rfl rfl
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · c_exit (fun _ hl => ⟨_, _, rfl, .inl (by decide), hl⟩)
    · c_steps
      · c_steps
        c_exit (fun _ hl => ⟨_, _, rfl, .inr ⟨_, rfl⟩, hl⟩)
      · c_steps
        c_exit (fun _ hl => ⟨_, _, rfl, .inl (by decide), hl⟩)
  · refine body_enter (atoms0 := [slot prog.tags kr br (.int .i32) v0]) rfl rfl
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    · c_exit (fun _ hl => ⟨_, _, rfl, .inl (by decide), hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨_, _, rfl, .inl (by decide), hl⟩)

theorem NextPos_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ prog.tags) n) :
    BodyValid prog strictC17 ext G n "NextPos" lookupTU_fn_NextPos
      (nextPosSpec prog.tags) := by
  have hproto := hL.proto_GetMultibyteLength
  have henum := hL.no_enum "GetMultibyteLength" (by simp)
  have hunbound := hL.unbound "NextPos" "GetMultibyteLength" (by simp) (by simp)
  c_intro
  obtain ⟨bg, glen, bk, lo, klen, bp, kp, bkk, kk, bm, km, op, ok, vm⟩ := g
  obtain ⟨rfl, h0, h1, h2, h3, hm, hl⟩ := hpre
  obtain ⟨harr, hkarr⟩ :
    FArr prog.tags F bg (.int .u8) glen ∧ FSlice F bk lo klen := hro
  have hlo := hkarr.nonneg
  dsimp only at h0 h1 h2 h3 hm hl
  rcases hm with rfl | ⟨om, rfl, hm0, hm1⟩
  · refine body_enter rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_fn_name []
    c_steps
    c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_open ⟨⟨r, rfl⟩, hl⟩
    c_steps
    · c_steps
      c_exit (fun _ hl => ⟨ok, _, Int.le_refl _, by c_arith, .inr ⟨ok, rfl, h2, Int.le_refl _⟩, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨ok + 1, _, by c_arith, Int.le_refl _, .inl rfl, hl⟩)
  · refine body_enter rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_fn_name []
    c_steps
    c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_open ⟨⟨r, rfl⟩, hl⟩
    c_steps
    · c_steps
      c_exit (fun _ hl => ⟨ok + 1, _, by c_arith, Int.le_refl _, .inl rfl, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨ok + 1, _, by c_arith, Int.le_refl _, .inr ⟨om, rfl, hm0, hm1⟩, hl⟩)

set_option hygiene false in
/-- Every exit of `GetNextOffset`: the two pointer objects go back to the caller, and
the bounds on their new contents are linear arithmetic. -/
local macro "gno_exit" : tactic =>
  `(tactic| c_exit (fun _ hl => ⟨_, _, _, rfl, by c_arith, by c_arith, by c_arith, by c_arith, hl⟩))

set_option hygiene false in
/-- The part of `GetNextOffset` after the `switch` has chosen its label, which is the
same on all three paths: decode `step`, compare it with what is left, advance. -/
local macro "gno_tail" : tactic =>
  `(tactic| (c_steps
             · gno_exit
             · c_steps
               · gno_exit
               · c_steps
                 gno_exit))

set_option maxHeartbeats 1000000 in
theorem GetNextOffset_body (n : Nat) :
    BodyValid prog strictC17 ext G n "GetNextOffset" lookupTU_fn_GetNextOffset
      (getNextOffsetSpec prog.tags) := by
  c_intro
  obtain ⟨bg, glen, bp, kp, bo, ko, op, oo, oe⟩ := g
  obtain ⟨rfl, h0, h1, h2, h3, h4, hl⟩ := hpre
  have harr : FArr prog.tags F bg (.int .u8) glen := hro
  dsimp only at h0 h1 h2 h3 h4 hl
  refine body_enter rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · gno_exit
  · c_steps
    · gno_exit
    · c_steps
      by_cases h96 : iv = 96
      · c_case h96
        gno_tail
      · by_cases h64 : iv = 64
        · c_case h64
          gno_tail
        · c_default
          gno_tail

theorem GetUtfMode_body (n : Nat) :
    BodyValid prog strictC17 ext G n "GetUtfMode" lookupTU_fn_GetUtfMode
      (getUtfModeSpec prog.tags) := by
  c_intro
  obtain ⟨bg, glen, og, bk, klen, ok⟩ := g
  obtain ⟨⟨L, rfl, h0, h1⟩, hl⟩ := hpre
  have harr : FArr prog.tags F bg (.int .u8) glen := hro
  dsimp only at h0 h1
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem Mbs.mono {bk : BlockId} {lo a b : Int} {v : Val} (h : Mbs bk lo a v) (hab : a ≤ b) :
    Mbs bk lo b v := by
  rcases h with rfl | ⟨om, rfl, h0, h1⟩
  · exact .inl rfl
  · exact .inr ⟨om, rfl, h0, Int.le_trans h1 hab⟩

theorem Mbs.canon {bk : BlockId} {lo a : Int} {v : Val} (h : Mbs bk lo a v) : Canon .ptr v := by
  rcases h with rfl | ⟨om, rfl, _, _⟩ <;> trivial

/-- What changes from one iteration of the lookup loops to the next: where `pos`,
`offset` and `key` point, and the value of `multibyte_start`. `oe` and `ke` are the
offsets of `end` and `key_end`. -/
structure LoopV (bk : BlockId) (og oe ok ke : Int) where
  op : Int
  oo : Int
  okk : Int
  vm : Val
  hop : og ≤ op ∧ op ≤ oe
  hoo : og ≤ oo ∧ oo ≤ oe
  hok : ok ≤ okk ∧ okk ≤ ke
  hvm : Mbs bk ok okk vm

/-- The state after the first `if` of the outer loop's body, where its paths meet:
`did_consume`, and where `offset` and `key` point. -/
structure JoinV (bk : BlockId) (og oe ok ke : Int) where
  dc : BitVec 32
  oo : Int
  okk : Int
  vm : Val
  hoo : og ≤ oo ∧ oo ≤ oe
  hok : ok ≤ okk ∧ okk ≤ ke
  hvm : Mbs bk ok okk vm

set_option maxHeartbeats 4000000 in
theorem Lookup_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ prog.tags) n) :
    BodyValid prog strictC17 ext G n "LookupStringInFixedSet"
      lookupTU_fn_LookupStringInFixedSet (lookupSpec prog.tags) := by
  have hp1 := hL.proto_GetNextOffset
  have hp2 := hL.proto_IsEOL
  have hp3 := hL.proto_IsMatch
  have hp4 := hL.proto_NextPos
  have hp5 := hL.proto_GetReturnValue
  have hp6 := hL.proto_IsEndCharMatch
  have he1 := hL.no_enum "GetNextOffset" (by simp)
  have he2 := hL.no_enum "IsEOL" (by simp)
  have he3 := hL.no_enum "IsMatch" (by simp)
  have he4 := hL.no_enum "NextPos" (by simp)
  have he5 := hL.no_enum "GetReturnValue" (by simp)
  have he6 := hL.no_enum "IsEndCharMatch" (by simp)
  have hu1 := hL.unbound "LookupStringInFixedSet" "GetNextOffset" (by simp) (by simp)
  have hu2 := hL.unbound "LookupStringInFixedSet" "IsEOL" (by simp) (by simp)
  have hu3 := hL.unbound "LookupStringInFixedSet" "IsMatch" (by simp) (by simp)
  have hu4 := hL.unbound "LookupStringInFixedSet" "NextPos" (by simp) (by simp)
  have hu5 := hL.unbound "LookupStringInFixedSet" "GetReturnValue" (by simp) (by simp)
  have hu6 := hL.unbound "LookupStringInFixedSet" "IsEndCharMatch" (by simp) (by simp)
  c_intro
  obtain ⟨bg, glen, og, bk, klen, ok⟩ := g
  obtain ⟨⟨gv, kv, L, KL, rfl, hg, hkv⟩, hl⟩ := hpre
  dsimp only at hg hkv
  rcases hg with rfl | ⟨rfl, hg0, hg1⟩
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩
      hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · rcases hkv with rfl | ⟨rfl, hk0, hk1⟩
    · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩
        hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · obtain ⟨harr, hkarr⟩ := hro (by simp) (by simp)
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩
        hco hH hl ?_
      intro m1 hS
      c_steps
      c_loop (fun (a : LoopV bk og (og + L.toNat) ok (ok + KL.toNat)) =>
        [slot _ _ _ _ (some a.vm), _, slot _ _ _ _ (some (.ptr bg (Int64.ofInt a.oo))), _,
         slot _ _ _ _ (some (.ptr bg (Int64.ofInt a.op))), _,
         slot _ _ _ _ (some (.ptr bk (Int64.ofInt a.okk))), _, _])
        ⟨og, og, ok, .null, by omega, by omega, by omega, .inl rfl⟩
      obtain ⟨op, oo, okk, vm, hop, hoo, hok, hvm⟩ := a
      have hcan := hvm.canon
      dsimp only at hS
      c_fn_name []
      c_steps
      c_call [4, 2] (⟨bg, glen, _, _, _, _, op, oo, og + L.toNat⟩ : OffG)
        (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, by c_arith, hl⟩)
        (fun _ hs => harr.mono hs)
      c_open ⟨r, op', oo', rfl, hop1, hop2, hoo1, hoo2, hl⟩
      c_step
      · -- the loop body
        c_to_if
        c_join (fun (a : JoinV bk og (og + L.toNat) ok (ok + KL.toNat)) =>
          [slot _ _ _ _ (some (.int .i32 a.dc)), _,
           slot _ _ _ _ (some (.ptr bg (Int64.ofInt a.oo))), slot _ _ _ _ (some a.vm), _, _, _,
           slot _ _ _ _ (some (.ptr bk (Int64.ofInt a.okk))), _, _])
          ⟨0, oo', okk, vm, by omega, hok, hvm⟩
        · -- after the first `if`
          obtain ⟨dc, oo2, okk2, vm2, hoo2, hok2, hvm2⟩ := a
          have hcan2 := hvm2.canon
          dsimp only at hS
          c_steps
          · -- `key == key_end`
            c_fn_name []
            c_steps
            c_call [0] (⟨bg, glen, oo2, og + L.toNat, vm2, _, _, _⟩ : RetG)
              (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, hvm2.canon, hl⟩)
              (fun _ hs => harr.mono hs)
            c_open ⟨r5, v5, rfl, hv5, hl⟩
            c_steps
            · obtain ⟨x5, rfl⟩ := hv5.resolve_left hc
              c_steps
              c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            · c_steps
              · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
              · c_steps
                c_continue ⟨op', oo2, okk2, vm2, by c_arith, hoo2, hok2, hvm2⟩
          · -- `key != key_end`
            c_steps
            c_fn_name []
            c_steps
            c_call [] (⟨bg, glen, bk, ok, klen, oo2, og + L.toNat, okk2, vm2⟩ : MatchG)
              (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, by c_arith,
                by c_arith, hvm2.mono (by c_arith), hl⟩)
              (fun _ hs => ⟨harr.mono hs, hkarr.mono hs⟩)
            c_open ⟨⟨r6, rfl, hr6⟩, hl⟩
            c_steps
            · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            · c_steps
              c_continue ⟨op', oo2, okk2, vm2, by c_arith, hoo2, hok2, hvm2⟩
            · c_steps
              c_fn_name []
              c_steps
              c_call [2, 7, 3] (⟨bg, glen, bk, ok, klen, _, _, _, _, _, _, oo2, okk2, vm2⟩ : NextG)
                (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, hvm2, hl⟩)
                (fun _ hs => ⟨harr.mono hs, hkarr.mono hs⟩)
              c_open ⟨okk7, vm7, hk7, hk8, hvm7, hl⟩
              c_steps
              c_continue ⟨oo2 + 1, oo2 + 1, okk7, vm7, by c_arith, by c_arith, by c_arith,
                hvm7.mono (by c_arith)⟩
        · -- the first `if`
          c_steps
          · c_fn_name []
            c_steps
            c_call [] (⟨bg, glen, oo', og + L.toNat⟩ : EolG)
              (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, hl⟩) (fun _ hs => harr.mono hs)
            c_open ⟨⟨r1, rfl⟩, hl⟩
            c_steps
            · c_fn_name []
              c_steps
              c_call [] (⟨bg, glen, bk, ok, klen, oo', og + L.toNat, okk, vm⟩ : MatchG)
                (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, by c_arith, by c_arith,
                  hvm.mono (by c_arith), hl⟩)
                (fun _ hs => ⟨harr.mono hs, hkarr.mono hs⟩)
              c_open ⟨⟨r2, rfl, hr2⟩, hl⟩
              c_steps
              · c_continue ⟨op', oo', okk, vm, by c_arith, by c_arith, hok, hvm⟩
              · c_steps
                c_fn_name []
                c_steps
                c_call [2, 7, 3] (⟨bg, glen, bk, ok, klen, _, _, _, _, _, _, oo', okk, vm⟩ : NextG)
                  (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, hvm, hl⟩)
                  (fun _ hs => ⟨harr.mono hs, hkarr.mono hs⟩)
                c_open ⟨okk1, vm1, hk1', hk2', hvm1, hl⟩
                c_steps
                -- the inner loop
                c_loop (fun (a : JoinV bk og (og + L.toNat) ok (ok + KL.toNat)) =>
                  [slot _ _ _ _ (some (.ptr bg (Int64.ofInt a.oo))),
                   slot _ _ _ _ (some (.ptr bk (Int64.ofInt a.okk))), slot _ _ _ _ (some a.vm),
                   _, _, _, _, _, _, _])
                  ⟨1, oo' + 1, okk1, vm1, by c_arith, by c_arith, hvm1.mono (by c_arith)⟩
                obtain ⟨dc, oo2, okk2, vm2, hoo2, hok2, hvm2⟩ := a
                have hcan2 := hvm2.canon
                dsimp only at hS
                c_step_core
                c_steps
                c_fn_name []
                c_steps
                c_call [] (⟨bg, glen, oo2, og + L.toNat⟩ : EolG)
                  (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, hl⟩)
                  (fun _ hs => harr.mono hs)
                c_open ⟨⟨r3, rfl⟩, hl⟩
                c_steps
                · c_fn_name []
                  c_steps
                  c_call [] (⟨bg, glen, bk, ok, klen, oo2, og + L.toNat, okk2, vm2⟩ : MatchG)
                    (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, by c_arith,
                      by c_arith, hvm2.mono (by c_arith), hl⟩)
                    (fun _ hs => ⟨harr.mono hs, hkarr.mono hs⟩)
                  c_open ⟨⟨r4, rfl, hr4⟩, hl⟩
                  c_steps
                  · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
                  · c_steps
                    c_fn_name []
                    c_steps
                    c_call [0, 1, 2] (⟨bg, glen, bk, ok, klen, _, _, _, _, _, _, oo2, okk2, vm2⟩ : NextG)
                      (fun _ hl => ⟨rfl, by c_arith, by c_arith, by c_arith, by c_arith, hvm2, hl⟩)
                      (fun _ hs => ⟨harr.mono hs, hkarr.mono hs⟩)
                    c_open ⟨okk3, vm3, hk3, hk4, hvm3, hl⟩
                    c_steps
                    c_continue ⟨1, oo2 + 1, okk3, vm3, by c_arith, by c_arith, hvm3.mono (by c_arith)⟩
                · c_steps
                  c_joined ⟨_, oo2, okk2, vm2, hoo2, hok2, hvm2⟩
                · c_steps
                  c_joined ⟨_, oo2, okk2, vm2, hoo2, hok2, hvm2⟩
            · c_steps
              c_joined ⟨_, oo', okk, vm, by c_arith, hok, hvm⟩
          · c_steps
            c_joined ⟨_, oo', okk, vm, by c_arith, hok, hvm⟩
      · -- the loop is left
        c_steps
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-! ## The library theorem -/

/-- **`lookup_string_in_fixed_set.c` is memory safe.** In every program that links it,
under every external-call handler, and given what initialisation establishes about its
one global, every function of the file is valid against its spec — for any caller,
with any frame. No function of the file is assumed, and the file calls no function
outside itself. -/
theorem lookup_safety (hL : Linked prog) (hGl : Globals prog G) :
    ∀ n, TableValid prog strictC17 ext G (Γ prog.tags) n :=
  table_valid_ofList (specs prog.tags)
    ⟨.body _ hL.GetMultibyteLength ⟨rfl, rfl, rfl⟩ (fun n _ => GetMultibyteLength_body hGl n),
     .body _ hL.NextPos ⟨rfl, rfl, rfl⟩ (fun n hΓ => NextPos_body hL n hΓ),
     .body _ hL.GetNextOffset ⟨rfl, rfl, rfl⟩ (fun n _ => GetNextOffset_body n),
     .body _ hL.IsEOL ⟨rfl, rfl, rfl⟩ (fun n _ => IsEOL_body n),
     .body _ hL.IsMatchUnchecked ⟨rfl, rfl, rfl⟩ (fun n hΓ => IsMatchUnchecked_body hL n hΓ),
     .body _ hL.IsMatch ⟨rfl, rfl, rfl⟩ (fun n hΓ => IsMatch_body hL n hΓ),
     .body _ hL.IsEndCharMatch ⟨rfl, rfl, rfl⟩ (fun n hΓ => IsEndCharMatch_body hL n hΓ),
     .body _ hL.GetReturnValue ⟨rfl, rfl, rfl⟩ (fun n _ => GetReturnValue_body n),
     .body _ hL.LookupStringInFixedSet ⟨rfl, rfl, rfl⟩ (fun n hΓ => Lookup_body hL n hΓ),
     .body _ hL.GetUtfMode ⟨rfl, rfl, rfl⟩ (fun n _ => GetUtfMode_body n),
     trivial⟩

end

/-! ## The translation unit on its own -/

/-- The program consisting of this file alone links it; every fact is computed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env)
    (hst : ∀ f, f ∈ ["NextPos", "IsMatchUnchecked", "IsMatch", "IsEndCharMatch",
      "LookupStringInFixedSet"] → st f = [])
    (hg : ∀ x, x ∈ ["GetMultibyteLength", "NextPos", "GetNextOffset", "IsEOL", "IsMatchUnchecked",
      "IsMatch", "IsEndCharMatch", "GetReturnValue"] → gEnv.lookup x = none) :
    Linked (mkProg [lookupTU] gEnv st) where
  GetMultibyteLength := rfl
  NextPos := rfl
  GetNextOffset := rfl
  IsEOL := rfl
  IsMatchUnchecked := rfl
  IsMatch := rfl
  IsEndCharMatch := rfl
  GetReturnValue := rfl
  LookupStringInFixedSet := rfl
  GetUtfMode := rfl
  proto_GetMultibyteLength := rfl
  proto_NextPos := rfl
  proto_GetNextOffset := rfl
  proto_IsEOL := rfl
  proto_IsMatchUnchecked := rfl
  proto_IsMatch := rfl
  proto_IsEndCharMatch := rfl
  proto_GetReturnValue := rfl
  no_enum := by
    intro x _
    show enumConst? [] x = none
    simp [enumConst?]
  unbound := by
    intro f x hf hx
    simp [mkProg, hst f hf, hg x hx]

/-- The file alone: every function meets its spec, under any external-call handler. -/
theorem lookup_safety_standalone (ext : ExtHandler) (gEnv : Env) (st : String → Env) (G : PMem)
    (hst : ∀ f, f ∈ ["NextPos", "IsMatchUnchecked", "IsMatch", "IsEndCharMatch",
      "LookupStringInFixedSet"] → st f = [])
    (hg : ∀ x, x ∈ ["GetMultibyteLength", "NextPos", "GetNextOffset", "IsEOL", "IsMatchUnchecked",
      "IsMatch", "IsEndCharMatch", "GetReturnValue"] → gEnv.lookup x = none)
    (hGl : Globals (mkProg [lookupTU] gEnv st) G) :
    ∀ n, TableValid (mkProg [lookupTU] gEnv st) strictC17 ext G
      (Γ (mkProg [lookupTU] gEnv st).tags) n :=
  lookup_safety (linked_mkProg gEnv st hst hg) hGl


end Libpsl.LookupSafety
