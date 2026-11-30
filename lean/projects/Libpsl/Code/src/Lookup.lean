-- reviewed-unit: libpsl src/lookup_string_in_fixed_set.c
import C99.DSL.Code
import C99.DSL
import C99.Logic
import C99.Policy

/-! Ownership contracts and linking conditions for this translation unit. -/

namespace Libpsl.LookupSafety

open C99 C99.Sem C99.Logic C99.Proof C99.Policy

abbrev u8p : CTy := .ptr (.const_ (.int .u8))
abbrev i8p : CTy := .ptr (.const_ (.int .i8))
abbrev sizeT : CTy := .typedef "size_t" (.int .u64)

/-- A pointer `multibyte_start`: null, or into the key buffer at an offset of at most `hi`. -/
def Mbs (bk : BlockId) (hi : Int) (v : Val) : Prop :=
  v = .null ∨ ∃ om : Int, v = .ptr bk (Int64.ofInt om) ∧ 0 ≤ om ∧ om ≤ hi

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
  klen : Nat
  ok : Int
  vm : Val

/-- `IsMatchUnchecked(matcher, key, multibyte_start)`: `key` points to a readable byte. -/
def isMatchUncheckedSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.const_ (.int .u8), i8p, i8p]
  retTy := .int .i32
  ghost := KeyG
  pre := fun g args h => (∃ mt : BitVec 8, args = [.int .u8 mt, .ptr g.bk (Int64.ofInt g.ok), g.vm]) ∧
    0 ≤ g.ok ∧ g.ok < g.klen ∧ Mbs g.bk g.klen g.vm ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.bk (.int .i8) g.klen
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- Logical variables of `IsMatch` / `IsEndCharMatch`. -/
structure MatchG where
  bg : BlockId
  glen : Nat
  bk : BlockId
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
    0 ≤ g.ok ∧ g.ok < g.klen ∧ Mbs g.bk g.klen g.vm ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen ∧ FArr tags F g.bk (.int .i8) g.klen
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
    0 ≤ g.op ∧ g.op < g.glen ∧ 0 ≤ g.ok ∧ g.ok < g.klen ∧ Mbs g.bk g.ok g.vm ∧
    sepList [slot tags g.kp g.bp u8p (some (.ptr g.bg (Int64.ofInt g.op))),
      slot tags g.kk g.bkk i8p (some (.ptr g.bk (Int64.ofInt g.ok))),
      slot tags g.km g.bm i8p (some g.vm)] h
  ro := fun g _ F => FArr tags F g.bg (.int .u8) g.glen ∧ FArr tags F g.bk (.int .i8) g.klen
  post := fun g _ _ h => ∃ (ok' : Int) (vm' : Val), g.ok ≤ ok' ∧ ok' ≤ g.ok + 1 ∧
    Mbs g.bk g.ok vm' ∧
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
    FArr tags F g.bg (.int .u8) g.glen ∧ FArr tags F g.bk (.int .i8) g.klen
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

end Libpsl.LookupSafety

namespace Libpsl.Code.src.Lookup

open C99 C99.Sem Libpsl.LookupSafety

c_typedef unsigned long size_t;

c_tu_begin lookupTU "lookup_string_in_fixed_set.c"

c_include "stddef.h"

c_global static const char multibyte_length_table[16] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 2, 3, 4
};

c_fn static int GetMultibyteLength(char c) {
  return multibyte_length_table[((unsigned char)c) >> 4];
}

def «GetMultibyteLength» : C99.ReviewedFunction lookupTU_fn_GetMultibyteLength where
  contract := getMultibyteLengthSpec
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_GetMultibyteLength => «GetMultibyteLength»

c_fn static void NextPos(const unsigned char * * pos, const char * * key, const char * * multibyte_start) {
  ++*pos;
  if (*multibyte_start) {
    ++*key;
    if (*key - *multibyte_start == GetMultibyteLength(**multibyte_start))
      *multibyte_start = 0;
  } else {
    if (GetMultibyteLength(**key)) {
      *multibyte_start = *key;
    } else {
      ++*key;
    }
  }
}

def «NextPos» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_NextPos where
  contract := nextPosSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_NextPos => «NextPos»

c_fn static int GetNextOffset(const unsigned char * * pos, const unsigned char * end, const unsigned char * * offset) {
  size_t bytes_consumed;
  size_t step;
  if (*pos == end)
    return 0;
  if ((size_t)(end - *pos) < 3)
    return 0;
  switch (**pos & 96) {
  case 96:
    step = (size_t)((((*pos)[0] & 31) << 16) | ((*pos)[1] << 8) | (*pos)[2]);
  bytes_consumed = 3;
  break;
  case 64:
    step = (size_t)((((*pos)[0] & 31) << 8) | (*pos)[1]);
  bytes_consumed = 2;
  break;
  default:
    step = (size_t)((*pos)[0] & 63);
  bytes_consumed = 1;
  }
  if (step > (size_t)(end - *offset))
    return 0;
  *offset += step;
  if ((**pos & 128) != 0) {
    *pos = end;
  } else {
    *pos += bytes_consumed;
  }
  return 1;
}

def «GetNextOffset» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_GetNextOffset where
  contract := getNextOffsetSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_GetNextOffset => «GetNextOffset»

c_fn static int IsEOL(const unsigned char * offset, const unsigned char * end) {
  if ((offset) >= end)
    return 0;
  return (*offset & 128) != 0;
}

def «IsEOL» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_IsEOL where
  contract := isEOLSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_IsEOL => «IsEOL»

c_fn static int IsMatchUnchecked(const unsigned char matcher, const char * key, const char * multibyte_start) {
  if (multibyte_start) {
    if (multibyte_start == key) {
      return (matcher ^ 128) == (unsigned char)*key;
    } else {
      return (matcher ^ 192) == (unsigned char)*key;
    }
  }
  if (GetMultibyteLength(*key)) {
    return matcher == 31;
  }
  return matcher == (unsigned char)*key;
}

def «IsMatchUnchecked» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_IsMatchUnchecked where
  contract := isMatchUncheckedSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_IsMatchUnchecked => «IsMatchUnchecked»

c_fn static int IsMatch(const unsigned char * offset, const unsigned char * end, const char * key, const char * multibyte_start) {
  if ((offset) >= end)
    return 0;
  return IsMatchUnchecked(*offset, key, multibyte_start);
}

def «IsMatch» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_IsMatch where
  contract := isMatchSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_IsMatch => «IsMatch»

c_fn static int IsEndCharMatch(const unsigned char * offset, const unsigned char * end, const char * key, const char * multibyte_start) {
  if ((offset) >= end)
    return 0;
  return IsMatchUnchecked(*offset ^ 128, key, multibyte_start);
}

def «IsEndCharMatch» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_IsEndCharMatch where
  contract := isMatchSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_IsEndCharMatch => «IsEndCharMatch»

c_fn static int GetReturnValue(const unsigned char * offset, const unsigned char * end, const char * multibyte_start, int * return_value) {
  if ((offset) >= end)
    return 0;
  if (!multibyte_start && (*offset & 224) == 128) {
    *return_value = *offset & 15;
    return 1;
  }
  return 0;
}

def «GetReturnValue» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_GetReturnValue where
  contract := getReturnValueSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_GetReturnValue => «GetReturnValue»

c_fn int LookupStringInFixedSet(const unsigned char * graph, size_t length, const char * key, size_t key_length) {
  const unsigned char * pos = graph;
  const unsigned char * end;
  const unsigned char * offset = pos;
  const char * key_end;
  const char * multibyte_start = 0;
  if (!graph || !key)
    return -1;
  end = graph + length;
  key_end = key + key_length;
  while (GetNextOffset(&pos, end, &offset)) {
    int did_consume = 0;
    if (key != key_end && !IsEOL(offset, end)) {
      if (!IsMatch(offset, end, key, multibyte_start))
        continue;
      did_consume = 1;
      NextPos(&offset, &key, &multibyte_start);
      while (!IsEOL(offset, end) && key != key_end) {
        if (!IsMatch(offset, end, key, multibyte_start))
          return -1;
        NextPos(&offset, &key, &multibyte_start);
      }
    }
    if (key == key_end) {
      int return_value;
      if (GetReturnValue(offset, end, multibyte_start, &return_value))
        return return_value;
      if (did_consume)
        return -1;
      continue;
    }
    if (!IsEndCharMatch(offset, end, key, multibyte_start)) {
      if (did_consume)
        return -1;
      continue;
    }
    NextPos(&offset, &key, &multibyte_start);
    pos = offset;
  }
  return -1;
}

def «LookupStringInFixedSet» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_LookupStringInFixedSet where
  contract := lookupSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_LookupStringInFixedSet => «LookupStringInFixedSet»

c_fn int GetUtfMode(const unsigned char * graph, size_t length) {
  return length > 0 && graph[length - 1] < 128;
}

def «GetUtfMode» (tags : TypeEnv) : C99.ReviewedFunction lookupTU_fn_GetUtfMode where
  contract := getUtfModeSpec tags
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry lookupTU_fn_GetUtfMode => «GetUtfMode»

c_tu_end lookupTU

end Libpsl.Code.src.Lookup

namespace Libpsl.LookupSafety

open C99 C99.Sem C99.Logic C99.Proof Libpsl.Code.src.Lookup C99.Policy

/-- The functions of the file with their specs. -/
def specs (tags : TypeEnv) : List (String × FnSpec) := [
  (Libpsl.Code.src.Lookup.«GetMultibyteLength»).tableEntry,
  (Libpsl.Code.src.Lookup.«NextPos» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«GetNextOffset» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«IsEOL» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«IsMatchUnchecked» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«IsMatch» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«IsEndCharMatch» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«GetReturnValue» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«LookupStringInFixedSet» tags).tableEntry,
  (Libpsl.Code.src.Lookup.«GetUtfMode» tags).tableEntry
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

end Libpsl.LookupSafety
