-- reviewed-unit: zlib zutil.c
import C99.DSL.Code
import C99.DSL
import Zlib.Code.Headers
import C99.Logic
import C99.Logic.Unit
import C99.Policy

/-! Ownership contracts and linking conditions for this translation unit. -/

namespace Zlib.ZutilSafety

open C99 C99.Sem C99.Logic C99.Proof C99.Policy

abbrev voidpf : CTy := .typedef "voidpf" (.ptr .void)
abbrev uLong : CTy := .typedef "uLong" (.int .u64)

/-! ## Specs -/

/-- `zcfree(opaque, ptr)`: takes ownership of the block `ptr` points to, or `ptr` is null. -/
def zcfreeSpec : FnSpec where
  paramTys := [voidpf, voidpf]
  retTy := .void
  pre := fun _ args h => ∃ op ptr, args = [op, ptr] ∧
    ((ptr = .null ∧ h = PMem.empty) ∨ ∃ b sz, ptr = .ptr b 0 ∧ heapBlock b sz h)
  post := fun _ _ _ h => h = PMem.empty

/-- `zcalloc(opaque, items, size)`: returns null, or a fresh heap block the caller owns, of
`items * size` bytes (the product is computed in `unsigned`, as the code does) and
aligned for any object. -/
def zcallocSpec : FnSpec where
  paramTys := [voidpf, .int .u32, .int .u32]
  retTy := voidpf
  pre := fun _ args h => (∃ op items size, args = [op, .int .u32 items, .int .u32 size]) ∧
    h = PMem.empty
  post := fun _ args rv h => (rv = .null ∧ h = PMem.empty) ∨
    ∃ b op, ∃ items size : BitVec 32, args = [op, .int .u32 items, .int .u32 size] ∧ rv = .ptr b 0 ∧
      mblock b ((items.toNat * size.toNat) % 4294967296) h

def zlibCompileFlagsSpec : FnSpec where
  paramTys := []
  retTy := uLong
  pre := fun _ args h => args = [] ∧ h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

def zlibVersionSpec : FnSpec where
  paramTys := []
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ args h => args = [] ∧ h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

/-- `zError(err)`: returns one of the message pointers stored in the read-only global
`z_errmsg`; owns nothing. -/
def zErrorSpec : FnSpec where
  paramTys := [.int .i32]
  retTy := .ptr (.const_ (.int .i8))
  pre := fun _ args h => (∃ e : BitVec 32, args = [.int .i32 e]) ∧ h = PMem.empty
  post := fun _ _ _ h => h = PMem.empty

end Zlib.ZutilSafety

/-!
# `zutil.c` — Target-Dependent Utility Functions
-/

namespace Zlib.Code.Zutil

open C99 C99.Sem Zlib.ZutilSafety Zlib.Spec

c_tu_begin zutilTU "zutil.c"

c_include_local "abi_common.h"
c_include_local "abi_gz.h"

c_global z_const char * const z_errmsg[10] = {
  (z_const char *)"need dictionary",
  (z_const char *)"stream end",
  (z_const char *)"",
  (z_const char *)"file error",
  (z_const char *)"stream error",
  (z_const char *)"data error",
  (z_const char *)"insufficient memory",
  (z_const char *)"buffer error",
  (z_const char *)"incompatible version",
  (z_const char *)""
};

c_fn const char * ZEXPORT zlibVersion(void)
  requires True;
  ensures  CString m' ret ∧ view' = view;
{
  return ZLIB_VERSION;
}

def «zlibVersion» : C99.ReviewedFunction zutilTU_fn_zlibVersion Zlib.Spec.ClientView where
  contract := zlibVersionSpec
  signature := ⟨rfl, rfl, rfl⟩
  client := some ⟨zlibVersion_contract, rfl, rfl, rfl, rfl⟩
c_reviewed_entry zutilTU_fn_zlibVersion => «zlibVersion»

c_fn uLong ZEXPORT zlibCompileFlags(void)
  requires True;
  ensures  view' = view;
{
  uLong flags;

  flags = 0;
  switch ((int)(sizeof(uInt))) {
  case 2:   break;
  case 4:   flags += 1;     break;
  case 8:   flags += 2;     break;
  default:  flags += 3;
  }
  switch ((int)(sizeof(uLong))) {
  case 2:   break;
  case 4:   flags += 1 << 2;    break;
  case 8:   flags += 2 << 2;    break;
  default:  flags += 3 << 2;
  }
  switch ((int)(sizeof(voidpf))) {
  case 2:   break;
  case 4:   flags += 1 << 4;    break;
  case 8:   flags += 2 << 4;    break;
  default:  flags += 3 << 4;
  }
  switch ((int)(sizeof(z_off_t))) {
  case 2:   break;
  case 4:   flags += 1 << 6;    break;
  case 8:   flags += 2 << 6;    break;
  default:  flags += 3 << 6;
  }
  return flags;
}

def «zlibCompileFlags» : C99.ReviewedFunction zutilTU_fn_zlibCompileFlags Zlib.Spec.ClientView where
  contract := zlibCompileFlagsSpec
  signature := ⟨rfl, rfl, rfl⟩
  client := some ⟨zlibCompileFlags_contract, rfl, rfl, rfl, rfl⟩
c_reviewed_entry zutilTU_fn_zlibCompileFlags => «zlibCompileFlags»

c_fn const char * ZEXPORT zError(int err) {
  return ERR_MSG(err);
}

def «zError» : C99.ReviewedFunction zutilTU_fn_zError where
  contract := zErrorSpec
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry zutilTU_fn_zError => «zError»

c_fn voidpf ZLIB_INTERNAL zcalloc(voidpf opaque, unsigned items, unsigned size) {
  (void)opaque;
  return sizeof(uInt) > 2 ? (voidpf)malloc(items * size) :
                            (voidpf)calloc(items, size);
}

def «zcalloc» : C99.ReviewedFunction zutilTU_fn_zcalloc where
  contract := zcallocSpec
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry zutilTU_fn_zcalloc => «zcalloc»

c_fn void ZLIB_INTERNAL zcfree(voidpf opaque, voidpf ptr) {
  (void)opaque;
  free(ptr);
}

def «zcfree» : C99.ReviewedFunction zutilTU_fn_zcfree where
  contract := zcfreeSpec
  signature := ⟨rfl, rfl, rfl⟩
c_reviewed_entry zutilTU_fn_zcfree => «zcfree»

c_tu_end zutilTU

end Zlib.Code.Zutil

namespace Zlib.ZutilSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Zutil C99.Policy

/-- The functions of `zutil.c` and the libc functions it calls, with their specs. -/
def specs : List (String × FnSpec) := [
  ("malloc", mallocASpec),
  ("calloc", callocSpec),
  ("free", freeSpec),
  (Zlib.Code.Zutil.«zcfree»).tableEntry,
  (Zlib.Code.Zutil.«zcalloc»).tableEntry,
  (Zlib.Code.Zutil.«zlibCompileFlags»).tableEntry,
  (Zlib.Code.Zutil.«zlibVersion»).tableEntry,
  (Zlib.Code.Zutil.«zError»).tableEntry
]

/-- The spec table. -/
def Γ : SpecTable := SpecTable.ofList specs

/-- Functions of the table whose bodies are not verified yet: none. -/
def unproven : List String := []

abbrev errmsgElTy : CTy := .const_ (.ptr (.const_ (.int .i8)))

/-- `prog` links `zutil.c` and declares the libc functions it calls. -/
structure Linked (prog : Prog) : Prop where
  zcfree : prog.fns "zcfree" = some zutilTU_fn_zcfree
  zcalloc : prog.fns "zcalloc" = some zutilTU_fn_zcalloc
  zlibCompileFlags : prog.fns "zlibCompileFlags" = some zutilTU_fn_zlibCompileFlags
  zlibVersion : prog.fns "zlibVersion" = some zutilTU_fn_zlibVersion
  zError : prog.fns "zError" = some zutilTU_fn_zError
  free_proto : prog.fnProtos "free" = some (.void, [.ptr .void], false)
  malloc_proto : prog.fnProtos "malloc" = some (.ptr .void, [.int .u64], false)
  free_enum : enumConst? prog.tags "free" = none
  malloc_enum : enumConst? prog.tags "malloc" = none
  free_unbound : (prog.fnStatics "zcfree" ++ prog.globalEnv).lookup "free" = none
  malloc_unbound : (prog.fnStatics "zcalloc" ++ prog.globalEnv).lookup "malloc" = none

/-- What program initialisation establishes about the globals of `zutil.c`: the table
`z_errmsg` is in scope, lives in the persistent part of the frame, and holds ten
readable pointers. -/
structure Globals (prog : Prog) (G : PMem) : Prop where
  errmsg : ∃ b blk,
    (prog.fnStatics "zError" ++ prog.globalEnv).lookup "z_errmsg" =
      some (b, .array errmsgElTy (some 10)) ∧
    G b = some blk ∧ ArrBlk prog.tags errmsgElTy 10 blk

end Zlib.ZutilSafety
