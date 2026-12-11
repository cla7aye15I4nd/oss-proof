import Logic.Auto
import Curl.Code.All.Lib__hash
import Curl.IrisProof.Strdup
import Curl.IrisProof.Slist

/-! # `curl/lib/hash.c` Core Predicates & Internal Helpers (`Curl.IrisProof.Hash.Core`)

Layouts, Iris ownership predicates (`hashElem`, `bucketChain`, `bucketSlots`, `hashInv`),
and proofs of `fns[0]!..fns[14]!` of `Curl.Code.All.Lib__hash.tu`. -/

namespace Curl.IrisProof.Hash

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Curl.Code.All.Lib__hash Curl.IrisProof.Strdup Curl.IrisProof.Slist
open Logic.Interface (AbsVal)
open Logic.Interface.Libc (AllocAxioms MemStrAxioms)

local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Types, Record Layouts, and Program Bundle -/

abbrev hashPtrTy : CTy := .ptr (.structTy "Curl_hash")
abbrev elemPtrTy : CTy := .ptr (.structTy "Curl_hash_element")
abbrev elemPtrPtrTy : CTy := .ptr elemPtrTy
abbrev funcsPtrTy : CTy := .ptr (.const_ (.structTy "hash_functions"))
abbrev hashDtorTy : CTy := .fnPtr .void [.ptr .void] false
abbrev elemDtorTy : CTy := .fnPtr .void [.ptr (.const_ .void), .int .u64, .ptr .void] false
abbrev hashFnTy : CTy := .fnPtr (.int .u64) [.ptr (.const_ .void), .int .u64, .int .u64] false
abbrev compFnTy : CTy := .fnPtr (.int .u64) [.ptr (.const_ .void), .int .u64, .ptr (.const_ .void), .int .u64] false
abbrev critFnTy : CTy := .fnPtr (.int .i32) [.ptr .void, .ptr .void] false
abbrev ccallocTy : CTy := .fnPtr (.ptr .void) [.int .u64, .int .u64] false

def hashLayout : RecordLayout where
  tag := "Curl_hash"; isUnion := false; size := 40; align := 8
  fields := [{ name := "table", offset := 0, ty := elemPtrPtrTy }, { name := "dtor", offset := 8, ty := hashDtorTy },
    { name := "slots", offset := 16, ty := .int .u64 }, { name := "size", offset := 24, ty := .int .u64 }, { name := "type", offset := 32, ty := .int .u8 }]
def hashElemLayout : RecordLayout where
  tag := "Curl_hash_element"; isUnion := false; size := 40; align := 8
  fields := [{ name := "next", offset := 0, ty := elemPtrTy }, { name := "ptr", offset := 8, ty := .ptr .void },
    { name := "dtor", offset := 16, ty := elemDtorTy }, { name := "key_len", offset := 24, ty := .int .u64 }, { name := "key", offset := 32, ty := .array (.int .i8) 1 }]
def hashFuncsLayout : RecordLayout where
  tag := "hash_functions"; isUnion := false; size := 16; align := 8
  fields := [{ name := "hash", offset := 0, ty := hashFnTy }, { name := "compare", offset := 8, ty := compFnTy }]

/-- Bundled linking, layout & external libc soundness hypotheses for `lib/hash.c`. -/
structure HashProg (prog : Program) : Prop where
  hTagH : lookupRecord? prog.tags "Curl_hash" = some hashLayout
  hTagE : lookupRecord? prog.tags "Curl_hash_element" = some hashElemLayout
  hTagF : lookupRecord? prog.tags "hash_functions" = some hashFuncsLayout
  hGlobFuncs : tu.globals[2]! ∈ prog.globals
  hFn : ∀ i : Fin 23, prog.findFn? (tu.fns[i.val]!).sym = some tu.fns[i.val]!
  hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none
  hExtCalloc : prog.findFn? ⟨none, "calloc"⟩ = none
  hExtFree : prog.findFn? ⟨none, "free"⟩ = none
  hExtMemcpy : prog.findFn? ⟨none, "memcpy"⟩ = none
  hExtMemcmp : prog.findFn? ⟨none, "memcmp"⟩ = none

structure HashExt (ext : ExtFn) : Prop where
  hAlloc : AllocAxioms (c99Logic (extRel ext))
  hMem : MemStrAxioms (c99Logic (extRel ext))
  hMemcmp : MemcmpValid ext

theorem HashProg.szFuncs {prog : Program} (hp : HashProg prog) : sizeofTy prog.tags (.structTy "hash_functions") = 16 := by simp [sizeofTy, hp.hTagF, hashFuncsLayout]
theorem HashProg.alFuncs {prog : Program} (hp : HashProg prog) : alignofTy prog.tags (.structTy "hash_functions") = 8 := by simp [alignofTy, hp.hTagF, hashFuncsLayout]
theorem HashProg.flHash {prog : Program} (hp : HashProg prog) : fieldLayout? prog.tags "hash_functions" "hash" = some { name := "hash", offset := 0, ty := hashFnTy } := by simp [fieldLayout?, hp.hTagF, hashFuncsLayout]
theorem HashProg.flComp {prog : Program} (hp : HashProg prog) : fieldLayout? prog.tags "hash_functions" "compare" = some { name := "compare", offset := 8, ty := compFnTy } := by simp [fieldLayout?, hp.hTagF, hashFuncsLayout]
theorem HashProg.flNext {prog : Program} (hp : HashProg prog) : fieldLayout? prog.tags "Curl_hash_element" "next" = some { name := "next", offset := 0, ty := elemPtrTy } := by simp [fieldLayout?, hp.hTagE, hashElemLayout]

/-- Pure `MemByte` image of `static const struct hash_functions hash_functions[2]`. -/
def hashFuncsBytes : List MemByte :=
  Mem.encodeFnPtr ⟨some "hash.c", "hash_str"⟩ hashFnTy ++ Mem.encodeFnPtr ⟨some "hash.c", "compare_bytes"⟩ compFnTy ++
  Mem.encodeFnPtr ⟨some "hash.c", "hash_socket"⟩ hashFnTy ++ Mem.encodeFnPtr ⟨some "hash.c", "compare_socket"⟩ compFnTy
theorem hashFuncsBytes_eval {prog : Program} (hp : HashProg prog) : evalPureConstMemBytes prog.tags tu.globals[2]! = some hashFuncsBytes := by
  have hgl : tu.globals[2]! =
      { sym := ⟨some "hash.c", "hash_functions"⟩, ty := .array (.const_ (.structTy "hash_functions")) 2, isConst := true,
        init? := some (.cons (.cons (.expr (.addrOfFn ⟨some "hash.c", "hash_str"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .int .u64] false))
            (.cons (.expr (.addrOfFn ⟨some "hash.c", "compare_bytes"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .ptr (.const_ .void), .int .u64] false)) .nil))
          (.cons (.cons (.expr (.addrOfFn ⟨some "hash.c", "hash_socket"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .int .u64] false))
            (.cons (.expr (.addrOfFn ⟨some "hash.c", "compare_socket"⟩ (.int .u64) [.ptr (.const_ .void), .int .u64, .ptr (.const_ .void), .int .u64] false)) .nil)) .nil)) } := rfl
  rw [hgl]; simp only [evalPureConstMemBytes, evalPureConstMemInit, evalPureArrayMemInit, evalPureStructMemInit, hp.hTagF,
    hashFuncsLayout, CTy.unqual, Eval.spliceBytes, Eval.evalCast, Mem.encodeVal, bind, Option.bind, Pure.pure, hashFuncsBytes, hashFnTy, compFnTy]; rfl
theorem hashFuncsBytes_len : hashFuncsBytes.length = 32 := by decide
theorem hashFuncsBytes_dec0 : Mem.decodePtr ((List.range 8).map fun k => hashFuncsBytes.getD (0 + k) .undef) = some (.fnPtr ⟨some "hash.c", "hash_str"⟩ hashFnTy) := by decide
theorem hashFuncsBytes_dec8 : Mem.decodePtr ((List.range 8).map fun k => hashFuncsBytes.getD (8 + k) .undef) = some (.fnPtr ⟨some "hash.c", "compare_bytes"⟩ compFnTy) := by decide
theorem hashFuncsBytes_dec16 : Mem.decodePtr ((List.range 8).map fun k => hashFuncsBytes.getD (16 + k) .undef) = some (.fnPtr ⟨some "hash.c", "hash_socket"⟩ hashFnTy) := by decide
theorem hashFuncsBytes_dec24 : Mem.decodePtr ((List.range 8).map fun k => hashFuncsBytes.getD (24 + k) .undef) = some (.fnPtr ⟨some "hash.c", "compare_socket"⟩ compFnTy) := by decide
def keyOkForType (htype : Nat) (kbs : List UInt8) : Prop :=
  htype = 1 → ∀ b0 b1 b2 b3, kbs = [b0, b1, b2, b3] → 0 ≤ i32Of4 b0 b1 b2 b3

/-! ## Global Resources, Callback Specs & Hash Table Invariants -/

def ccallocGlobal (tags : TypeEnv) : IProp GF := lift (c99GlobalPointsTo tags ⟨none, "Curl_ccalloc"⟩ ccallocTy (some (.fnPtr ⟨none, "calloc"⟩ ccallocTy)))
def hashAllocGlobals (tags : TypeEnv) : IProp GF := iprop(cmallocGlobal tags ∗ ccallocGlobal tags ∗ cfreeGlobal tags)
def hashSeedGlobal (tags : TypeEnv) (seed : Nat) : IProp GF := iprop(⌜seed < 2 ^ 64⌝ ∗ lift (c99GlobalPointsTo tags ⟨some "hash.c", "hash_seed"⟩ (.int .u64) (some (.int .u64 seed))))
def hashSeededGlobal (tags : TypeEnv) (seeded : Bool) : IProp GF := lift (c99GlobalPointsTo tags ⟨some "hash.c", "__static_Curl_hash_global_init_seeded_0"⟩ .bool (some (.bool seeded)))
abbrev keyBytes (M : Heaplet → Prop) (bk : Nat) (offk : Int) (kbs : List UInt8) : IProp GF := iprop(lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))

def randBytesSpec (bBuf : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [.null, .ptr bBuf 0 0 8, .int .u64 8]⌝ ∗ lift (c99BlockOwned bBuf .stack 8) ∗ lift (c99ByteSlice bBuf 0 (List.replicate 8 none)))
  post _ rv := iprop(∃ rc : Nat, ⌜rv = .int .u32 rc ∧ rc < 2 ^ 32⌝ ∗ lift (c99BlockOwned bBuf .stack 8) ∗
    ((⌜rc ≠ 0⌝ ∗ ∃ bs, ⌜bs.length = 8⌝ ∗ lift (c99ByteSlice bBuf 0 bs)) ∨ (⌜rc = 0⌝ ∗ ∃ bs : List UInt8, ⌜bs.length = 8⌝ ∗ lift (c99ByteSlice bBuf 0 (bs.map some)))))
def hashDtorSpec (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) : FnSpec GF where
  pre args := iprop(∃ p, ⌜args = [p] ∧ isPtrOrNull p ∧ p ≠ .null⌝ ∗ stackFuel df ∗ P_ctx ∗ V p)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel df ∗ P_ctx)
def elemDtorSpec (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df b : Nat) (kbs : List UInt8) : FnSpec GF where
  pre args := iprop(∃ p, ⌜args = [.ptr b 32 0 (40 + kbs.length), .int .u64 kbs.length, p] ∧ 40 + kbs.length < 2 ^ 63 ∧ isPtrOrNull p ∧ p ≠ .null⌝ ∗
    stackFuel df ∗ P_ctx ∗ V p ∗ lift (c99BlkSizeGe b (40 + kbs.length)) ∗ lift (c99ByteSlice b 32 (kbs.map some)))
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel df ∗ P_ctx ∗ lift (c99BlkSizeGe b (40 + kbs.length)) ∗ lift (c99ByteSlice b 32 (kbs.map some)))
def critCompSpec (U : IProp GF) (V : AbsVal → IProp GF) (cf : Nat) (user : AbsVal) : FnSpec GF where
  pre args := iprop(∃ p, ⌜args = [user, p] ∧ isPtrOrNull p⌝ ∗ stackFuel cf ∗ U ∗ (⌜p = .null⌝ ∨ (⌜p ≠ .null⌝ ∗ V p)))
  post args rv := iprop(∃ (p : AbsVal) (r : Int), ⌜args = [user, p] ∧ rv = .int .i32 r ∧ IntKind.i32.inRange r⌝ ∗ stackFuel cf ∗ U ∗ (⌜p = .null⌝ ∨ (⌜p ≠ .null⌝ ∗ V p)))

def hashDtorValid (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (dtor : AbsVal) : IProp GF :=
  iprop(∃ fn : FnDef, ⌜dtor = .fnPtr fn.sym hashDtorTy ∧ CallableFn prog fn.sym .void [.ptr .void] false fn⌝ ∗ □ fnHolds prog ext fn (hashDtorSpec P_ctx V df))
def optElemDtorValid (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (edtor : AbsVal) : IProp GF :=
  iprop(⌜edtor = .null⌝ ∨ ∃ fn : FnDef, ⌜edtor = .fnPtr fn.sym elemDtorTy ∧ CallableFn prog fn.sym .void [.ptr (.const_ .void), .int .u64, .ptr .void] false fn⌝ ∗ □ ∀ b kbs, fnHolds prog ext fn (elemDtorSpec P_ctx V df b kbs))
def optCritCompValid (prog : Program) (ext : ExtFn) (U : IProp GF) (V : AbsVal → IProp GF) (cf : Nat) (user comp : AbsVal) : IProp GF :=
  iprop(⌜comp = .null⌝ ∨ ∃ fn : FnDef, ⌜comp = .fnPtr fn.sym critFnTy ∧ CallableFn prog fn.sym (.int .i32) [.ptr .void, .ptr .void] false fn⌝ ∗ □ fnHolds prog ext fn (critCompSpec U V cf user))
theorem hashDtorValid_ok {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {dtor : AbsVal} :
    hashDtorValid (GF := GF) prog ext P_ctx V df dtor ⊢ iprop(⌜isFnPtrOrNull hashDtorTy dtor⌝ ∗ hashDtorValid prog ext P_ctx V df dtor) := by
  unfold hashDtorValid; iintro ⟨%fn, ⟨%heq, %hcf⟩, #Hf⟩; wp_pure (by subst heq; rfl); iexists fn; wp_pure ⟨heq, hcf⟩; imodintro; iexact Hf
theorem optElemDtorValid_ok {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {edtor : AbsVal} :
    optElemDtorValid (GF := GF) prog ext P_ctx V df edtor ⊢ iprop(⌜isFnPtrOrNull elemDtorTy edtor⌝ ∗ optElemDtorValid prog ext P_ctx V df edtor) := by
  unfold optElemDtorValid; iintro H; icases H with (%hn | ⟨%fn, ⟨%heq, %hcf⟩, #Hf⟩)
  · wp_pure (by subst hn; trivial); ileft; ipureintro; exact hn
  · wp_pure (by subst heq; rfl); iright; iexists fn; wp_pure ⟨heq, hcf⟩; imodintro; iexact Hf

structure ElemInfo where
  b : Nat
  key : List UInt8
  ptr : AbsVal
  edtor : AbsVal

def elemPtr (e : ElemInfo) : AbsVal := .ptr e.b 0 0 (40 + e.key.length)
abbrev bucketHead : List ElemInfo → AbsVal := Logic.chainHead elemPtr
@[c_vc] theorem evalCast_elemPtr (e : ElemInfo) : Logic.Interface.PureEval.evalCast elemPtrTy (elemPtr e) = some (elemPtr e) := rfl
@[c_vc] theorem evalCast_bucketHead (bkt : List ElemInfo) : Logic.Interface.PureEval.evalCast elemPtrTy (bucketHead bkt) = some (bucketHead bkt) := by cases bkt <;> rfl
theorem isPtrOrNull_bucketHead (bkt : List ElemInfo) : isPtrOrNull (bucketHead bkt) := Logic.isPtrOrNull_chainHead (nodePtr := elemPtr) (fun _ => trivial) bkt
def optPayload (V : AbsVal → IProp GF) (p : AbsVal) : IProp GF := iprop(⌜p = .null⌝ ∨ (⌜p ≠ .null⌝ ∗ V p))

abbrev elemCoreFields (tags : TypeEnv) (e : ElemInfo) (nxt : AbsVal) : IProp GF :=
  iprop(lift (c99BlockOwned e.b .libcHeap (40 + e.key.length)) ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗
    fieldPt tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt) ∗ fieldPt tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "ptr" (.ptr .void) (some e.ptr) ∗
    fieldPt tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "dtor" elemDtorTy (some e.edtor) ∗ fieldPt tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "key_len" (.int .u64) (some (.int .u64 e.key.length)) ∗
    lift (c99ByteSlice e.b 32 (e.key.map some)) ∗ lift (c99ByteSlice e.b ((32 + e.key.length : Nat) : Int) (List.replicate 8 none)))
def hashElemCore (tags : TypeEnv) (e : ElemInfo) (nxt : AbsVal) : IProp GF :=
  iprop(⌜40 + e.key.length < 2 ^ 63 ∧ isPtrOrNull nxt ∧ isPtrOrNull e.ptr ∧ isFnPtrOrNull elemDtorTy e.edtor⌝ ∗ elemCoreFields tags e nxt)
def hashElem (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (e : ElemInfo) (nxt : AbsVal) : IProp GF :=
  iprop(hashElemCore prog.tags e nxt ∗ optElemDtorValid prog ext P_ctx V df e.edtor ∗ optPayload V e.ptr)
theorem hashElem_intro {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {e : ElemInfo} {nxt : AbsVal}
    (hk : 40 + e.key.length < 2 ^ 63) (hnx : isPtrOrNull nxt) (hp : isPtrOrNull e.ptr) (hed : isFnPtrOrNull elemDtorTy e.edtor) :
    iprop(elemCoreFields prog.tags e nxt ∗ optElemDtorValid prog ext P_ctx V df e.edtor ∗ optPayload V e.ptr) ⊢ hashElem prog ext P_ctx V df e nxt := by
  iintro ⟨Hc, Hed, Hpay⟩; dsimp only [hashElem, hashElemCore]; isplitr [Hed Hpay]; (· wp_pure ⟨hk, hnx, hp, hed⟩; iexact Hc); iframe

/-- Lenses exposing key-lookup fields, `ptr`+payload, and raw `next` slot on `hashElem`. -/
theorem hashElem_focus_key {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} (e : ElemInfo) (nxt : AbsVal) :
    hashElem (GF := GF) prog ext P_ctx V df e nxt
    ⊢ iprop(⌜40 + e.key.length < 2 ^ 63 ∧ isPtrOrNull nxt ∧ isPtrOrNull e.ptr ∧ isFnPtrOrNull elemDtorTy e.edtor⌝ ∗
        lift (c99BlockOwned e.b .libcHeap (40 + e.key.length)) ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗
        fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt) ∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "ptr" (.ptr .void) (some e.ptr) ∗
        fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "key_len" (.int .u64) (some (.int .u64 e.key.length)) ∗ lift (c99ByteSlice e.b 32 (e.key.map some)) ∗
        (lift (c99BlockOwned e.b .libcHeap (40 + e.key.length)) -∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt) -∗
          fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "ptr" (.ptr .void) (some e.ptr) -∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "key_len" (.int .u64) (some (.int .u64 e.key.length)) -∗
          lift (c99ByteSlice e.b 32 (e.key.map some)) -∗ hashElem prog ext P_ctx V df e nxt)) := by
  unfold hashElem hashElemCore elemCoreFields; iintro ⟨⟨%hok, Ho, Hg, Hn, Hp, Hd, Hk, Hbs, Ht⟩, Hed, Hpay⟩
  icases lift_blkSizeGe_dup $$ Hg with ⟨Hg1, Hg2⟩; wp_pure hok
  isplitl [Ho]; (· iexact Ho); isplitl [Hg1]; (· iexact Hg1); isplitl [Hn]; (· iexact Hn); isplitl [Hp]; (· iexact Hp); isplitl [Hk]; (· iexact Hk); isplitl [Hbs]; (· iexact Hbs)
  iintro Ho Hn Hp Hk Hbs; isplitr [Hed Hpay]; (· wp_pure hok; iframe); iframe
theorem hashElem_focus_ptr {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} (e : ElemInfo) (nxt : AbsVal) :
    hashElem (GF := GF) prog ext P_ctx V df e nxt
    ⊢ iprop(⌜40 + e.key.length < 2 ^ 63 ∧ isPtrOrNull nxt ∧ isPtrOrNull e.ptr ∧ isFnPtrOrNull elemDtorTy e.edtor⌝ ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗
        fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt) ∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "ptr" (.ptr .void) (some e.ptr) ∗ optPayload V e.ptr ∗
        (fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt) -∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "ptr" (.ptr .void) (some e.ptr) -∗
          optPayload V e.ptr -∗ hashElem prog ext P_ctx V df e nxt)) := by
  unfold hashElem hashElemCore elemCoreFields; iintro ⟨⟨%hok, Ho, Hg, Hn, Hp, Hd, Hk, Hbs, Ht⟩, Hed, Hpay⟩
  icases lift_blkSizeGe_dup $$ Hg with ⟨Hg1, Hg2⟩; wp_pure hok
  isplitl [Hg1]; (· iexact Hg1); isplitl [Hn]; (· iexact Hn); isplitl [Hp]; (· iexact Hp); isplitl [Hpay]; (· iexact Hpay)
  iintro Hn Hp Hpay; isplitr [Hed Hpay]; (· wp_pure hok; iframe); iframe
theorem hashElem_open_next {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} (hp : HashProg prog) (e : ElemInfo) (nxt : AbsVal) :
    hashElem (GF := GF) prog ext P_ctx V df e nxt
    ⊢ iprop(lift (c99BlkSizeGe e.b 8) ∗ lift (c99PointsTo prog.tags e.b 0 elemPtrTy (some nxt)) ∗
        (∀ rem : List ElemInfo, lift (c99PointsTo prog.tags e.b 0 elemPtrTy (some (bucketHead rem))) -∗ hashElem prog ext P_ctx V df e (bucketHead rem))) := by
  unfold hashElem hashElemCore elemCoreFields; iintro ⟨⟨%heOk, Hown, Hge, Hnx, Hptr, Hed, Hkl, Hkbs, Htail⟩, HedV, Hpay⟩
  icases lift_blkSizeGe_dup $$ Hge with ⟨Hge, Hge8⟩; ihave Hge8 := lift_blkSizeGe_mono (hi := 40 + e.key.length) (hi' := 8) (by omega) $$ Hge8
  icases fieldPt_open_ptr hp.flNext $$ Hnx with ⟨%_, HnxPt, HnxW⟩; dsimp only [Int.toNat, Nat.zero_add]; rw [show ((0 : Nat) : Int) = 0 from rfl]
  isplitl [Hge8]; (· iexact Hge8); isplitl [HnxPt]; (· iexact HnxPt)
  iintro %rem Hnx'; ihave HnxF := HnxW $$ %(some (bucketHead rem)) Hnx'
  isplitr [HedV Hpay]; (· wp_pure ⟨heOk.1, isPtrOrNull_bucketHead rem, heOk.2.2.1, heOk.2.2.2⟩; iframe); iframe

abbrev bucketChain (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) : List ElemInfo → AbsVal → IProp GF :=
  Logic.linkedChain elemPtr (hashElem prog ext P_ctx V df)
abbrev bucketSlots (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df bTbl : Nat) : Nat → List (List ElemInfo) → IProp GF :=
  ptrElemArray prog.tags bTbl elemPtrTy bucketHead (fun bkt => bucketChain prog ext P_ctx V df bkt (bucketHead bkt))
abbrev slotWand (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df bTbl idx : Nat) (bs : List (List ElemInfo)) : IProp GF :=
  iprop(∀ bkt', lift (c99PointsTo prog.tags bTbl ((idx : Int) * 8) elemPtrTy (some (bucketHead bkt'))) -∗
    bucketChain prog ext P_ctx V df bkt' (bucketHead bkt') -∗ bucketSlots prog ext P_ctx V df bTbl 0 (bs.set idx bkt'))

structure HashInfo where
  slots : Nat
  htype : Nat
  dtor : AbsVal
  table? : Option (Nat × List (List ElemInfo))

def HashInfo.tablePtr (hi : HashInfo) : AbsVal := match hi.table? with | none => .null | some (bTbl, _) => .ptr bTbl 0 0 (hi.slots * 8)
def HashInfo.count (hi : HashInfo) : Nat := match hi.table? with | none => 0 | some (_, bs) => bs.flatten.length
def HashInfo.wf (hi : HashInfo) : Prop :=
  1 ≤ hi.slots ∧ hi.slots * 8 < 2 ^ 63 ∧ hi.htype < 2 ∧ (hi.htype = 1 → hi.slots < 2 ^ 31) ∧
  hi.count < 2 ^ 64 ∧ match hi.table? with | none => True | some (_, bs) => bs.length = hi.slots

abbrev hashFields (tags : TypeEnv) (h : Slot) (tbl dtor : AbsVal) (slots sz htype : Nat) : IProp GF :=
  iprop(lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt tags h.b h.off h.lo h.hi "Curl_hash" "table" elemPtrPtrTy (some tbl) ∗ fieldPt tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some dtor) ∗
    fieldPt tags h.b h.off h.lo h.hi "Curl_hash" "slots" (.int .u64) (some (.int .u64 slots)) ∗ fieldPt tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) (some (.int .u64 sz)) ∗ fieldPt tags h.b h.off h.lo h.hi "Curl_hash" "type" (.int .u8) (some (.int .u8 htype)))
def hashHeader (tags : TypeEnv) (h : Slot) (tbl dtor : AbsVal) (slots sz htype : Nat) : IProp GF :=
  iprop(⌜h.ok 40 ∧ slots < 2 ^ 64 ∧ sz < 2 ^ 64 ∧ htype < 256⌝ ∗ hashFields tags h tbl dtor slots sz htype)
def hashTableRes (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df slots : Nat) : Option (Nat × List (List ElemInfo)) → IProp GF
  | none => iprop(emp)
  | some (bTbl, bs) => iprop(lift (c99BlockOwned bTbl .libcHeap (slots * 8)) ∗ lift (c99BlkSizeGe bTbl (slots * 8)) ∗ bucketSlots prog ext P_ctx V df bTbl 0 bs)
def hashInv (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (hi : HashInfo) : IProp GF :=
  iprop(⌜hi.wf⌝ ∗ hashHeader prog.tags h hi.tablePtr hi.dtor hi.slots hi.count hi.htype ∗ hashDtorValid prog ext P_ctx V df hi.dtor ∗ hashTableRes prog ext P_ctx V df hi.slots hi.table?)
abbrev hashDtorSz (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (dtor : AbsVal) (sz : Nat) : IProp GF :=
  iprop(lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some dtor) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) (some (.int .u64 sz)) ∗ hashDtorValid prog ext P_ctx V df dtor)
abbrev hashTableHdr (prog : Program) (h : Slot) (bTbl slots : Nat) : IProp GF :=
  iprop(fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "table" elemPtrPtrTy (some (.ptr bTbl 0 0 (slots * 8))) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "slots" (.int .u64) (some (.int .u64 slots)) ∗ lift (c99BlkSizeGe bTbl (slots * 8)))

theorem hashInv_elim {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {h : Slot} {hi : HashInfo} :
    hashInv (GF := GF) prog ext P_ctx V df h hi ⊢ iprop(⌜hi.wf⌝ ∗ (⌜h.ok 40 ∧ hi.slots < 2 ^ 64 ∧ hi.count < 2 ^ 64 ∧ hi.htype < 256⌝ ∗ hashFields prog.tags h hi.tablePtr hi.dtor hi.slots hi.count hi.htype) ∗ hashDtorValid prog ext P_ctx V df hi.dtor ∗ hashTableRes prog ext P_ctx V df hi.slots hi.table?) := .rfl
theorem hashInv_intro {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {h : Slot} (hi : HashInfo) (hwf : hi.wf) (hok : h.ok 40) :
    iprop(hashFields prog.tags h hi.tablePtr hi.dtor hi.slots hi.count hi.htype ∗ hashDtorValid prog ext P_ctx V df hi.dtor ∗ hashTableRes prog ext P_ctx V df hi.slots hi.table?) ⊢ hashInv prog ext P_ctx V df h hi := by
  have ⟨_, hsl63, hty2, _, hcnt, _⟩ := hwf; iintro ⟨Hf, Hdv, Htr⟩; unfold hashInv hashHeader
  wp_pure hwf; isplitr [Hdv Htr]; (· wp_pure ⟨hok, by omega, hcnt, by omega⟩; iexact Hf); iframe
theorem hashInv_intro_none {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {h : Slot} {slots htype : Nat} {dtor : AbsVal}
    (hsl1 : 1 ≤ slots) (hsl63 : slots * 8 < 2 ^ 63) (hty2 : htype < 2) (hty1 : htype = 1 → slots < 2 ^ 31) (hok : h.ok 40) :
    iprop(hashFields prog.tags h .null dtor slots 0 htype ∗ hashDtorValid prog ext P_ctx V df dtor) ⊢ hashInv prog ext P_ctx V df h ⟨slots, htype, dtor, none⟩ := by
  iintro ⟨Hf, Hdv⟩; iapply hashInv_intro ⟨slots, htype, dtor, none⟩ ⟨hsl1, hsl63, hty2, hty1, show (0 : Nat) < 2 ^ 64 by decide, trivial⟩ hok; dsimp only [HashInfo.tablePtr, HashInfo.count, hashTableRes]; iframe
theorem hashInv_intro_some {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} {h : Slot} {slots htype bTbl : Nat} {dtor : AbsVal} {bs : List (List ElemInfo)}
    (hsl1 : 1 ≤ slots) (hsl63 : slots * 8 < 2 ^ 63) (hty2 : htype < 2) (hty1 : htype = 1 → slots < 2 ^ 31) (hcnt : bs.flatten.length < 2 ^ 64) (hlen : bs.length = slots) (hok : h.ok 40) :
    iprop(hashFields prog.tags h (.ptr bTbl 0 0 (slots * 8)) dtor slots bs.flatten.length htype ∗ hashDtorValid prog ext P_ctx V df dtor ∗ lift (c99BlockOwned bTbl .libcHeap (slots * 8)) ∗ lift (c99BlkSizeGe bTbl (slots * 8)) ∗ bucketSlots prog ext P_ctx V df bTbl 0 bs)
    ⊢ hashInv prog ext P_ctx V df h ⟨slots, htype, dtor, some (bTbl, bs)⟩ := by
  iintro ⟨Hf, Hdv, Ho, Hg, Hbs⟩; iapply hashInv_intro ⟨slots, htype, dtor, some (bTbl, bs)⟩ ⟨hsl1, hsl63, hty2, hty1, hcnt, hlen⟩ hok; dsimp only [HashInfo.tablePtr, HashInfo.count, hashTableRes]; iframe

/-! ## Structural Lemmas & Proofs of `fns[0]!..fns[14]!` -/

private theorem flElemOk {tags : TypeEnv} (hTagE : lookupRecord? tags "Curl_hash_element" = some hashElemLayout) (klen : Nat) (hk : 40 + klen < 2 ^ 63) :
    FieldOk tags 0 0 (40 + klen) "Curl_hash_element" "next" elemPtrTy { name := "next", offset := 0, ty := elemPtrTy } ∧ FieldOk tags 0 0 (40 + klen) "Curl_hash_element" "ptr" (.ptr .void) { name := "ptr", offset := 8, ty := .ptr .void } ∧
    FieldOk tags 0 0 (40 + klen) "Curl_hash_element" "dtor" elemDtorTy { name := "dtor", offset := 16, ty := elemDtorTy } ∧ FieldOk tags 0 0 (40 + klen) "Curl_hash_element" "key_len" (.int .u64) { name := "key_len", offset := 24, ty := .int .u64 } :=
  ⟨⟨by simp [fieldLayout?, hTagE, hashElemLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]; omega⟩, ⟨by simp [fieldLayout?, hTagE, hashElemLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]; omega⟩,
   ⟨by simp [fieldLayout?, hTagE, hashElemLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]; omega⟩, ⟨by simp [fieldLayout?, hTagE, hashElemLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega⟩⟩
theorem hashElem_of_malloc {tags : TypeEnv} (hTagE : lookupRecord? tags "Curl_hash_element" = some hashElemLayout) (b klen : Nat) (hk : 40 + klen < 2 ^ 63) :
    iprop(lift (GF := GF) (c99BlockOwned b .libcHeap (40 + klen)) ∗ lift (c99ByteSlice b 0 (List.replicate (40 + klen) none)))
    ⊢ iprop(lift (c99BlockOwned b .libcHeap (40 + klen)) ∗ lift (c99BlkSizeGe b (40 + klen)) ∗ fieldPt tags b 0 0 (40 + klen) "Curl_hash_element" "next" elemPtrTy none ∗ fieldPt tags b 0 0 (40 + klen) "Curl_hash_element" "ptr" (.ptr .void) none ∗
      fieldPt tags b 0 0 (40 + klen) "Curl_hash_element" "dtor" elemDtorTy none ∗ fieldPt tags b 0 0 (40 + klen) "Curl_hash_element" "key_len" (.int .u64) none ∗ lift (c99ByteSlice b 32 (List.replicate klen none)) ∗ lift (c99ByteSlice b ((32 + klen : Nat) : Int) (List.replicate 8 none))) := by
  obtain ⟨f0, f1, f2, f3⟩ := flElemOk hTagE klen hk
  exact struct4_8_flex_of_malloc (tail := 8) f0 f1 f2 f3 rfl rfl rfl rfl (by simp [alignofTy, elemPtrTy, CTy.unqual]) (by simp [alignofTy, CTy.unqual]) (by simp [alignofTy, elemDtorTy, CTy.unqual]) (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
theorem hashElemCore_to_free {tags : TypeEnv} (hTagE : lookupRecord? tags "Curl_hash_element" = some hashElemLayout) (e : ElemInfo) (nxt : AbsVal) :
    hashElemCore (GF := GF) tags e nxt ⊢ iprop(lift (c99BlockOwned e.b .libcHeap (40 + e.key.length)) ∗ lift (c99ByteSlice e.b 0 (List.replicate (40 + e.key.length) none))) := by
  unfold hashElemCore elemCoreFields; iintro ⟨%h, Hown, -, Hf0, Hf1, Hf2, Hf3, Hkey, Htail⟩; obtain ⟨f0, f1, f2, f3⟩ := flElemOk hTagE e.key.length h.1
  isplitl [Hown]; (· iexact Hown); iapply struct4_8_flex_to_free (tail := 8) f0 f1 f2 f3 rfl rfl rfl rfl; iframe
theorem bucketSlots_of_calloc {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} (bTbl slots : Nat) :
    iprop(lift (GF := GF) (c99BlockOwned bTbl .libcHeap (slots * 8)) ∗ lift (c99ByteSlice bTbl 0 (List.replicate (slots * 8) (some 0))))
    ⊢ iprop(lift (c99BlockOwned bTbl .libcHeap (slots * 8)) ∗ lift (c99BlkSizeGe bTbl (slots * 8)) ∗ bucketSlots prog ext P_ctx V df bTbl 0 (List.replicate slots [])) :=
  ptrElemArray_of_calloc (Or.inl ⟨_, rfl⟩) rfl (by dsimp only [bucketHead, bucketChain, Logic.chainHead, Logic.linkedChain]; ipureintro; rfl) bTbl slots
theorem bucketSlots_empty_to_byteSlice {prog : Program} {ext : ExtFn} {P_ctx : IProp GF} {V : AbsVal → IProp GF} {df : Nat} (bTbl idx n : Nat) (hn : 1 ≤ n) :
    bucketSlots (GF := GF) prog ext P_ctx V df bTbl idx (List.replicate n []) ⊢ lift (c99ByteSlice bTbl ((idx * 8 : Nat) : Int) (List.replicate (n * 8) none)) := by
  simpa [List.length_replicate] using ptrElemArray_to_byteSlice (GF := GF) (tags := prog.tags) (ty := elemPtrTy) (toPtr := bucketHead) (R := fun bkt => bucketChain prog ext P_ctx V df bkt (bucketHead bkt)) (by simp [sizeofTy, elemPtrTy, CTy.unqual]) bTbl idx (List.replicate n []) (by simp; omega)

/-- `[0]` `Curl_hash_global_init`: initializes `hash_seed` from `Curl_rand_bytes(NULL, buf, 8)`. -/
def hashGlobalInitSpec (prog : Program) (ext : ExtFn) (randFn : FnDef) (seeded : Bool) (seed : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [] ∧ CallableFn prog randFn.sym (.int .u32) [.ptr (.structTy "Curl_easy"), .ptr (.int .u8), .int .u64] false randFn ∧
      (∀ bBuf, ⊢ fnHolds (GF := GF) prog ext randFn (randBytesSpec bBuf))⌝ ∗ stackFuel 1 ∗ hashSeededGlobal prog.tags seeded ∗ hashSeedGlobal prog.tags seed)
  post _ rv := iprop(∃ rc seed' : Nat, ⌜rv = .int .u32 rc ∧ rc < 2 ^ 32⌝ ∗ stackFuel 1 ∗ hashSeededGlobal prog.tags (seeded || (rc == 0)) ∗ hashSeedGlobal prog.tags seed')
theorem Curl_hash_global_init_holds (prog : Program) (ext : ExtFn) (randFn : FnDef) (seeded : Bool) (seed : Nat) (hRand : prog.findFn? ⟨none, "Curl_rand_bytes"⟩ = some randFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (hashGlobalInitSpec prog ext randFn seeded seed) := by
  wp_start; dsimp only [hashSeededGlobal, hashSeedGlobal]; iintro ⟨⟨%hp, Hfuel, Hsd, ⟨%hsLt, Hseed⟩⟩, Hstk⟩; obtain ⟨rfl, hcf, hRandH⟩ := hp
  wp_stack1 newBlks hblksLen Hstk => b_stk (Hown, Hal, Hbs); wp_straight
  cases seeded with
  | true => wp_run; isplitl [Hown Hbs]; (· iapply stackRes_singleton (List.length_replicate ..); iframe); iexists 0, seed; wp_post
  | false =>
    wp_straight; wp_call randFn (hRandH b_stk); iintro %rv ⟨%rc, ⟨%hrv, %hrcLt⟩, Hown, Hres⟩; subst hrv; wp_bind_fuel Hfuel
    icases Hres with (⟨%hne, %bs, %hlen, Hbs⟩ | ⟨%h0, %bs, %hlen, Hbs⟩)
    · have hbeq : (false || (rc == 0)) = false := by simp [beq_false_of_ne hne]
      wp_run; isplitl [Hown Hbs]; (· iapply stackRes_singleton hlen; iframe); iexists rc, seed; rw [hbeq]; wp_post
    · subst h0; wp_to_while
      wp_while (fun e => iprop(∃ i acc : Nat, ⌜i ≤ 8 ∧ acc < 2 ^ 64 ∧ e.vals "i" = some (.int .u64 i) ∧ e.vals "seed" = some (.int .u64 acc)⌝ ∗ lift (c99BlockOwned b_stk .stack 8) ∗ lift (c99ByteSlice b_stk 0 (bs.map some))))
        (fun e => iprop(∃ acc : Nat, ⌜acc < 2 ^ 64 ∧ e.vals "seed" = some (.int .u64 acc)⌝ ∗ lift (c99BlockOwned b_stk .stack 8) ∗ lift (c99ByteSlice b_stk 0 (bs.map some)))) keep [Hown Hbs]
      · iexists 0, 0; wp_post
      · iintro ⟨%i, %acc, ⟨%hi, %hacc, %hvi, %hvs⟩, Hown, Hbs⟩ IH
        by_cases hlt : i < 8
        · have hby : (bs.map some)[i]? = some (some (bs[i]'(by omega))) := by simp [hlen, hlt]
          have hsh : ((acc * 2 ^ 8) % 2 ^ 64 : Nat) < 2 ^ 64 := Nat.mod_lt _ (by decide)
          have hbyte : (bs[i]'(by omega)).toNat < 256 := (bs[i]'(by omega)).toBitVec.isLt
          wp_step; wp_straight; wp_next IH; iexists (i + 1), (((acc * 2 ^ 8) % 2 ^ 64) ||| (bs[i]'(by omega)).toNat); wp_pure ⟨by omega, Nat.or_lt_two_pow hsh (by omega), rfl, rfl⟩; iframe
        · wp_step; wp_run; iexists acc; wp_post
      · iintro ⟨%acc, ⟨%haccLt, %hvs⟩, Hown, Hbs⟩
        have hlen' : (bs.map some).length = 8 := by simp [hlen]
        have hbt : (false || (0 == 0)) = true := rfl
        ihave Hsr : stackRes [b_stk] $$ [Hown Hbs]; · (iapply stackRes_singleton hlen'; iframe)
        by_cases hz : acc = 0
        · subst hz; wp_run; isplitl [Hsr]; (· iexact Hsr); iexists 0, 1; rw [hbt]; wp_post
        · wp_run; isplitl [Hsr]; (· iexact Hsr); iexists 0, acc; rw [hbt]; wp_post

/-- `[1]` `hash_str_seeded`, `[2]` `hash_str`, `[3]` `hash_elem_key`. -/
def hashStrSeededSpec (M : Heaplet → Prop) (bk : Nat) (offk : Int) (lo hi : Nat) (kbs : List UInt8) (slots seed : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr bk offk lo hi, .int .u64 kbs.length, .int .u64 slots, .int .u64 seed]⌝ ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))
  post _ rv := iprop(∃ res : Nat, ⌜rv = .int .u64 res ∧ res < slots⌝ ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))
theorem hash_str_seeded_holds (prog : Program) (ext : ExtFn) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (lo hi : Nat) (kbs : List UInt8) (slots seed : Nat)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) (hsl1 : 1 ≤ slots) (hsl64 : slots < 2 ^ 64) (hsd64 : seed < 2 ^ 64) (hbr : ByteRangeOk offk lo hi kbs.length szk) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (hashStrSeededSpec M bk offk lo hi kbs slots seed) := by
  obtain ⟨hoff0, hlo, hhi, hsz, hhi63⟩ := hbr; wp_start; iintro ⟨%ha, HM, Hbs⟩; subst ha; wp_straight
  wp_while (fun e => iprop(∃ i h : Nat, ⌜i ≤ kbs.length ∧ h < 2 ^ 64 ∧ e.vals "key_str" = some (.ptr bk (offk + i) lo hi) ∧ e.vals "h" = some (.int .u64 h)⌝ ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some))))
    (fun e => iprop(∃ h : Nat, ⌜h < 2 ^ 64 ∧ e.vals "h" = some (.int .u64 h)⌝ ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)))) keep [HM Hbs]
  · have h5381 : 5381 ^^^ seed < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hsd64
    iexists 0, (5381 ^^^ seed); wp_pure ⟨Nat.zero_le _, h5381, by simp [Logic.Interface.AbsEnv.update], by simp [Logic.Interface.AbsEnv.update, Logic.Interface.normInt_u64_of_bounds (v := ((5381 ^^^ seed : Nat) : Int)) (Int.natCast_nonneg _) (by omega)]⟩; iframe
  · iintro ⟨%i, %h, ⟨%hle, %hh64, %hvks, %hvh⟩, HM, Hbs⟩ IH
    by_cases hlt : i < kbs.length
    · have hby : (kbs.map some)[i]? = some (some (kbs[i]'hlt)) := by simp [hlt]
      have hi8 := Logic.Interface.u8ToI8_bounds (kbs[i]'hlt)
      have hj1 : 0 ≤ Logic.Interface.PureEval.normInt .u64 (Logic.Interface.u8ToI8 (kbs[i]'hlt)) := by rw [Logic.Interface.normInt_u64_eq_emod]; omega
      have hj2 : Logic.Interface.PureEval.normInt .u64 (Logic.Interface.u8ToI8 (kbs[i]'hlt)) < 2 ^ 64 := by rw [Logic.Interface.normInt_u64_eq_emod]; omega
      have hxorLt : ((h + h * 32) % 18446744073709551616) ^^^ (Logic.Interface.PureEval.normInt .u64 (Logic.Interface.u8ToI8 (kbs[i]'hlt))).toNat < 2 ^ 64 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
      wp_step; wp_straight; wp_next IH; iexists (i + 1), (((h + h * 32) % 18446744073709551616) ^^^ (Logic.Interface.PureEval.normInt .u64 (Logic.Interface.u8ToI8 (kbs[i]'hlt))).toNat)
      wp_pure ⟨by omega, hxorLt, by rw [show offk + ((i + 1 : Nat) : Int) = offk + (i : Int) + 1 by omega]; rfl, by simp [Logic.Interface.AbsEnv.restoreScope, Logic.Interface.AbsEnv.update]⟩; iframe
    · have hiEq : i = kbs.length := by omega
      subst hiEq; wp_step; wp_run; iexists h; wp_post
  · iintro ⟨%h, ⟨%hh64, %hvh⟩, HM, Hbs⟩; have hmodLt : h % slots < slots := Nat.mod_lt h (by omega)
    wp_run; iexists (h % slots); wp_pure ⟨by simp [← Int.natCast_emod], hmodLt⟩; iframe

def hashStrSpec (prog : Program) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (slots seed : Nat) : FnSpec GF where
  pre args := iprop(∃ lo hi : Nat, ⌜args = [.ptr bk offk lo hi, .int .u64 kbs.length, .int .u64 slots] ∧ 1 ≤ slots ∧ slots < 2 ^ 64 ∧ ByteRangeOk offk lo hi kbs.length szk⌝ ∗ stackFuel 1 ∗ hashSeedGlobal prog.tags seed ∗ keyBytes M bk offk kbs)
  post _ rv := iprop(∃ res : Nat, ⌜rv = .int .u64 res ∧ res < slots⌝ ∗ stackFuel 1 ∗ hashSeedGlobal prog.tags seed ∗ keyBytes M bk offk kbs)
theorem hash_str_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (slots seed : Nat)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (hashStrSpec prog M bk szk offk kbs slots seed) := by
  have hSeeded := hp.hFn ⟨1, by decide⟩; wp_start; dsimp only [hashSeedGlobal, keyBytes]
  iintro ⟨%lo, %hi, ⟨%ha, %hsl1, %hsl64, %hbr⟩, Hfuel, ⟨%hsd64, Hseed⟩, HM, Hbs⟩; subst ha
  wp_straight; wp_call tu.fns[1]! (hash_str_seeded_holds (GF := GF) prog ext M bk szk offk lo hi kbs slots seed hM hsl1 hsl64 hsd64 hbr)
  iintro %rv ⟨%res, ⟨%hrv, %hlt⟩, HM, Hbs⟩; subst hrv; wp_bind_fuel Hfuel; wp_run; iexists res; wp_post

def hashElemKeySpec (b klen : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr b 0 0 (40 + klen)]⌝ ∗ lift (c99BlockOwned b .libcHeap (40 + klen)))
  post _ rv := iprop(⌜rv = .ptr b 32 0 (40 + klen)⌝ ∗ lift (c99BlockOwned b .libcHeap (40 + klen)))
theorem hash_elem_key_holds (prog : Program) (ext : ExtFn) (b klen : Nat) (hk : 40 + klen < 2 ^ 63) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (hashElemKeySpec b klen) := by wp_start; iintro ⟨%hargs, Hown⟩; subst hargs; wp_run; wp_post

private theorem list_len4 {α : Type} : ∀ (l : List α), l.length = 4 → ∃ a b c d, l = [a, b, c, d]
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

/-- `[4]` `hash_socket`, `[5]` `compare_socket`, `[6]` `compare_bytes`. -/
def hashSocketSpec (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (slots : Nat) : FnSpec GF where
  pre args := iprop(∃ lo hi : Nat, ⌜args = [.ptr bk offk lo hi, .int .u64 kbs.length, .int .u64 slots] ∧ 1 ≤ slots ∧ slots < 2 ^ 31 ∧ keyOkForType 1 kbs ∧ ByteRangeOk offk lo hi kbs.length szk⌝ ∗ keyBytes M bk offk kbs)
  post _ rv := iprop(∃ res : Nat, ⌜rv = .int .u64 res ∧ res < slots⌝ ∗ keyBytes M bk offk kbs)
theorem hash_socket_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (kbs : List UInt8) (slots : Nat)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (hashSocketSpec M bk szk offk kbs slots) := by
  have hExtMemcpy := hp.hExtMemcpy; wp_start; dsimp only [keyBytes]; iintro ⟨⟨%lo, %hi, %hpre, HM, Hbs⟩, Hstk⟩
  obtain ⟨rfl, hsl1, hsl31, hkeyOk, hoff0, hlo, hhi, hsz, hhi63⟩ := hpre; wp_stack1 newBlks hblksLen Hstk => b_stk (Hown, Hal, HbsS)
  by_cases h4 : kbs.length = 4
  · obtain ⟨b0, b1, b2, b3, rfl⟩ := list_len4 kbs h4
    have hnn : 0 ≤ i32Of4 b0 b1 b2 b3 := hkeyOk rfl b0 b1 b2 b3 rfl; have ⟨_, hle31⟩ := i32Of4_bounds b0 b1 b2 b3
    have hBridge := owned_sep_readable_bridge b_stk .stack 4 M bk szk hM
    ihave Hcomb := (lift_sep _ _).mpr $$ [$Hown $HM]; wp_straight; wp_memcpy he.hMem; icases (lift_sep _ _).mp $$ Hcomb with ⟨Hown, HM⟩
    ihave HbsS := lift_byteSlice_bs_cast (bs2 := [b0, b1, b2, b3].map some) (by rfl) $$ HbsS
    icases stack_i32_of_bytes (tags := prog.tags) b_stk b0 b1 b2 b3 $$ [$Hown $Hal $HbsS] with ⟨Hown, Hpt⟩
    have hslPos : (0 : Int) < (slots : Int) := by omega
    have hmod0 : 0 ≤ i32Of4 b0 b1 b2 b3 % (slots : Int) := Int.emod_nonneg _ (Int.ne_of_gt hslPos)
    have hmodLt : i32Of4 b0 b1 b2 b3 % (slots : Int) < (slots : Int) := Int.emod_lt_of_pos _ hslPos
    have htmod : (i32Of4 b0 b1 b2 b3).tmod (slots : Int) = i32Of4 b0 b1 b2 b3 % (slots : Int) := Int.tmod_eq_emod_of_nonneg hnn
    wp_run; ihave HbsS' := stack_i32_to_bytes b_stk _ $$ Hpt; isplitl [Hown HbsS']; (· iapply stackRes_singleton (List.length_replicate ..); iframe)
    iexists (i32Of4 b0 b1 b2 b3 % (slots : Int)).toNat; wp_pure ⟨congrArg (AbsVal.int .u64) (Int.toNat_of_nonneg hmod0).symm, (Int.toNat_lt hmod0).mpr hmodLt⟩; iframe
  · wp_run; isplitl [Hown HbsS]; (· iapply stackRes_singleton (List.length_replicate ..); iframe); iexists 0; wp_pure ⟨rfl, hsl1⟩; iframe

def compareKeySpec (M1 M2 : Heaplet → Prop) (b1 sz1 b2 sz2 : Nat) (o1 o2 : Int) (k1 k2 : List UInt8) : FnSpec GF where
  pre args := iprop(∃ l1 h1 l2 h2 : Nat, ⌜args = [.ptr b1 o1 l1 h1, .int .u64 k1.length, .ptr b2 o2 l2 h2, .int .u64 k2.length] ∧ ByteRangeOk o1 l1 h1 k1.length sz1 ∧ ByteRangeOk o2 l2 h2 k2.length sz2⌝ ∗ keyBytes M1 b1 o1 k1 ∗ keyBytes M2 b2 o2 k2)
  post _ rv := iprop(∃ eq : Nat, ⌜rv = .int .u64 eq ∧ eq ≤ 1⌝ ∗ keyBytes M1 b1 o1 k1 ∗ keyBytes M2 b2 o2 k2)
theorem compare_socket_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (M1 M2 : Heaplet → Prop) (b1 sz1 b2 sz2 : Nat) (o1 o2 : Int) (k1 k2 : List UInt8)
    (hM1 : ∀ h, M1 h → c99ReadableBlock b1 sz1 h) (hM2 : ∀ h, M2 h → c99ReadableBlock b2 sz2 h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (compareKeySpec M1 M2 b1 sz1 b2 sz2 o1 o2 k1 k2) := by
  have hExtMemcpy := hp.hExtMemcpy; wp_start; dsimp only [keyBytes]; iintro ⟨⟨%l1, %h1, %l2, %h2, %hpre, ⟨HM1, Hbs1⟩, HM2, Hbs2⟩, Hstk⟩
  obtain ⟨rfl, ⟨ho1, hl1, hh1, hsz1, hh1_63⟩, ⟨ho2, hl2, hh2, hsz2, hh2_63⟩⟩ := hpre; wp_stack2 newBlks hblksLen Hstk => bs1 (Hown1, Hal1, HbsS1) bs2 (Hown2, Hal2, HbsS2)
  by_cases hk : k1.length = 4 ∧ k2.length = 4
  · obtain ⟨a0, a1, a2, a3, rfl⟩ := list_len4 k1 hk.1; obtain ⟨c0, c1, c2, c3, rfl⟩ := list_len4 k2 hk.2
    have ⟨h1a, h1b⟩ := i32Of4_bounds a0 a1 a2 a3; have ⟨h2a, h2b⟩ := i32Of4_bounds c0 c1 c2 c3
    have hBr1 := owned_sep_readable_bridge bs1 .stack 4 M1 b1 sz1 hM1; have hBr2 := owned_sep_readable_bridge bs2 .stack 4 M2 b2 sz2 hM2
    ihave Hc1 := (lift_sep _ _).mpr $$ [$Hown1 $HM1]; wp_straight; wp_memcpy he.hMem; icases (lift_sep _ _).mp $$ Hc1 with ⟨Hown1, HM1⟩
    ihave Hc2 := (lift_sep _ _).mpr $$ [$Hown2 $HM2]; wp_straight; wp_memcpy he.hMem; icases (lift_sep _ _).mp $$ Hc2 with ⟨Hown2, HM2⟩
    ihave HbsS1 := lift_byteSlice_bs_cast (bs2 := [a0, a1, a2, a3].map some) (by rfl) $$ HbsS1; ihave HbsS2 := lift_byteSlice_bs_cast (bs2 := [c0, c1, c2, c3].map some) (by rfl) $$ HbsS2
    icases stack_i32_of_bytes (tags := prog.tags) bs1 a0 a1 a2 a3 $$ [$Hown1 $Hal1 $HbsS1] with ⟨Hown1, Hpt1⟩
    icases stack_i32_of_bytes (tags := prog.tags) bs2 c0 c1 c2 c3 $$ [$Hown2 $Hal2 $HbsS2] with ⟨Hown2, Hpt2⟩
    generalize i32Of4 a0 a1 a2 a3 = s1 at h1a h1b ⊢; generalize i32Of4 c0 c1 c2 c3 = s2 at h2a h2b ⊢
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    ihave HbsS1' := stack_i32_to_bytes bs1 _ $$ Hpt1; ihave HbsS2' := stack_i32_to_bytes bs2 _ $$ Hpt2
    ihave Hsr : stackRes [bs1, bs2] $$ [Hown1 HbsS1' Hown2 HbsS2']; · (iapply stackRes_pair_bytes (List.length_replicate ..) (List.length_replicate ..); iframe)
    let eq : Nat := if s1 = s2 then 1 else 0
    iapply Logic.wpA_ret_pure_frame (av := .int .u64 eq) (av' := .int .u64 eq)
      (by by_cases hse : s1 = s2
          · subst hse; simp only [Logic.Interface.PureEval.evalExpr, Logic.Interface.AbsEnv.update, show ("__t3" == "__t4") = false from rfl, show ("__t3" == "__t3") = true from rfl, show ("__t4" == "__t4") = true from rfl, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, Logic.Interface.evalIntBin_i32_eq h1a h1b h1a h1b, beq_self_eq_true, eq, Logic.Interface.evalCast_u64_of_int (k := .i32) (v := 1) (by decide) (by decide)]; rfl
          · have hne : (s1 == s2) = false := beq_false_of_ne hse
            simp only [Logic.Interface.PureEval.evalExpr, Logic.Interface.AbsEnv.update, show ("__t3" == "__t4") = false from rfl, show ("__t3" == "__t3") = true from rfl, show ("__t4" == "__t4") = true from rfl, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, Logic.Interface.evalIntBin_i32_eq h1a h1b h2a h2b, hne, eq, hse, Logic.Interface.evalCast_u64_of_int (k := .i32) (v := 0) (by decide) (by decide)]; rfl)
      (by rw [hrty]; exact Logic.Interface.evalCast_u64_of_bounds (by omega) (by dsimp [eq]; split <;> decide))
    iintro _; isplitl [Hsr]; (· iexact Hsr); iexists eq; wp_pure ⟨rfl, by dsimp [eq]; split <;> omega⟩; iframe
  · ihave Hsr : stackRes [bs1, bs2] $$ [Hown1 HbsS1 Hown2 HbsS2]; · (iapply stackRes_pair_bytes (List.length_replicate ..) (List.length_replicate ..); iframe)
    by_cases hk1 : k1.length = 4
    · have hk2 : k2.length ≠ 4 := fun h => hk ⟨hk1, h⟩; wp_run; isplitl [Hsr]; (· iexact Hsr); iexists 0; wp_post
    · wp_run; isplitl [Hsr]; (· iexact Hsr); iexists 0; wp_post

theorem compare_bytes_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (M1 M2 : Heaplet → Prop) (b1 sz1 b2 sz2 : Nat) (o1 o2 : Int) (k1 k2 : List UInt8)
    (hM1 : ∀ h, M1 h → c99ReadableBlock b1 sz1 h) (hM2 : ∀ h, M2 h → c99ReadableBlock b2 sz2 h) : ⊢ fnHolds (GF := GF) prog ext tu.fns[6]! (compareKeySpec M1 M2 b1 sz1 b2 sz2 o1 o2 k1 k2) := by
  have hExtMemcmp := hp.hExtMemcmp; wp_start; dsimp only [keyBytes]; iintro ⟨%l1, %h1, %l2, %h2, %hpre, ⟨HM1, Hbs1⟩, HM2, Hbs2⟩
  obtain ⟨rfl, ⟨ho1, hl1, hh1, hsz1, hh1_63⟩, ⟨ho2, hl2, hh2, hsz2, hh2_63⟩⟩ := hpre
  by_cases hlen : k1.length = k2.length
  · wp_straight; wp_memcmp he.hMemcmp
    · iapply reads_and; isplit
      · iapply reads_memReadable_of_readable_slice hM1 ho1 hl1 hh1 hsz1 (Nat.le_refl _); isplit; (· iexact HM1); iexact Hbs1
      · iapply reads_memReadable_of_readable_slice (kbs := k2) hM2 ho2 hl2 (by omega) hsz2 (by omega); isplit; (· iexact HM2); iexact Hbs2
    iintro %r %hr; by_cases hz : r = 0
    · subst hz; wp_run; iexists 1; wp_pure ⟨rfl, by omega⟩; iframe
    · wp_run; iexists 0; wp_pure ⟨rfl, by omega⟩; iframe
  · wp_run; iexists 0; wp_pure ⟨rfl, by omega⟩; iframe

/-- `[7]` `hash_get_functions`, `[8]` `hash_key_is_valid`, `[9]` `Curl_hash_init`, `[10]` `hash_elem_create`. -/
def hashGetFunctionsSpec (prog : Program) (htype : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [.int .u8 htype]⌝)
  post _ rv := iprop(∃ bHf : Nat, ⌜rv = .ptr bHf (((if htype < 2 then htype else 0) * 16 : Nat) : Int) 0 32⌝ ∗ roMemTable prog bHf 32 8 hashFuncsBytes)
theorem hash_get_functions_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (htype : Nat) (h256 : htype < 256) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[7]! (hashGetFunctionsSpec prog htype) := by
  have hSzF := hp.szFuncs; have hAlF := hp.alFuncs
  have hGsz : max 1 (sizeofTy prog.tags (tu.globals[2]!).ty) = 32 := by simp [tu, sizeofTy, hp.hTagF, hashFuncsLayout]
  have hGal : max 1 (alignofTy prog.tags (tu.globals[2]!).ty) = 8 := by simp [tu, alignofTy, hp.hTagF, hashFuncsLayout]
  wp_start; iintro %ha; subst ha; iapply wpA_intro_roMemGlobal hp.hGlobFuncs rfl rfl (hashFuncsBytes_eval hp) hGsz hGal; iintro %bHf Hrg Hrt
  by_cases hlt : htype < 2
  · rcases (show htype = 0 ∨ htype = 1 by omega) with rfl | rfl <;> (wp_run; iexists bHf; wp_post)
  · wp_run; iexists bHf; simp [hlt]; wp_post

def hashKeyIsValidSpec (htype klen : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [.int .u8 htype, .int .u64 klen]⌝)
  post _ rv := iprop(⌜rv = .bool (decide (htype = 0 ∨ (htype = 1 ∧ klen = 4)))⌝)
theorem hash_key_is_valid_holds (prog : Program) (ext : ExtFn) (htype klen : Nat) (h256 : htype < 256) (hk : klen < 2 ^ 64) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[8]! (hashKeyIsValidSpec htype klen) := by
  wp_start; iintro %ha; subst ha
  by_cases h0 : htype = 0; · (subst h0; wp_run; wp_post)
  by_cases h1 : htype = 1
  · subst h1; by_cases hk4 : klen = 4
    · subst hk4; wp_run; wp_post
    · wp_run; simp [hk4]; wp_post
  · wp_run; simp [h0, h1]; wp_post

def hashInitSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (slots htype : Nat) (dtor : AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr, .int .u64 slots, .int .u32 htype, dtor] ∧ h.ok 40 ∧ 1 ≤ slots ∧ slots * 8 < 2 ^ 63 ∧ htype < 2 ∧ (htype = 1 → slots < 2 ^ 31)⌝ ∗
    lift (c99BlkSizeGe h.b h.hi) ∗ (∃ t0, fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "table" elemPtrPtrTy t0) ∗ (∃ d0, fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy d0) ∗
    (∃ sl0, fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "slots" (.int .u64) sl0) ∗ (∃ sz0, fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) sz0) ∗ (∃ ty0, fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "type" (.int .u8) ty0) ∗ hashDtorValid prog ext P_ctx V df dtor)
  post _ rv := iprop(⌜rv = .void⌝ ∗ hashInv prog ext P_ctx V df h { slots := slots, htype := htype, dtor := dtor, table? := none })
theorem Curl_hash_init_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (slots htype : Nat) (dtor : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (hashInitSpec prog ext P_ctx V df h slots htype dtor) := by
  wp_start; iintro ⟨%hp, Hge, ⟨%t0, Ht⟩, ⟨%d0, Hd⟩, ⟨%sl0, Hsl⟩, ⟨%sz0, Hsz⟩, ⟨%ty0, Hty⟩, Hdv⟩
  obtain ⟨rfl, ⟨ho, hlo, hhi, hhi63⟩, hsl1, hsl63, hty2, hty1⟩ := hp; icases hashDtorValid_ok $$ Hdv with ⟨%hdtOk, Hdv⟩
  wp_run; wp_pure rfl; iapply hashInv_intro_none hsl1 hsl63 hty2 hty1 ⟨ho, hlo, hhi, hhi63⟩; dsimp only [hashFields]; iframe

def hashElemCreateSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (M : Heaplet → Prop) (bk : Nat) (offk : Int) (lo hi : Nat) (kbs : List UInt8) (p edtor : AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [.ptr bk offk lo hi, .int .u64 kbs.length, p, edtor]⌝ ∗ stackFuel 1 ∗ lift (c99GlobalPointsTo prog.tags ⟨none, "Curl_cmalloc"⟩ cmallocTy (some (.fnPtr ⟨none, "malloc"⟩ cmallocTy))) ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)) ∗ optElemDtorValid prog ext P_ctx V df edtor ∗ optPayload V p)
  post _ rv := iprop(stackFuel 1 ∗ lift (c99GlobalPointsTo prog.tags ⟨none, "Curl_cmalloc"⟩ cmallocTy (some (.fnPtr ⟨none, "malloc"⟩ cmallocTy))) ∗ lift M ∗ lift (c99ByteSlice bk offk (kbs.map some)) ∗
    ((⌜rv = .null⌝ ∗ optElemDtorValid prog ext P_ctx V df edtor ∗ optPayload V p) ∨ (∃ bNew : Nat, ⌜rv = .ptr bNew 0 0 (40 + kbs.length)⌝ ∗ hashElem prog ext P_ctx V df { b := bNew, key := kbs, ptr := p, edtor := edtor } .null)))
theorem hash_elem_create_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat)
    (M : Heaplet → Prop) (bk szk : Nat) (offk : Int) (lo hi : Nat) (kbs : List UInt8) (p edtor : AbsVal)
    (hM : ∀ h, M h → c99ReadableBlock bk szk h) (hk63 : 40 + kbs.length < 2 ^ 63) (hpOk : isPtrOrNull p) (hbr : ByteRangeOk offk lo hi kbs.length szk) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[10]! (hashElemCreateSpec prog ext P_ctx V df M bk offk lo hi kbs p edtor) := by
  have hExtMalloc := hp.hExtMalloc; have hExtMemcpy := hp.hExtMemcpy; have hElemKey := hp.hFn ⟨3, by decide⟩; obtain ⟨hoff0, hlo, hhi, hsz, hhi63⟩ := hbr
  wp_start; iintro ⟨%ha, Hfuel, Hmal, HM, HbsK, Hed, Hpay⟩; subst ha; icases optElemDtorValid_ok $$ Hed with ⟨%hedOk, Hed⟩
  wp_straight; wp_malloc he.hAlloc
  · wp_run; iframe; ileft; wp_pure rfl; iframe
  · iintro %bNew Hown Hbs; icases hashElem_of_malloc hp.hTagE bNew kbs.length hk63 $$ [$Hown $Hbs] with ⟨Hown, Hge, Hnx, Hptr, Hdt, Hkl, HkSlice, Htail⟩
    wp_straight; wp_call tu.fns[3]! (hash_elem_key_holds (GF := GF) prog ext bNew kbs.length hk63); iintro %rvK ⟨%hrvK, Hown⟩; subst hrvK; wp_bind_fuel Hfuel
    have hBr := owned_sep_readable_bridge bNew .libcHeap (40 + kbs.length) M bk szk hM
    ihave Hcomb := (lift_sep _ _).mpr $$ [$Hown $HM]; wp_straight; wp_memcpy he.hMem; icases (lift_sep _ _).mp $$ Hcomb with ⟨Hown, HM⟩
    ihave HkSlice := lift_byteSlice_bs_cast (bs2 := kbs.map some) (by simp) $$ HkSlice
    wp_run; iframe; iright; iexists bNew; wp_pure rfl; iapply hashElem_intro (nxt := .null) hk63 trivial hpOk hedOk; dsimp only [elemCoreFields]; iframe

/-- `[11]` `hash_elem_clear_ptr`, `[12]` `hash_elem_destroy`, `[13]` `hash_elem_unlink`, `[14]` `hash_elem_link`. -/
def hashElemClearPtrSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (dtor : AbsVal) (e : ElemInfo) (nxt : AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr, elemPtr e] ∧ h.ok 40⌝ ∗ stackFuel (df + 1) ∗ P_ctx ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some dtor) ∗ hashDtorValid prog ext P_ctx V df dtor ∗ hashElem prog ext P_ctx V df e nxt)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel (df + 1) ∗ P_ctx ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some dtor) ∗ hashDtorValid prog ext P_ctx V df dtor ∗ hashElem prog ext P_ctx V df { e with ptr := .null } nxt)
theorem hash_elem_clear_ptr_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (dtor : AbsVal) (e : ElemInfo) (nxt : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[11]! (hashElemClearPtrSpec prog ext P_ctx V df h dtor e nxt) := by
  have hElemKey := hp.hFn ⟨3, by decide⟩; rcases e with ⟨eb, ek, ep, eed⟩
  wp_start; dsimp only [elemPtr, hashElem, hashElemCore, elemCoreFields, optPayload]
  iintro ⟨⟨%ha, %ho, %hlo, %hhi, %hhi63⟩, Hfuel, Hctx, Hhge, Hhdt, HdtV, ⟨⟨%hk63, %hnxOk, %hpOk, %hedOk⟩, Hown, Hge, Hnx, Hptr, Hed, Hkl, Hkbs, Htail⟩, HedV, Hpay⟩; subst ha
  icases Hpay with (%hpNull | ⟨%hpNe, HV⟩)
  · subst hpNull; wp_run; iframe; wp_pure rfl; wp_pure ⟨hk63, hnxOk, trivial, hedOk⟩; ileft; ipureintro; rfl
  · obtain ⟨bp, op, lp, hp', rfl⟩ : ∃ bp op lp hp', ep = .ptr bp op lp hp' := by cases ep with | null => exact (hpNe rfl).elim | ptr bp op lp hp' => exact ⟨bp, op, lp, hp', rfl⟩ | _ => simp [isPtrOrNull] at hpOk
    dsimp only [optElemDtorValid]; icases HedV with (%hedNull | ⟨%eFn, ⟨%hedEq, %hcfE⟩, #HeFn⟩)
    · subst hedNull; dsimp only [hashDtorValid]; icases HdtV with ⟨%hFn, ⟨%hdtEq, %hcfH⟩, #HhFn⟩; subst hdtEq
      wp_straight; wp_call_hyp hFn HhFn; isplitl [Hfuel Hctx HV]; (· iexists (.ptr bp op lp hp'); wp_post)
      iintro %_ ⟨%_, Hfuel, Hctx⟩; wp_bind_fuel Hfuel; wp_run; iframe; wp_pure rfl; isplitr; (· iexists hFn; wp_pure ⟨rfl, hcfH⟩; imodintro; iexact HhFn)
      wp_pure ⟨hk63, hnxOk, trivial, hedOk⟩; isplitr; (· ileft; ipureintro; rfl); ileft; ipureintro; rfl
    · subst hedEq; ihave HeFn1 := BI.forall_elim eb $$ HeFn; ihave HeFnSpec := BI.forall_elim ek $$ HeFn1
      wp_straight; wp_call tu.fns[3]! (hash_elem_key_holds (GF := GF) prog ext eb ek.length hk63); iintro %rvK ⟨%hrvK, Hown⟩; subst hrvK; wp_bind_fuel Hfuel
      wp_straight; wp_call_hyp eFn HeFnSpec; isplitl [Hfuel Hctx HV Hge Hkbs]; (· iexists (.ptr bp op lp hp'); wp_post)
      iintro %_ ⟨%_, Hfuel, Hctx, Hge, Hkbs⟩; wp_bind_fuel Hfuel; wp_run; iframe; wp_pure rfl
      wp_pure ⟨hk63, hnxOk, trivial, hedOk⟩; isplitr; (· iright; iexists eFn; wp_pure ⟨rfl, hcfE⟩; imodintro; iexact HeFn); ileft; ipureintro; rfl

def hashElemDestroySpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (dtor : AbsVal) (e : ElemInfo) (nxt : AbsVal) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr, elemPtr e] ∧ h.ok 40⌝ ∗ stackFuel (df + 2) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some dtor) ∗ hashDtorValid prog ext P_ctx V df dtor ∗ hashElem prog ext P_ctx V df e nxt)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel (df + 2) ∗ cfreeGlobal prog.tags ∗ P_ctx ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "dtor" hashDtorTy (some dtor) ∗ hashDtorValid prog ext P_ctx V df dtor)
theorem hash_elem_destroy_holds (prog : Program) (ext : ExtFn) (hp : HashProg prog) (he : HashExt ext) (P_ctx : IProp GF) (V : AbsVal → IProp GF) (df : Nat) (h : Slot) (dtor : AbsVal) (e : ElemInfo) (nxt : AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[12]! (hashElemDestroySpec prog ext P_ctx V df h dtor e nxt) := by
  have hClear := hp.hFn ⟨11, by decide⟩; have hExtFree := hp.hExtFree
  wp_start; dsimp only [cfreeGlobal, elemPtr]; iintro ⟨⟨%ha, %ho, %hlo, %hhi, %hhi63⟩, Hfuel, Hfr, Hctx, Hhge, Hhdt, HdtV, Helem⟩; subst ha
  wp_straight; wp_call tu.fns[11]! (hash_elem_clear_ptr_holds (GF := GF) prog ext hp P_ctx V df h dtor e nxt)
  iintro %_ ⟨%_, Hfuel, Hctx, Hhge, Hhdt, HdtV, Helem⟩; wp_bind_fuel Hfuel
  dsimp only [hashElem]; icases Helem with ⟨Hcore, -, -⟩; icases hashElemCore_to_free hp.hTagE { e with ptr := .null } nxt $$ Hcore with ⟨Hown, Hbs⟩
  wp_straight; wp_free he.hAlloc; wp_run; wp_post

def hashElemUnlinkSpec (prog : Program) (h a : Slot) (e : ElemInfo) (nxt : AbsVal) (sz : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr, a.toPtr, .ptr e.b 0 0 (40 + e.key.length)]⌝ ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) (some (.int .u64 sz)) ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (.ptr e.b 0 0 (40 + e.key.length)))) ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt))
  post _ rv := iprop(⌜rv = .void⌝ ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) (some (.int .u64 (sz - 1))) ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some nxt)) ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some nxt))
theorem hash_elem_unlink_holds (prog : Program) (ext : ExtFn) (h a : Slot) (e : ElemInfo) (nxt : AbsVal) (sz : Nat) (hh : h.ok 40) (ha : a.ok 8) (hsz1 : 1 ≤ sz) (hsz64 : sz < 2 ^ 64) (hnxOk : isPtrOrNull nxt) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[13]! (hashElemUnlinkSpec prog h a e nxt sz) := by
  obtain ⟨ho, hlo, hhi, hhi63⟩ := hh; obtain ⟨ao, alo, ahi, ahi63⟩ := ha; wp_start; iintro ⟨%hargs, Hhge, Hhsz, Hage, Hapt, Hege, Henx⟩; subst hargs; wp_run; wp_post

def hashElemLinkSpec (prog : Program) (h a : Slot) (e : ElemInfo) (oldHd oldNx : AbsVal) (sz : Nat) : FnSpec GF where
  pre args := iprop(⌜args = [h.toPtr, a.toPtr, .ptr e.b 0 0 (40 + e.key.length)]⌝ ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) (some (.int .u64 sz)) ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some oldHd)) ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some oldNx))
  post _ rv := iprop(⌜rv = .void⌝ ∗ lift (c99BlkSizeGe h.b h.hi) ∗ fieldPt prog.tags h.b h.off h.lo h.hi "Curl_hash" "size" (.int .u64) (some (.int .u64 (sz + 1))) ∗ lift (c99BlkSizeGe a.b a.hi) ∗ lift (c99PointsTo prog.tags a.b a.off elemPtrTy (some (.ptr e.b 0 0 (40 + e.key.length)))) ∗ lift (c99BlkSizeGe e.b (40 + e.key.length)) ∗ fieldPt prog.tags e.b 0 0 (40 + e.key.length) "Curl_hash_element" "next" elemPtrTy (some oldHd))
theorem hash_elem_link_holds (prog : Program) (ext : ExtFn) (h a : Slot) (e : ElemInfo) (oldHd oldNx : AbsVal) (sz : Nat) (hh : h.ok 40) (ha : a.ok 8) (hsz64 : sz + 1 < 2 ^ 64) (hhdOk : isPtrOrNull oldHd) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[14]! (hashElemLinkSpec prog h a e oldHd oldNx sz) := by
  obtain ⟨ho, hlo, hhi, hhi63⟩ := hh; obtain ⟨ao, alo, ahi, ahi63⟩ := ha; wp_start; iintro ⟨%hargs, Hhge, Hhsz, Hage, Hapt, Hege, Henx⟩; subst hargs; wp_run; wp_post

end
end Curl.IrisProof.Hash
