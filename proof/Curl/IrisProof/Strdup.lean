import Logic.Auto
import Curl.Code.All.Lib__curlx__strdup
import Musl.All.Src__string__explicit_bzero

/-!
# `curl/lib/curlx/strdup.c` + musl `explicit_bzero` on the Iris-based logic (`Curl.IrisProof.Strdup`)

Verifies all 4 functions of `Curl.Code.All.Lib__curlx__strdup.tu` together with musl's
`explicit_bzero` (`Musl.All.Src__string__explicit_bzero.tu`):
* `explicit_bzero` — zeroes `n` bytes via `memset(d, 0, n)`
* `curlx_memdup` — heap-duplicates `length` bytes via `Curl_cmalloc` + `memcpy`
* `curlx_memdup0` — heap-duplicates `length` bytes + trailing NUL via `Curl_cmalloc` + `memcpy`
* `curlx_memzero` — null-safe wrapper around `explicit_bzero`
* `curlx_strzero` — null-safe `strlen` + `explicit_bzero`
-/

namespace Curl.IrisProof.Strdup

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Logic.Interface.Libc (AllocAxioms MemStrAxioms)
open Curl.Code.All.Lib__curlx__strdup

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- The `Curl_cmalloc` global pointing to C11 `malloc`. -/
abbrev cmallocTy : CTy := .fnPtr (.ptr .void) [.int .u64] false

/-- `Curl_cmalloc` global slot holding `malloc`. -/
def cmallocGlobal (tags : TypeEnv) : IProp GF :=
  lift (c99GlobalPointsTo tags ⟨none, "Curl_cmalloc"⟩ cmallocTy
    (some (.fnPtr ⟨none, "malloc"⟩ cmallocTy)))

/-- Specification of musl `void explicit_bzero(void *d, size_t n)`. -/
def explicitBzeroSpec (bd dsz : Nat) (doff : Int) (dstBs : List (Option UInt8))
    (M : Heaplet → Prop) (n : Nat) : FnSpec GF where
  pre args := iprop(
    ⌜∃ dlo dhi, args = [.ptr bd doff dlo dhi, .int .u64 n] ∧
      n ≤ dstBs.length ∧ n < 2 ^ 63 ∧
      0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + n ≤ dhi ∧ dhi ≤ dsz⌝ ∗
    lift M ∗ lift (c99ByteSlice bd doff dstBs))
  post _ rv := iprop(⌜rv = .void⌝ ∗
    lift M ∗ lift (c99ByteSlice bd doff (List.replicate n (some 0) ++ dstBs.drop n)))

/-- Specification of `void *curlx_memdup(const void *src, size_t length)`. -/
def memdupSpec (tags : TypeEnv) (bs ssz : Nat) (soff : Int) (wSrc : Bool)
    (srcBs : List (Option UInt8)) : FnSpec GF where
  pre args := iprop(
    ⌜∃ slo shi, args = [.ptr bs soff slo shi, .int .u64 srcBs.length] ∧
      srcBs.length < 2 ^ 63 ∧
      0 ≤ soff ∧ slo ≤ soff.toNat ∧ soff.toNat + srcBs.length ≤ shi ∧ shi ≤ ssz⌝ ∗
    cmallocGlobal tags ∗ lift (c99SharedBlock bs ssz wSrc) ∗ lift (c99ByteSlice bs soff srcBs))
  post _ rv := iprop(
    (⌜rv = .null⌝ ∨
      ∃ bNew : Nat, ⌜rv = .ptr bNew 0 0 srcBs.length⌝ ∗
        lift (c99BlockOwned bNew .libcHeap srcBs.length) ∗ lift (c99ByteSlice bNew 0 srcBs)) ∗
    cmallocGlobal tags ∗ lift (c99SharedBlock bs ssz wSrc) ∗ lift (c99ByteSlice bs soff srcBs))

/-- Specification of `void *curlx_memdup0(const char *src, size_t length)`. -/
def memdup0Spec (tags : TypeEnv) (bs ssz : Nat) (soff : Int) (wSrc : Bool)
    (srcBs : List (Option UInt8)) : FnSpec GF where
  pre args := iprop(
    ⌜∃ slo shi, args = [.ptr bs soff slo shi, .int .u64 srcBs.length] ∧
      srcBs.length + 1 < 2 ^ 63 ∧
      0 ≤ soff ∧ slo ≤ soff.toNat ∧ soff.toNat + srcBs.length ≤ shi ∧ shi ≤ ssz⌝ ∗
    cmallocGlobal tags ∗ lift (c99SharedBlock bs ssz wSrc) ∗ lift (c99ByteSlice bs soff srcBs))
  post _ rv := iprop(
    (⌜rv = .null⌝ ∨
      ∃ bNew : Nat, ⌜rv = .ptr bNew 0 0 (srcBs.length + 1)⌝ ∗
        lift (c99BlockOwned bNew .libcHeap (srcBs.length + 1)) ∗
        lift (c99ByteSlice bNew 0 (srcBs ++ [some 0]))) ∗
    cmallocGlobal tags ∗ lift (c99SharedBlock bs ssz wSrc) ∗ lift (c99ByteSlice bs soff srcBs))

/-- Specification of `void curlx_memzero(void *buf, size_t size)`. -/
def memzeroSpec (bd dsz : Nat) (doff : Int) (dstBs : List (Option UInt8))
    (M : Heaplet → Prop) (n : Nat) : FnSpec GF where
  pre args := iprop(
    (⌜args = [.null, .int .u64 n] ∧ n < 2 ^ 64⌝ ∗ stackFuel 1) ∨
    (⌜∃ dlo dhi, args = [.ptr bd doff dlo dhi, .int .u64 n] ∧
      n ≤ dstBs.length ∧ n < 2 ^ 63 ∧
      0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + n ≤ dhi ∧ dhi ≤ dsz⌝ ∗
      stackFuel 1 ∗ lift M ∗ lift (c99ByteSlice bd doff dstBs)))
  post args rv := match args with
    | [.null, _] => iprop(⌜rv = .void⌝ ∗ stackFuel 1)
    | [.ptr _ _ _ _, _] => iprop(⌜rv = .void⌝ ∗ stackFuel 1 ∗
        lift M ∗ lift (c99ByteSlice bd doff (List.replicate n (some 0) ++ dstBs.drop n)))
    | _ => iprop(False)

/-- Specification of `void curlx_strzero(void *buf)`. -/
def strzeroSpec (bd dsz : Nat) (doff : Int) (str : List UInt8) (M : Heaplet → Prop) : FnSpec GF where
  pre args := iprop(
    (⌜args = [.null]⌝ ∗ stackFuel 1) ∨
    (⌜∃ dlo dhi, args = [.ptr bd doff dlo dhi] ∧
      str.all (· != 0) = true ∧ str.length < 2 ^ 63 ∧
      0 ≤ doff ∧ dlo ≤ doff.toNat ∧ doff.toNat + str.length + 1 ≤ dhi ∧ dhi ≤ dsz⌝ ∗
      stackFuel 1 ∗ lift M ∗ lift (c99ByteSlice bd doff (str.map some ++ [some 0]))))
  post args rv := match args with
    | [.null] => iprop(⌜rv = .void⌝ ∗ stackFuel 1)
    | [.ptr _ _ _ _] => iprop(⌜rv = .void⌝ ∗ stackFuel 1 ∗
        lift M ∗ lift (c99ByteSlice bd doff (List.replicate str.length (some 0) ++ [some 0])))
    | _ => iprop(False)

private theorem memdup0_slice_pos (srcBs : List (Option UInt8)) :
    (srcBs ++ (List.replicate (srcBs.length + 1) (none : Option UInt8)).drop srcBs.length).take srcBs.length ++
      [some 0] ++
      (srcBs ++ (List.replicate (srcBs.length + 1) (none : Option UInt8)).drop srcBs.length).drop (srcBs.length + 1) =
    srcBs ++ [some 0] := by
  simp [List.drop_replicate, List.drop_append]

/-- `musl/src/string/explicit_bzero.c:explicit_bzero`. -/
theorem explicit_bzero_holds (prog : Program) (ext : ExtFn)
    (bd dsz : Nat) (doff : Int) (dstBs : List (Option UInt8)) (M : Heaplet → Prop) (n : Nat)
    (hExtMemset : prog.findFn? ⟨none, "memset"⟩ = none)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bd dsz h) :
    ⊢ fnHolds (GF := GF) prog ext Musl.All.Src__string__explicit_bzero.tu.fns[0]!
        (explicitBzeroSpec bd dsz doff dstBs M n) := by
  wp_start
  iintro ⟨%hp, HM, Hdst⟩
  obtain ⟨dlo, dhi, rfl, hnLe, hn63, hoff, hdlo, hdhi, hdsz⟩ := hp
  wp_straight
  wp_memset hMem
  wp_run; wp_post

/-- `lib/curlx/strdup.c:curlx_memdup`. -/
theorem curlx_memdup_holds (prog : Program) (ext : ExtFn)
    (bs ssz : Nat) (soff : Int) (wSrc : Bool) (srcBs : List (Option UInt8))
    (hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none)
    (hExtMemcpy : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (memdupSpec prog.tags bs ssz soff wSrc srcBs) := by
  wp_start
  dsimp only [cmallocGlobal]
  iintro ⟨%hp, Hgl, Hsh, Hsrc⟩
  obtain ⟨slo, shi, rfl, hs63, hsoff, hslo, hshi, hssz⟩ := hp
  wp_straight
  wp_malloc hAlloc
  · wp_run
    isplitl []
    · ileft; ipureintro; rfl
    · wp_post
  · iintro %bNew Hown Hdst
    wp_straight
    wp_memcpy hMem
    wp_run
    isplitl [Hown Hdst]
    · iright; iexists bNew
      simp only [List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
      wp_post
    · wp_post

/-- `lib/curlx/strdup.c:curlx_memdup0`. -/
theorem curlx_memdup0_holds (prog : Program) (ext : ExtFn)
    (bs ssz : Nat) (soff : Int) (wSrc : Bool) (srcBs : List (Option UInt8))
    (hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none)
    (hExtMemcpy : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (memdup0Spec prog.tags bs ssz soff wSrc srcBs) := by
  wp_start
  dsimp only [cmallocGlobal]
  iintro ⟨%hp, Hgl, Hsh, Hsrc⟩
  obtain ⟨slo, shi, rfl, hs63, hsoff, hslo, hshi, hssz⟩ := hp
  wp_straight
  wp_malloc hAlloc
  · wp_run
    isplitl []
    · ileft; ipureintro; rfl
    · wp_post
  · iintro %bNew Hown Hdst
    wp_straight
    by_cases hlen : srcBs.length = 0
    · obtain rfl : srcBs = [] := List.eq_nil_of_length_eq_zero hlen
      wp_run
      isplitl [Hown Hdst]
      · iright; iexists bNew
        isplitr; · (ipureintro; rfl)
        isplitl [Hown]; · iexact Hown
        rw [show ([] : List (Option UInt8)) ++ [some 0] =
          List.take 0 (List.replicate (([]: List (Option UInt8)).length + 1) none) ++ [some 0] ++
          List.drop (0 + 1) (List.replicate (([]: List (Option UInt8)).length + 1) none) from rfl]
        iexact Hdst
      · wp_post
    · wp_straight
      wp_memcpy hMem
      wp_run
      isplitl [Hown Hdst]
      · iright; iexists bNew; rw [memdup0_slice_pos]; wp_post
      · wp_post

/-- `lib/curlx/strdup.c:curlx_memzero`. -/
theorem curlx_memzero_holds (prog : Program) (ext : ExtFn)
    (bd dsz : Nat) (doff : Int) (dstBs : List (Option UInt8)) (M : Heaplet → Prop) (n : Nat)
    (hBzeroFind : prog.findFn? ⟨none, "explicit_bzero"⟩ =
      some Musl.All.Src__string__explicit_bzero.tu.fns[0]!)
    (hExtMemset : prog.findFn? ⟨none, "memset"⟩ = none)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bd dsz h) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (memzeroSpec bd dsz doff dstBs M n) := by
  have hBzero := explicit_bzero_holds (GF := GF) prog ext bd dsz doff dstBs M n hExtMemset hMem hM
  wp_start
  iintro (⟨%hp, Hfuel⟩ | ⟨%hp, Hfuel, HM, Hdst⟩)
  · obtain ⟨rfl, hn64⟩ := hp; wp_run; wp_post
  · obtain ⟨dlo, dhi, rfl, hnLe, hn63, hoff, hdlo, hdhi, hdsz⟩ := hp
    wp_straight
    wp_call Musl.All.Src__string__explicit_bzero.tu.fns[0]! hBzero
    · exact ⟨dlo, dhi, ⟨rfl, rfl⟩, by omega, by omega, hdsz⟩
    · iintro %rv ⟨%hrv, HM, Hdst⟩; subst hrv; wp_bind; iintro Hfuel
      wp_run; wp_post

/-- `lib/curlx/strdup.c:curlx_strzero`. -/
theorem curlx_strzero_holds (prog : Program) (ext : ExtFn)
    (bd dsz : Nat) (doff : Int) (str : List UInt8) (M : Heaplet → Prop)
    (hBzeroFind : prog.findFn? ⟨none, "explicit_bzero"⟩ =
      some Musl.All.Src__string__explicit_bzero.tu.fns[0]!)
    (hExtStrlen : prog.findFn? ⟨none, "strlen"⟩ = none)
    (hExtMemset : prog.findFn? ⟨none, "memset"⟩ = none)
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hM : ∀ h, M h → c99WritableBlock bd dsz h) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (strzeroSpec bd dsz doff str M) := by
  have hBzero := explicit_bzero_holds (GF := GF) prog ext bd dsz doff
    (str.map some ++ [some 0]) M str.length hExtMemset hMem hM
  wp_start
  iintro (⟨%hp, Hfuel⟩ | ⟨%hp, Hfuel, HM, Hdst⟩)
  · subst hp; wp_run; wp_post
  · obtain ⟨dlo, dhi, rfl, hNoNul, hStr63, hoff, hdlo, hdhi, hdsz⟩ := hp
    wp_straight
    wp_strlen hMem
    wp_straight
    wp_call Musl.All.Src__string__explicit_bzero.tu.fns[0]! hBzero
    · exact ⟨dlo, dhi, ⟨rfl, rfl⟩, by omega, by omega, hdsz⟩
    · iintro %rv ⟨%hrv, HM, Hdst⟩; subst hrv; wp_bind; iintro Hfuel
      wp_run
      have hdrop : (str.map some ++ [some 0]).drop str.length = [some 0] := by simp
      rw [hdrop]; wp_post

end

end Curl.IrisProof.Strdup
