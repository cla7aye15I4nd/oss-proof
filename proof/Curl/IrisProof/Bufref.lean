import Logic.Auto
import Curl.Code.All.Lib__bufref
import Curl.IrisProof.Strdup

/-!
# `curl/lib/bufref.c` on the Iris-based logic (`Curl.IrisProof.Bufref`)

Verifies all 7 functions of `Curl.Code.All.Lib__bufref.tu` with a higher-order Iris destructor
invariant supporting arbitrary user-supplied callbacks `void (*dtor)(void *)` and `CURL_UNCONST`:
* `Curl_bufref_init`, `Curl_bufref_free`, `Curl_bufref_set`, `Curl_bufref_uptr`,
  `Curl_bufref_ptr`, `Curl_bufref_len`, `Curl_bufref_memdup0`.
-/

namespace Curl.IrisProof.Bufref

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Logic.Interface.Libc (AllocAxioms MemStrAxioms)
open Curl.Code.All.Lib__bufref Curl.IrisProof.Strdup

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- Signature `void (*)(void *)` of a `bufref` destructor callback. -/
abbrev dtorTy : CTy := .fnPtr .void [.ptr .void] false

/-- Higher-order Iris specification for `void dtor(void *p)`: consumes owned resource `R` and
preserves caller context `P_ctx` (e.g. `Curl_cfree`). -/
def bufrefDtorSpec (p : AbsVal) (R P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(⌜args = [p]⌝ ∗ R ∗ P_ctx)
  post _ rv := iprop(⌜rv = .void⌝ ∗ P_ctx)

/-- Destructor payload held in a `bufref`: when both `ptr` and `dtor` are non-null, `dtor` is a
callable program function whose `fnHolds` destroys an existentially packaged `R` that also
witnesses `c99LivePtr ptr` (via additive `∧`) for `CURL_UNCONST`. -/
def bufrefPayload (prog : Program) (ext : ExtFn) (ptr dtor : AbsVal) (P_ctx : IProp GF) :
    IProp GF :=
  iprop(⌜ptr = .null ∨ dtor = .null⌝ ∨
    ∃ (dtorFn : Core.FnDef) (R : IProp GF),
      ⌜dtor = .fnPtr dtorFn.sym dtorTy ∧
        CallableFn prog dtorFn.sym .void [.ptr .void] false dtorFn⌝ ∗
      (lift (c99LivePtr ptr) ∧ R) ∗
      fnHolds prog ext dtorFn (bufrefDtorSpec ptr R P_ctx))

/-- Representation invariant of `struct bufref` at `(b, off, lo, hi)` holding `(ptr, len, dtor)`. -/
def bufrefInv (prog : Program) (ext : ExtFn) (b : Nat) (off : Int) (lo hi : Nat)
    (ptr : AbsVal) (len : Nat) (dtor : AbsVal) (P_ctx : IProp GF) : IProp GF :=
  iprop(⌜isPtrOrNull ptr ∧ isFnPtrOrNull dtorTy dtor ∧ len < 2 ^ 64⌝ ∗
    lift (c99LivePtr (.ptr b off lo hi)) ∗
    fieldPt prog.tags b off lo hi "bufref" "dtor" dtorTy (some dtor) ∗
    fieldPt prog.tags b off lo hi "bufref" "ptr" (.ptr (.const_ (.int .u8))) (some ptr) ∗
    fieldPt prog.tags b off lo hi "bufref" "len" (.int .u64) (some (.int .u64 len)) ∗
    bufrefPayload prog ext ptr dtor P_ctx)

/-- Specification of `void Curl_bufref_init(struct bufref *br)`. -/
def bufrefInitSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(∃ (b : Nat) (off : Int) (lo hi : Nat) (d0 p0 l0 : Option AbsVal),
    ⌜args = [.ptr b off lo hi]⌝ ∗ lift (c99LivePtr (.ptr b off lo hi)) ∗
    fieldPt prog.tags b off lo hi "bufref" "dtor" dtorTy d0 ∗
    fieldPt prog.tags b off lo hi "bufref" "ptr" (.ptr (.const_ (.int .u8))) p0 ∗
    fieldPt prog.tags b off lo hi "bufref" "len" (.int .u64) l0)
  post args rv := match args with
    | [.ptr b off lo hi] => iprop(⌜rv = .void⌝ ∗ bufrefInv prog ext b off lo hi .null 0 .null P_ctx)
    | _ => iprop(False)

/-- Specification of `void Curl_bufref_free(struct bufref *br)`. -/
def bufrefFreeSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(∃ (b : Nat) (off : Int) (lo hi : Nat) (ptr dtor : AbsVal) (len : Nat),
    ⌜args = [.ptr b off lo hi]⌝ ∗ stackFuel 1 ∗ P_ctx ∗
    bufrefInv prog ext b off lo hi ptr len dtor P_ctx)
  post args rv := match args with
    | [.ptr b off lo hi] => iprop(⌜rv = .void⌝ ∗ stackFuel 1 ∗ P_ctx ∗
        bufrefInv prog ext b off lo hi .null 0 .null P_ctx)
    | _ => iprop(False)

/-- Specification of `void Curl_bufref_set(struct bufref *br, const void *ptr, size_t len, void (*dtor)(void *))`. -/
def bufrefSetSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) : FnSpec GF where
  pre args := iprop(∃ (b : Nat) (off : Int) (lo hi : Nat) (oldPtr oldDtor ptr dtor : AbsVal)
      (oldLen len : Nat),
    ⌜args = [.ptr b off lo hi, ptr, .int .u64 len, dtor] ∧
      isPtrOrNull ptr ∧ isFnPtrOrNull dtorTy dtor ∧ len < 2 ^ 64⌝ ∗
    stackFuel 2 ∗ P_ctx ∗ bufrefInv prog ext b off lo hi oldPtr oldLen oldDtor P_ctx ∗
    bufrefPayload prog ext ptr dtor P_ctx)
  post args rv := match args with
    | [.ptr b off lo hi, ptr, .int .u64 len, dtor] => iprop(⌜rv = .void⌝ ∗ stackFuel 2 ∗ P_ctx ∗
        bufrefInv prog ext b off lo hi ptr len.toNat dtor P_ctx)
    | _ => iprop(False)

/-- Read-only getter specification (`Curl_bufref_uptr`, `Curl_bufref_ptr`, `Curl_bufref_len`). -/
def bufrefGetSpec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF)
    (f : AbsVal → Nat → AbsVal) : FnSpec GF where
  pre args := iprop(∃ (b : Nat) (off : Int) (lo hi : Nat) (ptr dtor : AbsVal) (len : Nat),
    ⌜args = [.ptr b off lo hi]⌝ ∗ bufrefInv prog ext b off lo hi ptr len dtor P_ctx)
  post args rv := match args with
    | [.ptr b off lo hi] => iprop(∃ (ptr dtor : AbsVal) (len : Nat),
        ⌜rv = f ptr len⌝ ∗ bufrefInv prog ext b off lo hi ptr len dtor P_ctx)
    | _ => iprop(False)

/-- Specification of `CURLcode Curl_bufref_memdup0(struct bufref *br, const void *ptr, size_t len)`. -/
def bufrefMemdup0Spec (prog : Program) (ext : ExtFn) (P_ctx : IProp GF)
    (bs ssz : Nat) (soff : Int) (wSrc : Bool) (srcBs : List (Option UInt8)) : FnSpec GF where
  pre args := iprop(∃ (b : Nat) (off : Int) (lo hi : Nat) (oldPtr oldDtor ptr : AbsVal) (oldLen : Nat),
    ⌜args = [.ptr b off lo hi, ptr, .int .u64 srcBs.length] ∧ srcBs.length + 1 < 2 ^ 63 ∧
      (ptr = .null ∨ ∃ slo shi, ptr = .ptr bs soff slo shi ∧
        0 ≤ soff ∧ slo ≤ soff.toNat ∧ soff.toNat + srcBs.length ≤ shi ∧ shi ≤ ssz)⌝ ∗
    stackFuel 3 ∗ P_ctx ∗ cmallocGlobal prog.tags ∗
    bufrefInv prog ext b off lo hi oldPtr oldLen oldDtor P_ctx ∗
    lift (c99SharedBlock bs ssz wSrc) ∗ lift (c99ByteSlice bs soff srcBs))
  post args rv := match args with
    | [.ptr b off lo hi, ptr, .int .u64 _] => iprop(
        ((∃ (oldPtr oldDtor : AbsVal) (oldLen : Nat),
          ⌜rv = .int .u32 27⌝ ∗ bufrefInv prog ext b off lo hi oldPtr oldLen oldDtor P_ctx) ∨
        (∃ (newPtr : AbsVal), ⌜rv = .int .u32 0 ∧ (ptr = .null → newPtr = .null)⌝ ∗
          bufrefInv prog ext b off lo hi newPtr srcBs.length
            (.fnPtr ⟨none, "curl_free"⟩ dtorTy) P_ctx)) ∗
      stackFuel 3 ∗ P_ctx ∗ cmallocGlobal prog.tags ∗
      lift (c99SharedBlock bs ssz wSrc) ∗ lift (c99ByteSlice bs soff srcBs))
    | _ => iprop(False)

local macro "wp_bufref_empty " hl:ident hd:ident hp:ident hlen:ident : tactic => `(tactic| (
  isplitr; · (ipureintro; exact ⟨trivial, trivial, by omega⟩)
  isplitl [$hl:ident]; · iexact $hl:ident
  isplitl [$hd:ident]; · iexact $hd:ident
  isplitl [$hp:ident]; · iexact $hp:ident
  isplitl [$hlen:ident]; · iexact $hlen:ident
  ileft; ipureintro; exact Or.inl rfl))

local macro "wp_bufref_free_end " hf:ident hc:ident hl:ident hd:ident hp:ident hlen:ident : tactic =>
  `(tactic| (
    wp_run; isplitr; · (ipureintro; rfl)
    isplitl [$hf:ident]; · iexact $hf:ident
    isplitl [$hc:ident]; · iexact $hc:ident
    wp_bufref_empty $hl $hd $hp $hlen))

/-- `lib/bufref.c:Curl_bufref_init`. -/
theorem Curl_bufref_init_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (bufrefInitSpec prog ext P_ctx) := by
  wp_start
  iintro ⟨%b, %off, %lo, %hi, %d0, %p0, %l0, %hargs, Hlive, Hd, Hp, Hl⟩
  subst hargs; wp_run; dsimp only [bufrefInv, bufrefPayload]
  isplitr; · (ipureintro; rfl)
  wp_bufref_empty Hlive Hd Hp Hl

/-- `lib/bufref.c:Curl_bufref_free`. -/
theorem Curl_bufref_free_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (bufrefFreeSpec prog ext P_ctx) := by
  wp_start; dsimp only [bufrefInv, bufrefPayload]
  iintro ⟨%b, %off, %lo, %hi, %ptr, %dtor, %len, %hargs, Hfuel, Hctx, %hinv, Hlive, Hd, Hp, Hl, Hpay⟩
  subst hargs; obtain ⟨hptr, hdtor, hlen64⟩ := hinv
  cases ptr with
  | null =>
    cases dtor with
    | null | fnPtr _ _ =>
      try simp only [isFnPtrOrNull] at hdtor; try subst hdtor
      wp_bufref_free_end Hfuel Hctx Hlive Hd Hp Hl
    | _ => cases hdtor
  | ptr bp offp lop hip =>
    cases dtor with
    | null => wp_bufref_free_end Hfuel Hctx Hlive Hd Hp Hl
    | fnPtr sym sig =>
      simp only [isFnPtrOrNull] at hdtor; subst hdtor
      icases Hpay with (%habs | ⟨%dtorFn, %R, %hfn, Hpay, Hdtor⟩)
      · rcases habs with h | h <;> cases h
      · obtain ⟨hsymEq, hcf⟩ := hfn
        injection hsymEq with hsymEq' _; subst hsymEq'
        wp_straight; wp_call_hyp dtorFn Hdtor
        icases Hpay with ⟨-, HR⟩
        isplitl [HR Hctx]; · wp_post
        iintro %rv ⟨%hrv, Hctx⟩; subst hrv; wp_bind; iintro Hfuel
        wp_bufref_free_end Hfuel Hctx Hlive Hd Hp Hl
    | _ => cases hdtor
  | _ => cases hptr

/-- `lib/bufref.c:Curl_bufref_set`. -/
theorem Curl_bufref_set_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF)
    (hFreeFind : prog.findFn? ⟨none, "Curl_bufref_free"⟩ = some tu.fns[1]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (bufrefSetSpec prog ext P_ctx) := by
  have hFree := Curl_bufref_free_holds (GF := GF) prog ext P_ctx
  wp_start
  iintro ⟨%b, %off, %lo, %hi, %oldPtr, %oldDtor, %ptr, %dtor, %oldLen, %len, %hp, Hfuel, Hctx, Hinv, Hpay⟩
  obtain ⟨rfl, hptr, hdtor, hlen64⟩ := hp
  wp_straight
  wp_call tu.fns[1]! hFree
  isplitl [Hfuel Hctx Hinv]
  · iexists b, off, lo, hi, oldPtr, oldDtor, oldLen; wp_post
  · iintro %rv ⟨%hrv, Hfuel1, Hctx, Hinv⟩; subst hrv; wp_bind; iintro Hfuel2
    dsimp only [bufrefInv]
    icases Hinv with ⟨-, Hlive, Hd, Hp, Hl, -⟩
    wp_run
    isplitr; · (ipureintro; rfl)
    isplitl [Hfuel1 Hfuel2]; · (iapply (Logic.stackFuel_split 1 1).mpr; iframe)
    isplitl [Hctx]; · iexact Hctx
    rw [Int.toNat_natCast]; wp_post

local macro "wp_bufref_get" : tactic => `(tactic| (
  wp_start
  dsimp only [bufrefInv]
  iintro ⟨%b, %off, %lo, %hi, %ptr, %dtor, %len, %hargs, %hinv, Hlive, Hd, Hp, Hl, Hpay⟩
  subst hargs
  obtain ⟨hptr, hdtor, hlen64⟩ := hinv
  wp_run; iexists ptr, dtor, len; wp_post))

/-- `lib/bufref.c:Curl_bufref_uptr`. -/
theorem Curl_bufref_uptr_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (bufrefGetSpec prog ext P_ctx fun ptr _ => ptr) := by
  wp_bufref_get

/-- `lib/bufref.c:Curl_bufref_ptr`. -/
theorem Curl_bufref_ptr_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (bufrefGetSpec prog ext P_ctx fun ptr _ => ptr) := by
  wp_bufref_get

/-- `lib/bufref.c:Curl_bufref_len`. -/
theorem Curl_bufref_len_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]!
        (bufrefGetSpec prog ext P_ctx fun _ len => .int .u64 len) := by
  wp_bufref_get

/-- `lib/bufref.c:Curl_bufref_memdup0`. -/
theorem Curl_bufref_memdup0_holds (prog : Program) (ext : ExtFn) (P_ctx : IProp GF)
    (bs ssz : Nat) (soff : Int) (wSrc : Bool) (srcBs : List (Option UInt8))
    (curlFreeFn : Core.FnDef)
    (hFreeFind : prog.findFn? ⟨none, "Curl_bufref_free"⟩ = some tu.fns[1]!)
    (hSetFind : prog.findFn? ⟨none, "Curl_bufref_set"⟩ = some tu.fns[2]!)
    (hMemdup0Find : prog.findFn? ⟨none, "curlx_memdup0"⟩ =
      some Curl.Code.All.Lib__curlx__strdup.tu.fns[1]!)
    (hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none)
    (hExtMemcpy : prog.findFn? ⟨none, "memcpy"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext)))
    (hMem : MemStrAxioms (c99Logic (extRel ext)))
    (hCurlFreeCallable : CallableFn prog ⟨none, "curl_free"⟩ .void [.ptr .void] false curlFreeFn)
    (hCurlFree : ∀ bNew,
      ⊢ fnHolds (GF := GF) prog ext curlFreeFn
          (bufrefDtorSpec (.ptr bNew 0 0 (srcBs.length + 1))
            (iprop(lift (c99BlockOwned bNew .libcHeap (srcBs.length + 1)) ∗
              lift (c99ByteSlice bNew 0 (srcBs ++ [some 0])))) P_ctx)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]!
        (bufrefMemdup0Spec prog ext P_ctx bs ssz soff wSrc srcBs) := by
  have hSet := Curl_bufref_set_holds (GF := GF) prog ext P_ctx hFreeFind
  have hDup := curlx_memdup0_holds (GF := GF) prog ext bs ssz soff wSrc srcBs
    hExtMalloc hExtMemcpy hAlloc hMem
  wp_start
  iintro ⟨%b, %off, %lo, %hi, %oldPtr, %oldDtor, %ptr, %oldLen, %hp, Hfuel, Hctx, Hgl, Hinv, Hsh, Hsrc⟩
  obtain ⟨rfl, hs63, hptr⟩ := hp
  rcases hptr with rfl | ⟨slo, shi, rfl, hsoff, hslo, hshi, hssz⟩
  · wp_straight; wp_call tu.fns[2]! hSet
    isplitl [Hfuel Hctx Hinv]
    · iexists b, off, lo, hi, oldPtr, oldDtor, .null, (.fnPtr ⟨none, "curl_free"⟩ dtorTy), oldLen, srcBs.length
      isplitr; · (ipureintro; exact ⟨rfl, trivial, rfl, by omega⟩)
      iframe; dsimp only [bufrefPayload]; ileft; ipureintro; exact Or.inl rfl
    · iintro %rv ⟨%hrv, Hfuel2, Hctx, Hinv⟩; subst hrv; wp_bind; iintro Hfuel1
      wp_run; rw [Int.toNat_natCast] at *
      isplitl [Hinv]; · (iright; iexists .null; wp_post)
      isplitl [Hfuel1 Hfuel2]; · (iapply (Logic.stackFuel_split 1 2).mpr; iframe)
      wp_post
  · wp_straight; wp_call Curl.Code.All.Lib__curlx__strdup.tu.fns[1]! hDup
    · exact ⟨slo, shi, ⟨rfl, rfl⟩, by omega, by omega, hssz⟩
    · iintro %rv ⟨Hres, Hgl, Hsh, Hsrc⟩
      icases Hres with (%hnull | ⟨%bNew, %hptrNew, Hown, HnewBs⟩)
      · subst hnull; wp_bind; iintro Hfuel1; wp_run
        isplitl [Hinv]; · (ileft; iexists oldPtr, oldDtor, oldLen; wp_post)
        isplitl [Hfuel1 Hfuel]; · (iapply (Logic.stackFuel_split 1 2).mpr; iframe)
        wp_post
      · subst hptrNew; wp_bind; iintro Hfuel1; wp_straight
        wp_call tu.fns[2]! hSet
        isplitl [Hfuel Hctx Hinv Hown HnewBs]
        · iexists b, off, lo, hi, oldPtr, oldDtor, (.ptr bNew 0 0 (srcBs.length + 1)),
            (.fnPtr ⟨none, "curl_free"⟩ dtorTy), oldLen, srcBs.length
          isplitr; · (ipureintro; exact ⟨rfl, trivial, rfl, by omega⟩)
          iframe; dsimp only [bufrefPayload]; iright
          iexists curlFreeFn, iprop(lift (c99BlockOwned bNew .libcHeap (srcBs.length + 1)) ∗
            lift (c99ByteSlice bNew 0 (srcBs ++ [some 0])))
          isplitr; · (ipureintro; exact ⟨by rw [hCurlFreeCallable.1], by rw [hCurlFreeCallable.1]; exact hCurlFreeCallable⟩)
          isplitl [Hown HnewBs]
          · isplit
            · iapply Logic.lift_blockOwned_livePtr (by omega) (by omega) (by omega) (by omega) $$ Hown
            · iframe
          · iapply hCurlFree bNew
        · iintro %rv2 ⟨%hrv2, Hfuel2, Hctx, Hinv⟩; subst hrv2; wp_bind; iintro Hfuel1'; wp_run
          isplitl [Hinv]
          · iright; iexists (.ptr bNew 0 0 (srcBs.length + 1))
            isplitr; · (ipureintro; exact ⟨rfl, fun h => by cases h⟩)
            rw [show (srcBs.length : Int).toNat = srcBs.length from Int.toNat_natCast _]; iexact Hinv
          · isplitl [Hfuel1' Hfuel2]; · (iapply (Logic.stackFuel_split 1 2).mpr; iframe)
            wp_post

end

end Curl.IrisProof.Bufref
