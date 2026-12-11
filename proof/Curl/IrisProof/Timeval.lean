import Logic.Auto
import Curl.Code.All.Lib__curlx__timeval
import Curl.IrisProof.MuslTime
import Curl.IrisProof.Wait

/-!
# `curl/lib/curlx/timeval.c` on the Iris-based logic (`Curl.IrisProof.Timeval`)

Function specifications (`Logic.fnHolds`) for all 9 functions in `curl/lib/curlx/timeval.c`:
`curlx_pnow`, `curlx_now`, `curlx_ptimediff_ms`, `curlx_timediff_ms`,
`curlx_timediff_ceil_ms`, `curlx_us_to_ceil_ms`, `curlx_ptimediff_us`,
`curlx_timediff_us`, and `curlx_gmtime`.
-/

namespace Curl.IrisProof.Timeval

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Curl.Code.All.Lib__curlx__timeval Curl.IrisProof.MuslTime Curl.IrisProof.Wait Curl.Math

local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Struct layout & value-bytes predicate for `struct curltime` -/

/-- Layout of `struct curltime` (`tv_sec : i64` at 0, `tv_usec : i32` at 8, 4 bytes padding). -/
def curltimeLayout : RecordLayout where
  tag := "curltime"; isUnion := false; size := 16; align := 8
  fields := [{ name := "tv_sec", offset := 0, ty := .int .i64 },
             { name := "tv_usec", offset := 8, ty := .int .i32 }]

/-- Concrete 16-byte representation of a `struct curltime` passed/returned by value. -/
def CurltimeBytes (bs : List (Option UInt8)) (sec usec : Int) : Prop :=
  ∃ (usSec usUsec : List UInt8) (pad : List (Option UInt8)) (svSec svUsec : Val),
    bs = usSec.map some ++ usUsec.map some ++ pad ∧
    usSec.length = 8 ∧ usUsec.length = 4 ∧ pad.length = 4 ∧
    decodeVal (.int .i64) (usSec.map MemByte.byte) = some svSec ∧
    toAbsVal svSec = some (.int .i64 sec) ∧
    decodeVal (.int .i32) (usUsec.map MemByte.byte) = some svUsec ∧
    toAbsVal svUsec = some (.int .i32 usec)

theorem CurltimeBytes.length {bs : List (Option UInt8)} {sec usec : Int}
    (h : CurltimeBytes bs sec usec) : bs.length = 16 := by
  rcases h with ⟨u1, u2, pad, _, _, rfl, h1, h2, h3, _⟩; simp [h1, h2, h3]

theorem CurltimeBytes.of_bytesRefine {bs bs' : List (Option UInt8)} {sec usec : Int}
    (h : CurltimeBytes bs sec usec) (href : bytesRefine bs bs') :
    CurltimeBytes bs' sec usec := by
  rcases h with ⟨u1, u2, pad, sv1, sv2, rfl, h1, h2, h3, hd1, ht1, hd2, ht2⟩
  have h12 : (u1.map some ++ u2.map some).length = 12 := by simp [h1, h2]
  have h16 : (u1.map some ++ u2.map some ++ pad).length = 16 := by simp [h1, h2, h3]
  have hlen : bs'.length = 16 := by have := href.1; omega
  have htake12 : bs'.take 12 = u1.map some ++ u2.map some := by
    apply List.ext_getElem (by simp [h12, hlen])
    intro i hi1 hi2
    have hi12 : i < 12 := by simp [hlen] at hi1; omega
    have hgi : (u1.map some ++ u2.map some ++ pad)[i]? = some ((u1.map some ++ u2.map some)[i]) := by
      rw [List.getElem?_eq_getElem (by omega)]; congr 1; rw [List.getElem_append_left (by omega)]
    simp only [List.getElem_take]
    by_cases hlt8 : i < 8
    · have hu : (u1.map some ++ u2.map some)[i] = some (u1[i]'(by omega)) := by
        rw [List.getElem_append_left (by simp [h1]; omega)]; simp
      have hrefi := href.2 i (u1[i]'(by omega)) (by rw [hgi, hu])
      rw [List.getElem?_eq_getElem (by omega)] at hrefi; rw [hu]; exact Option.some.inj hrefi
    · have hu : (u1.map some ++ u2.map some)[i] = some (u2[i - 8]'(by omega)) := by
        rw [List.getElem_append_right (by simp [h1]; omega)]; simp [h1]
      have hrefi := href.2 i (u2[i - 8]'(by omega)) (by rw [hgi, hu])
      rw [List.getElem?_eq_getElem (by omega)] at hrefi; rw [hu]; exact Option.some.inj hrefi
  refine ⟨u1, u2, bs'.drop 12, sv1, sv2, ?_, h1, h2, by simp [hlen], hd1, ht1, hd2, ht2⟩
  rw [← htake12, List.take_append_drop]

/-- Bounds on a pair of `struct curltime` values guaranteeing overflow-free `timediff`. -/
def CurltimeDiffOk (s1 u1 s2 u2 : Int) : Prop :=
  i64Min ≤ s1 ∧ s1 ≤ i64Max ∧ i64Min ≤ s2 ∧ s2 ≤ i64Max ∧
  i64Min ≤ s1 - s2 ∧ s1 - s2 ≤ i64Max ∧
  0 ≤ u1 ∧ u1 ≤ 999999 ∧ 0 ≤ u2 ∧ u2 ≤ 999999

/-! ## FieldOk / stack helpers for `struct curltime` and `struct timespec` -/

theorem fieldOk_curltime_sec {tags : TypeEnv}
    (hCt : lookupRecord? tags "curltime" = some curltimeLayout) :
    FieldOk tags 0 0 16 "curltime" "tv_sec" (.int .i64) { name := "tv_sec", offset := 0, ty := .int .i64 } :=
  ⟨by simp [fieldLayout?, hCt, curltimeLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩

theorem fieldOk_curltime_usec {tags : TypeEnv}
    (hCt : lookupRecord? tags "curltime" = some curltimeLayout) :
    FieldOk tags 0 0 16 "curltime" "tv_usec" (.int .i32) { name := "tv_usec", offset := 8, ty := .int .i32 } :=
  ⟨by simp [fieldLayout?, hCt, curltimeLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩

theorem curltime_of_concrete {tags : TypeEnv} {b : Nat} {bs : List (Option UInt8)}
    {sec usec : Int} (hCt : lookupRecord? tags "curltime" = some curltimeLayout)
    (hBs : CurltimeBytes bs sec usec) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack 16) ∗
      lift (c99BlockAligned b 8) ∗ lift (c99ByteSlice b 0 bs))
    ⊢ iprop(lift (c99BlockOwned b .stack 16) ∗ lift (c99BlockAligned b 8) ∗
        lift (c99BlkSizeGe b 16) ∗
        fieldPt tags b 0 0 16 "curltime" "tv_sec" (.int .i64) (some (.int .i64 sec)) ∗
        fieldPt tags b 0 0 16 "curltime" "tv_usec" (.int .i32) (some (.int .i32 usec)) ∗
        ∃ pad : List (Option UInt8), ⌜pad.length = 4⌝ ∗ lift (c99ByteSlice b 12 pad)) := by
  rcases hBs with ⟨u1, u2, pad, sv1, sv2, rfl, h1, h2, h3, hd1, ht1, hd2, ht2⟩
  iintro ⟨Ho, Ha, Hbs⟩
  icases struct2_pad4_concrete_of_bytes (fieldOk_curltime_sec hCt) (fieldOk_curltime_usec hCt)
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    h1 h2 hd1 ht1 hd2 ht2 $$ [$Ho $Ha $Hbs] with ⟨Ho, Ha, Hge, Hs, Hu, Hp⟩
  iframe; ipureintro; exact h3

theorem curltime_to_stackSlot {tags : TypeEnv} {b : Nat}
    {s? u? : Option AbsVal} {pad : List (Option UInt8)}
    (hCt : lookupRecord? tags "curltime" = some curltimeLayout) (hPad : pad.length = 4) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack 16) ∗
      fieldPt tags b 0 0 16 "curltime" "tv_sec" (.int .i64) s? ∗
      fieldPt tags b 0 0 16 "curltime" "tv_usec" (.int .i32) u? ∗
      lift (c99ByteSlice b 12 pad))
    ⊢ lift (stackSlot b) :=
  struct2_pad4_to_stackSlot (fieldOk_curltime_sec hCt) (fieldOk_curltime_usec hCt)
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) hPad

def curltimePt (tags : TypeEnv) (p : Slot) (sec usec : Int) : IProp GF :=
  iprop(lift (c99BlkSizeGe p.b p.hi) ∗
    fieldPt tags p.b p.off p.lo p.hi "curltime" "tv_sec" (.int .i64) (some (.int .i64 sec)) ∗
    fieldPt tags p.b p.off p.lo p.hi "curltime" "tv_usec" (.int .i32) (some (.int .i32 usec)))

theorem curltime_to_stackRes {tags : TypeEnv} {b : Nat} {s? u? : Option AbsVal}
    {pad : List (Option UInt8)} (hCt : lookupRecord? tags "curltime" = some curltimeLayout) (hPad : pad.length = 4) :
    iprop(lift (GF := GF) (c99BlockOwned b .stack 16) ∗
      fieldPt tags b 0 0 16 "curltime" "tv_sec" (.int .i64) s? ∗
      fieldPt tags b 0 0 16 "curltime" "tv_usec" (.int .i32) u? ∗ lift (c99ByteSlice b 12 pad))
    ⊢ stackRes [b] :=
  (curltime_to_stackSlot hCt hPad).trans ((lift_mono fun h hs =>
    ⟨h, Heaplet.empty, Heaplet.compat_symm _ _ (Heaplet.compat_emp_left h),
      ((Heaplet.op_comm h Heaplet.empty (Heaplet.compat_symm _ _ (Heaplet.compat_emp_left h))).trans
        (Heaplet.op_emp_left h)).symm, hs, rfl⟩).trans stackRes_of)

/-! ## Specifications -/

/-- Specification of `curlx_pnow(pnow)`: writes valid `(sec, usec)` into `*pnow`. -/
def pnowSpec (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat)
    (oldSec? oldUsec? : Option AbsVal) : FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.ptr b off lo hi]⌝ ∗ stackFuel 1 ∗ errnoAny tags ∗ lift (c99BlkSizeGe b hi) ∗
    fieldPt tags b off lo hi "curltime" "tv_sec" (.int .i64) oldSec? ∗
    fieldPt tags b off lo hi "curltime" "tv_usec" (.int .i32) oldUsec?)
  post _ rv := iprop(∃ sec usec : Int,
    ⌜rv = .void ∧ 0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ usec ∧ usec ≤ 999999⌝ ∗
    stackFuel 1 ∗ errnoAny tags ∗ lift (c99BlkSizeGe b hi) ∗
    fieldPt tags b off lo hi "curltime" "tv_sec" (.int .i64) (some (.int .i64 sec)) ∗
    fieldPt tags b off lo hi "curltime" "tv_usec" (.int .i32) (some (.int .i32 usec)))

/-- Specification of `curlx_now()`: returns a valid `struct curltime` by value. -/
def nowSpec (tags : TypeEnv) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = []⌝ ∗ stackFuel 2 ∗ errnoAny tags)
  post _ rv := iprop(∃ (bs : List (Option UInt8)) (sec usec : Int),
    ⌜rv = .agg bs ∧ CurltimeBytes bs sec usec ∧
      0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ usec ∧ usec ≤ 999999⌝ ∗
    stackFuel 2 ∗ errnoAny tags)

/-- Specification of `curlx_ptimediff_ms(newer, older)` and `curlx_ptimediff_us(newer, older)`. -/
def ptimediffSpec (tags : TypeEnv) (b1 : Nat) (o1 : Int) (l1 h1 : Nat) (s1 u1 : Int)
    (b2 : Nat) (o2 : Int) (l2 h2 : Nat) (s2 u2 : Int) : FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.ptr b1 o1 l1 h1, .ptr b2 o2 l2 h2] ∧ CurltimeDiffOk s1 u1 s2 u2⌝ ∗
    lift (c99BlkSizeGe b1 h1) ∗
    fieldPt tags b1 o1 l1 h1 "curltime" "tv_sec" (.int .i64) (some (.int .i64 s1)) ∗
    fieldPt tags b1 o1 l1 h1 "curltime" "tv_usec" (.int .i32) (some (.int .i32 u1)) ∗
    lift (c99BlkSizeGe b2 h2) ∗
    fieldPt tags b2 o2 l2 h2 "curltime" "tv_sec" (.int .i64) (some (.int .i64 s2)) ∗
    fieldPt tags b2 o2 l2 h2 "curltime" "tv_usec" (.int .i32) (some (.int .i32 u2)))
  post _ rv := iprop(∃ r : Int,
    ⌜rv = .int .i64 r ∧ i64Min ≤ r ∧ r ≤ i64Max ∧
      (-2 ^ 41 ≤ s1 - s2 ∧ s1 - s2 ≤ 2 ^ 41 → -(2 ^ 62) ≤ r ∧ r ≤ 2 ^ 62)⌝ ∗
    lift (c99BlkSizeGe b1 h1) ∗
    fieldPt tags b1 o1 l1 h1 "curltime" "tv_sec" (.int .i64) (some (.int .i64 s1)) ∗
    fieldPt tags b1 o1 l1 h1 "curltime" "tv_usec" (.int .i32) (some (.int .i32 u1)) ∗
    lift (c99BlkSizeGe b2 h2) ∗
    fieldPt tags b2 o2 l2 h2 "curltime" "tv_sec" (.int .i64) (some (.int .i64 s2)) ∗
    fieldPt tags b2 o2 l2 h2 "curltime" "tv_usec" (.int .i32) (some (.int .i32 u2)))

/-- Specification of by-value `curlx_timediff_{ms,ceil_ms,us}(newer, older)`. -/
def timediffValSpec (fuel : Nat) (bs1 bs2 : List (Option UInt8)) (s1 u1 s2 u2 : Int) :
    FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.agg bs1, .agg bs2] ∧ CurltimeBytes bs1 s1 u1 ∧ CurltimeBytes bs2 s2 u2 ∧
      CurltimeDiffOk s1 u1 s2 u2⌝ ∗ stackFuel fuel)
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i64 r ∧ i64Min ≤ r ∧ r ≤ i64Max⌝ ∗ stackFuel fuel)

/-- Specification of `curlx_us_to_ceil_ms(us)`. -/
def usToCeilMsSpec (us : Int) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [.int .i64 us] ∧ i64Min ≤ us ∧ us ≤ i64Max⌝)
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i64 r ∧ i64Min ≤ r ∧ r ≤ i64Max ∧ (0 ≤ us → 0 ≤ r)⌝)

/-- Specification of `curlx_gmtime(intime, store)`. -/
def gmtimeSpec (tags : TypeEnv) (t : Int) (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) :
    FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.int .i64 t, .ptr bTm offTm loTm hiTm] ∧ i64Min ≤ t ∧ t ≤ i64Max⌝ ∗
    stackFuel 2 ∗ errnoAny tags ∗ tmFields tags bTm offTm loTm hiTm)
  post _ rv := iprop(∃ rc : Int,
    ⌜rv = .int .u32 rc ∧ (rc = 0 ∨ rc = 43)⌝ ∗
    stackFuel 2 ∗ errnoAny tags ∗ tmFields tags bTm offTm loTm hiTm)

section Proofs
variable (prog : Program) (ext : ExtFn)

/-! ## Function 1: `curlx_pnow` -/

theorem curlx_pnow_holds
    (hTsTag : lookupRecord? prog.tags "timespec" = some timespecLayout)
    (hTvTag : lookupRecord? prog.tags "timeval" = some timevalLayout)
    (hNoClk : prog.findFn? ⟨none, "clock_gettime"⟩ = none)
    (hClk : ClockGettimeValid ext prog.tags)
    (hGtod : prog.findFn? ⟨none, "gettimeofday"⟩ = some Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!)
    (b : Nat) (off : Int) (lo hi : Nat) (oldSec? oldUsec? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (pnowSpec prog.tags b off lo hi oldSec? oldUsec?) := by
  have hSzTs : sizeofTy prog.tags (.structTy "timespec") = 16 := by simp [sizeofTy, hTsTag, timespecLayout]
  have hAlTs : alignofTy prog.tags (.structTy "timespec") = 8 := by simp [alignofTy, hTsTag, timespecLayout]
  have hSzTv : sizeofTy prog.tags (.structTy "timeval") = 16 := by simp [sizeofTy, hTvTag, timevalLayout]
  have hAlTv : alignofTy prog.tags (.structTy "timeval") = 8 := by simp [alignofTy, hTvTag, timevalLayout]
  have hSzI64 : sizeofTy prog.tags (CTy.int .i64).unqual = 8 := by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]
  have hAlDvd : alignofTy prog.tags (CTy.int .i64).unqual ∣ 8 := by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]
  have hFlTsS : FieldOk prog.tags 0 0 16 "timespec" "tv_sec" (.int .i64) { name := "tv_sec", offset := 0, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTsTag, timespecLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  have hFlTsN : FieldOk prog.tags 0 0 16 "timespec" "tv_nsec" (.int .i64) { name := "tv_nsec", offset := 8, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTsTag, timespecLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  have hFlTvS : FieldOk prog.tags 0 0 16 "timeval" "tv_sec" (.int .i64) { name := "tv_sec", offset := 0, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTvTag, timevalLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  have hFlTvU : FieldOk prog.tags 0 0 16 "timeval" "tv_usec" (.int .i64) { name := "tv_usec", offset := 8, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTvTag, timevalLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  wp_start
  iintro ⟨⟨%ha, Hfuel, Herr, Hlv, Hsec, Husec⟩, Hstk⟩; subst ha
  cases newBlks with | nil => simp at hblksLen | cons bTs rest => cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_true, stackLocalsHeap_cons_false, stackLocalsHeap_nil,
    updateAddrs_cons_true, updateAddrs_cons_false, updateAddrs_nil,
    hSzTs, hAlTs, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide]
  icases lift_stackLocal_single $$ Hstk with ⟨Hto, Hta, Htb⟩
  wp_straight; wp_clock_gettime hClk
  · iintro _ Herr Htb; wp_straight; wp_clock_gettime hClk
    · iintro _ Herr Htb; wp_straight
      rename_i blksTv _ hlenTv
      cases blksTv with | nil => simp at hlenTv | cons bTv rest => cases rest with | cons _ _ => simp at hlenTv | nil =>
      simp only [stackLocalsHeap_cons_true, stackLocalsHeap_nil, updateAddrs_cons_true,
        updateAddrs_nil, hSzTv, hAlTv, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide]
      icases lift_stackLocal_single $$ Hstk with ⟨Htvo, Htva, Htvb⟩
      icases struct2_of_alloc hFlTvS hFlTvU hSzI64 hSzI64 hAlDvd hAlDvd hAlDvd $$
        [$Htvo $Htva $Htvb] with ⟨Htvo, HtvLv, HtvS, HtvU⟩
      have hGtodFit : localsFit prog.tags Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!.locals := by
        simp only [localsFit, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        intro x hx; rcases (show ∀ y ∈ Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!.locals,
          y.isAddressTaken = false ∨ y.ty = .structTy "timespec" by decide) x hx with h | h
        · exact .inl h
        · exact .inr (by rw [h, hSzTs]; decide)
      have hGtodH := gettimeofday_holds (GF := GF) prog ext hTsTag hNoClk hClk bTv 0 0 16 none none
      wp_call Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]! hGtodH
      iintro %rv ⟨%sec, %usec, ⟨%hrv, %hs0, %hs62, %hu0, %hu9⟩, Herr, HtvLv, HtvS, HtvU⟩
      wp_bind; iintro Hfuel; subst hrv; wp_straight
      ihave Htvb' := struct2_to_byteSlice hFlTvS hFlTvU hSzI64 hSzI64 $$ [$HtvS $HtvU]
      ihave HstkTv := lift_stackOwned_singleton (b := bTv) (sz := 16) (by decide) $$ [$Htvo $Htvb']
      isplitl [HstkTv]; (iexact HstkTv); iintro !>
      ihave HstkTs := stackRes_singleton (b := bTs) (sz := 16) (by decide) $$ [$Hto $Htb]
      wp_run; isplitl [HstkTs]; (iexact HstkTs)
      iexists sec, usec; isplitr; (ipureintro; exact ⟨rfl, hs0, hs62, hu0, hu9⟩); iframe
    · iintro %sec %nsec %us1 %us2 %sv1 %sv2 ⟨%hs0, %hs62, %hn0, %hn9, %hu1, %hu2, %hd1, %ht1, %hd2, %ht2⟩ Herr Htb
      icases struct2_concrete_of_bytes hFlTsS hFlTsN hSzI64 hSzI64 hAlDvd hAlDvd hAlDvd hu1 hu2 hd1 ht1 hd2 ht2 $$
        [$Hto $Hta $Htb] with ⟨Hto, Hta, HtsS, HtsN⟩
      wp_straight; ihave HstkTs := struct2_to_stackRes hFlTsS hFlTsN hSzI64 hSzI64 $$ [$Hto $HtsS $HtsN]
      wp_run; isplitl [HstkTs]; (iexact HstkTs)
      iexists sec, (nsec / 1000); isplitr; (ipureintro; exact ⟨rfl, hs0, hs62, by omega, by omega⟩); iframe
  · iintro %sec %nsec %us1 %us2 %sv1 %sv2 ⟨%hs0, %hs62, %hn0, %hn9, %hu1, %hu2, %hd1, %ht1, %hd2, %ht2⟩ Herr Htb
    icases struct2_concrete_of_bytes hFlTsS hFlTsN hSzI64 hSzI64 hAlDvd hAlDvd hAlDvd hu1 hu2 hd1 ht1 hd2 ht2 $$
      [$Hto $Hta $Htb] with ⟨Hto, Hta, HtsS, HtsN⟩
    wp_straight; ihave HstkTs := struct2_to_stackRes hFlTsS hFlTsN hSzI64 hSzI64 $$ [$Hto $HtsS $HtsN]
    wp_run; isplitl [HstkTs]; (iexact HstkTs)
    iexists sec, (nsec / 1000); isplitr; (ipureintro; exact ⟨rfl, hs0, hs62, by omega, by omega⟩); iframe

/-! ## Function 2: `curlx_now` -/

theorem curlx_now_holds
    (hCtTag : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hTsTag : lookupRecord? prog.tags "timespec" = some timespecLayout)
    (hTvTag : lookupRecord? prog.tags "timeval" = some timevalLayout)
    (hNoClk : prog.findFn? ⟨none, "clock_gettime"⟩ = none)
    (hClk : ClockGettimeValid ext prog.tags)
    (hGtod : prog.findFn? ⟨none, "gettimeofday"⟩ = some Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!)
    (hPnow : prog.findFn? ⟨none, "curlx_pnow"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (nowSpec prog.tags) := by
  have hSzCt : sizeofTy prog.tags (.structTy "curltime") = 16 := by simp [sizeofTy, hCtTag, curltimeLayout]
  have hAlCt : alignofTy prog.tags (.structTy "curltime") = 8 := by simp [alignofTy, hCtTag, curltimeLayout]
  have hSzTs : sizeofTy prog.tags (.structTy "timespec") = 16 := by simp [sizeofTy, hTsTag, timespecLayout]
  wp_start
  iintro ⟨⟨%ha, Hfuel, Herr⟩, Hstk⟩; subst ha
  cases newBlks with | nil => simp at hblksLen | cons bNow rest => cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_true, stackLocalsHeap_cons_false, stackLocalsHeap_nil,
    updateAddrs_cons_true, updateAddrs_cons_false, updateAddrs_nil,
    hSzCt, hAlCt, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide]
  icases lift_stackLocal_single $$ Hstk with ⟨Ho, Ha, Hbs⟩
  icases struct2_pad4_of_alloc (fieldOk_curltime_sec hCtTag) (fieldOk_curltime_usec hCtTag)
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ [$Ho $Ha $Hbs] with ⟨Ho, Ha, Hlv, Hs, Hu, Hpad⟩
  wp_straight
  have hPnowFit : localsFit prog.tags tu.fns[0]!.locals := by
    simp only [localsFit, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    intro x hx; rcases (show ∀ y ∈ tu.fns[0]!.locals,
      y.isAddressTaken = false ∨ y.ty = .structTy "timespec" by decide) x hx with h | h
    · exact .inl h
    · exact .inr (by rw [h, hSzTs]; decide)
  have hPnowH := curlx_pnow_holds (GF := GF) prog ext hTsTag hTvTag hNoClk hClk hGtod bNow 0 0 16 none none
  wp_call tu.fns[0]! hPnowH
  iintro %rv ⟨%sec, %usec, ⟨%hrv, %hs0, %hs62, %hu0, %hu9⟩, Hfuel1, Herr, Hlv, Hs, Hu⟩
  wp_bind; iintro Hfuel0; subst hrv
  icases fieldPt_int_to_byteSlice_concrete (fieldOk_curltime_sec hCtTag) rfl $$ Hs with ⟨%us1, %sv1, ⟨%h1, %hd1, %ht1⟩, Hb1⟩
  icases fieldPt_int_to_byteSlice_concrete (fieldOk_curltime_usec hCtTag) rfl $$ Hu with ⟨%us2, %sv2, ⟨%h2, %hd2, %ht2⟩, Hb2⟩
  have h1' : us1.length = 8 := by simpa [IntKind.bytes, IntKind.bits] using h1
  have h2' : us2.length = 4 := by simpa [IntKind.bytes, IntKind.bits] using h2
  clear h1 h2
  ihave Hb1 := lift_byteSlice_cast (off2 := (0 : Int)) (by decide) $$ Hb1
  ihave Hb2 := lift_byteSlice_cast (off2 := (0 : Int) + (us1.map some).length) (by simp [h1']) $$ Hb2
  icases (lift_byteSlice_split bNow 0 (us1.map some) (us2.map some)).mpr $$ [$Hb1 $Hb2] with Hb12
  ihave Hpad := lift_byteSlice_cast (off2 := (0 : Int) + (us1.map some ++ us2.map some).length) (by simp [h1', h2']) $$ Hpad
  icases (lift_byteSlice_split bNow 0 (us1.map some ++ us2.map some) (List.replicate 4 none)).mpr $$
    [$Hb12 $Hpad] with HbsFull
  have hCtBytes : CurltimeBytes (us1.map some ++ us2.map some ++ List.replicate 4 none) sec usec :=
    ⟨us1, us2, List.replicate 4 none, sv1, sv2, rfl, h1', h2', rfl, hd1, ht1, hd2, ht2⟩
  have hLenFull : (us1.map some ++ us2.map some ++ List.replicate 4 none).length = 16 := hCtBytes.length
  wp_straight; rename_i bs' href
  ihave HstkRes := stackRes_singleton (b := bNow) (sz := 16) hLenFull $$ [$Ho $HbsFull]
  wp_run; isplitl [HstkRes]; (iexact HstkRes)
  iexists bs', sec, usec; isplitr
  · ipureintro; exact ⟨rfl, hCtBytes.of_bytesRefine href, hs0, hs62, hu0, hu9⟩
  · wp_merge_fuel; iframe

/-! ## Functions 3 & 4: `curlx_ptimediff_ms`, `curlx_timediff_ms` -/

theorem curlx_ptimediff_ms_holds (b1 : Nat) (o1 : Int) (l1 h1 : Nat) (s1 u1 : Int)
    (b2 : Nat) (o2 : Int) (l2 h2 : Nat) (s2 u2 : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (ptimediffSpec prog.tags b1 o1 l1 h1 s1 u1 b2 o2 l2 h2 s2 u2) := by
  wp_start
  iintro ⟨⟨%ha, %hOk⟩, Hl1, Hs1, Hu1, Hl2, Hs2, Hu2⟩; subst ha
  rcases hOk with ⟨hs1Lo, hs1Hi, hs2Lo, hs2Hi, hdLo, hdHi, hu1Lo, hu1Hi, hu2Lo, hu2Hi⟩
  dsimp only [i64Min, i64Max] at *
  wp_straight
  by_cases hBig : s1 - s2 ≥ 9223372036854775
  · wp_run; iexists 9223372036854775807; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩); iframe
  · wp_straight
    by_cases hSmall : s1 - s2 ≤ -9223372036854775
    · wp_run; iexists (-9223372036854775808); isplitr; (ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩); iframe
    · have ⟨hEq, hRLo, hRHi, _, _⟩ := Logic.Interface.tdiv_tmod_pos (a := u1 - u2) (b := 1000) (by omega)
      wp_run; iexists _; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩); iframe

theorem curlx_timediff_ms_holds
    (hCtTag : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hPms : prog.findFn? ⟨none, "curlx_ptimediff_ms"⟩ = some tu.fns[2]!)
    (bs1 bs2 : List (Option UInt8)) (s1 u1 s2 u2 : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (timediffValSpec 1 bs1 bs2 s1 u1 s2 u2) := by
  have hSzCt : sizeofTy prog.tags (.structTy "curltime") = 16 := by simp [sizeofTy, hCtTag, curltimeLayout]
  have hAlCt : alignofTy prog.tags (.structTy "curltime") = 8 := by simp [alignofTy, hCtTag, curltimeLayout]
  wp_start
  iintro ⟨⟨⟨%ha, %hBs1, %hBs2, %hOk⟩, Hfuel⟩, Hstk⟩; subst ha
  cases newBlks with | nil => simp at hblksLen | cons b1 rest =>
  cases rest with | nil => simp at hblksLen | cons b2 rest =>
  cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_true, stackLocalsHeap_cons_false, stackLocalsHeap_nil,
    updateAddrs_cons_true, updateAddrs_cons_false, updateAddrs_nil,
    hSzCt, hAlCt, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide]
  icases (lift_sep _ _).mp $$ Hstk with ⟨Hstk1, Hstk2⟩
  icases (lift_sep _ _).mp $$ Hstk1 with ⟨Hoa1, Hbs1⟩; icases (lift_sep _ _).mp $$ Hoa1 with ⟨Ho1, Ha1⟩
  icases lift_stackLocal_single $$ Hstk2 with ⟨Ho2, Ha2, Hbs2⟩
  have hLen1 := hBs1.length; have hLen2 := hBs2.length
  wp_straight
  icases curltime_of_concrete hCtTag hBs1 $$ [$Ho1 $Ha1 $Hbs1] with ⟨Ho1, Ha1, Hl1, Hs1, Hu1, %p1, %hp1, Hp1⟩
  icases curltime_of_concrete hCtTag hBs2 $$ [$Ho2 $Ha2 $Hbs2] with ⟨Ho2, Ha2, Hl2, Hs2, Hu2, %p2, %hp2, Hp2⟩
  have hPmsH := curlx_ptimediff_ms_holds (GF := GF) prog ext b1 0 0 16 s1 u1 b2 0 0 16 s2 u2
  wp_call tu.fns[2]! hPmsH
  iintro %rv ⟨%r, ⟨%hrv, %hrLo, %hrHi, _⟩, Hl1, Hs1, Hu1, Hl2, Hs2, Hu2⟩
  dsimp only [i64Min, i64Max] at hrLo hrHi
  wp_bind; iintro Hfuel; subst hrv
  ihave Hsl1 := curltime_to_stackSlot hCtTag hp1 $$ [$Ho1 $Hs1 $Hu1 $Hp1]
  ihave Hsl2 := curltime_to_stackSlot hCtTag hp2 $$ [$Ho2 $Hs2 $Hu2 $Hp2]
  ihave HstkRes := stackRes_pair $$ [$Hsl1 $Hsl2]
  wp_run; isplitl [HstkRes]; (iexact HstkRes)
  iexists r; isplitr; (ipureintro; exact ⟨rfl, hrLo, hrHi⟩); iframe

/-! ## Function 5: `curlx_timediff_ceil_ms` -/

theorem curlx_timediff_ceil_ms_holds
    (hCtTag : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (bs1 bs2 : List (Option UInt8)) (s1 u1 s2 u2 : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (timediffValSpec 0 bs1 bs2 s1 u1 s2 u2) := by
  have hSzCt : sizeofTy prog.tags (.structTy "curltime") = 16 := by simp [sizeofTy, hCtTag, curltimeLayout]
  have hAlCt : alignofTy prog.tags (.structTy "curltime") = 8 := by simp [alignofTy, hCtTag, curltimeLayout]
  wp_start
  iintro ⟨⟨⟨%ha, %hBs1, %hBs2, %hOk⟩, Hfuel⟩, Hstk⟩; subst ha
  rcases hOk with ⟨hs1Lo, hs1Hi, hs2Lo, hs2Hi, hdLo, hdHi, hu1Lo, hu1Hi, hu2Lo, hu2Hi⟩
  dsimp only [i64Min, i64Max] at *
  cases newBlks with | nil => simp at hblksLen | cons b1 rest =>
  cases rest with | nil => simp at hblksLen | cons b2 rest =>
  cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_true, stackLocalsHeap_cons_false, stackLocalsHeap_nil,
    updateAddrs_cons_true, updateAddrs_cons_false, updateAddrs_nil,
    hSzCt, hAlCt, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide]
  icases (lift_sep _ _).mp $$ Hstk with ⟨Hstk1, Hstk2⟩
  icases (lift_sep _ _).mp $$ Hstk1 with ⟨Hoa1, Hbs1⟩; icases (lift_sep _ _).mp $$ Hoa1 with ⟨Ho1, Ha1⟩
  icases lift_stackLocal_single $$ Hstk2 with ⟨Ho2, Ha2, Hbs2⟩
  have hLen1 := hBs1.length; have hLen2 := hBs2.length
  wp_straight
  icases curltime_of_concrete hCtTag hBs1 $$ [$Ho1 $Ha1 $Hbs1] with ⟨Ho1, Ha1, Hl1, Hs1, Hu1, %p1, %hp1, Hp1⟩
  icases curltime_of_concrete hCtTag hBs2 $$ [$Ho2 $Ha2 $Hbs2] with ⟨Ho2, Ha2, Hl2, Hs2, Hu2, %p2, %hp2, Hp2⟩
  wp_straight
  by_cases hBig : s1 - s2 ≥ 9223372036854775
  · ihave Hsl1 := curltime_to_stackSlot hCtTag hp1 $$ [$Ho1 $Hs1 $Hu1 $Hp1]
    ihave Hsl2 := curltime_to_stackSlot hCtTag hp2 $$ [$Ho2 $Hs2 $Hu2 $Hp2]
    ihave HstkRes := stackRes_pair $$ [$Hsl1 $Hsl2]
    wp_run; isplitl [HstkRes]; (iexact HstkRes)
    iexists 9223372036854775807; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega⟩); iframe
  · wp_straight
    by_cases hSmall : s1 - s2 ≤ -9223372036854775
    · ihave Hsl1 := curltime_to_stackSlot hCtTag hp1 $$ [$Ho1 $Hs1 $Hu1 $Hp1]
      ihave Hsl2 := curltime_to_stackSlot hCtTag hp2 $$ [$Ho2 $Hs2 $Hu2 $Hp2]
      ihave HstkRes := stackRes_pair $$ [$Hsl1 $Hsl2]
      wp_run; isplitl [HstkRes]; (iexact HstkRes)
      iexists (-9223372036854775808); isplitr; (ipureintro; exact ⟨rfl, by omega, by omega⟩); iframe
    · have ⟨hEq, hRLo, hRHi, _, _⟩ := Logic.Interface.tdiv_tmod_pos (a := u1 - u2 + 999) (b := 1000) (by omega)
      wp_straight
      ihave Hsl1 := curltime_to_stackSlot hCtTag hp1 $$ [$Ho1 $Hs1 $Hu1 $Hp1]
      ihave Hsl2 := curltime_to_stackSlot hCtTag hp2 $$ [$Ho2 $Hs2 $Hu2 $Hp2]
      ihave HstkRes := stackRes_pair $$ [$Hsl1 $Hsl2]
      wp_run; isplitl [HstkRes]; (iexact HstkRes)
      iexists _; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega⟩); iframe

/-! ## Function 6: `curlx_us_to_ceil_ms` -/

theorem curlx_us_to_ceil_ms_holds (us : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (usToCeilMsSpec us) := by
  wp_start
  iintro ⟨%ha, %husLo, %husHi⟩; subst ha
  dsimp only [i64Min, i64Max] at *
  have ⟨hEq, hRLo, hRHi, _, _⟩ := Logic.Interface.tdiv_tmod_pos (a := us) (b := 1000) (by omega)
  wp_straight
  by_cases hpos : us > 0
  · wp_straight
    by_cases hmod : us % 1000 = 0 <;>
      (wp_run; iexists _; ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩)
  · wp_run; iexists _; ipureintro; exact ⟨rfl, by omega, by omega, fun h => by omega⟩

/-! ## Functions 7 & 8: `curlx_ptimediff_us`, `curlx_timediff_us` -/

theorem curlx_ptimediff_us_holds (b1 : Nat) (o1 : Int) (l1 h1 : Nat) (s1 u1 : Int)
    (b2 : Nat) (o2 : Int) (l2 h2 : Nat) (s2 u2 : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]! (ptimediffSpec prog.tags b1 o1 l1 h1 s1 u1 b2 o2 l2 h2 s2 u2) := by
  wp_start
  iintro ⟨⟨%ha, %hOk⟩, Hl1, Hs1, Hu1, Hl2, Hs2, Hu2⟩; subst ha
  rcases hOk with ⟨hs1Lo, hs1Hi, hs2Lo, hs2Hi, hdLo, hdHi, hu1Lo, hu1Hi, hu2Lo, hu2Hi⟩
  dsimp only [i64Min, i64Max] at *
  wp_straight
  by_cases hBig : s1 - s2 ≥ 9223372036854
  · wp_run; iexists 9223372036854775807; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩); iframe
  · wp_straight
    by_cases hSmall : s1 - s2 ≤ -9223372036854
    · wp_run; iexists (-9223372036854775808); isplitr; (ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩); iframe
    · wp_run; iexists _; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega, fun _ => by omega⟩); iframe

theorem curlx_timediff_us_holds
    (hCtTag : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hPus : prog.findFn? ⟨none, "curlx_ptimediff_us"⟩ = some tu.fns[6]!)
    (bs1 bs2 : List (Option UInt8)) (s1 u1 s2 u2 : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[7]! (timediffValSpec 1 bs1 bs2 s1 u1 s2 u2) := by
  have hSzCt : sizeofTy prog.tags (.structTy "curltime") = 16 := by simp [sizeofTy, hCtTag, curltimeLayout]
  have hAlCt : alignofTy prog.tags (.structTy "curltime") = 8 := by simp [alignofTy, hCtTag, curltimeLayout]
  wp_start
  iintro ⟨⟨⟨%ha, %hBs1, %hBs2, %hOk⟩, Hfuel⟩, Hstk⟩; subst ha
  cases newBlks with | nil => simp at hblksLen | cons b1 rest =>
  cases rest with | nil => simp at hblksLen | cons b2 rest =>
  cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_true, stackLocalsHeap_cons_false, stackLocalsHeap_nil,
    updateAddrs_cons_true, updateAddrs_cons_false, updateAddrs_nil,
    hSzCt, hAlCt, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide]
  icases (lift_sep _ _).mp $$ Hstk with ⟨Hstk1, Hstk2⟩
  icases (lift_sep _ _).mp $$ Hstk1 with ⟨Hoa1, Hbs1⟩; icases (lift_sep _ _).mp $$ Hoa1 with ⟨Ho1, Ha1⟩
  icases lift_stackLocal_single $$ Hstk2 with ⟨Ho2, Ha2, Hbs2⟩
  have hLen1 := hBs1.length; have hLen2 := hBs2.length
  wp_straight
  icases curltime_of_concrete hCtTag hBs1 $$ [$Ho1 $Ha1 $Hbs1] with ⟨Ho1, Ha1, Hl1, Hs1, Hu1, %p1, %hp1, Hp1⟩
  icases curltime_of_concrete hCtTag hBs2 $$ [$Ho2 $Ha2 $Hbs2] with ⟨Ho2, Ha2, Hl2, Hs2, Hu2, %p2, %hp2, Hp2⟩
  have hPusH := curlx_ptimediff_us_holds (GF := GF) prog ext b1 0 0 16 s1 u1 b2 0 0 16 s2 u2
  wp_call tu.fns[6]! hPusH
  iintro %rv ⟨%r, ⟨%hrv, %hrLo, %hrHi, _⟩, Hl1, Hs1, Hu1, Hl2, Hs2, Hu2⟩
  dsimp only [i64Min, i64Max] at hrLo hrHi
  wp_bind; iintro Hfuel; subst hrv
  ihave Hsl1 := curltime_to_stackSlot hCtTag hp1 $$ [$Ho1 $Hs1 $Hu1 $Hp1]
  ihave Hsl2 := curltime_to_stackSlot hCtTag hp2 $$ [$Ho2 $Hs2 $Hu2 $Hp2]
  ihave HstkRes := stackRes_pair $$ [$Hsl1 $Hsl2]
  wp_run; isplitl [HstkRes]; (iexact HstkRes)
  iexists r; isplitr; (ipureintro; exact ⟨rfl, hrLo, hrHi⟩); iframe

/-! ## Function 9: `curlx_gmtime` -/

theorem curlx_gmtime_holds
    (hGmtime : prog.findFn? ⟨none, "gmtime_r"⟩ = some Musl.All.Src__time__gmtime_r.tu.fns[1]!)
    (hSecsToTm : prog.findFn? ⟨none, "__secs_to_tm"⟩ = some Musl.All.Src__time____secs_to_tm.tu.fns[0]!)
    (hDaysTbl : Musl.All.Src__time____secs_to_tm.tu.globals[0]! ∈ prog.globals)
    (hUtcTbl : Musl.All.Src__time____utc.tu.globals[0]! ∈ prog.globals)
    (hNoErrno : prog.findFn? ⟨none, "__errno_location"⟩ = none)
    (hErrno : ErrnoLocValid ext)
    (t : Int) (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[8]! (gmtimeSpec prog.tags t bTm offTm loTm hiTm) := by
  have hSz8 : sizeofTy prog.tags (.int .i64) = 8 := by simp [sizeofTy, IntKind.bytes, IntKind.bits]
  have hSz8u : sizeofTy prog.tags (CTy.int .i64).unqual = 8 := by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]
  have hAl8 : alignofTy prog.tags (.int .i64) = 8 := by simp [alignofTy, IntKind.bytes, IntKind.bits]
  wp_start
  iintro ⟨⟨⟨%ha, %htLo, %htHi⟩, Hfuel, Herr, Htm⟩, Hstk⟩; subst ha
  dsimp only [i64Min, i64Max] at htLo htHi
  wp_stack1 newBlks hblksLen Hstk => bT (Ho, Ha, Hbs)
  icases lift_blockOwned_dup_blkSizeGe bT .stack 8 8 (Nat.le_refl _) $$ Ho with ⟨Ho, Hlv⟩
  ihave Hbs : lift (c99ByteSlice bT 0 (List.replicate (sizeofTy prog.tags (CTy.int .i64).unqual) none)) $$ [Hbs]
  · rw [hSz8u]; iexact Hbs
  icases lift_byteSlice_to_pointsTo_owned_aligned (tags := prog.tags) (ty := .int .i64) (off := 0)
    (by omega) (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ [$Ho $Ha $Hbs] with ⟨Ho, Ha, Hpt⟩
  wp_straight
  have hGmH := gmtime_r_holds (GF := GF) prog ext hSecsToTm hDaysTbl hUtcTbl hNoErrno hErrno bT 0 0 8 t bTm offTm loTm hiTm
  wp_call Musl.All.Src__time__gmtime_r.tu.fns[1]! hGmH
  iintro %rv ⟨%hrv, Hfuel1, Herr, Hlv, Hpt, Htm⟩
  ihave HstkRes := stackSlot_to_stackRes (tags := prog.tags) (b := bT) (sz := 8) (ty := .int .i64)
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ [$Ho $Hpt]
  rcases hrv with rfl | rfl
  · wp_bind; iintro Hfuel0
    wp_run; isplitl [HstkRes]; (iexact HstkRes)
    iexists 43; isplitr; (ipureintro; exact ⟨rfl, .inr rfl⟩); wp_merge_fuel; iframe
  · wp_bind; iintro Hfuel0
    wp_run; isplitl [HstkRes]; (iexact HstkRes)
    iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); wp_merge_fuel; iframe

end Proofs
end
end Curl.IrisProof.Timeval
