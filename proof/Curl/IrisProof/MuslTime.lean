import Logic.Auto
import Curl.IrisProof.Timediff
import Musl.All.Projects__musl__posix_sys_wrappers
import Musl.All.Src__time____secs_to_tm
import Musl.All.Src__time__gmtime_r
import Musl.All.Src__time____utc

/-!
# Musl time helpers on the Iris-based logic (`Curl.IrisProof.MuslTime`)

Function specifications (`Logic.fnHolds`) for the 3 compiled musl time functions called by
`curl/lib/curlx/timeval.c`:
- `gettimeofday` (`Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!`)
- `__secs_to_tm` (`Musl.All.Src__time____secs_to_tm.tu.fns[0]!`)
- `gmtime_r` (`Musl.All.Src__time__gmtime_r.tu.fns[1]!`)
-/

namespace Curl.IrisProof.MuslTime

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv u8ToI8)

local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Struct layouts & read-only musl tables -/

/-- Layout of POSIX `struct timespec` (`tv_sec : i64`, `tv_nsec : i64`). -/
def timespecLayout : RecordLayout where
  tag := "timespec"; isUnion := false; size := 16; align := 8
  fields := [{ name := "tv_sec", offset := 0, ty := .int .i64 },
             { name := "tv_nsec", offset := 8, ty := .int .i64 }]

/-- Layout of POSIX `struct tm` (56 bytes, align 8). -/
def tmLayout : RecordLayout where
  tag := "tm"; isUnion := false; size := 56; align := 8
  fields :=
    [ { name := "tm_sec", offset := 0, ty := .int .i32 }
    , { name := "tm_min", offset := 4, ty := .int .i32 }
    , { name := "tm_hour", offset := 8, ty := .int .i32 }
    , { name := "tm_mday", offset := 12, ty := .int .i32 }
    , { name := "tm_mon", offset := 16, ty := .int .i32 }
    , { name := "tm_year", offset := 20, ty := .int .i32 }
    , { name := "tm_wday", offset := 24, ty := .int .i32 }
    , { name := "tm_yday", offset := 28, ty := .int .i32 }
    , { name := "tm_isdst", offset := 32, ty := .int .i32 }
    , { name := "tm_gmtoff", offset := 40, ty := .int .i64 }
    , { name := "tm_zone", offset := 48, ty := .ptr (.const_ (.int .i8)) } ]

private def daysInMonthTable : List UInt8 :=
  [31, 30, 31, 30, 31, 31, 30, 31, 30, 31, 31, 29]

private def utcTable : List UInt8 := [85, 84, 67, 0]

private theorem evalDaysTable (tags : TypeEnv) :
    evalPureConstBytes tags Musl.All.Src__time____secs_to_tm.tu.globals[0]! = some daysInMonthTable := by
  rw [evalPureConstBytes_noTags tags Musl.All.Src__time____secs_to_tm.tu.globals[0]! rfl]; decide +kernel

private theorem evalUtcTable (tags : TypeEnv) :
    evalPureConstBytes tags Musl.All.Src__time____utc.tu.globals[0]! = some utcTable := by
  rw [evalPureConstBytes_noTags tags Musl.All.Src__time____utc.tu.globals[0]! rfl]; decide +kernel

private theorem daysSym : Musl.All.Src__time____secs_to_tm.tu.globals[0]!.sym =
    ⟨some "__secs_to_tm.c", "__static___secs_to_tm_days_in_month_0"⟩ := rfl
private theorem daysConst : Musl.All.Src__time____secs_to_tm.tu.globals[0]!.isConst = true := rfl
private theorem daysTy : Musl.All.Src__time____secs_to_tm.tu.globals[0]!.ty = .array (.const_ (.int .i8)) 12 := rfl
private theorem daysLen : daysInMonthTable.length = 12 := rfl

private def daysPrefixSum (m : Nat) : Nat := ((daysInMonthTable.take m).map UInt8.toNat).sum

private theorem daysPrefixSum_step (m : Nat) (hml : m < daysInMonthTable.length) :
    daysPrefixSum (m + 1) = daysPrefixSum m + (daysInMonthTable[m]'hml).toNat ∧
    u8ToI8 (daysInMonthTable[m]'hml) = ((daysInMonthTable[m]'hml).toNat : Int) ∧
    (daysInMonthTable[m]'hml).toNat ≤ 31 := by
  have hm : m < 12 := by rwa [daysLen] at hml
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp [daysPrefixSum, daysInMonthTable, u8ToI8]
  | m + 12 => omega

private theorem daysPrefixSum_12 : daysPrefixSum 12 = 366 := rfl

attribute [local irreducible] daysInMonthTable utcTable

/-! ## Specifications -/

/-- Ownership of all 11 fields of a live `struct tm` at `(b, off, lo, hi)`. -/
def tmFields (tags : TypeEnv) (b : Nat) (off : Int) (lo hi : Nat) : IProp GF := iprop(
  ∃ (s m h md mo y wd yd dst go zn : Option AbsVal),
    lift (c99BlkSizeGe b hi) ∗
    fieldPt tags b off lo hi "tm" "tm_sec" (.int .i32) s ∗
    fieldPt tags b off lo hi "tm" "tm_min" (.int .i32) m ∗
    fieldPt tags b off lo hi "tm" "tm_hour" (.int .i32) h ∗
    fieldPt tags b off lo hi "tm" "tm_mday" (.int .i32) md ∗
    fieldPt tags b off lo hi "tm" "tm_mon" (.int .i32) mo ∗
    fieldPt tags b off lo hi "tm" "tm_year" (.int .i32) y ∗
    fieldPt tags b off lo hi "tm" "tm_wday" (.int .i32) wd ∗
    fieldPt tags b off lo hi "tm" "tm_yday" (.int .i32) yd ∗
    fieldPt tags b off lo hi "tm" "tm_isdst" (.int .i32) dst ∗
    fieldPt tags b off lo hi "tm" "tm_gmtoff" (.int .i64) go ∗
    fieldPt tags b off lo hi "tm" "tm_zone" (.ptr (.const_ (.int .i8))) zn)

/-- Specification of musl `gettimeofday(tv, NULL)` writing bounded `(sec, usec)` and returning `0`. -/
def gettimeofdaySpec (tags : TypeEnv) (bTv : Nat) (offTv : Int) (loTv hiTv : Nat)
    (oldSec? oldUsec? : Option AbsVal) : FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.ptr bTv offTv loTv hiTv, .null]⌝ ∗
    errnoAny tags ∗
    lift (c99BlkSizeGe bTv hiTv) ∗
    fieldPt tags bTv offTv loTv hiTv "timeval" "tv_sec" (.int .i64) oldSec? ∗
    fieldPt tags bTv offTv loTv hiTv "timeval" "tv_usec" (.int .i64) oldUsec?)
  post _ rv := iprop(∃ sec usec : Int,
    ⌜rv = .int .i32 0 ∧ 0 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ usec ∧ usec ≤ 999999⌝ ∗
    errnoAny tags ∗
    lift (c99BlkSizeGe bTv hiTv) ∗
    fieldPt tags bTv offTv loTv hiTv "timeval" "tv_sec" (.int .i64) (some (.int .i64 sec)) ∗
    fieldPt tags bTv offTv loTv hiTv "timeval" "tv_usec" (.int .i64) (some (.int .i64 usec)))

/-- Specification of musl `__secs_to_tm(t, tm)`. -/
def secsToTmSpec (tags : TypeEnv) (t : Int) (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) :
    FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.int .i64 t, .ptr bTm offTm loTm hiTm] ∧ -2 ^ 63 ≤ t ∧ t < 2 ^ 63⌝ ∗
    tmFields tags bTm offTm loTm hiTm)
  post _ rv := iprop(∃ r : Int,
    ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = -1)⌝ ∗
    tmFields tags bTm offTm loTm hiTm)

/-- Specification of musl `gmtime_r(t, tm)`. -/
def gmtimeRSpec (tags : TypeEnv) (bT : Nat) (offT : Int) (loT hiT : Nat) (t : Int)
    (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) : FnSpec (GF := GF) where
  pre args := iprop(
    ⌜args = [.ptr bT offT loT hiT, .ptr bTm offTm loTm hiTm] ∧
      -2 ^ 63 ≤ t ∧ t < 2 ^ 63 ∧ 0 ≤ offT ∧ loT ≤ offT.toNat ∧ offT.toNat + 8 ≤ hiT⌝ ∗
    stackFuel 1 ∗ errnoAny tags ∗
    lift (c99BlkSizeGe bT hiT) ∗
    lift (c99PointsTo tags bT offT (.int .i64) (some (.int .i64 t))) ∗
    tmFields tags bTm offTm loTm hiTm)
  post _ rv := iprop(
    ⌜rv = .null ∨ rv = .ptr bTm offTm loTm hiTm⌝ ∗
    stackFuel 1 ∗ errnoAny tags ∗
    lift (c99BlkSizeGe bT hiT) ∗
    lift (c99PointsTo tags bT offT (.int .i64) (some (.int .i64 t))) ∗
    tmFields tags bTm offTm loTm hiTm)

private theorem lift_byteSlice_cast {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
    {b : Nat} {off1 off2 : Int} {bs : List (Option UInt8)} (h : off1 = off2) :
    lift (GF := GF) (c99ByteSlice b off1 bs) ⊢ lift (c99ByteSlice b off2 bs) := by
  subst h; exact .rfl

section Proofs
variable (prog : Program) (ext : ExtFn)

/-! ## Function 1: `gettimeofday` -/

theorem gettimeofday_holds
    (hTsTag : lookupRecord? prog.tags "timespec" = some timespecLayout)
    (hNoClk : prog.findFn? ⟨none, "clock_gettime"⟩ = none)
    (hClk : ClockGettimeValid ext prog.tags)
    (bTv : Nat) (offTv : Int) (loTv hiTv : Nat) (oldSec? oldUsec? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!
        (gettimeofdaySpec prog.tags bTv offTv loTv hiTv oldSec? oldUsec?) := by
  have hSzTs : sizeofTy prog.tags (.structTy "timespec") = 16 := by simp [sizeofTy, hTsTag, timespecLayout]
  have hAlTs : alignofTy prog.tags (.structTy "timespec") = 8 := by simp [alignofTy, hTsTag, timespecLayout]
  have hFlSec : FieldOk prog.tags 0 0 16 "timespec" "tv_sec" (.int .i64) { name := "tv_sec", offset := 0, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTsTag, timespecLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  have hFlNsec : FieldOk prog.tags 0 0 16 "timespec" "tv_nsec" (.int .i64) { name := "tv_nsec", offset := 8, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTsTag, timespecLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  wp_start
  iintro ⟨⟨%ha, Herr, Hlv, Hsec, Husec⟩, Hstk⟩; subst ha
  cases newBlks with | nil => simp at hblksLen | cons bTs rest => cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_true, stackLocalsHeap_cons_false, stackLocalsHeap_nil,
    updateAddrs_cons_true, updateAddrs_cons_false, updateAddrs_nil,
    hSzTs, hAlTs, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide] at *
  icases lift_stackLocal_single $$ Hstk with ⟨Hto, Hta, Htb⟩
  wp_straight
  wp_clock_gettime hClk
  · iintro %h0; exact absurd rfl h0
  · iintro %sec %nsec %us1 %us2 %sv1 %sv2 ⟨%hs0, %hs62, %hn0, %hn9, %hu1, %hu2, %hd1, %ht1, %hd2, %ht2⟩ Herr Htb
    have hSzI64 : sizeofTy prog.tags (CTy.int .i64).unqual = 8 := by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]
    have hAlI64 : alignofTy prog.tags (CTy.int .i64).unqual = 8 := by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]
    icases (lift_byteSlice_split bTs 0 (us1.map some) (us2.map some)).mp $$ Htb with ⟨Htb1, Htb2⟩
    ihave Htb1 := lift_byteSlice_cast (off1 := 0) (off2 := ((Int.toNat 0 + 0 : Nat) : Int)) rfl $$ Htb1
    ihave Htb2 := lift_byteSlice_cast (off1 := (0 : Int) + (us1.map some).length) (off2 := ((Int.toNat 0 + 8 : Nat) : Int)) (by simp [hu1]) $$ Htb2
    icases fieldPt_of_byteSlice_concrete_owned_aligned hFlSec (by rw [hSzI64]; omega) (by rw [hSzI64]; exact hu1)
      (by omega) (by rw [hAlI64]; exact Nat.dvd_refl 8) (by rw [hAlI64]; decide) hd1 ht1 $$ [$Hto $Hta $Htb1] with ⟨Hto, Hta, HtsSec⟩
    icases fieldPt_of_byteSlice_concrete_owned_aligned hFlNsec (by rw [hSzI64]; omega) (by rw [hSzI64]; exact hu2)
      (by omega) (by rw [hAlI64]; exact Nat.dvd_refl 8) (by rw [hAlI64]; decide) hd2 ht2 $$ [$Hto $Hta $Htb2] with ⟨Hto, Hta, HtsNsec⟩
    wp_straight
    ihave Htb1' := fieldPt_to_byteSlice hFlSec $$ HtsSec
    ihave Htb2' := fieldPt_to_byteSlice hFlNsec $$ HtsNsec
    ihave Htb1' := lift_byteSlice_cast (off1 := ((Int.toNat 0 + 0 : Nat) : Int)) (off2 := (0 : Int)) rfl $$ Htb1'
    ihave Htb2' := lift_byteSlice_cast (off1 := ((Int.toNat 0 + 8 : Nat) : Int))
      (off2 := (0 : Int) + (List.replicate (sizeofTy prog.tags (CTy.int .i64).unqual) (none : Option UInt8)).length)
      (by simp [hSzI64]) $$ Htb2'
    icases (lift_byteSlice_split bTs 0 _ _).mpr $$ [$Htb1' $Htb2'] with Htb'
    ihave HstkRes := stackRes_singleton (b := bTs) (sz := 16) (by simp [hSzI64]) $$ [$Hto $Htb']
    wp_run
    isplitl [HstkRes]; (iexact HstkRes)
    iexists sec, (nsec / 1000); isplitr; (ipureintro; exact ⟨rfl, hs0, hs62, by omega, by omega⟩); iframe

/-! ## Function 2: `__secs_to_tm` -/

private theorem secs_to_tm_tail
    (hDaysTbl : Musl.All.Src__time____secs_to_tm.tu.globals[0]! ∈ prog.globals)
    (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) (c : Frame)
    (hrty : c.retTy = CTy.int .i32)
    (sTail : Stmt) (tys : List (String × CTy))
    (hsTail : sTail = nthSeqRight 23 Musl.All.Src__time____secs_to_tm.tu.fns[0]!.body)
    (htys : tys = fnTys Musl.All.Src__time____secs_to_tm.tu.fns[0]!)
    (e : AbsEnv) (remsecs wday yday rd4 years0 : Int)
    (hrem0 : 0 ≤ remsecs) (hremHi : remsecs < 86400)
    (hw0 : 0 ≤ wday) (hw7 : wday < 7)
    (hy0 : 0 ≤ yday) (hy365 : yday ≤ 365)
    (hrd4Lo : 0 ≤ rd4) (hrd4Hi : rd4 ≤ 365)
    (hyrsLo : -2153000000 ≤ years0) (hyrsHi : years0 ≤ 2153000000)
    (htmV : e.vals "tm" = some (.ptr bTm offTm loTm hiTm))
    (hremV : e.vals "remsecs" = some (.int .i32 remsecs))
    (hwV : e.vals "wday" = some (.int .i32 wday))
    (hyV : e.vals "yday" = some (.int .i32 yday))
    (hrdV : e.vals "remdays" = some (.int .i32 rd4))
    (hyrsV : e.vals "years" = some (.int .i64 years0)) :
    tmFields (GF := GF) prog.tags bTm offTm loTm hiTm
    ⊢ wpA prog ext [] c .skip [ContItem.stmt sTail] tys e []
        (fnPost prog c fun rv => iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = -1)⌝ ∗
          tmFields prog.tags bTm offTm loTm hiTm)) := by
  subst hsTail; subst htys
  have _ := evalDaysTable prog.tags; have _ := daysSym; have _ := daysConst; have _ := daysTy; have _ := daysLen
  iintro Htm
  wp_norm_split
  wp_to_while
  let invM : AbsEnv → IProp GF := fun e => iprop(∃ (m : Nat) (rd : Int),
    ⌜m < 12 ∧ 0 ≤ rd ∧ rd + (daysPrefixSum m : Int) ≤ 365 ∧
      e.vals "months" = some (.int .i32 m) ∧ e.vals "remdays" = some (.int .i32 rd) ∧
      e.vals "years" = some (.int .i64 years0)⌝)
  wp_while invM invM keep []
  · iexists 0, rd4; ipureintro
    simp only [Logic.Interface.absEnv_update_vals, daysPrefixSum, hrdV, hyrsV]
    exact ⟨by omega, hrd4Lo, by simp; omega, rfl, rfl, rfl⟩
  · iintro ⟨%m, %rd, ⟨%hm12, %hrd0, %hrdSum, %hmV, %hrdV, %hyrs0V⟩⟩ IH
    have hml : m < daysInMonthTable.length := by rw [daysLen]; exact hm12
    obtain ⟨hsumStep, hu8Eq, hd31⟩ := daysPrefixSum_step m hml
    wp_step; wp_straight
    by_cases hle : ((daysInMonthTable[m]'hml).toNat : Int) ≤ rd
    · wp_straight; wp_next IH; iexists (m + 1), (rd - (daysInMonthTable[m]'hml).toNat)
      ipureintro
      have hne11 : m ≠ 11 := by
        intro h; subst h; have h12 : daysPrefixSum (11 + 1) = 366 := daysPrefixSum_12; omega
      simp only [Logic.Interface.absEnv_update_vals, hyrs0V, hsumStep]
      exact ⟨by omega, by omega, by omega, by push_cast; rfl, by simp, rfl⟩
    · wp_run; iexists m, rd; ipureintro; exact ⟨hm12, hrd0, hrdSum, hmV, hrdV, hyrs0V⟩
  iintro ⟨%m, %rd, ⟨%hm12, %hrd0, %hrdSum, %hmV, %hrdV, %hyrs0V⟩⟩; wp_straight
  wp_cut (fun e => iprop(∃ (mo : Int) (yrs : Int),
    ⌜-2 ≤ mo ∧ mo < 10 ∧ -2153000000 ≤ yrs ∧ yrs ≤ 2153000001 ∧
      e.vals "months" = some (.int .i32 mo) ∧ e.vals "years" = some (.int .i64 yrs)⌝)) keep []
  · by_cases hm10 : m ≥ 10
    · wp_run; iexists ((m : Int) - 12), (years0 + 1)
      ipureintro; simp only [Logic.Interface.absEnv_update_vals]
      exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
    · wp_run; iexists (m : Int), years0
      ipureintro; exact ⟨by omega, by omega, by omega, by omega, hmV, hyrs0V⟩
  iintro ⟨%mo, %yrs, ⟨%hmoLo, %hmoHi, %hyrsLo', %hyrsHi', %hmoV, %hyrsV'⟩⟩; wp_straight
  by_cases hyOvf : yrs + 100 > 2147483647 ∨ yrs + 100 < -2147483648
  · rcases hyOvf with h1 | h2 <;> (wp_run; iexists (-1); isplitr; (ipureintro; exact ⟨rfl, .inr rfl⟩); iframe)
  · unfold tmFields
    icases Htm with ⟨%s0, %m0, %h0, %md0, %mo0, %y0, %wd0, %yd0, %dst0, %go0, %zn0,
      Hlv, Hs, Hm, Hh, Hmd, Hmo, Hy, Hwd, Hyd, Hdst, Hgo, Hzn⟩
    wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩)
    iframe

theorem secs_to_tm_holds
    (hDaysTbl : Musl.All.Src__time____secs_to_tm.tu.globals[0]! ∈ prog.globals)
    (t : Int) (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) :
    ⊢ fnHolds (GF := GF) prog ext Musl.All.Src__time____secs_to_tm.tu.fns[0]!
        (secsToTmSpec prog.tags t bTm offTm loTm hiTm) := by
  wp_start
  iintro ⟨⟨%ha, %htLo, %htHi⟩, Htm⟩; subst ha
  wp_straight
  by_cases hRng : t < -67908586910515200 ∨ t > 67908586878892800
  · rcases hRng with hLo | hHi <;> (wp_run; iexists (-1); isplitr; (ipureintro; exact ⟨rfl, .inr rfl⟩); iframe)
  · have ht1 : -67908586910515200 ≤ t := by omega
    have ht2 : t ≤ 67908586878892800 := by omega
    have ⟨hEq1, hR1Lo, hR1Hi, _, _⟩ := Logic.Interface.tdiv_tmod_pos (a := t - 951868800) (b := 86400) (by omega)
    wp_straight
    wp_cut (fun e => iprop(∃ remsecs days : Int,
      ⌜0 ≤ remsecs ∧ remsecs < 86400 ∧ -785979026200 ≤ days ∧ days ≤ 785979026200 ∧
        e.vals "remsecs" = some (.int .i32 remsecs) ∧ e.vals "days" = some (.int .i64 days)⌝)) keep []
    · by_cases h : Int.tmod (t - 951868800) 86400 < 0
      · wp_run; iexists (Int.tmod (t - 951868800) 86400 + 86400), (Int.tdiv (t - 951868800) 86400 - 1)
        ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
      · wp_run; iexists (Int.tmod (t - 951868800) 86400), (Int.tdiv (t - 951868800) 86400)
        ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
    iintro ⟨%remsecs, %days, ⟨%hrem0, %hremHi, %hdayLo, %hdayHi, %hremV, %hdayV⟩⟩
    have ⟨_, hWLo, hWHi, _, _⟩ := Logic.Interface.tdiv_tmod_pos (a := 3 + days) (b := 7) (by omega)
    wp_straight
    wp_cut (fun e => iprop(∃ wday : Int,
      ⌜0 ≤ wday ∧ wday < 7 ∧ e.vals "wday" = some (.int .i32 wday)⌝)) keep []
    · by_cases h : Int.tmod (3 + days) 7 < 0
      · wp_run; iexists (Int.tmod (3 + days) 7 + 7); ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
      · wp_run; iexists (Int.tmod (3 + days) 7); ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
    iintro ⟨%wday, ⟨%hw0, %hw7, %hwdayV⟩⟩
    have ⟨hEq2, hR2Lo, hR2Hi, _, _⟩ := Logic.Interface.tdiv_tmod_pos (a := days) (b := 146097) (by omega)
    wp_straight
    wp_cut (fun e => iprop(∃ remdays1 qc : Int,
      ⌜0 ≤ remdays1 ∧ remdays1 < 146097 ∧ -5380000 ≤ qc ∧ qc ≤ 5380000 ∧
        e.vals "remdays" = some (.int .i32 remdays1) ∧ e.vals "qc_cycles" = some (.int .i32 qc)⌝)) keep []
    · by_cases h : Int.tmod days 146097 < 0
      · wp_run; iexists (Int.tmod days 146097 + 146097), (Int.tdiv days 146097 - 1)
        ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
      · wp_run; iexists (Int.tmod days 146097), (Int.tdiv days 146097)
        ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
    iintro ⟨%remdays1, %qc, ⟨%hrd1Lo, %hrd1Hi, %hqcLo, %hqcHi, %hrd1V, %hqcV⟩⟩; wp_straight
    wp_cut (fun e => iprop(∃ cc : Int,
      ⌜0 ≤ cc ∧ cc ≤ 3 ∧ 0 ≤ remdays1 - cc * 36524 ∧ remdays1 - cc * 36524 ≤ 36524 ∧
        e.vals "c_cycles" = some (.int .i32 cc)⌝)) keep []
    · by_cases h : remdays1 / 36524 = 4
      · wp_run; iexists 3; ipureintro; simp [Logic.Interface.absEnv_update_vals, h]; omega
      · wp_run; iexists (remdays1 / 36524); ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega
    iintro ⟨%cc, ⟨%hcc0, %hcc3, %hrd2Lo, %hrd2Hi, %hccV⟩⟩
    let remdays2 : Int := remdays1 - cc * 36524
    let q : Int := remdays2 / 1461
    have hqB : 0 ≤ q ∧ q ≤ 24 := by dsimp only [q, remdays2]; omega
    let remdays3 : Int := remdays2 - q * 1461
    have hrd3B : 0 ≤ remdays3 ∧ remdays3 ≤ 1460 := by dsimp only [remdays3, q, remdays2]; omega
    wp_straight
    wp_cut (fun e => iprop(∃ ry : Int,
      ⌜0 ≤ ry ∧ ry ≤ 3 ∧ 0 ≤ remdays3 - ry * 365 ∧ remdays3 - ry * 365 ≤ 365 ∧
        e.vals "remyears" = some (.int .i32 ry)⌝)) keep []
    · by_cases h : remdays3 / 365 = 4
      · wp_run; iexists 3; ipureintro; simp [Logic.Interface.absEnv_update_vals, remdays3, q, remdays2, h]; omega
      · wp_run; iexists (remdays3 / 365); ipureintro; simp [Logic.Interface.absEnv_update_vals, remdays3, q, remdays2]; omega
    iintro ⟨%ry, ⟨%hry0, %hry3, %hrd4Lo, %hrd4Hi, %hryV⟩⟩; wp_straight
    wp_cut (fun e => iprop(∃ leap rd4 : Int,
      ⌜0 ≤ leap ∧ leap ≤ 1 ∧ 0 ≤ rd4 ∧ rd4 ≤ 365 ∧
        e.vals "__t21" = some (.int .i32 leap) ∧
        e.vals "remdays" = some (.int .i32 rd4)⌝)) keep []
    · by_cases hryZ : ry = 0
      · by_cases hqZ : q = 0
        · by_cases hccZ : cc = 0
          · wp_run; iexists 1, (remdays3 - ry * 365); ipureintro; simp [Logic.Interface.absEnv_update_vals, remdays3, q, remdays2]; omega
          · wp_run; iexists 0, (remdays3 - ry * 365); ipureintro; simp [Logic.Interface.absEnv_update_vals, remdays3, q, remdays2]; omega
        · wp_run; iexists 1, (remdays3 - ry * 365); ipureintro; simp [Logic.Interface.absEnv_update_vals, remdays3, q, remdays2]; omega
      · wp_run; iexists 0, (remdays3 - ry * 365); ipureintro; simp [Logic.Interface.absEnv_update_vals, remdays3, q, remdays2]; omega
    iintro ⟨%leap, %rd4, ⟨%hleap0, %hleap1, %hrd4Lo', %hrd4Hi', %hlV, %hrd4V⟩⟩; wp_straight
    wp_cut (fun e => iprop(∃ yday : Int,
      ⌜0 ≤ yday ∧ yday ≤ 365 ∧ e.vals "yday" = some (.int .i32 yday) ∧
        e.vals "remdays" = some (.int .i32 rd4)⌝)) keep []
    · by_cases hy : rd4 + 31 + 28 + leap ≥ 365 + leap
      · wp_run; iexists (rd4 + 31 + 28 + leap - (365 + leap))
        ipureintro; simp [Logic.Interface.absEnv_update_vals, hrd4V]; omega
      · wp_run; iexists (rd4 + 31 + 28 + leap)
        ipureintro; simp [Logic.Interface.absEnv_update_vals, hrd4V]; omega
    iintro ⟨%yday, ⟨%hy0, %hy365, %hyV, %hrd4V'⟩⟩
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    iapply secs_to_tm_tail prog ext hDaysTbl bTm offTm loTm hiTm c hrty _ _ ?_ ?_ _
      remsecs wday yday rd4 ((ry + 4 * q + 100 * cc) + 400 * qc)
      hrem0 hremHi hw0 hw7 hy0 hy365 hrd4Lo' hrd4Hi' (by dsimp only [q, remdays2]; omega)
      (by dsimp only [q, remdays2]; omega) ?_ ?_ ?_ ?_ ?_ ?_ $$ Htm <;>
      first | rfl | wp_env_val

/-! ## Function 3: `gmtime_r` -/

theorem gmtime_r_holds
    (hSecsToTm : prog.findFn? ⟨none, "__secs_to_tm"⟩ = some Musl.All.Src__time____secs_to_tm.tu.fns[0]!)
    (hDaysTbl : Musl.All.Src__time____secs_to_tm.tu.globals[0]! ∈ prog.globals)
    (hUtcTbl : Musl.All.Src__time____utc.tu.globals[0]! ∈ prog.globals)
    (hNoErrno : prog.findFn? ⟨none, "__errno_location"⟩ = none)
    (hErrno : ErrnoLocValid ext)
    (bT : Nat) (offT : Int) (loT hiT : Nat) (t : Int)
    (bTm : Nat) (offTm : Int) (loTm hiTm : Nat) :
    ⊢ fnHolds (GF := GF) prog ext Musl.All.Src__time__gmtime_r.tu.fns[1]!
        (gmtimeRSpec prog.tags bT offT loT hiT t bTm offTm loTm hiTm) := by
  wp_start
  iintro ⟨⟨%ha, %htLo, %htHi, %hot0, %hlot, %hhot⟩, Hfuel, Herr, Hlt, Hpt, Htm⟩; subst ha
  wp_straight
  have hSecs := secs_to_tm_holds (GF := GF) prog ext hDaysTbl t bTm offTm loTm hiTm
  wp_call Musl.All.Src__time____secs_to_tm.tu.fns[0]! hSecs
  iintro %rv ⟨%r, ⟨%hrv, %hr01⟩, Htm⟩
  wp_bind; iintro Hfuel; subst hrv
  rcases hr01 with rfl | rfl
  · iapply wpA_intro_roGlobal hUtcTbl rfl rfl (evalUtcTable prog.tags) rfl
    iintro %bUtc HroUtc _HrtUtc
    unfold tmFields
    icases Htm with ⟨%s0, %m0, %h0, %md0, %mo0, %y0, %wd0, %yd0, %dst0, %go0, %zn0,
      Hlv, Hs, Hm, Hh, Hmd, Hmo, Hy, Hwd, Hyd, Hdst, Hgo, Hzn⟩
    wp_run; isplitr; (ipureintro; exact .inr rfl); iframe
  · wp_straight; wp_errno_location hErrno
    unfold errnoAny errnoPt; icases Herr with ⟨%oldE, HerrP⟩; wp_run
    isplitr; (ipureintro; exact .inl rfl); iframe

end Proofs
end
end Curl.IrisProof.MuslTime
