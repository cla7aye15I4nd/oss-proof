import Logic.Auto
import Curl.Code.All.Lib__splay
import Curl.IrisProof.Splay.Tree
import Curl.IrisProof.Timeval

/-!
# `curl/lib/splay.c` on the Iris-based logic (`Curl.IrisProof.Splay`)

Verifies all 7 public timeout-tree API functions in `Curl.Code.All.Lib__splay.tu`
(completing all 11 functions of `lib/splay.c` together with `Curl.IrisProof.Splay.Tree`).
-/

namespace Curl.IrisProof.Splay

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Curl.Code.All.Lib__splay Curl.IrisProof.Timeval Curl.IrisProof.MuslTime Curl.IrisProof.Wait Curl.Math

local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Layouts, invariants, and specifications -/

def curlTimeoutsLayout : RecordLayout where
  tag := "Curl_timeouts"; isUnion := false; size := 16; align := 8
  fields := [{ name := "tree", offset := 0, ty := treePtrTy }, { name := "time_base_sec", offset := 8, ty := .int .i64 }]

structure EasySplayLayouts (tags : TypeEnv) : Prop where
  hTr : lookupRecord? tags "Curl_tree" = some curlTreeLayout
  hFlState : fieldLayout? tags "Curl_easy" "state" = some { name := "state", offset := 1696, ty := .structTy "UrlState" }
  hFlTo : fieldLayout? tags "UrlState" "timeouts" = some { name := "timeouts", offset := 272, ty := .structTy "expire_timers" }
  hFlNode : fieldLayout? tags "expire_timers" "splaynode" = some { name := "splaynode", offset := 0, ty := .structTy "Curl_tree" }
  hSzUrl : sizeofTy tags (.structTy "UrlState") = 840
  hSzExp : sizeofTy tags (.structTy "expire_timers") = 160
  hNotUEasy : (lookupRecord? tags "Curl_easy").map (·.isUnion) ≠ some true
  hNotUUrl : (lookupRecord? tags "UrlState").map (·.isUnion) ≠ some true
  hNotUExp : (lookupRecord? tags "expire_timers").map (·.isUnion) ≠ some true
  hFlexEasy : ∀ o h, Eval.isFlexField tags "Curl_easy" "state" { name := "state", offset := 1696, ty := .structTy "UrlState" } o h = false
  hFlexUrl : ∀ o h, Eval.isFlexField tags "UrlState" "timeouts" { name := "timeouts", offset := 272, ty := .structTy "expire_timers" } o h = false
  hFlexExp : ∀ o h, Eval.isFlexField tags "expire_timers" "splaynode" { name := "splaynode", offset := 0, ty := .structTy "Curl_tree" } o h = false

abbrev easyNodeSlot (d : Slot) : Slot := ⟨d.b, max d.off 0 + 1968, d.off.toNat + 1968, d.off.toNat + 2008⟩

def timeoutsInv (tags : TypeEnv) (to : Slot) (baseSec : Int) (t : SplayModel) : IProp GF :=
  iprop(⌜-2 ^ 62 ≤ baseSec ∧ baseSec ≤ 2 ^ 62 ∧ t.bst (-2 ^ 62) (2 ^ 62)⌝ ∗ lift (c99BlkSizeGe to.b to.hi) ∗
    fieldPt tags to.b to.off to.lo to.hi "Curl_timeouts" "tree" treePtrTy (some t.rootPtr) ∗
    fieldPt tags to.b to.off to.lo to.hi "Curl_timeouts" "time_base_sec" (.int .i64) (some (.int .i64 baseSec)) ∗ splayTree tags t)

def timeoutsInitSpec (tags : TypeEnv) (to : Slot) (oldTree? oldBase? : Option AbsVal) (pb? : Option (Slot × List (Option UInt8) × Int × Int)) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [to.toPtr, match pb? with | none => .null | some (p, _, _, _) => p.toPtr]⌝ ∗
    stackFuel 3 ∗ errnoAny tags ∗ lift (c99BlkSizeGe to.b to.hi) ∗ fieldPt tags to.b to.off to.lo to.hi "Curl_timeouts" "tree" treePtrTy oldTree? ∗
    fieldPt tags to.b to.off to.lo to.hi "Curl_timeouts" "time_base_sec" (.int .i64) oldBase? ∗
    match pb? with | none => iprop(emp) | some (p, bs, sec, usec) => iprop(⌜CurltimeBytes bs sec usec ∧ -2 ^ 62 ≤ sec ∧ sec ≤ 2 ^ 62 ∧ 0 ≤ p.off ∧ p.lo ≤ p.off.toNat ∧ p.off.toNat + 16 ≤ p.hi⌝ ∗ lift (c99ReadableBlock p.b p.hi) ∗ lift (c99ByteSlice p.b p.off bs)))
  post _ rv := iprop(∃ baseSec : Int, ⌜rv = .void ∧ (∀ p bs sec usec, pb? = some (p, bs, sec, usec) → baseSec = sec)⌝ ∗
    stackFuel 3 ∗ errnoAny tags ∗ timeoutsInv tags to baseSec .leaf ∗
    match pb? with | none => iprop(emp) | some (p, bs, _, _) => iprop(lift (c99ReadableBlock p.b p.hi) ∗ lift (c99ByteSlice p.b p.off bs)))

def timeoutsHasSpec (tags : TypeEnv) (d? : Option (Slot × Nat)) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [match d? with | none => .null | some (d, _) => d.toPtr]⌝ ∗
    match d? with | none => iprop(emp) | some (d, reg) => iprop(⌜0 ≤ d.off ∧ d.lo ≤ d.off.toNat + 1696 ∧ d.off.toNat + 2536 ≤ d.hi ∧ reg < 2⌝ ∗ lift (c99LivePtr d.toPtr) ∗ bitfieldPt tags d.b (easyNodeSlot d).off (easyNodeSlot d).lo (easyNodeSlot d).hi "Curl_tree" "registered" 0 1 (.int .u32) (some (.int .u32 reg))))
  post _ rv := iprop(⌜rv = .bool (match d? with | none => false | some (_, reg) => reg != 0)⌝ ∗
    match d? with | none => iprop(emp) | some (d, reg) => iprop(lift (c99LivePtr d.toPtr) ∗ bitfieldPt tags d.b (easyNodeSlot d).off (easyNodeSlot d).lo (easyNodeSlot d).hi "Curl_tree" "registered" 0 1 (.int .u32) (some (.int .u32 reg))))

def timeoutsOffsetUsSpec (tags : TypeEnv) (to pts : Slot) (baseSec sec usec : Int) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [to.toPtr, pts.toPtr] ∧ CurltimeDiffOk sec usec baseSec 0⌝ ∗ stackFuel 1 ∗ lift (c99BlkSizeGe to.b to.hi) ∗ fieldPt tags to.b to.off to.lo to.hi "Curl_timeouts" "time_base_sec" (.int .i64) (some (.int .i64 baseSec)) ∗ curltimePt tags pts sec usec)
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i64 r ∧ i64Min ≤ r ∧ r ≤ i64Max ∧ (-2 ^ 41 ≤ sec - baseSec ∧ sec - baseSec ≤ 2 ^ 41 → -(2 ^ 62) ≤ r ∧ r ≤ 2 ^ 62)⌝ ∗ stackFuel 1 ∗ lift (c99BlkSizeGe to.b to.hi) ∗ fieldPt tags to.b to.off to.lo to.hi "Curl_timeouts" "time_base_sec" (.int .i64) (some (.int .i64 baseSec)) ∗ curltimePt tags pts sec usec)

def timeoutsNextMsSpec (tags : TypeEnv) (to pnow : Slot) (baseSec sec usec : Int) (t : SplayModel) (pexp? pmid? : Option (Slot × Option AbsVal)) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [to.toPtr, pnow.toPtr, optSlotVal pexp?, optSlotVal pmid?] ∧ CurltimeDiffOk sec usec baseSec 0 ∧ -2 ^ 41 ≤ sec - baseSec ∧ sec - baseSec ≤ 2 ^ 41⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t ∗ curltimePt tags pnow sec usec ∗ optSlotPre tags (.int .i64) 8 pexp? ∗ optSlotPre tags (.int .u32) 4 pmid?)
  post _ rv := iprop(∃ (t' : SplayModel) (ms expV : Int) (midV : Nat), ⌜rv = .int .i32 ms ∧ -1 ≤ ms ∧ ms ≤ 2147483647 ∧ (∀ s k, t'.hasKey s k ↔ t.hasKey s k)⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t' ∗ curltimePt tags pnow sec usec ∗ optSlotPost tags (.int .i64) (.int .i64 expV) pexp? ∗ optSlotPost tags (.int .u32) (.int .u32 midV) pmid?)

def timeoutsAddSpec (tags : TypeEnv) (to d : Slot) (baseSec offsetUs : Int) (t : SplayModel) (mid : Nat) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [to.toPtr, d.toPtr, .int .i64 offsetUs] ∧ -2 ^ 62 < offsetUs ∧ offsetUs < 2 ^ 62 ∧ mid < 2 ^ 32 ∧ 0 ≤ d.off ∧ d.lo ≤ d.off.toNat + 1696 ∧ d.off.toNat + 2536 ≤ d.hi⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t ∗ lift (c99LivePtr d.toPtr) ∗ fieldPt tags d.b d.off d.lo d.hi "Curl_easy" "mid" (.int .u32) (some (.int .u32 mid)) ∗ treeNodeUnreg tags (easyNodeSlot d))
  post _ rv := iprop(∃ t' : SplayModel, ⌜rv = .void ∧ (∀ s k, t'.hasKey s k ↔ (s = easyNodeSlot d ∧ k = offsetUs) ∨ t.hasKey s k)⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t' ∗ lift (c99LivePtr d.toPtr) ∗ fieldPt tags d.b d.off d.lo d.hi "Curl_easy" "mid" (.int .u32) (some (.int .u32 mid)))

def timeoutsRemoveExpiredSpec (tags : TypeEnv) (to ts pmid : Slot) (baseSec sec usec : Int) (t : SplayModel) (oldMid? : Option AbsVal) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [to.toPtr, ts.toPtr, pmid.toPtr] ∧ CurltimeDiffOk sec usec baseSec 0 ∧ 0 ≤ pmid.off ∧ pmid.lo ≤ pmid.off.toNat ∧ pmid.off.toNat + 4 ≤ pmid.hi⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t ∗ curltimePt tags ts sec usec ∗ lift (c99BlkSizeGe pmid.b pmid.hi) ∗ lift (c99PointsTo tags pmid.b pmid.off (.int .u32) oldMid?))
  post _ rv := iprop(∃ (t' : SplayModel) (found : Bool) (midV : Nat), ⌜rv = .bool found ∧ midV < 2 ^ 32⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t' ∗ curltimePt tags ts sec usec ∗ lift (c99BlkSizeGe pmid.b pmid.hi) ∗ lift (c99PointsTo tags pmid.b pmid.off (.int .u32) (some (.int .u32 midV))) ∗ ((⌜found = false ∧ midV = 4294967295 ∧ (∀ s k, t'.hasKey s k ↔ t.hasKey s k)⌝) ∨ (∃ (rem : Slot) (remK : Int), ⌜found = true ∧ t.hasKey rem remK ∧ (∀ s k, t'.hasKey s k ∨ (s = rem ∧ k = remK) ↔ t.hasKey s k)⌝ ∗ treeNodeUnreg tags rem)))

def timeoutsRemoveSpec (tags : TypeEnv) (to d : Slot) (baseSec : Int) (t : SplayModel) (remK? : Option Int) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [to.toPtr, d.toPtr] ∧ 0 ≤ d.off ∧ d.lo ≤ d.off.toNat + 1696 ∧ d.off.toNat + 2536 ≤ d.hi ∧ (∀ k, remK? = some k → t.hasKey (easyNodeSlot d) k)⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t ∗ lift (c99LivePtr d.toPtr) ∗ match remK? with | none => treeNodeUnreg tags (easyNodeSlot d) | some _ => iprop(emp))
  post _ rv := iprop(∃ t' : SplayModel, ⌜rv = .bool remK?.isSome ∧ match remK? with | none => ∀ s k, t'.hasKey s k ↔ t.hasKey s k | some remK => ∀ s k, t'.hasKey s k ∨ (s = easyNodeSlot d ∧ k = remK) ↔ t.hasKey s k⌝ ∗ stackFuel 2 ∗ timeoutsInv tags to baseSec t' ∗ lift (c99LivePtr d.toPtr) ∗ treeNodeUnreg tags (easyNodeSlot d))

/-! ## Proofs of the 7 Public Functions -/

section Proofs
variable (prog : Program) (ext : ExtFn)

private theorem curltime_localsFit (hCt : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    {fn : FnDef} (h : ∀ y ∈ fn.locals, y.isAddressTaken = false ∨ y.ty = .structTy "curltime") : localsFit prog.tags fn.locals :=
  localsFit_of_ty (tags := prog.tags) (ty := .structTy "curltime") (sz := 16) (by simp [sizeofTy, hCt, curltimeLayout]) (by decide) h

theorem curl_timeouts_init_holds (hCt : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hTs : lookupRecord? prog.tags "timespec" = some timespecLayout) (hTv : lookupRecord? prog.tags "timeval" = some timevalLayout)
    (hNoClk : prog.findFn? ⟨none, "clock_gettime"⟩ = none) (hClk : ClockGettimeValid ext prog.tags)
    (hGtod : prog.findFn? ⟨none, "gettimeofday"⟩ = some Musl.All.Projects__musl__posix_sys_wrappers.tu.fns[2]!)
    (hPnow : prog.findFn? ⟨none, "curlx_pnow"⟩ = some Curl.Code.All.Lib__curlx__timeval.tu.fns[0]!)
    (hNow : prog.findFn? ⟨none, "curlx_now"⟩ = some Curl.Code.All.Lib__curlx__timeval.tu.fns[1]!)
    (hNoMem : prog.findFn? ⟨none, "memmove"⟩ = none) (hMem : Logic.Interface.Libc.MemStrAxioms (c99Logic (extRel ext)))
    (to : Slot) (oldTree? oldBase? : Option AbsVal) (pb? : Option (Slot × List (Option UInt8) × Int × Int)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (timeoutsInitSpec prog.tags to oldTree? oldBase? pb?) := by
  have hSzCt : sizeofTy prog.tags (.structTy "curltime") = 16 := by simp [sizeofTy, hCt, curltimeLayout]
  have hAlCt : alignofTy prog.tags (.structTy "curltime") = 8 := by simp [alignofTy, hCt, curltimeLayout]
  have hNowFit := curltime_localsFit prog hCt (fn := Curl.Code.All.Lib__curlx__timeval.tu.fns[1]!) (by decide)
  wp_start; iintro ⟨⟨%ha, Hfuel, Herr, HgeTo, HtoTr, HtoBs, Hpb⟩, Hstk⟩; subst ha
  wp_stack1 newBlks hblksLen Hstk => bTb (HoTb, HaTb, HbsTb)
  cases pb? with
  | none =>
    wp_straight; have hNowH := curlx_now_holds (GF := GF) prog ext hCt hTs hTv hNoClk hClk hGtod hPnow
    wp_call Curl.Code.All.Lib__curlx__timeval.tu.fns[1]! hNowH; iintro %rv ⟨%bs, %sec, %usec, ⟨%hrv, %hBs, %hs0, %hs62, %hu0, %hu9⟩, Hfuel, Herr⟩
    wp_bind; iintro Hfuel0; subst hrv; have hLen := hBs.length; wp_straight
    icases curltime_of_concrete hCt hBs $$ [$HoTb $HaTb $HbsTb] with ⟨HoTb, HaTb, HgeTb, HtbS, HtbU, %pad, %hpad, Hpad⟩
    wp_straight; ihave HstkRes := curltime_to_stackRes hCt hpad $$ [$HoTb $HtbS $HtbU $Hpad]
    wp_run; isplitl [HstkRes]; (· iexact HstkRes); iexists sec; wp_pure ⟨rfl, fun _ _ _ _ h => by cases h⟩
    wp_merge_fuel; unfold timeoutsInv; dsimp only [splayTree, SplayModel.rootPtr]; iframe; ipureintro; exact ⟨by omega, hs62, trivial⟩
  | some p4 =>
    rcases p4 with ⟨p, bs, sec, usec⟩; icases Hpb with ⟨⟨%hBs, %hsLo, %hsHi, %hp0, %hplo, %hphi⟩, HrdP, HbsP⟩
    have hLen := hBs.length; wp_straight; wp_memmove hMem; wp_straight
    simp only [List.drop_eq_nil_of_le (by simp : (List.replicate 16 (none : Option UInt8)).length ≤ 16), List.append_nil]
    icases curltime_of_concrete hCt hBs $$ [$HoTb $HaTb $HbsTb] with ⟨HoTb, HaTb, HgeTb, HtbS, HtbU, %pad, %hpad, Hpad⟩
    wp_straight; ihave HstkRes := curltime_to_stackRes hCt hpad $$ [$HoTb $HtbS $HtbU $Hpad]
    wp_run; isplitl [HstkRes]; (· iexact HstkRes); iexists sec; wp_pure ⟨rfl, fun _ _ _ _ h => by injection h with h; injection h with _ h; injection h with _ h; exact (Prod.mk.inj h).1⟩
    unfold timeoutsInv; dsimp only [splayTree, SplayModel.rootPtr]; iframe; ipureintro; exact ⟨hsLo, hsHi, trivial⟩

theorem curl_timeouts_has_holds (hL : EasySplayLayouts prog.tags) (d? : Option (Slot × Nat)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (timeoutsHasSpec prog.tags d?) := by
  obtain ⟨hTr, hFlS, hFlT, hFlN, hSzU, hSzE, hNUE, hNUU, hNUEx, hFE, hFU, hFEx⟩ := hL
  have hSzTr : sizeofTy prog.tags (.structTy "Curl_tree") = 40 := by simp [sizeofTy, hTr, curlTreeLayout]
  wp_start; iintro ⟨%ha, Hd⟩; subst ha
  cases d? with
  | none => wp_run; wp_pure rfl; iempintro
  | some p => rcases p with ⟨d, reg⟩; icases Hd with ⟨⟨%hd0, %hdlo, %hdhi, %hreg⟩, HlvD, Hreg⟩; wp_run; wp_pure (by cases reg with | zero => rfl | succ r => cases r with | zero => rfl | succ _ => omega); dsimp only; iframe

theorem curl_timeouts_offset_us_holds (hCt : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hPus : prog.findFn? ⟨none, "curlx_ptimediff_us"⟩ = some Curl.Code.All.Lib__curlx__timeval.tu.fns[6]!)
    (to pts : Slot) (baseSec sec usec : Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (timeoutsOffsetUsSpec prog.tags to pts baseSec sec usec) := by
  have hSzCt : sizeofTy prog.tags (.structTy "curltime") = 16 := by simp [sizeofTy, hCt, curltimeLayout]
  have hAlCt : alignofTy prog.tags (.structTy "curltime") = 8 := by simp [alignofTy, hCt, curltimeLayout]
  wp_start; iintro ⟨⟨⟨%ha, %hOk⟩, Hfuel, HgeTo, HtoBs, Hpts⟩, Hstk⟩; subst ha
  have hOk' := hOk; rcases hOk' with ⟨hs1Lo, hs1Hi, hs2Lo, hs2Hi, hdLo, hdHi, hu1Lo, hu1Hi, hu2Lo, hu2Hi⟩
  dsimp only [i64Min, i64Max] at hs1Lo hs1Hi hs2Lo hs2Hi hdLo hdHi
  wp_stack1 newBlks hblksLen Hstk => bTb (HoTb, HaTb, HbsTb)
  icases struct2_pad4_of_alloc (fieldOk_curltime_sec hCt) (fieldOk_curltime_usec hCt)
    (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
    (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ [$HoTb $HaTb $HbsTb] with ⟨HoTb, HaTb, HlvTb, HtbS, HtbU, Hpad⟩
  icases lift_blockOwned_dup_blkSizeGe bTb .stack 16 16 (Nat.le_refl 16) $$ HoTb with ⟨HoTb, HgeTb⟩
  unfold curltimePt; icases Hpts with ⟨HgeP, HpS, HpU⟩; wp_straight
  have hPusH := curlx_ptimediff_us_holds (GF := GF) prog ext pts.b pts.off pts.lo pts.hi sec usec bTb 0 0 16 baseSec 0
  wp_call Curl.Code.All.Lib__curlx__timeval.tu.fns[6]! hPusH; iintro %rv ⟨%r, ⟨%hrv, %hrLo, %hrHi, %hrBnd⟩, HgeP, HpS, HpU, HgeTb, HtbS, HtbU⟩
  dsimp only [i64Min, i64Max] at hrLo hrHi; wp_bind; iintro Hfuel; subst hrv
  ihave HstkRes := curltime_to_stackRes hCt (by decide) $$ [$HoTb $HtbS $HtbU $Hpad]
  wp_run; isplitl [HstkRes]; (· iexact HstkRes); iexists r; wp_pure ⟨rfl, hrLo, hrHi, hrBnd⟩; iframe

theorem curl_timeouts_next_ms_holds (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout)
    (hCt : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (hOff : prog.findFn? ⟨none, "Curl_timeouts_offset_us"⟩ = some tu.fns[2]!)
    (hPus : prog.findFn? ⟨none, "curlx_ptimediff_us"⟩ = some Curl.Code.All.Lib__curlx__timeval.tu.fns[6]!)
    (hCeil : prog.findFn? ⟨none, "curlx_us_to_ceil_ms"⟩ = some Curl.Code.All.Lib__curlx__timeval.tu.fns[5]!)
    (to pnow : Slot) (baseSec sec usec : Int) (t : SplayModel) (pexp? pmid? : Option (Slot × Option AbsVal)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (timeoutsNextMsSpec prog.tags to pnow baseSec sec usec t pexp? pmid?) := by
  have hSplayFit := splay_localsFit prog hTr
  have hOffFit := curltime_localsFit prog hCt (fn := tu.fns[2]!) (by decide)
  wp_start; iintro ⟨⟨%ha, %hOk, %hdLo, %hdHi⟩, Hfuel, Hinv, Hnow, Hexp, Hmid⟩; subst ha
  unfold timeoutsInv; icases Hinv with ⟨⟨%hbLo, %hbHi, %hBst⟩, HgeTo, HtoTr, HtoBs, Ht⟩
  cases t with
  | leaf =>
    cases pmid? <;> cases pexp? <;> (unfold optSlotVal optSlotPre optSlotPost at *; (try icases Hmid with ⟨⟨%hm0, %hmlo, %hmhi⟩, HgeM, HptM⟩); (try icases Hexp with ⟨⟨%he0, %helo, %hehi⟩, HgeE, HptE⟩); wp_run; iexists .leaf, (-1), 0, 4294967295; wp_pure ⟨rfl, by omega, by omega, fun _ _ => Iff.rfl⟩; dsimp only [SplayModel.rootPtr]; iframe; ipureintro; exact ⟨hbLo, hbHi, trivial⟩)
  | node r0 k0 id0 sm0 l0 rr0 =>
    wp_straight; have hSplayH := splay_holds (GF := GF) prog ext hTr (-2 ^ 62) (2 ^ 62) (-9223372036854775808) (.node r0 k0 id0 sm0 l0 rr0)
    wp_call tu.fns[4]! hSplayH; iintro %rv Hres
    icases Hres with (⟨%hLeaf, _⟩ | ⟨%r, %rk, %rid, %rsm, %L', %R', ⟨%hrv, %ht'Bst, _, _, %hMemEq⟩, Ht'⟩)
    · cases hLeaf
    · wp_bind; iintro Hfuel0; subst hrv; wp_merge_fuel; obtain ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, hrLBst, hrRBst⟩ := ht'Bst
      wp_straight; have hOffH := curl_timeouts_offset_us_holds (GF := GF) prog ext hCt hPus to pnow baseSec sec usec
      wp_call tu.fns[2]! hOffH; iintro %rvE ⟨%el, ⟨%hrvE, %helLo, %helHi, %helBnd⟩, Hfuel1, HgeTo, HtoBs, Hnow⟩
      wp_bind; iintro Hfuel0; subst hrvE; wp_merge_fuel; obtain ⟨hel62Lo, hel62Hi⟩ := helBnd ⟨hdLo, hdHi⟩
      have hDR1 : i64Min ≤ rk - el := by dsimp only [i64Min]; omega
      have hDR2 : rk - el ≤ i64Max := by dsimp only [i64Max]; omega
      dsimp only [splayTree, treeNodeRaw]; icases Ht' with ⟨⟨HgeR, HrSm, HrLg, HrSa, HrK, HrId, HrReg⟩, HrCh, HL', HR'⟩
      cases pmid? <;> cases pexp? <;> (
        unfold optSlotVal optSlotPre optSlotPost at *; (try icases Hmid with ⟨⟨%hm0, %hmlo, %hmhi⟩, HgeM, HptM⟩); (try icases Hexp with ⟨⟨%he0, %helo, %hehi⟩, HgeE, HptE⟩);
        wp_straight; by_cases hPos : rk - el > 0
        · wp_straight; have hCeilH := curlx_us_to_ceil_ms_holds (GF := GF) prog ext (rk - el)
          wp_call Curl.Code.All.Lib__curlx__timeval.tu.fns[5]! hCeilH
          iintro %rvC ⟨%ms, ⟨%hrvC, %hmsLo, %hmsHi, %hmsGe⟩⟩; dsimp only [i64Min, i64Max] at hmsLo hmsHi
          wp_bind; iintro Hfuel0; subst hrvC; wp_merge_fuel; wp_straight; have hms0 : 0 ≤ ms := hmsGe (by omega)
          by_cases hBig : ms > 2147483647 <;> (wp_run; iexists (.node r rk rid rsm L' R'), _, rk, rid; wp_pure ⟨rfl, by omega, by omega, hMemEq⟩; dsimp only [splayTree, treeNodeRaw, SplayModel.rootPtr]; iframe; ipureintro; exact ⟨hbLo, hbHi, hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, hrLBst, hrRBst⟩)
        · wp_run; iexists (.node r rk rid rsm L' R'), 0, rk, rid; wp_pure ⟨rfl, by omega, by omega, hMemEq⟩; dsimp only [splayTree, treeNodeRaw, SplayModel.rootPtr]; iframe; ipureintro; exact ⟨hbLo, hbHi, hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, hrLBst, hrRBst⟩)

theorem curl_timeouts_add_holds (hL : EasySplayLayouts prog.tags)
    (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (hIns : prog.findFn? ⟨some "splay.c", "splayinsert"⟩ = some tu.fns[5]!)
    (to d : Slot) (baseSec offsetUs : Int) (t : SplayModel) (mid : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]! (timeoutsAddSpec prog.tags to d baseSec offsetUs t mid) := by
  obtain ⟨hTr, hFlS, hFlT, hFlN, hSzU, hSzE, hNUE, hNUU, hNUEx, hFE, hFU, hFEx⟩ := hL
  have hSzTr : sizeofTy prog.tags (.structTy "Curl_tree") = 40 := by simp [sizeofTy, hTr, curlTreeLayout]
  wp_start; iintro ⟨⟨%ha, %hoLo, %hoHi, %hmid, %hd0, %hdlo, %hdhi⟩, Hfuel, Hinv, HgeD, HdMid, Hnode⟩; subst ha
  unfold timeoutsInv; icases Hinv with ⟨⟨%hbLo, %hbHi, %hBst⟩, HgeTo, HtoTr, HtoBs, Ht⟩
  wp_straight; have hInsH := splayinsert_holds (GF := GF) prog ext hTr hSplay (-2 ^ 62) (2 ^ 62) offsetUs t (easyNodeSlot d) mid
  wp_call tu.fns[5]! hInsH; iintro %rv ⟨%t', ⟨%hrv, %hBst', %hMem'⟩, Hfuel, Ht'⟩
  wp_bind; iintro Hfuel0; subst hrv; wp_merge_fuel; wp_run; iexists t'; wp_pure ⟨rfl, hMem'⟩; iframe; ipureintro; exact ⟨hbLo, hbHi, hBst'⟩

theorem curl_timeouts_remove_expired_holds (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout)
    (hCt : lookupRecord? prog.tags "curltime" = some curltimeLayout)
    (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (hOff : prog.findFn? ⟨none, "Curl_timeouts_offset_us"⟩ = some tu.fns[2]!)
    (hPus : prog.findFn? ⟨none, "curlx_ptimediff_us"⟩ = some Curl.Code.All.Lib__curlx__timeval.tu.fns[6]!)
    (hBest : prog.findFn? ⟨some "splay.c", "splaygetbest"⟩ = some tu.fns[7]!)
    (to ts pmid : Slot) (baseSec sec usec : Int) (t : SplayModel) (oldMid? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[8]! (timeoutsRemoveExpiredSpec prog.tags to ts pmid baseSec sec usec t oldMid?) := by
  have hOffFit := curltime_localsFit prog hCt (fn := tu.fns[2]!) (by decide)
  wp_start; iintro ⟨⟨%ha, %hOk, %hm0, %hmlo, %hmhi⟩, Hfuel, Hinv, Hts, HgeM, HptM⟩; subst ha
  unfold timeoutsInv; icases Hinv with ⟨⟨%hbLo, %hbHi, %hBst⟩, HgeTo, HtoTr, HtoBs, Ht⟩
  cases t with
  | leaf => wp_run; iexists .leaf, false, 4294967295; wp_pure ⟨rfl, by omega⟩; dsimp only [SplayModel.rootPtr]; iframe; wp_pure ⟨hbLo, hbHi, trivial⟩; ileft; ipureintro; exact ⟨rfl, rfl, fun _ _ => Iff.rfl⟩
  | node r0 k0 id0 sm0 l0 rr0 =>
    have hScopeFit : localsFit prog.tags [{ name := "t", ty := treePtrTy, isAddressTaken := true }, { name := "elapsed_us", ty := .int .i64 }] := by simp [localsFit, sizeofTy, ptrDiffLimit]
    wp_straight; rename_i blksT _ hlenT; wp_stack1 blksT hlenT Hstk => bT (HoT, HaT, HbsT)
    icases stackSlot_of_alloc (tags := prog.tags) (ty := treePtrTy) (by simp [sizeofTy, CTy.unqual]) (by omega) (by simp [alignofTy, CTy.unqual]) $$ [$HoT $HaT $HbsT] with ⟨HoT, HptT⟩
    icases lift_blockOwned_dup_blkSizeGe bT .stack 8 8 (Nat.le_refl 8) $$ HoT with ⟨HoT, HgeT⟩
    wp_straight; have hOffH := curl_timeouts_offset_us_holds (GF := GF) prog ext hCt hPus to ts baseSec sec usec
    wp_call tu.fns[2]! hOffH; iintro %rvE ⟨%el, ⟨%hrvE, %helLo, %helHi, _⟩, Hfuel1, HgeTo, HtoBs, Hts⟩
    dsimp only [i64Min, i64Max] at helLo helHi; wp_bind; iintro Hfuel0; subst hrvE; wp_merge_fuel; wp_straight
    have hBestH := splaygetbest_holds (GF := GF) prog ext hTr hSplay (-2 ^ 62) (2 ^ 62) el (.node r0 k0 id0 sm0 l0 rr0) ⟨bT, 0, 0, 8⟩ (some .null)
    wp_call tu.fns[7]! hBestH; iintro %rvB ⟨%t', ⟨%hrvB, %hBst'⟩, Hfuel2, Ht', HgeT, Hrem⟩; wp_bind; iintro Hfuel0; subst hrvB; wp_merge_fuel
    icases Hrem with (⟨%hSame, HptT⟩ | ⟨%rem, %remK, %remId, %sm?, %lg?, ⟨%hrId, %hHas, _, %hRemEq⟩, HptT, HremN⟩)
    · wp_straight; ihave HbsT := lift_pointsTo_to_byteSlice $$ HptT
      ihave HstkT := lift_stackOwned_singleton (b := bT) (sz := 8) (by simp [sizeofTy, CTy.unqual]) $$ [$HoT $HbsT]
      isplitl [HstkT]; (· iexact HstkT); iintro !>; wp_run; iexists t', false, 4294967295; wp_pure ⟨rfl, by omega⟩
      iframe; wp_pure ⟨trivial, trivial, hBst'⟩; ileft; ipureintro; exact ⟨rfl, rfl, hSame⟩
    · dsimp only [treeNodeRaw]; icases HremN with ⟨HgeR, HrSm, HrLg, HrSa, HrK, HrId, HrReg⟩; wp_straight
      ihave HbsT := lift_pointsTo_to_byteSlice $$ HptT; ihave HstkT := stackRes_singleton (b := bT) (sz := 8) (by simp [sizeofTy, CTy.unqual]) $$ [$HoT $HbsT]
      isplitl [HstkT]; (· rw [List.append_nil]; iexact HstkT); iexists t', true, remId; wp_pure ⟨rfl, hrId⟩
      iframe; wp_pure ⟨trivial, trivial, hBst'⟩; iright; iexists rem, remK; wp_pure ⟨rfl, hHas, hRemEq⟩
      unfold treeNodeUnreg treeNodeRaw; iexists sm?, lg?, (some .null), (some (.int .i64 remK)), (some (.int .u32 remId)); iframe

theorem curl_timeouts_remove_holds (hL : EasySplayLayouts prog.tags) (hTo : lookupRecord? prog.tags "Curl_timeouts" = some curlTimeoutsLayout)
    (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (hRem : prog.findFn? ⟨some "splay.c", "splayremove"⟩ = some tu.fns[9]!)
    (to d : Slot) (baseSec : Int) (t : SplayModel) (remK? : Option Int) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[10]! (timeoutsRemoveSpec prog.tags to d baseSec t remK?) := by
  obtain ⟨hTr, hFlS, hFlT, hFlN, hSzU, hSzE, hNUE, hNUU, hNUEx, hFE, hFU, hFEx⟩ := hL
  have hSzTr : sizeofTy prog.tags (.structTy "Curl_tree") = 40 := by simp [sizeofTy, hTr, curlTreeLayout]
  have hFlToTr : fieldLayout? prog.tags "Curl_timeouts" "tree" = some { name := "tree", offset := 0, ty := treePtrTy } := by simp [fieldLayout?, hTo, curlTimeoutsLayout]
  have hNotUTo : (lookupRecord? prog.tags "Curl_timeouts").map (·.isUnion) ≠ some true := by simp [hTo, curlTimeoutsLayout]
  wp_start; iintro ⟨⟨%ha, %hd0, %hdlo, %hdhi, %hMem⟩, Hfuel, Hinv, HgeD, Hnd⟩; subst ha
  cases remK? with
  | none =>
    dsimp only [treeNodeUnreg, treeNodeRaw]; icases Hnd with ⟨%sm?, %lg?, %sa?, %k?, %id?, HgeN, HnSm, HnLg, HnSa, HnK, HnId, HnReg⟩
    wp_run; iexists t; wp_pure ⟨rfl, fun _ _ => Iff.rfl⟩; iframe
  | some remK =>
    have hHas := hMem remK rfl; unfold timeoutsInv; icases Hinv with ⟨⟨%hbLo, %hbHi, %hBst⟩, HgeTo, HtoTr, HtoBs, Ht⟩
    icases splayTree_focus hHas $$ Ht with ⟨Hkr, HwF⟩; dsimp only [nodeKeyReg]; icases Hkr with ⟨HgeN, HkN, HregN⟩
    wp_straight; ihave Ht := HwF $$ [HgeN HkN HregN]; (· iframe)
    icases lift_blkSizeGe_dup $$ HgeTo with ⟨HgeTo1, HgeTo2⟩
    icases fieldPt_open_ptr hFlToTr $$ HtoTr with ⟨⟨%hto0, %htolo, %htohi⟩, HptTr, HwTr⟩
    have hSz8 : sizeofTy prog.tags treePtrTy = 8 := by simp [sizeofTy]
    simp only [hSz8] at htohi
    ihave HgeTr := lift_blkSizeGe_mono (hi' := to.off.toNat + 8) (by omega) $$ HgeTo1
    have hRemH := splayremove_holds (GF := GF) prog ext hTr hSplay (-2 ^ 62) (2 ^ 62) t (easyNodeSlot d) remK ⟨to.b, ((to.off.toNat : Nat) : Int), to.off.toNat, to.off.toNat + 8⟩ (some t.rootPtr)
    wp_call tu.fns[9]! hRemH; iintro %rv ⟨%t', ⟨%hrv, %hBst', %hEq'⟩, Hfuel, Ht', Hunreg, HgeTr, HptTr⟩
    wp_bind; iintro Hfuel0; subst hrv; wp_merge_fuel; ihave HtoTr := HwTr $$ HptTr; wp_run; iexists t'; wp_pure ⟨rfl, hEq'⟩; iframe; ipureintro; exact ⟨hbLo, hbHi, hBst'⟩

end Proofs
end
end Curl.IrisProof.Splay
