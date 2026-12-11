import Logic.Auto
import Curl.Code.All.Lib__curlx__strparse
import Curl.IrisProof.Strequal

/-! # `curl/lib/curlx/strparse.c` specifications & numeric/whitespace parsers (`Curl.IrisProof.Strparse.Num`)
Defines shared predicates/specs and verifies functions 9..14 & 21 (`str_num_base`, `curlx_str_number`,
`curlx_str_hex`, `curlx_str_octal`, `curlx_str_numblanks`, `curlx_str_newline`, `curlx_str_passblanks`). -/
namespace Curl.IrisProof.Strparse
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness Curl.Code.All.Lib__curlx__strparse Curl.IrisProof.Strequal Curl.IrisProof.Strcase
open Logic.Interface (AbsVal u8ToI8 u8ToI8_eq_zero_iff)
open Logic.Interface.Libc (MemStrAxioms)
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

abbrev constCharPtrTy : CTy := .ptr (.const_ (.int .i8))
def hexAsciiTable : List UInt8 :=
  [16, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 10, 11, 12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 11, 12, 13, 14, 15]
private theorem evalHexTable (tags : TypeEnv) : evalPureConstBytes tags tu.globals[0]! = some hexAsciiTable := by
  rw [evalPureConstBytes_noTags tags tu.globals[0]! rfl]; decide +kernel
private theorem hexTable_mask_16 : ∀ i : Fin 55, ((hexAsciiTable[i.val]'(i.isLt)).toNat : Int) % 16 ≥ 0 ∧ ((hexAsciiTable[i.val]'(i.isLt)).toNat : Int) % 16 < 16 := by decide
private theorem hexTable_mask_10 : ∀ i : Fin 10, ((hexAsciiTable[i.val]'(Nat.lt_trans i.isLt (by decide))).toNat : Int) % 16 < 10 := by decide
private theorem hexTable_mask_8 : ∀ i : Fin 8, ((hexAsciiTable[i.val]'(Nat.lt_trans i.isLt (by decide))).toNat : Int) % 16 < 8 := by decide
private theorem hexAsciiTable_length : hexAsciiTable.length = 55 := rfl
private theorem hexTable_mask_lt (base m : Int) (hbm : (base = 8 ∧ m = 55) ∨ (base = 10 ∧ m = 57) ∨ (base = 16 ∧ m = 102))
    (c : UInt8) (hlo : 48 ≤ u8ToI8 c) (hhi : u8ToI8 c ≤ m) (hlen : (u8ToI8 c).toNat - 48 < hexAsciiTable.length) :
    ((hexAsciiTable[(u8ToI8 c).toNat - 48]'hlen).toNat : Int) % 16 ≥ 0 ∧ ((hexAsciiTable[(u8ToI8 c).toNat - 48]'hlen).toNat : Int) % 16 < base := by
  have hidx : (u8ToI8 c).toNat - 48 < 55 := by rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨(hexTable_mask_16 ⟨(u8ToI8 c).toNat - 48, hidx⟩).1, ?_⟩
  rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hexTable_mask_8 ⟨(u8ToI8 c).toNat - 48, by omega⟩
  · exact hexTable_mask_10 ⟨(u8ToI8 c).toNat - 48, by omega⟩
  · exact (hexTable_mask_16 ⟨(u8ToI8 c).toNat - 48, hidx⟩).2
attribute [local irreducible] hexAsciiTable
private theorem hex_nz_of_getD {s : List UInt8} {i : Nat} (hlt : i < s.length) {h1 : (u8ToI8 (s[i]?.getD 0)).toNat - 48 < hexAsciiTable.length} (h2 : (u8ToI8 (s[i]'hlt)).toNat - 48 < hexAsciiTable.length) (h : (hexAsciiTable[(u8ToI8 (s[i]?.getD 0)).toNat - 48]'h1).toNat ≠ 0) : (hexAsciiTable[(u8ToI8 (s[i]'hlt)).toNat - 48]'h2).toNat ≠ 0 := by
  have heq : s[i]?.getD 0 = s[i]'hlt := by simp [List.getElem?_eq_getElem hlt]
  simpa only [heq] using h
private theorem tdiv_bounds {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a.tdiv b ∧ a.tdiv b ≤ a := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha]; refine ⟨Int.ediv_nonneg ha (by omega), ?_⟩
  have h1 : b * (a / b) ≤ a := by have := Int.mul_ediv_add_emod a b; have := Int.emod_nonneg a (by omega : b ≠ 0); omega
  have h2 : 1 * (a / b) ≤ b * (a / b) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.ediv_nonneg ha (by omega)); omega
private theorem num_step_le_max {num max base d : Int} (hb : 0 < base) (hmd : 0 ≤ max - d) (hcut : num ≤ (max - d).tdiv base) : num * base + d ≤ max := by
  rw [Int.tdiv_eq_ediv_of_nonneg hmd] at hcut; have h1 := Int.mul_le_mul_of_nonneg_right hcut (by omega : 0 ≤ base)
  have h2 := Int.mul_ediv_add_emod (max - d) base; have h3 := Int.emod_nonneg (max - d) (by omega : base ≠ 0); have h4 := Int.mul_comm ((max - d) / base) base; omega
theorem cstr_nz_lt {s : List UInt8} {i : Nat} (hnn : s.all (· != 0) = true) (hle : i ≤ s.length) (h : u8ToI8 (s[i]?.getD 0) ≠ 0) : i < s.length := by
  have hnz : s.getD i 0 ≠ 0 := fun hz => h (by rw [← List.getD_eq_getElem?_getD, hz]; exact Logic.Interface.u8ToI8_zero)
  have := mt (Logic.Interface.cstr_getD_eq_zero_iff hnn hle).mpr hnz; omega

/-! ## Predicates & Specifications -/
abbrev I32Ok (r : Int) : Prop := -2147483648 ≤ r ∧ r ≤ 2147483647
abbrev SlotOk (lo hi : Nat) (off : Int) (sz : Nat) : Prop := 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + sz ≤ hi ∧ hi < 2 ^ 63
abbrev CStrSliceOk (s : List UInt8) (pos : Nat) (baseOff : Int) (slo shi sz : Nat) : Prop :=
  s.all (· != 0) = true ∧ s.length < 2 ^ 63 ∧ pos ≤ s.length ∧ 0 ≤ baseOff ∧ slo ≤ baseOff.toNat ∧ baseOff.toNat + s.length + 1 ≤ shi ∧ shi ≤ sz ∧ shi < 2 ^ 63
abbrev BufSliceOk (fullBs : List UInt8) (start len : Nat) (baseOff : Int) (blo bhi sz : Nat) : Prop :=
  fullBs.length < 2 ^ 63 ∧ start + len ≤ fullBs.length ∧ 0 ≤ baseOff ∧ blo ≤ baseOff.toNat ∧ baseOff.toNat + fullBs.length ≤ bhi ∧ bhi ≤ sz ∧ bhi < 2 ^ 63

def curlStrOpt (tags : TypeEnv) (p : AbsVal) (sv? lv? : Option AbsVal) : IProp GF :=
  iprop(∃ (b lo hi : Nat) (off : Int), ⌜p = .ptr b off lo hi ∧ SlotOk lo hi off 16⌝ ∗ lift (c99BlkSizeGe b hi) ∗ fieldPt tags b off lo hi "Curl_str" "str" constCharPtrTy sv? ∗ fieldPt tags b off lo hi "Curl_str" "len" (.int .u64) lv?)
def curlStr (tags : TypeEnv) (p sv : AbsVal) (len : Nat) : IProp GF :=
  iprop(⌜isPtrOrNull sv ∧ len < 2 ^ 64⌝ ∗ curlStrOpt tags p (some sv) (some (.int .u64 len)))
def curlStrBuf (tags : TypeEnv) (p : AbsVal) (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) : IProp GF :=
  iprop(∃ (sz lo hi : Nat) (w : Bool), ⌜BufSliceOk fullBs start len baseOff lo hi sz⌝ ∗ curlStr tags p (.ptr b (baseOff + start) lo hi) len ∗ lift (c99SharedBlock b sz w) ∗ lift (c99ByteSlice b baseOff (fullBs.map some)))
def lineCursor (tags : TypeEnv) (linep : AbsVal) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) : IProp GF :=
  iprop(∃ (bp lo hi : Nat) (poff : Int) (slo shi sz : Nat) (w : Bool), ⌜linep = .ptr bp poff lo hi ∧ SlotOk lo hi poff 8 ∧ CStrSliceOk s pos baseOff slo shi sz⌝ ∗
    lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos) slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])))
def i64Slot (tags : TypeEnv) (p : AbsVal) (v? : Option AbsVal) : IProp GF :=
  iprop(∃ (b lo hi : Nat) (off : Int), ⌜p = .ptr b off lo hi ∧ SlotOk lo hi off 8⌝ ∗ lift (c99BlkSizeGe b hi) ∗ lift (c99PointsTo tags b off (.int .i64) v?))

def strInitSpec (tags : TypeEnv) (sv? lv? : Option AbsVal) : FnSpec GF where
  pre args := iprop(∃ out, ⌜args = [out]⌝ ∗ curlStrOpt tags out sv? lv?)
  post args rv := match args with | [out] => iprop(⌜rv = .void⌝ ∗ curlStr tags out .null 0) | _ => iprop(False)
def strAssignSpec (tags : TypeEnv) (sv? lv? : Option AbsVal) (strV : AbsVal) (len : Nat) : FnSpec GF where
  pre args := iprop(∃ out, ⌜args = [out, strV, .int .u64 len] ∧ isPtrOrNull strV ∧ len < 2 ^ 64⌝ ∗ curlStrOpt tags out sv? lv?)
  post args rv := match args with | [out, _, _] => iprop(⌜rv = .void⌝ ∗ curlStr tags out strV len) | _ => iprop(False)
def strTrimSpec (tags : TypeEnv) (sv : AbsVal) (oldLen trimLen : Nat) : FnSpec GF where
  pre args := iprop(∃ out, ⌜args = [out, .int .u64 trimLen] ∧ trimLen ≤ oldLen⌝ ∗ curlStr tags out sv oldLen)
  post args rv := match args with | [out, _] => iprop(⌜rv = .void⌝ ∗ curlStr tags out sv (oldLen - trimLen)) | _ => iprop(False)
def strScanOutSpec (tags : TypeEnv) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos max : Nat) (sv? lv? : Option AbsVal) (F : IProp GF) (extra : List AbsVal) : FnSpec GF where
  pre args := iprop(∃ linep out, ⌜args = linep :: out :: .int .u64 max :: extra ∧ isPtrOrNull linep ∧ isPtrOrNull out ∧ max < 2 ^ 64⌝ ∗ F ∗ lineCursor tags linep bs baseOff s pos ∗ curlStrOpt tags out sv? lv?)
  post args rv := match args with | linep :: out :: _ => iprop(∃ (r : Int) (pos' : Nat) (sv : AbsVal) (len : Nat), ⌜rv = .int .i32 r ∧ I32Ok r ∧ pos ≤ pos' ∧ pos' ≤ s.length⌝ ∗ F ∗ lineCursor tags linep bs baseOff s pos' ∗ curlStr tags out sv len) | _ => iprop(False)
def strAdvanceSpec (tags : TypeEnv) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (F : IProp GF) (extra : List AbsVal) : FnSpec GF where
  pre args := iprop(∃ linep, ⌜args = linep :: extra ∧ isPtrOrNull linep⌝ ∗ F ∗ lineCursor tags linep bs baseOff s pos)
  post args rv := match args with | linep :: _ => iprop(∃ (r : Int) (pos' : Nat), ⌜rv = .int .i32 r ∧ I32Ok r ∧ pos ≤ pos' ∧ pos' ≤ s.length⌝ ∗ F ∗ lineCursor tags linep bs baseOff s pos') | _ => iprop(False)
def strNumSpec (tags : TypeEnv) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (max : Int) (v? : Option AbsVal) (F : IProp GF) (extra : List AbsVal) : FnSpec GF where
  pre args := iprop(∃ linep nump, ⌜args = linep :: nump :: extra ∧ isPtrOrNull linep ∧ isPtrOrNull nump ∧ 0 ≤ max ∧ max ≤ 9223372036854775807⌝ ∗ F ∗ lineCursor tags linep bs baseOff s pos ∗ i64Slot tags nump v?)
  post args rv := match args with | linep :: nump :: _ => iprop(∃ (r : Int) (pos' : Nat) (v : Int), ⌜rv = .int .i32 r ∧ I32Ok r ∧ pos ≤ pos' ∧ pos' ≤ s.length ∧ 0 ≤ v ∧ v ≤ max⌝ ∗ F ∗ lineCursor tags linep bs baseOff s pos' ∗ i64Slot tags nump (some (.int .i64 v))) | _ => iprop(False)
def strPassBlanksSpec (tags : TypeEnv) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) : FnSpec GF where
  pre args := iprop(∃ linep, ⌜args = [linep] ∧ isPtrOrNull linep⌝ ∗ lineCursor tags linep bs baseOff s pos)
  post args rv := match args with | [linep] => iprop(∃ pos' : Nat, ⌜rv = .void ∧ pos ≤ pos' ∧ pos' ≤ s.length⌝ ∗ lineCursor tags linep bs baseOff s pos') | _ => iprop(False)
def strCasecmp2Spec (tags : TypeEnv) (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) (chk? : Option (List UInt8)) (clen : Nat) : FnSpec GF where
  pre args := iprop(∃ strP chk, ⌜args = [strP, chk, .int .u64 clen] ∧ isPtrOrNull strP ∧ isPtrOrNull chk ∧ clen < 2 ^ 64⌝ ∗ stackFuel 3 ∗ curlStrBuf tags strP b baseOff fullBs start len ∗ optBoundedBuf chk chk? clen)
  post args rv := match args with | [strP, chk, _] => iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = 1)⌝ ∗ stackFuel 3 ∗ curlStrBuf tags strP b baseOff fullBs start len ∗ optBoundedBuf chk chk? clen) | _ => iprop(False)
def strCmpOptSpec (tags : TypeEnv) (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) (chk? : Option (List UInt8)) (F : IProp GF) : FnSpec GF where
  pre args := iprop(∃ strP chk, ⌜args = [strP, chk] ∧ isPtrOrNull strP ∧ isPtrOrNull chk⌝ ∗ F ∗ curlStrBuf tags strP b baseOff fullBs start len ∗ c99OptCStr chk chk?)
  post args rv := match args with | [strP, chk] => iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = 1)⌝ ∗ F ∗ curlStrBuf tags strP b baseOff fullBs start len ∗ c99OptCStr chk chk?) | _ => iprop(False)
def strNudgeSpec (tags : TypeEnv) (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len num : Nat) : FnSpec GF where
  pre args := iprop(∃ strP, ⌜args = [strP, .int .u64 num] ∧ num < 2 ^ 64⌝ ∗ curlStrBuf tags strP b baseOff fullBs start len)
  post args rv := match args with | [strP, _] => iprop(∃ (r : Int) (start' len' : Nat), ⌜rv = .int .i32 r ∧ start ≤ start' ∧ start' + len' ≤ start + len⌝ ∗ curlStrBuf tags strP b baseOff fullBs start' len') | _ => iprop(False)
def strCspnSpec (tags : TypeEnv) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (sv? lv? : Option AbsVal) (br szr : Nat) (offr : Int) (wr : Bool) (rej : List UInt8) : FnSpec GF where
  pre args := iprop(∃ linep out rlo rhi, ⌜args = [linep, out, .ptr br offr rlo rhi] ∧ isPtrOrNull out ∧ rej.all (· != 0) = true ∧ rej.length < 2 ^ 63 ∧ 0 ≤ offr ∧ rlo ≤ offr.toNat ∧ offr.toNat + rej.length + 1 ≤ rhi ∧ rhi ≤ szr ∧ rhi < 2 ^ 63⌝ ∗
    stackFuel 1 ∗ lineCursor tags linep bs baseOff s pos ∗ curlStrOpt tags out sv? lv? ∗ lift (c99SharedBlock br szr wr) ∗ lift (c99ByteSlice br offr (rej.map some ++ [some 0])))
  post args rv := match args with | [linep, out, _] => iprop(∃ (r : Int) (pos' : Nat) (sv : AbsVal) (len : Nat), ⌜rv = .int .i32 r ∧ pos ≤ pos' ∧ pos' ≤ s.length⌝ ∗ stackFuel 1 ∗ lineCursor tags linep bs baseOff s pos' ∗ curlStr tags out sv len ∗ lift (c99SharedBlock br szr wr) ∗ lift (c99ByteSlice br offr (rej.map some ++ [some 0]))) | _ => iprop(False)
def strTrimBlanksSpec (tags : TypeEnv) (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) : FnSpec GF where
  pre args := iprop(∃ out, ⌜args = [out]⌝ ∗ curlStrBuf tags out b baseOff fullBs start len)
  post args rv := match args with | [out] => iprop(∃ start' len' : Nat, ⌜rv = .void ∧ start ≤ start' ∧ start' + len' ≤ start + len⌝ ∗ curlStrBuf tags out b baseOff fullBs start' len') | _ => iprop(False)

/-! ## Open/Pack Helpers -/
theorem curlStrOpt_open {tags : TypeEnv} {p : AbsVal} {sv? lv? : Option AbsVal} :
    curlStrOpt (GF := GF) tags p sv? lv? ⊢ iprop(∃ (b lo hi : Nat) (off : Int), ⌜p = .ptr b off lo hi ∧ SlotOk lo hi off 16⌝ ∗ lift (c99BlkSizeGe b hi) ∗ fieldPt tags b off lo hi "Curl_str" "str" constCharPtrTy sv? ∗ fieldPt tags b off lo hi "Curl_str" "len" (.int .u64) lv?) := .rfl
theorem curlStr_open {tags : TypeEnv} {p sv : AbsVal} {len : Nat} :
    curlStr (GF := GF) tags p sv len ⊢ iprop(⌜isPtrOrNull sv ∧ len < 2 ^ 64⌝ ∗ ∃ (b lo hi : Nat) (off : Int), ⌜p = .ptr b off lo hi ∧ SlotOk lo hi off 16⌝ ∗ lift (c99BlkSizeGe b hi) ∗ fieldPt tags b off lo hi "Curl_str" "str" constCharPtrTy (some sv) ∗ fieldPt tags b off lo hi "Curl_str" "len" (.int .u64) (some (.int .u64 len))) := .rfl
theorem curlStrBuf_open {tags : TypeEnv} {p : AbsVal} {b : Nat} {baseOff : Int} {fullBs : List UInt8} {start len : Nat} :
    curlStrBuf (GF := GF) tags p b baseOff fullBs start len ⊢ iprop(∃ (sz blo bhi : Nat) (w : Bool) (ob olo ohi : Nat) (ooff : Int), ⌜BufSliceOk fullBs start len baseOff blo bhi sz ∧ len < 2 ^ 64 ∧ p = .ptr ob ooff olo ohi ∧ SlotOk olo ohi ooff 16⌝ ∗
      lift (c99BlkSizeGe ob ohi) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "str" constCharPtrTy (some (.ptr b (baseOff + start) blo bhi)) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "len" (.int .u64) (some (.int .u64 len)) ∗ lift (c99SharedBlock b sz w) ∗ lift (c99ByteSlice b baseOff (fullBs.map some))) := by
  dsimp only [curlStrBuf, curlStr, curlStrOpt]; iintro ⟨%sz, %blo, %bhi, %w, %hbuf, ⟨%hl, %ob, %olo, %ohi, %ooff, %hop, Hosz, Hos, Hol⟩, Hsh, Hbs⟩
  iexists sz, blo, bhi, w, ob, olo, ohi, ooff; isplitr; (ipureintro; exact ⟨hbuf, hl.2, hop⟩); iframe
theorem lineCursor_open {tags : TypeEnv} {linep : AbsVal} {bs : Nat} {baseOff : Int} {s : List UInt8} {pos : Nat} :
    lineCursor (GF := GF) tags linep bs baseOff s pos ⊢ iprop(∃ (bp lo hi : Nat) (poff : Int) (slo shi sz : Nat) (w : Bool), ⌜linep = .ptr bp poff lo hi ∧ SlotOk lo hi poff 8 ∧ CStrSliceOk s pos baseOff slo shi sz⌝ ∗
      lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos) slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))) := .rfl
theorem i64Slot_open {tags : TypeEnv} {p : AbsVal} {v? : Option AbsVal} :
    i64Slot (GF := GF) tags p v? ⊢ iprop(∃ (b lo hi : Nat) (off : Int), ⌜p = .ptr b off lo hi ∧ SlotOk lo hi off 8⌝ ∗ lift (c99BlkSizeGe b hi) ∗ lift (c99PointsTo tags b off (.int .i64) v?)) := .rfl
abbrev scanRes (tags : TypeEnv) (bs sz bp hi slo shi ob olo ohi : Nat) (baseOff poff ooff : Int) (w : Bool) (s : List UInt8) (pos : Nat) : IProp GF :=
  iprop(stackFuel 1 ∗ lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos) slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])) ∗ lift (c99BlkSizeGe ob ohi) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "str" constCharPtrTy (some .null) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "len" (.int .u64) (some (.int .u64 0)))
theorem lineCursor_pack {tags : TypeEnv} {bs sz bp lo hi slo shi pos : Nat} {baseOff poff : Int} {w : Bool} {s : List UInt8} (h1 : SlotOk lo hi poff 8) (h2 : CStrSliceOk s pos baseOff slo shi sz) :
    iprop(lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos) slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))) ⊢ lineCursor (GF := GF) tags (.ptr bp poff lo hi) bs baseOff s pos := by
  iintro H; dsimp only [lineCursor]; iexists bp, lo, hi, poff, slo, shi, sz, w; isplitr; (ipureintro; exact ⟨rfl, h1, h2⟩); iexact H
theorem curlStr_pack {tags : TypeEnv} {ob olo ohi len : Nat} {ooff : Int} (sv : AbsVal) (h1 : SlotOk olo ohi ooff 16) (h2 : isPtrOrNull sv) (h3 : len < 2 ^ 64) :
    iprop(lift (c99BlkSizeGe ob ohi) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "str" constCharPtrTy (some sv) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "len" (.int .u64) (some (.int .u64 len))) ⊢ curlStr (GF := GF) tags (.ptr ob ooff olo ohi) sv len := by
  iintro H; dsimp only [curlStr, curlStrOpt]; isplitr; (ipureintro; exact ⟨h2, h3⟩); iexists ob, olo, ohi, ooff; isplitr; (ipureintro; exact ⟨rfl, h1⟩); iexact H
theorem curlStrBuf_pack {tags : TypeEnv} {b sz blo bhi ob olo ohi start len : Nat} {baseOff ooff : Int} {w : Bool} {fullBs : List UInt8} (h1 : BufSliceOk fullBs start len baseOff blo bhi sz) (h2 : SlotOk olo ohi ooff 16) (h3 : len < 2 ^ 64) :
    iprop(lift (c99BlkSizeGe ob ohi) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "str" constCharPtrTy (some (.ptr b (baseOff + start) blo bhi)) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "len" (.int .u64) (some (.int .u64 len)) ∗ lift (c99SharedBlock b sz w) ∗ lift (c99ByteSlice b baseOff (fullBs.map some))) ⊢ curlStrBuf (GF := GF) tags (.ptr ob ooff olo ohi) b baseOff fullBs start len := by
  iintro ⟨Hosz, Hos, Hol, Hsh, Hbs⟩; dsimp only [curlStrBuf]; iexists sz, blo, bhi, w; isplitr; (ipureintro; exact h1)
  isplitl [Hosz Hos Hol]; (iapply curlStr_pack (.ptr b (baseOff + start) blo bhi) h2 trivial h3; iframe); iframe
theorem scan_post_pack {tags : TypeEnv} {bs sz bp lo hi slo shi ob olo ohi : Nat} {baseOff poff ooff : Int} {w : Bool} {s : List UInt8} {pos pos' : Nat} (r : Int) (sv : AbsVal) (len : Nat) (hr : I32Ok r) (hple : pos ≤ pos') (h1 : SlotOk lo hi poff 8) (h2 : CStrSliceOk s pos' baseOff slo shi sz) (h3 : SlotOk olo ohi ooff 16) (hsv : isPtrOrNull sv) (hlen : len < 2 ^ 64) :
    iprop(stackFuel 1 ∗ lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos') slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])) ∗ lift (c99BlkSizeGe ob ohi) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "str" constCharPtrTy (some sv) ∗ fieldPt tags ob ooff olo ohi "Curl_str" "len" (.int .u64) (some (.int .u64 len))) ⊢
    iprop(∃ (r' : Int) (p' : Nat) (sv' : AbsVal) (l' : Nat), ⌜AbsVal.int .i32 r = .int .i32 r' ∧ I32Ok r' ∧ pos ≤ p' ∧ p' ≤ s.length⌝ ∗ stackFuel 1 ∗ lineCursor tags (.ptr bp poff lo hi) bs baseOff s p' ∗ curlStr tags (.ptr ob ooff olo ohi) sv' l') := by
  iintro ⟨Hfuel, Hbsz, Hlp, Hsh, Hbs, Hosz, Hos, Hol⟩; iexists r, pos', sv, len; isplitr; (ipureintro; exact ⟨rfl, hr, hple, h2.2.2.1⟩)
  isplitl [Hfuel]; iexact Hfuel; isplitl [Hbsz Hlp Hsh Hbs]; (iapply lineCursor_pack h1 h2; iframe); iapply curlStr_pack sv h3 hsv hlen; iframe
private theorem num_post_pack {tags : TypeEnv} {bs sz bp lo hi slo shi nb nlo nhi : Nat} {baseOff poff noff : Int} {w : Bool} {s : List UInt8} {pos pos' : Nat} {max v : Int} (r : Int) (hr : I32Ok r) (hple : pos ≤ pos') (h1 : SlotOk lo hi poff 8) (h2 : CStrSliceOk s pos' baseOff slo shi sz) (h3 : SlotOk nlo nhi noff 8) (hv0 : 0 ≤ v) (hvM : v ≤ max) :
    iprop(lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos') slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])) ∗ lift (c99BlkSizeGe nb nhi) ∗ lift (c99PointsTo tags nb noff (.int .i64) (some (.int .i64 v)))) ⊢
    iprop(∃ (r' : Int) (p' : Nat) (v' : Int), ⌜AbsVal.int .i32 r = .int .i32 r' ∧ I32Ok r' ∧ pos ≤ p' ∧ p' ≤ s.length ∧ 0 ≤ v' ∧ v' ≤ max⌝ ∗ ⌜True⌝ ∗ lineCursor tags (.ptr bp poff lo hi) bs baseOff s p' ∗ i64Slot tags (.ptr nb noff nlo nhi) (some (.int .i64 v'))) := by
  iintro ⟨Hbsz, Hlp, Hsh, Hbs, Hnsz, Hnp⟩; iexists r, pos', v; isplitr; (ipureintro; exact ⟨rfl, hr, hple, h2.2.2.1, hv0, hvM⟩)
  isplitr; (ipureintro; trivial); isplitl [Hbsz Hlp Hsh Hbs]; (iapply lineCursor_pack h1 h2; iframe)
  dsimp only [i64Slot]; iexists nb, nlo, nhi, noff; isplitr; (ipureintro; exact ⟨rfl, h3⟩); iframe

/-! ## Functions 9..14 & 21 (`str_num_base`, `number`, `hex`, `octal`, `passblanks`, `numblanks`, `newline`) -/
section NumProofs
variable (prog : Program) (ext : ExtFn)
private def seqTail : Nat → Stmt → Stmt | 0, s => s | n + 1, .seq _ s => seqTail n s | _, _ => .skip
private def strNumSmallStmt : Stmt := match seqTail 8 tu.fns[9]!.body with | .seq (.ifElse _ thn _) _ => thn | _ => .skip
private def strNumLargeStmt : Stmt := match seqTail 8 tu.fns[9]!.body with | .seq (.ifElse _ _ els) _ => els | _ => .skip
private abbrev strNumTys : List (String × CTy) :=
  [("linep", .ptr constCharPtrTy), ("nump", .ptr (.int .i64)), ("max", .int .i64), ("base", .int .i32), ("num", .int .i64), ("p", constCharPtrTy), ("m", .int .i32), ("__t0", .int .i32), ("__t1", .int .i32), ("__t2", .int .i64), ("__t3", constCharPtrTy), ("__t4", constCharPtrTy), ("__t5", .int .i32), ("__t6", .int .i8), ("__t7", .int .i8), ("__t8", .int .i8), ("__t9", .int .u8), ("__t10", constCharPtrTy), ("__t11", .int .i8), ("__t12", .int .u8), ("__t13", .int .i64), ("__t14", .int .i32), ("__t15", .int .i8), ("__t16", .int .i8), ("__t17", .int .i8), ("__t18", .int .u8), ("__t19", .int .i32), ("__t20", .int .i8), ("__t21", .int .i8), ("__t22", .int .i8), ("__t23", .int .u8), ("__t24", constCharPtrTy), ("__t25", .int .i8), ("__t26", .int .u8), ("__t27", .int .i64), ("__t28", constCharPtrTy), ("__t29", .int .i8), ("__t30", .int .u8), ("__t31", .int .i64), ("__t32", .int .i64), ("__t33", constCharPtrTy)]
private abbrev strNumMods : List String :=
  ["__t10", "p", "__t11", "__t12", "num", "__t13", "__t14", "__t15", "__t16", "__t17", "__t18", "__t19", "__t20", "__t21", "__t22", "__t23", "__t24", "__t25", "__t26", "__t27", "__t28", "__t29", "__t30", "__t31"]
private abbrev numLoopExit (bs sz slo shi pos : Nat) (w : Bool) (baseOff max : Int) (s : List UInt8) : Interface.AbsEnv → IProp GF :=
  fun e => iprop(∃ (k : Nat) (num : Int), ⌜pos + k ≤ s.length ∧ 0 ≤ num ∧ num ≤ max ∧ e.vals "p" = some (.ptr bs (baseOff + (pos + k)) slo shi) ∧ e.vals "num" = some (.int .i64 num)⌝ ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])))
private abbrev NumLoopPre (prog : Program) (env : Interface.AbsEnv) (bs sz slo shi pos : Nat) (baseOff max base m : Int) (s : List UInt8) : Prop :=
  tu.globals[0]! ∈ prog.globals ∧ ((base = 8 ∧ m = 55) ∨ (base = 10 ∧ m = 57) ∨ (base = 16 ∧ m = 102)) ∧
  0 ≤ max ∧ max ≤ 9223372036854775807 ∧ CStrSliceOk s pos baseOff slo shi sz ∧
  env.vals "p" = some (.ptr bs (baseOff + pos) slo shi) ∧ env.vals "num" = some (.int .i64 0) ∧
  env.vals "m" = some (.int .i32 m) ∧ env.vals "max" = some (.int .i64 max) ∧ env.vals "base" = some (.int .i32 base)
local macro "wp_hex_digit" s:term:max idx:term:max hpk:ident hnn:ident m:ident hlt:ident hloE:ident hhiE:ident hidxE:ident " fail " onFail:tactic : tactic => `(tactic| (
  by_cases hlo : ¬(48 ≤ u8ToI8 (($s)[$idx]?.getD 0))
  · ($onFail:tactic)
  have hlo' := Classical.not_not.mp hlo; wp_straight
  by_cases hhi : ¬(u8ToI8 (($s)[$idx]?.getD 0) ≤ $m)
  · ($onFail:tactic)
  have hhi' := Classical.not_not.mp hhi
  have hidx : (u8ToI8 (($s)[$idx]?.getD 0)).toNat - 48 < hexAsciiTable.length := by omega
  wp_straight; by_cases hz : (hexAsciiTable[(u8ToI8 (($s)[$idx]?.getD 0)).toNat - 48]'hidx).toNat = 0
  · ($onFail:tactic)
  have $hlt:ident := cstr_nz_lt $hnn $hpk (by omega)
  have $hloE:ident : 48 ≤ u8ToI8 (($s)[$idx]'$hlt) := by simp only [List.getElem?_eq_getElem $hlt, Option.getD_some] at hlo'; exact hlo'
  have $hhiE:ident : u8ToI8 (($s)[$idx]'$hlt) ≤ $m := by simp only [List.getElem?_eq_getElem $hlt, Option.getD_some] at hhi'; exact hhi'
  have $hidxE:ident : (u8ToI8 (($s)[$idx]'$hlt)).toNat - 48 < hexAsciiTable.length := by omega
  have _ := hex_nz_of_getD $hlt $hidxE hz))

private theorem str_num_small_loop (c : Frame) (hrty : c.retTy = .int .i32) (K : List ContItem) (sBody : Stmt) (env : Interface.AbsEnv)
    (F : IProp GF) (R : AbsVal → IProp GF) (bs sz slo shi pos : Nat) (w : Bool) (baseOff max base m : Int) (s : List UInt8)
    (hltB : max < base) (hposLt0 : pos < s.length) (h0loE : 48 ≤ u8ToI8 (s[pos]'hposLt0)) (h0hiE : u8ToI8 (s[pos]'hposLt0) ≤ m) :
    iprop(⌜sBody = strNumSmallStmt ∧ NumLoopPre prog env bs sz slo shi pos baseOff max base m s⌝ ∗
      (□ iprop((F ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))) -∗ R (.int .i32 7))) ∗
      lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))) ⊢
    wpA prog ext K c sBody [] strNumTys env []
      (seqPost c strNumTys [] F (withEnvFrame strNumMods env (numLoopExit bs sz slo shi pos w baseOff max s)) (fnPost prog c R)) := by
  have _ := evalHexTable prog.tags; have _ := hexAsciiTable_length
  iintro ⟨⟨%hsBody, %hpre⟩, #Hret7, Hsh, Hbs⟩; subst hsBody
  obtain ⟨hHex, hbm, hmax0, hmaxHi, ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩, heP, heNum, heM, heMax, heBase⟩ := hpre
  have ⟨hbPos, hb16, hmBnd⟩ : 0 < base ∧ base ≤ 16 ∧ 55 ≤ m ∧ m ≤ 102 := by rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  wp_straight
  wp_while (fun e => iprop(∃ (k : Nat) (num : Int), ⌜∃ hpk : pos + k < s.length, 0 ≤ num ∧ num ≤ max ∧ 48 ≤ u8ToI8 (s[pos + k]'hpk) ∧ u8ToI8 (s[pos + k]'hpk) ≤ m ∧ e.vals "p" = some (.ptr bs (baseOff + (pos + k)) slo shi) ∧ e.vals "num" = some (.int .i64 num)⌝ ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))))
    (numLoopExit bs sz slo shi pos w baseOff max s) keep [Hsh Hbs]
  · iexists 0, 0; isplitr; (ipureintro; refine ⟨hposLt0, by omega, hmax0, h0loE, h0hiE, ?_, heNum⟩; simpa using heP); iframe
  · iintro ⟨%k, %num, %hinv, Hsh, Hbs⟩ IH; obtain ⟨hpk, hnum0, hnumM, hclo, hchi, hpV, hnV⟩ := hinv
    have _ := Logic.Interface.getElem?_cstr_gen (s := s) (by omega : pos + k ≤ s.length)
    have hidx : (u8ToI8 (s[pos + k]'hpk)).toNat - 48 < hexAsciiTable.length := by omega
    obtain ⟨hdGe, hdLt⟩ := hexTable_mask_lt base m hbm (s[pos + k]'hpk) hclo hchi hidx
    have hmul0 : 0 ≤ num * base := Int.mul_nonneg hnum0 (by omega)
    have hmulHi : num * base ≤ 240 := Int.mul_le_mul (c := 15) (d := 16) (by omega) (by omega) (by omega) (by omega)
    wp_step; wp_straight; by_cases hov : num * base + ((hexAsciiTable[(u8ToI8 (s[pos + k]'hpk)).toNat - 48]'hidx).toNat : Int) % 16 > max
    · wp_run; iapply Hret7; iframe
    · have hpk1 : pos + k + 1 ≤ s.length := by omega
      have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk1; wp_straight
      let nv := num * base + ((hexAsciiTable[(u8ToI8 (s[pos + k]'hpk)).toNat - 48]'hidx).toNat : Int) % 16
      wp_hex_digit s (pos + k + 1) hpk1 hnn m hlt1 h1loE h1hiE hidx1E
        fail (wp_run; iexists (k + 1), nv; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, Logic.Interface.absEnv_restoreScope_vals, nv]; omega); iframe)
      wp_straight; wp_next IH; iexists (k + 1), nv
      isplitr; (ipureintro; refine ⟨by omega, by omega, by omega, by simpa [Nat.add_assoc] using h1loE, by simpa [Nat.add_assoc] using h1hiE, ?_, ?_⟩ <;> simp [Logic.Interface.absEnv_update_vals, Logic.Interface.absEnv_restoreScope_vals, nv]; omega); iframe
  · iintro ⟨%k, %num, %hinv, Hsh, Hbs⟩; obtain ⟨hpk, hnum0, hnumM, hpV, hnV⟩ := hinv
    wp_run; iexists k, num; isplitr; (ipureintro; exact ⟨hpk, hnum0, hnumM, hpV, hnV⟩); iframe
private theorem str_num_large_loop (c : Frame) (hrty : c.retTy = .int .i32) (K : List ContItem) (sBody : Stmt) (env : Interface.AbsEnv)
    (F : IProp GF) (R : AbsVal → IProp GF) (bs sz slo shi pos : Nat) (w : Bool) (baseOff max base m : Int) (s : List UInt8) (hge : ¬max < base) :
    iprop(⌜sBody = strNumLargeStmt ∧ NumLoopPre prog env bs sz slo shi pos baseOff max base m s⌝ ∗
      (□ iprop((F ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))) -∗ R (.int .i32 7))) ∗
      lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0]))) ⊢
    wpA prog ext K c sBody [] strNumTys env []
      (seqPost c strNumTys [] F (withEnvFrame strNumMods env (numLoopExit bs sz slo shi pos w baseOff max s)) (fnPost prog c R)) := by
  have _ := evalHexTable prog.tags; have _ := hexAsciiTable_length
  iintro ⟨⟨%hsBody, %hpre⟩, #Hret7, Hsh, Hbs⟩; subst hsBody
  obtain ⟨hHex, hbm, _, hmaxHi, ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩, heP, heNum, heM, heMax, heBase⟩ := hpre
  have ⟨hbPos, hb16, hmBnd⟩ : 0 < base ∧ base ≤ 16 ∧ 55 ≤ m ∧ m ≤ 102 := by rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hcutBnd := tdiv_bounds (a := max - (base - 1)) (b := base) (by omega) hbPos
  wp_straight
  wp_while (numLoopExit bs sz slo shi pos w baseOff max s) (numLoopExit bs sz slo shi pos w baseOff max s) keep [Hsh Hbs]
  · iexists 0, 0; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, Logic.Interface.absEnv_clearVals_vals, heP, heNum]; omega); iframe
  · iintro ⟨%k, %num, %hinv, Hsh, Hbs⟩ IH; obtain ⟨hpk, hnum0, hnumM, hpV, hnV⟩ := hinv
    have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk; wp_step; wp_straight
    wp_hex_digit s (pos + k) hpk hnn m hlt hkloE hkhiE hidxE
      fail (wp_run; iexists k, num; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, hpV, hnV]; omega); iframe)
    obtain ⟨hdGeE, hdLtE⟩ := hexTable_mask_lt base m hbm (s[pos + k]'hlt) hkloE hkhiE hidxE
    wp_straight; by_cases hcut : num ≤ (max - (base - 1)).tdiv base
    · have hleMax : num * base + ((hexAsciiTable[(u8ToI8 (s[pos + k]'hlt)).toNat - 48]'hidxE).toNat : Int) % 16 ≤ max := by
        have := num_step_le_max hbPos (by omega) hcut; omega
      have hmul0 : 0 ≤ num * base := Int.mul_nonneg hnum0 (by omega); have _ : num * base ≤ max := by omega
      wp_straight; wp_next IH; iexists (k + 1), (num * base + ((hexAsciiTable[(u8ToI8 (s[pos + k]'hlt)).toNat - 48]'hidxE).toNat : Int) % 16)
      isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; exact ⟨by omega, by omega, hleMax, by omega⟩); iframe
    · have hdCutBnd := tdiv_bounds (a := max - ((hexAsciiTable[(u8ToI8 (s[pos + k]'hlt)).toNat - 48]'hidxE).toNat : Int) % 16) (b := base) (by omega) hbPos
      wp_straight; by_cases hov : num > (max - ((hexAsciiTable[(u8ToI8 (s[pos + k]'hlt)).toNat - 48]'hidxE).toNat : Int) % 16).tdiv base
      · wp_run; iapply Hret7; iframe
      · have hleMax : num * base + ((hexAsciiTable[(u8ToI8 (s[pos + k]'hlt)).toNat - 48]'hidxE).toNat : Int) % 16 ≤ max := num_step_le_max hbPos (by omega) (by omega)
        have hmul0 : 0 ≤ num * base := Int.mul_nonneg hnum0 (by omega); have _ : num * base ≤ max := by omega
        wp_straight; wp_next IH; iexists (k + 1), (num * base + ((hexAsciiTable[(u8ToI8 (s[pos + k]'hlt)).toNat - 48]'hidxE).toNat : Int) % 16)
        isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, Logic.Interface.absEnv_restoreScope_vals]; exact ⟨by omega, by omega, hleMax, by omega⟩); iframe
  · iintro ⟨%k, %num, %hinv, Hsh, Hbs⟩; obtain ⟨hpk, hnum0, hnumM, hpV, hnV⟩ := hinv
    wp_run; iexists k, num; isplitr; (ipureintro; simp [Logic.Interface.absEnv_restoreScope_vals, hpV, hnV]; exact ⟨hpk, hnum0, hnumM⟩); iframe

theorem str_num_base_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (max base : Int) (v? : Option AbsVal)
    (hBase : base = 8 ∨ base = 10 ∨ base = 16) (hHex : tu.globals[0]! ∈ prog.globals) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (strNumSpec prog.tags bs baseOff s pos max v? iprop(⌜True⌝) [.int .i64 max, .int .i32 base]) := by
  have _ := evalHexTable prog.tags; have _ := hexAsciiTable_length
  wp_start; iintro ⟨%linep, %nump, %hargs, _, Hlc, Hnp⟩; obtain ⟨rfl, _, _, hmax0, hmaxHi⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  icases i64Slot_open $$ Hnp with ⟨%nb, %nlo, %nhi, %noff, %hnp, Hnsz, Hnp⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk
  obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk; obtain ⟨rfl, hnpOk⟩ := hnp; obtain ⟨hno0, hnlo, hnhi, hnhi63⟩ := id hnpOk; wp_straight
  wp_cut (fun e => iprop(∃ m : Int, ⌜((base = 8 ∧ m = 55) ∨ (base = 10 ∧ m = 57) ∨ (base = 16 ∧ m = 102)) ∧ e.vals "__t1" = some (.int .i32 m) ∧ e.vals "num" = some (.int .i64 0) ∧ e.vals "max" = some (.int .i64 max) ∧ e.vals "base" = some (.int .i32 base)⌝)) keep []
  · rcases hBase with rfl | rfl | rfl
    · wp_run; iexists 55; ipureintro; simp [Logic.Interface.absEnv_update_vals, Logic.envOfList_vals, List.lookup_cons]
    · wp_run; iexists 57; ipureintro; simp [Logic.Interface.absEnv_update_vals, Logic.envOfList_vals, List.lookup_cons]
    · wp_run; iexists 102; ipureintro; simp [Logic.Interface.absEnv_update_vals, Logic.envOfList_vals, List.lookup_cons]
  iintro ⟨%m, %hmEq⟩; obtain ⟨hbm, ht1V, hnumV, hmaxV, hbaseV⟩ := hmEq
  have ⟨hbPos, hb16, hmBnd⟩ : 0 < base ∧ base ≤ 16 ∧ 55 ≤ m ∧ m ≤ 102 := by rcases hbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpos; wp_straight
  wp_hex_digit s pos hpos hnn m hposLt0 h0loE h0hiE hidx0E
    fail (wp_run; iapply num_post_pack 8 (by decide) (by omega) hlpOk hcsOk hnpOk (by omega) hmax0; iframe)
  wp_straight
  wp_cut (numLoopExit bs sz slo shi pos w baseOff max s) keep [Hsh Hbs]
  · by_cases hltB : max < base
    · wp_step; simp only [↓reduceIte]
      iapply str_num_small_loop prog ext c hrty _ _ _ _ _ bs sz slo shi pos w baseOff max base m s hltB hposLt0 h0loE h0hiE
      isplitr; · (ipureintro; exact ⟨rfl, hHex, hbm, hmax0, hmaxHi, hcsOk, by simp [Logic.Interface.absEnv_update_vals], by simp [Logic.Interface.absEnv_update_vals, hnumV], by simp [Logic.Interface.absEnv_update_vals], by simp [Logic.Interface.absEnv_update_vals, hmaxV], by simp [Logic.Interface.absEnv_update_vals, hbaseV]⟩)
      isplitr; · (iintro !> ⟨⟨H0, H1, H2, H3, H4⟩, Hsh, Hbs⟩; iapply num_post_pack 7 (by decide) (by omega) hlpOk hcsOk hnpOk (by omega) hmax0; iframe)
      iframe
    · wp_step; simp only [Bool.false_eq_true, ↓reduceIte]
      iapply str_num_large_loop prog ext c hrty _ _ _ _ _ bs sz slo shi pos w baseOff max base m s hltB
      isplitr; · (ipureintro; exact ⟨rfl, hHex, hbm, hmax0, hmaxHi, hcsOk, by simp [Logic.Interface.absEnv_update_vals], by simp [Logic.Interface.absEnv_update_vals, hnumV], by simp [Logic.Interface.absEnv_update_vals], by simp [Logic.Interface.absEnv_update_vals, hmaxV], by simp [Logic.Interface.absEnv_update_vals, hbaseV]⟩)
      isplitr; · (iintro !> ⟨⟨H0, H1, H2, H3, H4⟩, Hsh, Hbs⟩; iapply num_post_pack 7 (by decide) (by omega) hlpOk hcsOk hnpOk (by omega) hmax0; iframe)
      iframe
  · iintro ⟨%k, %num, %hfin, Hsh, Hbs⟩; obtain ⟨hpk, hnum0, hnumM, hpV, hnV⟩ := hfin
    wp_run; iapply num_post_pack 0 (by decide) (by omega) hlpOk ⟨hnn, hsl, hpk, hbo, hslo, hshi, hsz, hshi63⟩ hnpOk hnum0 hnumM; rw [Int.natCast_add]; iframe

private theorem str_num_wrap_holds (fn : FnDef) (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (max base : Int) (v? : Option AbsVal)
    (hBase : base = 8 ∨ base = 10 ∨ base = 16) (hHex : tu.globals[0]! ∈ prog.globals) (hBaseFn : prog.findFn? ⟨some "strparse.c", "str_num_base"⟩ = some tu.fns[9]!)
    (hret : fn.retTy = .int .i32) (hpar : fn.params = [("linep", .ptr constCharPtrTy), ("nump", .ptr (.int .i64)), ("max", .int .i64)]) (hloc : fn.locals = [{ name := "__t0", ty := .int .i32, isAddressTaken := false }])
    (hbody : fn.body = .seq (.call (some "__t0") (.addrOfFn ⟨some "strparse.c", "str_num_base"⟩ (.int .i32) [.ptr constCharPtrTy, .ptr (.int .i64), .int .i64, .int .i32] false) [.var "linep" (.ptr constCharPtrTy), .var "nump" (.ptr (.int .i64)), .var "max" (.int .i64), .intLit .i32 base]) (.returnStmt (some (.var "__t0" (.int .i32))))) :
    ⊢ fnHolds (GF := GF) prog ext fn (strNumSpec prog.tags bs baseOff s pos max v? (stackFuel 1) [.int .i64 max]) := by
  have hB := str_num_base_holds (GF := GF) prog ext bs baseOff s pos max base v? hBase hHex; have hbb : I32Ok base := by rcases hBase with rfl | rfl | rfl <;> decide
  iapply fnHolds_intro (by simp [hloc]); intro args c hsym hrty hargs; rw [hret] at hrty; simp only [fnTys, entryEnv, hpar, hloc, hbody, List.map]; dsimp only [strNumSpec]
  iintro ⟨%linep, %nump, %ha, Hfuel, Hlc, Hnp⟩; obtain ⟨rfl, hlp, hnp, hmax0, hmaxHi⟩ := ha
  wp_straight; wp_call tu.fns[9]! hB; isplitl [Hlc Hnp]; (iexists linep, nump; isplitr; (ipureintro; exact ⟨rfl, hlp, hnp, hmax0, hmaxHi⟩); isplitr; (ipureintro; trivial); iframe)
  iintro %rv ⟨%r, %pos', %v, %hr, _, Hlc, Hnp⟩; obtain ⟨rfl, ⟨hrLo, hrHi⟩, h1, h2, h3, h4⟩ := hr; wp_bind; iintro Hfuel1
  wp_run; iexists r, pos', v; isplitr; (ipureintro; exact ⟨rfl, ⟨hrLo, hrHi⟩, h1, h2, h3, h4⟩); iframe

theorem curlx_str_number_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (max : Int) (v? : Option AbsVal) (hHex : tu.globals[0]! ∈ prog.globals) (hBaseFn : prog.findFn? ⟨some "strparse.c", "str_num_base"⟩ = some tu.fns[9]!) : ⊢ fnHolds (GF := GF) prog ext tu.fns[10]! (strNumSpec prog.tags bs baseOff s pos max v? (stackFuel 1) [.int .i64 max]) :=
  str_num_wrap_holds prog ext tu.fns[10]! bs baseOff s pos max 10 v? (.inr (.inl rfl)) hHex hBaseFn rfl rfl rfl rfl
theorem curlx_str_hex_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (max : Int) (v? : Option AbsVal) (hHex : tu.globals[0]! ∈ prog.globals) (hBaseFn : prog.findFn? ⟨some "strparse.c", "str_num_base"⟩ = some tu.fns[9]!) : ⊢ fnHolds (GF := GF) prog ext tu.fns[11]! (strNumSpec prog.tags bs baseOff s pos max v? (stackFuel 1) [.int .i64 max]) :=
  str_num_wrap_holds prog ext tu.fns[11]! bs baseOff s pos max 16 v? (.inr (.inr rfl)) hHex hBaseFn rfl rfl rfl rfl
theorem curlx_str_octal_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (max : Int) (v? : Option AbsVal) (hHex : tu.globals[0]! ∈ prog.globals) (hBaseFn : prog.findFn? ⟨some "strparse.c", "str_num_base"⟩ = some tu.fns[9]!) : ⊢ fnHolds (GF := GF) prog ext tu.fns[12]! (strNumSpec prog.tags bs baseOff s pos max v? (stackFuel 1) [.int .i64 max]) :=
  str_num_wrap_holds prog ext tu.fns[12]! bs baseOff s pos max 8 v? (.inl rfl) hHex hBaseFn rfl rfl rfl rfl

theorem curlx_str_passblanks_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[21]! (strPassBlanksSpec prog.tags bs baseOff s pos) := by
  wp_start; iintro ⟨%linep, %hargs, Hlc⟩; obtain ⟨rfl, _⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  let inv : Interface.AbsEnv → IProp GF := fun _ => iprop(∃ pos' : Nat, ⌜pos ≤ pos' ∧ pos' ≤ s.length⌝ ∗ lift (c99BlkSizeGe bp hi) ∗ lift (c99PointsTo prog.tags bp poff constCharPtrTy (some (.ptr bs (baseOff + pos') slo shi))) ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])))
  wp_straight; wp_while inv inv
  · iexists pos; isplitr; (ipureintro; exact ⟨by omega, hpos⟩); iframe
  · iintro ⟨%pos', %hp', Hbsz, Hlp, Hsh, Hbs⟩ IH; obtain ⟨hle1, hle2⟩ := hp'
    have _ := Logic.Interface.getElem?_cstr_gen (s := s) hle2; wp_step; wp_straight
    by_cases hsp : u8ToI8 (s[pos']?.getD 0) = 32 ∨ u8ToI8 (s[pos']?.getD 0) = 9
    · rcases hsp with h | h <;> (have hlt := cstr_nz_lt hnn hle2 (by omega); simp only [List.getElem?_eq_getElem hlt, Option.getD_some] at h; wp_straight; wp_next IH; iexists (pos' + 1); isplitr; (ipureintro; omega); rw [show baseOff + ((pos' + 1 : Nat) : Int) = baseOff + (pos' : Int) + 1 by omega]; iframe)
    · have ⟨h1, h2⟩ := not_or.mp hsp; wp_run; iexists pos'; isplitr; (ipureintro; exact ⟨hle1, hle2⟩); iframe
  · iintro ⟨%pos', %hp', Hbsz, Hlp, Hsh, Hbs⟩; wp_run; iexists pos'; isplitr; (ipureintro; exact ⟨rfl, hp'.1, hp'.2⟩); iapply lineCursor_pack hlpOk ⟨hnn, hsl, hp'.2, hbo, hslo, hshi, hsz, hshi63⟩; iframe

theorem curlx_str_numblanks_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (v? : Option AbsVal)
    (hHex : tu.globals[0]! ∈ prog.globals) (hBaseFn : prog.findFn? ⟨some "strparse.c", "str_num_base"⟩ = some tu.fns[9]!)
    (hNumFn : prog.findFn? ⟨none, "curlx_str_number"⟩ = some tu.fns[10]!) (hPassFn : prog.findFn? ⟨none, "curlx_str_passblanks"⟩ = some tu.fns[21]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[13]! (strNumSpec prog.tags bs baseOff s pos 9223372036854775807 v? (stackFuel 2) []) := by
  have hPass := curlx_str_passblanks_holds (GF := GF) prog ext bs baseOff s pos
  wp_start; iintro ⟨%linep, %nump, %hargs, Hfuel, Hlc, Hnp⟩; obtain ⟨rfl, hlp, hnp, _, _⟩ := hargs
  wp_straight; wp_call tu.fns[21]! hPass; isplitl [Hlc]; (iexists linep; wp_post)
  iintro %_ ⟨%pos1, %hp1, Hlc⟩; obtain ⟨_, h1, h2⟩ := hp1; wp_bind; iintro Hfuel1
  have hNum := curlx_str_number_holds (GF := GF) prog ext bs baseOff s pos1 9223372036854775807 v? hHex hBaseFn
  wp_straight; wp_call tu.fns[10]! hNum; isplitl [Hfuel1 Hlc Hnp]; (iexists linep, nump; isplitr; (ipureintro; exact ⟨rfl, hlp, hnp, by decide, by decide⟩); iframe)
  iintro %rv ⟨%r, %pos2, %v, %hr, Hfuel1, Hlc, Hnp⟩; obtain ⟨rfl, ⟨hrLo, hrHi⟩, h3, h4, h5, h6⟩ := hr; wp_bind; iintro Hfuel2
  wp_run; iexists r, pos2, v; isplitr; (ipureintro; exact ⟨rfl, ⟨hrLo, hrHi⟩, by omega, h4, h5, h6⟩); wp_merge_fuel; iframe

theorem curlx_str_newline_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[14]! (strAdvanceSpec prog.tags bs baseOff s pos iprop(⌜True⌝) []) := by
  wp_start; iintro ⟨%linep, %hargs, _, Hlc⟩; obtain ⟨rfl, _⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpos; wp_straight
  by_cases hnl : u8ToI8 (s[pos]?.getD 0) = 10 ∨ u8ToI8 (s[pos]?.getD 0) = 13
  · rcases hnl with h | h <;> (have hlt := cstr_nz_lt hnn hpos (by omega); simp only [List.getElem?_eq_getElem hlt, Option.getD_some] at h; wp_run; iexists 0, (pos + 1); isplitr; (ipureintro; exact ⟨rfl, by decide, by omega, by omega⟩); isplitr; (ipureintro; trivial); iapply lineCursor_pack hlpOk ⟨hnn, hsl, by omega, hbo, hslo, hshi, hsz, hshi63⟩; rw [show baseOff + ((pos + 1 : Nat) : Int) = baseOff + (pos : Int) + 1 by omega]; iframe)
  · have ⟨h1, h2⟩ := not_or.mp hnl; wp_run; iexists 6, pos; isplitr; (ipureintro; exact ⟨rfl, by decide, by omega, hpos⟩); isplitr; (ipureintro; trivial); iapply lineCursor_pack hlpOk hcsOk; iframe

end NumProofs
end
end Curl.IrisProof.Strparse
