import Logic.Auto
import Curl.Code.All.Lib__strcase

/-!
# `curl/lib/strcase.c` on the Iris-based logic (`Curl.IrisProof.Strcase`)

Verifies all 6 functions of `Curl.Code.All.Lib__strcase.tu` (`Curl_raw_toupper`, `Curl_raw_tolower`,
`Curl_strntoupper`, `Curl_strntolower`, `Curl_safecmp`, `Curl_timestrcmp`).
-/

namespace Curl.IrisProof.Strcase
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal u8ToI8 u8ToI8_inj u8ToI8_eq_zero_iff)
open Logic.Interface.Libc (MemStrAxioms)
open Curl.Code.All.Lib__strcase
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Pure ASCII case tables & specifications -/

def toupperByte (b : UInt8) : UInt8 :=
  if 97 ≤ b.toNat ∧ b.toNat ≤ 122 then UInt8.ofNat (b.toNat - 32) else b
def tolowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b
def toupperTable : List UInt8 := (List.range 256).map fun i => toupperByte (UInt8.ofNat i)
def tolowerTable : List UInt8 := (List.range 256).map fun i => tolowerByte (UInt8.ofNat i)

private theorem evalUpper (tags : TypeEnv) : evalPureConstBytes tags tu.globals[0]! = some toupperTable := by
  rw [evalPureConstBytes_noTags tags tu.globals[0]! rfl]; decide +kernel
private theorem evalLower (tags : TypeEnv) : evalPureConstBytes tags tu.globals[1]! = some tolowerTable := by
  rw [evalPureConstBytes_noTags tags tu.globals[1]! rfl]; decide +kernel

/-- Specification of `static char Curl_raw_toupper(char in)` / `Curl_raw_tolower(char in)`. -/
def rawCaseSpec (f : UInt8 → UInt8) : FnSpec GF where
  pre args := iprop(∃ c : UInt8, ⌜args = [.int .i8 (u8ToI8 c)]⌝)
  post args rv := match args with
    | [.int .i8 x] => iprop(∃ c : UInt8, ⌜x = u8ToI8 c ∧ rv = .int .i8 (u8ToI8 (f c))⌝)
    | _ => iprop(False)

/-- Output byte slice after `Curl_strntoupper`/`Curl_strntolower` writes `min n (s.length + 1)` bytes. -/
def strntoResult (f : UInt8 → UInt8) (dstBs : List (Option UInt8)) (s : List UInt8) (n : Nat) :
    List (Option UInt8) :=
  let w := min n (s.length + 1); ((s ++ [0]).take w).map (fun c => some (f c)) ++ dstBs.drop w

/-- Specification of `void Curl_strntoupper(char *dest, const char *src, size_t n)` and `Curl_strntolower`. -/
def strntoSpec (f : UInt8 → UInt8) (bDst bSrc szDst szSrc : Nat) (offDst offSrc : Int) (wSrc : Bool)
    (dstBs : List (Option UInt8)) (s : List UInt8) (n : Nat) : FnSpec GF where
  pre args := iprop(∃ (dlo dhi slo shi : Nat),
    ⌜args = [.ptr bDst offDst dlo dhi, .ptr bSrc offSrc slo shi, .int .u64 n] ∧
      n < 2 ^ 64 ∧ s.all (· != 0) = true ∧ s.length < 2 ^ 63 ∧ min n (s.length + 1) ≤ dstBs.length ∧
      0 ≤ offDst ∧ dlo ≤ offDst.toNat ∧ offDst.toNat + dstBs.length ≤ dhi ∧ dhi ≤ szDst ∧ dhi < 2 ^ 63 ∧
      0 ≤ offSrc ∧ slo ≤ offSrc.toNat ∧ offSrc.toNat + s.length + 1 ≤ shi ∧ shi ≤ szSrc ∧ shi < 2 ^ 63⌝ ∗
    stackFuel 1 ∗ lift (c99WritableBlock bDst szDst) ∗ lift (c99ByteSlice bDst offDst dstBs) ∗
    lift (c99SharedBlock bSrc szSrc wSrc) ∗ lift (c99ByteSlice bSrc offSrc (s.map some ++ [some 0])))
  post args rv := match args with
    | [.ptr _ _ _ _, .ptr _ _ _ _, .int .u64 _] => iprop(⌜rv = .void⌝ ∗ stackFuel 1 ∗
        lift (c99WritableBlock bDst szDst) ∗ lift (c99ByteSlice bDst offDst (strntoResult f dstBs s n)) ∗
        lift (c99SharedBlock bSrc szSrc wSrc) ∗ lift (c99ByteSlice bSrc offSrc (s.map some ++ [some 0])))
    | _ => iprop(False)

/-- Specification of `bool Curl_safecmp(const char *a, const char *b)`. -/
def safecmpSpec (s1? s2? : Option (List UInt8)) : FnSpec GF where
  pre args := iprop(∃ a b, ⌜args = [a, b]⌝ ∗ c99OptCStr a s1? ∗ c99OptCStr b s2?)
  post args rv := match args with
    | [a, b] => iprop(⌜rv = .bool (decide (s1? = s2?))⌝ ∗ c99OptCStr a s1? ∗ c99OptCStr b s2?)
    | _ => iprop(False)

/-- Specification of `int Curl_timestrcmp(const char *a, const char *b)`. -/
def timestrcmpSpec (s1? s2? : Option (List UInt8)) : FnSpec GF where
  pre args := iprop(∃ a b, ⌜args = [a, b] ∧ (match s1?, s2? with
      | some s1, some s2 => min s1.length s2.length < 2 ^ 31 - 1 | _, _ => True)⌝ ∗
    c99OptCStr a s1? ∗ c99OptCStr b s2?)
  post args rv := match args with
    | [a, b] => iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ↔ s1? = s2?)⌝ ∗
        c99OptCStr a s1? ∗ c99OptCStr b s2?)
    | _ => iprop(False)

/-! ## Function proofs -/

/-- `lib/strcase.c:Curl_raw_toupper` (static). -/
theorem Curl_raw_toupper_holds (prog : Program) (ext : ExtFn)
    (hUpper : tu.globals[0]! ∈ prog.globals) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (rawCaseSpec toupperByte) := by
  have _ := evalUpper prog.tags; wp_start; iintro ⟨%c, %hargs⟩; subst hargs
  have _ : c.toNat < toupperTable.length := by simp [toupperTable]; exact c.toBitVec.isLt
  wp_run; iexists c; ipureintro; exact ⟨rfl, by simp [toupperTable, UInt8.ofNat_toNat]⟩

/-- `lib/strcase.c:Curl_raw_tolower` (static). -/
theorem Curl_raw_tolower_holds (prog : Program) (ext : ExtFn)
    (hLower : tu.globals[1]! ∈ prog.globals) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (rawCaseSpec tolowerByte) := by
  have _ := evalLower prog.tags; wp_start; iintro ⟨%c, %hargs⟩; subst hargs
  have _ : c.toNat < tolowerTable.length := by simp [tolowerTable]; exact c.toBitVec.isLt
  wp_run; iexists c; ipureintro; exact ⟨rfl, by simp [tolowerTable, UInt8.ofNat_toNat]⟩

private theorem cstr_slice_set_step_set (f : UInt8 → UInt8) (dstBs : List (Option UInt8)) (s : List UInt8)
    {k : Nat} (hk : k ≤ s.length) (hkl : k < dstBs.length) :
    (((s ++ [0]).take k).map (fun c => some (f c)) ++ dstBs.drop k).set k (some (f (s.getD k 0))) =
      ((s ++ [0]).take (k + 1)).map (fun c => some (f c)) ++ dstBs.drop (k + 1) := by
  rw [Logic.list_set_eq_take_drop (by simp; omega)]
  exact Logic.Interface.cstr_slice_set_step f dstBs s hk hkl

local macro "wp_strntocase " f:ident fnExpr:term:max hRaw:ident
    bDst:ident bSrc:ident szDst:ident szSrc:ident offDst:ident offSrc:ident wSrc:ident
    dstBs:ident s:ident n:ident : tactic => `(tactic| (
  wp_start; iintro ⟨%dlo, %dhi, %slo, %shi, %hp, Hfuel, Hw, Hdst, Hsh, Hsrc⟩
  obtain ⟨hargsEq, hn64, hNoNul, hs63, hlenDst, hoffDst, hdlo, hdhi, hszDst, hdhi63,
    hoffSrc, hslo, hshi, hszSrc, hshi63⟩ := hp
  subst hargsEq
  by_cases hn0 : $n = 0
  · subst hn0; wp_run; rw [show strntoResult $f $dstBs $s 0 = $dstBs by simp [strntoResult]]; wp_post
  · wp_straight
    wp_while
      (fun e => iprop(∃ k : Nat,
        ⌜k < min $n (($s).length + 1) ∧ e.vals "dest" = some (.ptr $bDst ($offDst + k) dlo dhi) ∧
          e.vals "src" = some (.ptr $bSrc ($offSrc + k) slo shi) ∧ e.vals "n" = some (.int .u64 ($n - k))⌝ ∗
        stackFuel 1 ∗ lift (c99WritableBlock $bDst $szDst) ∗
        lift (c99ByteSlice $bDst $offDst ((($s ++ [0]).take k).map (fun c => some ($f c)) ++ ($dstBs).drop k)) ∗
        lift (c99SharedBlock $bSrc $szSrc $wSrc) ∗ lift (c99ByteSlice $bSrc $offSrc (($s).map some ++ [some 0]))))
      (fun _ => iprop(stackFuel 1 ∗ lift (c99WritableBlock $bDst $szDst) ∗
        lift (c99ByteSlice $bDst $offDst (strntoResult $f $dstBs $s $n)) ∗
        lift (c99SharedBlock $bSrc $szSrc $wSrc) ∗ lift (c99ByteSlice $bSrc $offSrc (($s).map some ++ [some 0]))))
    · iexists 0; isplitr
      · ipureintro; refine ⟨by omega, by simp [Logic.envOfList_vals],
          by simp [Logic.envOfList_vals]; rfl, by simp [Logic.envOfList_vals]; rfl⟩
      · simp; iframe
    · iintro ⟨%k, %hinv, Hfuel, Hw, Hdst, Hsh, Hsrc⟩ IH
      obtain ⟨hk, hde, hse, hne⟩ := hinv
      have hks : k ≤ ($s).length := by omega
      have hkd : k < ($dstBs).length := by omega
      have _ : ((($s ++ [0]).take k).map (fun c => some ($f c)) ++ ($dstBs).drop k).length = ($dstBs).length := by simp; omega
      have _ := Logic.Interface.getElem?_cstr_gen (s := $s) hks
      wp_step; wp_straight; wp_call $fnExpr $hRaw; isplitl []
      · iexists (($s).getD k 0); wp_post
      · iintro %rv ⟨%c', %hc'⟩; obtain ⟨hcEq, hrv⟩ := hc'; subst hrv; have := u8ToI8_inj.mp hcEq; subst this
        wp_bind; iintro Hfuel; wp_straight
        simp only [Logic.Interface.u8_ofNat_bv8_u8ToI8, show ($s)[k]?.getD 0 = ($s).getD k 0 from rfl,
          cstr_slice_set_step_set $f $dstBs $s hks hkd]
        by_cases hcz : ($s).getD k 0 = 0
        · have hkeq : k = ($s).length := (Logic.Interface.cstr_getD_eq_zero_iff hNoNul hks).mp hcz
          have hweq : min $n (($s).length + 1) = k + 1 := by omega
          have _ : u8ToI8 (($s).getD k 0) = 0 := by rw [hcz]; exact Logic.Interface.u8ToI8_zero
          wp_run; rw [strntoResult, hweq]; wp_post
        · have hkl : k < ($s).length := by have := mt (Logic.Interface.cstr_getD_eq_zero_iff hNoNul hks).mpr hcz; omega
          have _ : u8ToI8 (($s)[k]'hkl) ≠ 0 := by simpa [List.getD, hkl] using mt (u8ToI8_eq_zero_iff _).mp hcz
          have _ : u8ToI8 (($s).getD k 0) ≠ 0 := mt (u8ToI8_eq_zero_iff _).mp hcz
          wp_straight
          by_cases hlast : k + 1 = $n
          · wp_run; rw [strntoResult, show min $n (($s).length + 1) = k + 1 by omega]; wp_post
          · wp_straight; wp_next IH; iexists (k + 1); isplitr
            · ipureintro; simp [Logic.Interface.absEnv_update_vals]; refine ⟨by omega, by omega, by omega, by omega⟩
            · iframe
    · iintro ⟨Hfuel, Hw, Hdst, Hsh, Hsrc⟩; wp_run; wp_post))

/-- `lib/strcase.c:Curl_strntoupper`. -/
theorem Curl_strntoupper_holds (prog : Program) (ext : ExtFn) (bDst bSrc szDst szSrc : Nat) (offDst offSrc : Int)
    (wSrc : Bool) (dstBs : List (Option UInt8)) (s : List UInt8) (n : Nat) (hUpper : tu.globals[0]! ∈ prog.globals)
    (hRawFind : prog.findFn? ⟨some "strcase.c", "Curl_raw_toupper"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (strntoSpec toupperByte bDst bSrc szDst szSrc offDst offSrc wSrc dstBs s n) := by
  have hRaw := Curl_raw_toupper_holds (GF := GF) prog ext hUpper
  wp_strntocase toupperByte (tu.fns[0]!) hRaw bDst bSrc szDst szSrc offDst offSrc wSrc dstBs s n

/-- `lib/strcase.c:Curl_strntolower`. -/
theorem Curl_strntolower_holds (prog : Program) (ext : ExtFn) (bDst bSrc szDst szSrc : Nat) (offDst offSrc : Int)
    (wSrc : Bool) (dstBs : List (Option UInt8)) (s : List UInt8) (n : Nat) (hLower : tu.globals[1]! ∈ prog.globals)
    (hRawFind : prog.findFn? ⟨some "strcase.c", "Curl_raw_tolower"⟩ = some tu.fns[1]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (strntoSpec tolowerByte bDst bSrc szDst szSrc offDst offSrc wSrc dstBs s n) := by
  have hRaw := Curl_raw_tolower_holds (GF := GF) prog ext hLower
  wp_strntocase tolowerByte (tu.fns[1]!) hRaw bDst bSrc szDst szSrc offDst offSrc wSrc dstBs s n

local macro "pack2 " h1:ident h2:ident b1:ident sz1:ident lo1:ident hi1:ident off1:ident w1:ident
    b2:ident sz2:ident lo2:ident hi2:ident off2:ident w2:ident : tactic => `(tactic| (
  isplitl [$h1:ident $h2:ident]
  · iexists $b1, $sz1, $lo1, $hi1, $off1, $w1; wp_post
  · iexists $b2, $sz2, $lo2, $hi2, $off2, $w2; wp_post))

/-- `lib/strcase.c:Curl_safecmp`. -/
theorem Curl_safecmp_holds (prog : Program) (ext : ExtFn) (s1? s2? : Option (List UInt8))
    (hExtStrcmp : prog.findFn? ⟨none, "strcmp"⟩ = none) (hMem : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (safecmpSpec s1? s2?) := by
  wp_start; iintro ⟨%a, %b, %hargs, Ha, Hb⟩; subst hargs
  cases s1? <;> cases s2? <;> dsimp only [c99OptCStr]
  · icases Ha with %ha; icases Hb with %hb; subst ha; subst hb; wp_run; wp_post
  · icases Ha with %ha; subst ha; icases Hb with ⟨%b2, %sz2, %lo2, %hi2, %off2, %w2, %hp2, Hsh2, Hs2⟩
    obtain ⟨rfl, _⟩ := hp2; wp_run; isplitr; (ipureintro; rfl); isplitr; (ipureintro; rfl); iexists b2, sz2, lo2, hi2, off2, w2; wp_post
  · icases Hb with %hb; subst hb; icases Ha with ⟨%b1, %sz1, %lo1, %hi1, %off1, %w1, %hp1, Hsh1, Hs1⟩
    obtain ⟨rfl, _⟩ := hp1; wp_run; isplitr; (ipureintro; rfl); isplitl [Hsh1 Hs1]; (iexists b1, sz1, lo1, hi1, off1, w1; wp_post); ipureintro; rfl
  · rename_i s1 s2
    icases Ha with ⟨%b1, %sz1, %lo1, %hi1, %off1, %w1, %hp1, Hsh1, Hs1⟩
    icases Hb with ⟨%b2, %sz2, %lo2, %hi2, %off2, %w2, %hp2, Hsh2, Hs2⟩
    obtain ⟨rfl, hnn1, hl1, ho1, hlo1, hhi1, hsz1, _⟩ := hp1; obtain ⟨rfl, hnn2, hl2, ho2, hlo2, hhi2, hsz2, _⟩ := hp2
    wp_straight; wp_strcmp hMem; iintro %r %hr Hsh1 Hs1 Hsh2 Hs2; obtain ⟨hrMin, hrMax, hrz, _⟩ := hr
    have heqIff : r = 0 ↔ s1 = s2 := by rw [← hrz, cmpBytesPure_cstr_eq_zero_iff]
    by_cases h0 : r = 0
    · have hsEq := heqIff.mp h0; subst h0; wp_run; isplitr; · (ipureintro; simp [hsEq])
      pack2 Hsh1 Hs1 b1 sz1 lo1 hi1 off1 w1 b2 sz2 lo2 hi2 off2 w2
    · have hsNe : s1 ≠ s2 := fun h => h0 (heqIff.mpr h); wp_run; isplitr; · (ipureintro; simp [hsNe])
      pack2 Hsh1 Hs1 b1 sz1 lo1 hi1 off1 w1 b2 sz2 lo2 hi2 off2 w2

/-- `lib/strcase.c:Curl_timestrcmp`. -/
theorem Curl_timestrcmp_holds (prog : Program) (ext : ExtFn) (s1? s2? : Option (List UInt8)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (timestrcmpSpec s1? s2?) := by
  wp_start; iintro ⟨%a, %b, %hp, Ha, Hb⟩; obtain ⟨rfl, hmin⟩ := hp
  cases s1? <;> cases s2? <;> dsimp only [c99OptCStr] at *
  · icases Ha with %ha; icases Hb with %hb; subst ha; subst hb; wp_run; iexists 0; wp_post
  · icases Ha with %ha; subst ha; icases Hb with ⟨%b2, %sz2, %lo2, %hi2, %off2, %w2, %hp2, Hsh2, Hs2⟩
    obtain ⟨rfl, _⟩ := hp2; wp_run; iexists 1; isplitr; (ipureintro; exact ⟨rfl, by simp⟩); isplitr; (ipureintro; rfl); iexists b2, sz2, lo2, hi2, off2, w2; wp_post
  · icases Hb with %hb; subst hb; icases Ha with ⟨%b1, %sz1, %lo1, %hi1, %off1, %w1, %hp1, Hsh1, Hs1⟩
    obtain ⟨rfl, _⟩ := hp1; wp_run; iexists 1; isplitr; (ipureintro; exact ⟨rfl, by simp⟩); isplitl [Hsh1 Hs1]; (iexists b1, sz1, lo1, hi1, off1, w1; wp_post); ipureintro; rfl
  · rename_i s1 s2
    icases Ha with ⟨%b1, %sz1, %lo1, %hi1, %off1, %w1, %hp1, Hsh1, Hs1⟩
    icases Hb with ⟨%b2, %sz2, %lo2, %hi2, %off2, %w2, %hp2, Hsh2, Hs2⟩
    obtain ⟨rfl, hnn1, hl1, ho1, hlo1, hhi1, hsz1, hhi1_63⟩ := hp1; obtain ⟨rfl, hnn2, hl2, ho2, hlo2, hhi2, hsz2, hhi2_63⟩ := hp2
    wp_straight
    wp_while
      (fun e => iprop(∃ (i : Nat) (m : BitVec 32),
        ⌜i ≤ min s1.length s2.length ∧ e.vals "i" = some (.int .i32 i) ∧
          e.vals "match" = some (.int .i32 m.toInt) ∧ (m = 0 ↔ ∀ j < i, s1.getD j 0 = s2.getD j 0)⌝ ∗
        lift (c99SharedBlock b1 sz1 w1) ∗ lift (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) ∗
        lift (c99SharedBlock b2 sz2 w2) ∗ lift (c99ByteSlice b2 off2 (s2.map some ++ [some 0]))))
      (fun e => iprop(∃ m : BitVec 32, ⌜e.vals "match" = some (.int .i32 m.toInt) ∧ (m.toInt = 0 ↔ s1 = s2)⌝ ∗
        lift (c99SharedBlock b1 sz1 w1) ∗ lift (c99ByteSlice b1 off1 (s1.map some ++ [some 0])) ∗
        lift (c99SharedBlock b2 sz2 w2) ∗ lift (c99ByteSlice b2 off2 (s2.map some ++ [some 0]))))
    · iexists 0, 0; wp_post
    · iintro ⟨%i, %m, %hinv, Hsh1, Hs1, Hsh2, Hs2⟩ IH; obtain ⟨hiLe, hiVal, hmVal, hmIff⟩ := hinv
      have hi1 : i ≤ s1.length := by omega
      have hi2 : i ≤ s2.length := by omega
      have _ := Logic.Interface.getElem?_cstr_gen (s := s1) hi1; have _ := Logic.Interface.getElem?_cstr_gen (s := s2) hi2
      let m' : BitVec 32 := m ||| (BitVec.ofInt 32 (u8ToI8 (s1.getD i 0)) ^^^ BitVec.ofInt 32 (u8ToI8 (s2.getD i 0)))
      have hm'Iff : m' = 0 ↔ m = 0 ∧ s1.getD i 0 = s2.getD i 0 := Logic.Interface.bv32_match_step_eq_zero_iff m (s1.getD i 0) (s2.getD i 0)
      wp_step; wp_straight
      by_cases hc1 : s1.getD i 0 = 0
      · have _ : u8ToI8 (s1[i]?.getD 0) = 0 := by change u8ToI8 (s1.getD i 0) = 0; rw [hc1]; exact Logic.Interface.u8ToI8_zero
        wp_run; iexists m'; isplitr
        · ipureintro; refine ⟨rfl, ?_⟩; rw [Logic.Interface.bv_toInt_eq_zero_iff]; change m' = 0 ↔ _; rw [hm'Iff, hmIff]
          exact ⟨fun ⟨hp, hl⟩ => Logic.Interface.cstr_prefix_ext hnn1 hnn2 hi1 hi2 hp hc1 (hl.symm.trans hc1), fun h => by subst h; exact ⟨fun _ _ => rfl, rfl⟩⟩
        · iframe
      · have _ : u8ToI8 (s1[i]?.getD 0) ≠ 0 := mt (u8ToI8_eq_zero_iff _).mp hc1; wp_straight
        by_cases hc2 : s2.getD i 0 = 0
        · have _ : u8ToI8 (s2[i]?.getD 0) = 0 := by change u8ToI8 (s2.getD i 0) = 0; rw [hc2]; exact Logic.Interface.u8ToI8_zero
          wp_run; iexists m'; isplitr
          · ipureintro; refine ⟨rfl, ?_⟩; rw [Logic.Interface.bv_toInt_eq_zero_iff]; change m' = 0 ↔ _; rw [hm'Iff, hmIff]
            exact ⟨fun ⟨_, hl⟩ => False.elim (hc1 (hl.trans hc2)), fun h => by subst h; exact False.elim (hc1 hc2)⟩
          · iframe
        · have hne2 : u8ToI8 (s2[i]?.getD 0) ≠ 0 := mt (u8ToI8_eq_zero_iff _).mp hc2
          have _ : i < s1.length := by have := mt (Logic.Interface.cstr_getD_eq_zero_iff hnn1 hi1).mpr hc1; omega
          have _ : i < s2.length := by have := mt (Logic.Interface.cstr_getD_eq_zero_iff hnn2 hi2).mpr hc2; omega
          simp only [hne2, ↓reduceIte]; wp_straight; wp_next IH; iexists (i + 1), m'; isplitr
          · ipureintro; refine ⟨by omega, rfl, rfl, ?_⟩; rw [hm'Iff, hmIff]
            exact ⟨fun ⟨hp, hi'⟩ j hj => if h : j < i then hp j h else by rw [show j = i by omega]; exact hi',
              fun hall => ⟨fun j hj => hall j (by omega), hall i (by omega)⟩⟩
          · iframe
    · iintro ⟨%m, %hm, Hsh1, Hs1, Hsh2, Hs2⟩; wp_run; iexists m.toInt; isplitr; · (ipureintro; exact ⟨rfl, by simpa using hm.2⟩)
      pack2 Hsh1 Hs1 b1 sz1 lo1 hi1 off1 w1 b2 sz2 lo2 hi2 off2 w2

end

end Curl.IrisProof.Strcase
