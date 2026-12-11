import Curl.IrisProof.Strparse.Num

/-! # `curl/lib/curlx/strparse.c` on the Iris-based logic (`Curl.IrisProof.Strparse`)
Exports all 22 verified functions of `Curl.Code.All.Lib__curlx__strparse.tu` (numeric/whitespace
parsers in `Curl.IrisProof.Strparse.Num`; scanning/comparison/trimming functions below). -/
namespace Curl.IrisProof.Strparse
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness Curl.Code.All.Lib__curlx__strparse Curl.IrisProof.Strequal Curl.IrisProof.Strcase
open Logic.Interface (AbsVal u8ToI8 u8ToI8_eq_zero_iff)
open Logic.Interface.Libc (MemStrAxioms)
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)
section Proofs
variable (prog : Program) (ext : ExtFn)

/-! ## Functions 0..8 (`init`, `assign`, `trim`, `until`, `word`, `untilnl`, `quotedword`, `single`, `singlespace`) -/
theorem curlx_str_init_holds (sv? lv? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (strInitSpec prog.tags sv? lv?) := by
  wp_start; iintro ⟨%out, %hargs, Hout⟩; subst hargs
  icases curlStrOpt_open $$ Hout with ⟨%b, %lo, %hi, %off, %hp, Hsz, Hs, Hl⟩; obtain ⟨rfl, hpOk⟩ := hp; obtain ⟨_, _, _, _⟩ := id hpOk
  wp_run; isplitr; (ipureintro; rfl); iapply curlStr_pack .null hpOk trivial (by decide); iframe

theorem curlx_str_assign_holds (sv? lv? : Option AbsVal) (strV : AbsVal) (len : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (strAssignSpec prog.tags sv? lv? strV len) := by
  wp_start; iintro ⟨%out, %hargs, Hout⟩; obtain ⟨rfl, hisP, hlen⟩ := hargs
  icases curlStrOpt_open $$ Hout with ⟨%b, %lo, %hi, %off, %hp, Hsz, Hs, Hl⟩; obtain ⟨rfl, hpOk⟩ := hp; obtain ⟨_, _, _, _⟩ := id hpOk
  cases strV with
  | ptr b' o' l' h' => wp_run; isplitr; (ipureintro; rfl); iapply curlStr_pack (.ptr b' o' l' h') hpOk trivial hlen; iframe
  | null => wp_run; isplitr; (ipureintro; rfl); iapply curlStr_pack .null hpOk trivial hlen; iframe
  | _ => cases hisP

theorem curlx_str_trim_holds (sv : AbsVal) (oldLen trimLen : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (strTrimSpec prog.tags sv oldLen trimLen) := by
  wp_start; iintro ⟨%out, %hargs, Hout⟩; obtain ⟨rfl, hle⟩ := hargs
  icases curlStr_open $$ Hout with ⟨%hl, %b, %lo, %hi, %off, %hp, Hsz, Hs, Hl⟩; obtain ⟨hisP, hold⟩ := hl; obtain ⟨rfl, hpOk⟩ := hp; obtain ⟨_, _, _, _⟩ := id hpOk
  wp_run; isplitr; (ipureintro; rfl); iapply curlStr_pack sv hpOk hisP (by omega); rw [Int.ofNat_sub hle]; iframe

local macro "wp_scan_loop_exit" bs:ident baseOff:ident pos:ident slo:ident shi:ident hlpOk:ident hcsOk:ident hopOk:ident hnn:ident hsl:ident hbo:ident hslo:ident hshi:ident hsz:ident hshi63:ident : tactic => `(tactic| (
  iintro ⟨%k, %hinv, Hfuel, Hbsz, Hlp, Hsh, Hbs, Hosz, Hos, Hol⟩; obtain ⟨hpk, hkm, hsV, hlV⟩ := hinv
  by_cases hk0 : k = 0
  · subst hk0; wp_run; iapply scan_post_pack 2 .null 0 (by decide) (by omega) $hlpOk $hcsOk $hopOk trivial (by decide); iframe
  · wp_run; iapply scan_post_pack 0 (.ptr $bs ($baseOff + $pos) $slo $shi) k (by decide) (by omega) $hlpOk ⟨$hnn, $hsl, hpk, $hbo, $hslo, $hshi, $hsz, $hshi63⟩ $hopOk trivial (by omega); rw [Int.natCast_add]; iframe))

theorem curlx_str_until_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos max : Nat) (delim : UInt8) (sv? lv? : Option AbsVal)
    (hInit : prog.findFn? ⟨none, "curlx_str_init"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (strScanOutSpec prog.tags bs baseOff s pos max sv? lv? (stackFuel 1) [.int .i8 (u8ToI8 delim)]) := by
  have hInitH := curlx_str_init_holds (GF := GF) prog ext sv? lv?
  wp_start; iintro ⟨%linep, %out, %hargs, Hfuel, Hlc, Hout⟩; obtain ⟨rfl, _, _, hmax⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  wp_straight; wp_call tu.fns[0]! hInitH; isplitl [Hout]; (iexists out; wp_post); iintro %_ ⟨%_, Hout⟩; wp_bind; iintro Hfuel
  icases curlStr_open $$ Hout with ⟨%_, %ob, %olo, %ohi, %ooff, %hop, Hosz, Hos, Hol⟩; obtain ⟨rfl, hopOk⟩ := hop; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  let inv : Interface.AbsEnv → IProp GF := fun e => iprop(∃ k : Nat, ⌜pos + k ≤ s.length ∧ k ≤ max ∧ e.vals "s" = some (.ptr bs (baseOff + (pos + k)) slo shi) ∧ e.vals "len" = some (.int .u64 k)⌝ ∗ scanRes prog.tags bs sz bp hi slo shi ob olo ohi baseOff poff ooff w s pos)
  wp_straight; wp_while inv inv
  · iexists 0; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); dsimp only [scanRes]; iframe
  · iintro ⟨%k, %hinv, Hfuel, Hbsz, Hlp, Hsh, Hbs, Hosz, Hos, Hol⟩ IH; obtain ⟨hpk, hkm, hsV, hlV⟩ := hinv
    have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk; wp_step; wp_straight
    by_cases hcz : s[pos + k]?.getD 0 = 0
    · have _ : u8ToI8 (s[pos + k]?.getD 0) = 0 := by rw [hcz]; exact Logic.Interface.u8ToI8_zero
      wp_run; iexists k; dsimp only [scanRes]; wp_post
    · have hlt := cstr_nz_lt hnn hpk (mt (u8ToI8_eq_zero_iff _).mp hcz)
      have _ : u8ToI8 (s[pos + k]'hlt) ≠ 0 := by simpa [hlt] using mt (u8ToI8_eq_zero_iff _).mp hcz; wp_straight
      by_cases hdeq : s[pos + k]'hlt = delim
      · have _ : u8ToI8 (s[pos + k]'hlt) = u8ToI8 delim := congrArg u8ToI8 hdeq; wp_run; iexists k; dsimp only [scanRes]; wp_post
      · have _ : u8ToI8 (s[pos + k]'hlt) ≠ u8ToI8 delim := fun h => hdeq (Logic.Interface.u8ToI8_inj.mp h); wp_straight
        by_cases hov : k + 1 > max
        · wp_run; iapply scan_post_pack 1 .null 0 (by decide) (by omega) hlpOk hcsOk hopOk trivial (by decide); iframe
        · wp_straight; wp_next IH; iexists (k + 1); isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); dsimp only [scanRes]; iframe
  · wp_scan_loop_exit bs baseOff pos slo shi hlpOk hcsOk hopOk hnn hsl hbo hslo hshi hsz hshi63

theorem curlx_str_word_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos max : Nat) (sv? lv? : Option AbsVal)
    (hInit : prog.findFn? ⟨none, "curlx_str_init"⟩ = some tu.fns[0]!) (hUntil : prog.findFn? ⟨none, "curlx_str_until"⟩ = some tu.fns[3]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (strScanOutSpec prog.tags bs baseOff s pos max sv? lv? (stackFuel 2) []) := by
  have hU := curlx_str_until_holds (GF := GF) prog ext bs baseOff s pos max 32 sv? lv? hInit
  wp_start; iintro ⟨%linep, %out, %hargs, Hfuel, Hlc, Hout⟩; obtain ⟨rfl, hlp, hout, hmax⟩ := hargs
  wp_straight; wp_call tu.fns[3]! hU; isplitl [Hfuel Hlc Hout]; (iexists linep, out; wp_post)
  iintro %rv ⟨%r, %pos', %sv, %len, %hr, Hfuel, Hlc, Hout⟩; obtain ⟨rfl, ⟨hrLo, hrHi⟩, h1, h2⟩ := hr; wp_bind; iintro Hfuel1
  wp_run; iexists r, pos', sv, len; isplitr; (ipureintro; exact ⟨rfl, ⟨hrLo, hrHi⟩, h1, h2⟩); wp_merge_fuel; iframe

theorem curlx_str_untilnl_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos max : Nat) (sv? lv? : Option AbsVal)
    (hInit : prog.findFn? ⟨none, "curlx_str_init"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (strScanOutSpec prog.tags bs baseOff s pos max sv? lv? (stackFuel 1) []) := by
  have hInitH := curlx_str_init_holds (GF := GF) prog ext sv? lv?
  wp_start; iintro ⟨%linep, %out, %hargs, Hfuel, Hlc, Hout⟩; obtain ⟨rfl, _, _, hmax⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  wp_straight; wp_call tu.fns[0]! hInitH; isplitl [Hout]; (iexists out; wp_post); iintro %_ ⟨%_, Hout⟩; wp_bind; iintro Hfuel
  icases curlStr_open $$ Hout with ⟨%_, %ob, %olo, %ohi, %ooff, %hop, Hosz, Hos, Hol⟩; obtain ⟨rfl, hopOk⟩ := hop; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  let inv : Interface.AbsEnv → IProp GF := fun e => iprop(∃ k : Nat, ⌜pos + k ≤ s.length ∧ k ≤ max ∧ e.vals "s" = some (.ptr bs (baseOff + (pos + k)) slo shi) ∧ e.vals "len" = some (.int .u64 k)⌝ ∗ scanRes prog.tags bs sz bp hi slo shi ob olo ohi baseOff poff ooff w s pos)
  wp_straight; wp_while inv inv
  · iexists 0; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); dsimp only [scanRes]; iframe
  · iintro ⟨%k, %hinv, Hfuel, Hbsz, Hlp, Hsh, Hbs, Hosz, Hos, Hol⟩ IH; obtain ⟨hpk, hkm, hsV, hlV⟩ := hinv
    have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk; wp_step; wp_straight
    by_cases hcz : s[pos + k]?.getD 0 = 0
    · have _ : u8ToI8 (s[pos + k]?.getD 0) = 0 := by rw [hcz]; exact Logic.Interface.u8ToI8_zero
      wp_run; iexists k; dsimp only [scanRes]; wp_post
    · have hlt := cstr_nz_lt hnn hpk (mt (u8ToI8_eq_zero_iff _).mp hcz)
      have _ : u8ToI8 (s[pos + k]'hlt) ≠ 0 := by simpa [hlt] using mt (u8ToI8_eq_zero_iff _).mp hcz; wp_straight
      by_cases hnl : u8ToI8 (s[pos + k]'hlt) = 10 ∨ u8ToI8 (s[pos + k]'hlt) = 13
      · rcases hnl with h | h <;> (wp_run; iexists k; dsimp only [scanRes]; wp_post)
      · have ⟨h1, h2⟩ := not_or.mp hnl; wp_straight; by_cases hov : k + 1 > max
        · wp_run; iapply scan_post_pack 1 .null 0 (by decide) (by omega) hlpOk hcsOk hopOk trivial (by decide); iframe
        · wp_straight; wp_next IH; iexists (k + 1); isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); dsimp only [scanRes]; iframe
  · wp_scan_loop_exit bs baseOff pos slo shi hlpOk hcsOk hopOk hnn hsl hbo hslo hshi hsz hshi63

theorem curlx_str_quotedword_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos max : Nat) (sv? lv? : Option AbsVal)
    (hInit : prog.findFn? ⟨none, "curlx_str_init"⟩ = some tu.fns[0]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]! (strScanOutSpec prog.tags bs baseOff s pos max sv? lv? (stackFuel 1) []) := by
  have hInitH := curlx_str_init_holds (GF := GF) prog ext sv? lv?
  wp_start; iintro ⟨%linep, %out, %hargs, Hfuel, Hlc, Hout⟩; obtain ⟨rfl, _, _, hmax⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  wp_straight; wp_call tu.fns[0]! hInitH; isplitl [Hout]; (iexists out; wp_post); iintro %_ ⟨%_, Hout⟩; wp_bind; iintro Hfuel
  icases curlStr_open $$ Hout with ⟨%_, %ob, %olo, %ohi, %ooff, %hop, Hosz, Hos, Hol⟩; obtain ⟨rfl, hopOk⟩ := hop; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpos; wp_straight
  by_cases hq0 : u8ToI8 (s[pos]?.getD 0) ≠ 34
  · wp_run; iapply scan_post_pack 3 .null 0 (by decide) (by omega) hlpOk hcsOk hopOk trivial (by decide); iframe
  · have hq0Eq := Classical.not_not.mp hq0; have hposLt := cstr_nz_lt hnn hpos (by omega)
    have hq0E : u8ToI8 (s[pos]'hposLt) = 34 := by simp only [List.getElem?_eq_getElem hposLt, Option.getD_some] at hq0Eq; exact hq0Eq
    let inv : Interface.AbsEnv → IProp GF := fun e => iprop(∃ k : Nat, ⌜pos + 1 + k ≤ s.length ∧ k ≤ max ∧ e.vals "s" = some (.ptr bs (baseOff + (pos + 1 + k)) slo shi) ∧ e.vals "len" = some (.int .u64 k)⌝ ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])))
    wp_straight; clear hq0 hq0Eq hq0E; wp_while inv inv keep [Hsh Hbs]
    · iexists 0; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); iframe
    · iintro ⟨%k, %hinv, Hsh, Hbs⟩ IH; obtain ⟨hpk, hkm, hsV, hlV⟩ := hinv
      have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk; wp_step; wp_straight
      by_cases hcz : s[pos + 1 + k]?.getD 0 = 0
      · have _ : u8ToI8 (s[pos + 1 + k]?.getD 0) = 0 := by rw [hcz]; exact Logic.Interface.u8ToI8_zero
        wp_run; iexists k; wp_post
      · have hlt := cstr_nz_lt hnn hpk (mt (u8ToI8_eq_zero_iff _).mp hcz); have hnzE : u8ToI8 (s[pos + 1 + k]'hlt) ≠ 0 := by simpa [hlt] using mt (u8ToI8_eq_zero_iff _).mp hcz
        wp_straight; by_cases hqe : u8ToI8 (s[pos + 1 + k]'hlt) = 34
        · wp_run; iexists k; wp_post
        · iterate 2 wp_step
          wp_cut (fun e => iprop(∃ k' : Nat, ⌜pos + 1 + k' < s.length ∧ k' ≤ max ∧ e.vals "s" = some (.ptr bs (baseOff + (pos + 1 + k')) slo shi) ∧ e.vals "len" = some (.int .u64 k')⌝ ∗ lift (c99SharedBlock bs sz w) ∗ lift (c99ByteSlice bs baseOff (s.map some ++ [some 0])))) keep [Hsh Hbs]
          · wp_straight; by_cases hbsl : u8ToI8 (s[pos + 1 + k]'hlt) = 92
            · have hpk1 : pos + 1 + k + 1 ≤ s.length := (by omega); have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk1; wp_straight
              by_cases hnxz : s[pos + 1 + k + 1]?.getD 0 = 0
              · have _ : u8ToI8 (s[pos + 1 + k + 1]?.getD 0) = 0 := by rw [hnxz]; exact Logic.Interface.u8ToI8_zero
                wp_run; iexists k; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, hsV, hlV]; omega); iframe
              · have hlt1 := cstr_nz_lt hnn hpk1 (mt (u8ToI8_eq_zero_iff _).mp hnxz); have _ : u8ToI8 (s[pos + 1 + k + 1]'hlt1) ≠ 0 := by simpa [hlt1] using mt (u8ToI8_eq_zero_iff _).mp hnxz
                wp_straight; by_cases hov : k + 1 > max
                · wp_run; iapply scan_post_pack 1 .null 0 (by decide) (by omega) hlpOk hcsOk hopOk trivial (by decide); iframe
                · wp_run; iexists (k + 1); isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); iframe
            · wp_run; iexists k; isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals, hsV, hlV]; omega); iframe
          · iintro ⟨%k', %hk', Hsh, Hbs⟩; obtain ⟨hpk', hk'm, hsV', hlV'⟩ := hk'
            clear hcz hnzE hqe; wp_straight; by_cases hov : k' + 1 > max
            · wp_run; iapply scan_post_pack 1 .null 0 (by decide) (by omega) hlpOk hcsOk hopOk trivial (by decide); iframe
            · wp_straight; wp_next IH; iexists (k' + 1); isplitr; (ipureintro; simp [Logic.Interface.absEnv_update_vals]; omega); iframe
    · iintro ⟨%k, %hinv, Hsh, Hbs⟩; obtain ⟨hpk, hkm, hsV, hlV⟩ := hinv
      have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpk; wp_straight
      by_cases hqe : u8ToI8 (s[pos + 1 + k]?.getD 0) ≠ 34
      · wp_run; iapply scan_post_pack 4 .null 0 (by decide) (by omega) hlpOk hcsOk hopOk trivial (by decide); iframe
      · have hqeEq := Classical.not_not.mp hqe; have hltE := cstr_nz_lt hnn hpk (by omega)
        have _ : u8ToI8 (s[pos + 1 + k]'hltE) = 34 := by simp only [List.getElem?_eq_getElem hltE, Option.getD_some] at hqeEq; exact hqeEq
        wp_run; iapply scan_post_pack 0 (.ptr bs (baseOff + pos + 1) slo shi) k (by decide) (by omega) hlpOk ⟨hnn, hsl, (by omega : pos + 1 + k + 1 ≤ s.length), hbo, hslo, hshi, hsz, hshi63⟩ hopOk trivial (by omega)
        rw [show baseOff + ((pos + 1 + k + 1 : Nat) : Int) = baseOff + ((pos : Int) + 1 + (k : Int)) + 1 by omega]; iframe

theorem curlx_str_single_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (byte : UInt8) (hByte : byte ≠ 0) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[7]! (strAdvanceSpec prog.tags bs baseOff s pos iprop(⌜True⌝) [.int .i8 (u8ToI8 byte)]) := by
  wp_start; iintro ⟨%linep, %hargs, _, Hlc⟩; obtain ⟨rfl, _⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  have _ := Logic.Interface.getElem?_cstr_gen (s := s) hpos; wp_straight
  by_cases hne : s[pos]?.getD 0 ≠ byte
  · have _ : u8ToI8 (s[pos]?.getD 0) ≠ u8ToI8 byte := fun h => hne (Logic.Interface.u8ToI8_inj.mp h)
    wp_run; iexists 5, pos; isplitr; (ipureintro; exact ⟨rfl, by decide, by omega, hpos⟩); isplitr; (ipureintro; trivial); iapply lineCursor_pack hlpOk hcsOk; iframe
  · have heq := Classical.not_not.mp hne; have hlt := cstr_nz_lt hnn hpos (by rw [heq]; exact mt (u8ToI8_eq_zero_iff _).mp hByte)
    have _ : u8ToI8 (s[pos]'hlt) = u8ToI8 byte := by simpa [hlt] using congrArg u8ToI8 heq
    wp_run; iexists 0, (pos + 1); isplitr; (ipureintro; exact ⟨rfl, by decide, by omega, by omega⟩); isplitr; (ipureintro; trivial)
    iapply lineCursor_pack hlpOk ⟨hnn, hsl, by omega, hbo, hslo, hshi, hsz, hshi63⟩; rw [show baseOff + ((pos + 1 : Nat) : Int) = baseOff + (pos : Int) + 1 by omega]; iframe

theorem curlx_str_singlespace_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat)
    (hSingle : prog.findFn? ⟨none, "curlx_str_single"⟩ = some tu.fns[7]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[8]! (strAdvanceSpec prog.tags bs baseOff s pos (stackFuel 1) []) := by
  have hS := curlx_str_single_holds (GF := GF) prog ext bs baseOff s pos 32 (by decide)
  wp_start; iintro ⟨%linep, %hargs, Hfuel, Hlc⟩; obtain ⟨rfl, hlp⟩ := hargs; wp_straight
  wp_call tu.fns[7]! hS; isplitl [Hlc]; (iexists linep; isplitr; (ipureintro; exact ⟨rfl, hlp⟩); isplitr; (ipureintro; trivial); iexact Hlc)
  iintro %rv ⟨%r, %pos', %hr, _, Hlc⟩; obtain ⟨rfl, ⟨hrLo, hrHi⟩, h1, h2⟩ := hr; wp_bind; iintro Hfuel1
  wp_run; iexists r, pos'; isplitr; (ipureintro; exact ⟨rfl, ⟨hrLo, hrHi⟩, h1, h2⟩); iframe

/-! ## Functions 15..20 (`casecompare2`, `casecompare`, `cmp`, `nudge`, `cspn`, `trimblanks`) -/
theorem curlx_str_casecompare2_holds (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) (chk? : Option (List UInt8)) (clen : Nat)
    (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals)
    (hRawFind : prog.findFn? ⟨some "strequal.c", "Curl_raw_toupper"⟩ = some Curl.Code.All.Lib__strequal.tu.fns[0]!)
    (hNcmpFind : prog.findFn? ⟨some "strequal.c", "ncasecompare"⟩ = some Curl.Code.All.Lib__strequal.tu.fns[2]!)
    (hStrneq : prog.findFn? ⟨none, "curl_strnequal"⟩ = some Curl.Code.All.Lib__strequal.tu.fns[4]!) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[15]! (strCasecmp2Spec prog.tags b baseOff fullBs start len chk? clen) := by
  wp_start; iintro ⟨%strP, %chk, %hargs, Hfuel, Hbuf, Hchk⟩; obtain ⟨rfl, _, hchkP, hclen⟩ := hargs
  icases curlStrBuf_open $$ Hbuf with ⟨%sz, %blo, %bhi, %w, %ob, %olo, %ohi, %ooff, %hbuf, Hosz, Hos, Hol, Hsh, Hbs⟩
  obtain ⟨hbufOk, hlen64, rfl, hopOk⟩ := hbuf; obtain ⟨hfl, hslen, hbo, hblo, hbhi, hsz, hbhi63⟩ := id hbufOk; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  wp_straight; by_cases heq : len = clen
  · subst heq; have hStrn := curl_strnequal_holds (GF := GF) prog ext (some (fullBs.drop start)) chk? len hUpper hRawFind hNcmpFind
    have hsplit : fullBs.map some = (fullBs.take start).map some ++ (fullBs.drop start).map some := by rw [← List.map_append, List.take_append_drop]
    rw [hsplit]; icases (lift_byteSlice_split b baseOff ((fullBs.take start).map some) ((fullBs.drop start).map some)).mp $$ Hbs with ⟨HbsPre, HbsDrop⟩
    have hpreLen : ((fullBs.take start).map some).length = start := by simp; omega
    rw [hpreLen]; wp_straight; wp_call Curl.Code.All.Lib__strequal.tu.fns[4]! hStrn; isplitl [Hfuel Hsh HbsDrop Hchk]
    · iexists (.ptr b (baseOff + start) blo bhi), chk; isplitr; (ipureintro; exact ⟨rfl, hclen⟩); isplitl [Hfuel]; iexact Hfuel
      isplitr [Hchk]
      · dsimp only [optBoundedBuf]; iexists b, sz, blo, bhi, (baseOff + start), w; isplitr; (ipureintro; exact ⟨rfl, .inl (by simp; omega), by simp; omega, by omega, by omega, by simp; omega, hsz, hbhi63⟩); iframe
      · iexact Hchk
    iintro %rv ⟨%r, %hr, Hfuel, Hsub, Hchk⟩; obtain ⟨rfl, hr01⟩ := hr; wp_bind; iintro Hfuel1
    dsimp only [optBoundedBuf]; icases Hsub with ⟨%b', %sz', %lo', %hi', %off', %w', %hp', Hsh, HbsDrop⟩; obtain ⟨⟨rfl, rfl, rfl, rfl⟩, _, _, _, _, _, hsz', _⟩ := hp'
    ihave Hbs : lift (c99ByteSlice b baseOff (fullBs.map some)) $$ [HbsPre HbsDrop]
    · rw [hsplit]; iapply (lift_byteSlice_split b baseOff ((fullBs.take start).map some) ((fullBs.drop start).map some)).mpr; rw [hpreLen]; iframe
    rcases hr01 with rfl | rfl <;>
      (wp_run; iexists _; isplitr; (ipureintro; exact ⟨rfl, by simp⟩); isplitr [Hosz Hos Hol Hsh Hbs Hchk]; (wp_merge_fuel; iframe);
       isplitr [Hchk]; (iapply curlStrBuf_pack ⟨hfl, hslen, hbo, hblo, hbhi, hsz', hbhi63⟩ hopOk hlen64; iframe); iexact Hchk)
  · wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); isplitl [Hfuel]; iexact Hfuel
    isplitr [Hchk]; (iapply curlStrBuf_pack hbufOk hopOk hlen64; iframe); iexact Hchk

theorem curlx_str_casecompare_holds (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) (chk? : Option (List UInt8))
    (hUpper : Curl.Code.All.Lib__strcase.tu.globals[0]! ∈ prog.globals)
    (hRawFind : prog.findFn? ⟨some "strequal.c", "Curl_raw_toupper"⟩ = some Curl.Code.All.Lib__strequal.tu.fns[0]!)
    (hNcmpFind : prog.findFn? ⟨some "strequal.c", "ncasecompare"⟩ = some Curl.Code.All.Lib__strequal.tu.fns[2]!)
    (hStrneq : prog.findFn? ⟨none, "curl_strnequal"⟩ = some Curl.Code.All.Lib__strequal.tu.fns[4]!)
    (hCmp2 : prog.findFn? ⟨none, "curlx_str_casecompare2"⟩ = some tu.fns[15]!)
    (hExtStrlen : prog.findFn? ⟨none, "strlen"⟩ = none) (hMemStr : MemStrAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[16]! (strCmpOptSpec prog.tags b baseOff fullBs start len chk? (stackFuel 4)) := by
  wp_start; iintro ⟨%strP, %chk, %hargs, Hfuel, Hbuf, Hchk⟩; obtain ⟨rfl, hsp, hcp⟩ := hargs
  cases chk? with
  | none =>
    dsimp only [c99OptCStr]; icases Hchk with %hnull; subst hnull
    have hC2 := curlx_str_casecompare2_holds (GF := GF) prog ext b baseOff fullBs start len none 0 hUpper hRawFind hNcmpFind hStrneq
    wp_straight; wp_call tu.fns[15]! hC2; isplitl [Hfuel Hbuf]; (iexists strP, .null; isplitr; (ipureintro; exact ⟨rfl, hsp, trivial, by decide⟩); isplitl [Hfuel]; iexact Hfuel; isplitl [Hbuf]; iexact Hbuf; dsimp only [optBoundedBuf]; ipureintro; rfl)
    iintro %rv ⟨%r, %hr, Hfuel, Hbuf, _⟩; obtain ⟨rfl, hr01⟩ := hr; wp_bind; iintro Hfuel1
    wp_run; iexists r; isplitr; (ipureintro; exact ⟨rfl, hr01⟩); isplitr [Hbuf]; (wp_merge_fuel; iframe); isplitl [Hbuf]; iexact Hbuf; ipureintro; rfl
  | some cs =>
    dsimp only [c99OptCStr]; icases Hchk with ⟨%cb, %csz, %clo, %chi, %coff, %cw, %hcp, Hcsh, Hcbs⟩
    obtain ⟨rfl, hcnn, hcl, hco0, hclo, hchi, hcsz, hchi63⟩ := hcp; wp_straight; wp_strlen hMemStr; wp_straight
    have hC2 := curlx_str_casecompare2_holds (GF := GF) prog ext b baseOff fullBs start len (some (cs ++ [0])) cs.length hUpper hRawFind hNcmpFind hStrneq
    have hmap : cs.map some ++ [some (0 : UInt8)] = (cs ++ [0]).map some := by simp
    wp_call tu.fns[15]! hC2; isplitl [Hfuel Hbuf Hcsh Hcbs]
    · iexists strP, (.ptr cb coff clo chi); isplitr; (ipureintro; exact ⟨rfl, hsp, trivial, by omega⟩); isplitl [Hfuel]; iexact Hfuel; isplitl [Hbuf]; iexact Hbuf
      dsimp only [optBoundedBuf]; iexists cb, csz, clo, chi, coff, cw; isplitr; (ipureintro; exact ⟨rfl, .inl (by simp), by simp; omega, hco0, hclo, by simp; omega, hcsz, hchi63⟩); rw [← hmap]; iframe
    iintro %rv ⟨%r, %hr, Hfuel, Hbuf, Hsub⟩; obtain ⟨rfl, hr01⟩ := hr; wp_bind; iintro Hfuel1
    dsimp only [optBoundedBuf]; icases Hsub with ⟨%cb', %csz', %clo', %chi', %coff', %cw', %hcp', Hcsh, Hcbs⟩; obtain ⟨⟨rfl, rfl, rfl, rfl⟩, _, _, _, _, _, hcsz', _⟩ := hcp'
    wp_run; iexists r; isplitr; (ipureintro; exact ⟨rfl, hr01⟩); isplitr [Hbuf Hcsh Hcbs]; (wp_merge_fuel; iframe); isplitl [Hbuf]; iexact Hbuf
    iexists cb, csz', clo, chi, coff, cw'; isplitr; (ipureintro; exact ⟨rfl, hcnn, hcl, hco0, hclo, hchi, hcsz', hchi63⟩); rw [hmap]; iframe

theorem curlx_str_cmp_holds (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) (chk? : Option (List UInt8))
    (hExtStrlen : prog.findFn? ⟨none, "strlen"⟩ = none) (hExtStrncmp : prog.findFn? ⟨none, "strncmp"⟩ = none)
    (hMemStr : MemStrAxioms (c99Logic (extRel ext))) (hStrncmp : StrncmpValid ext) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[17]! (strCmpOptSpec prog.tags b baseOff fullBs start len chk? iprop(⌜True⌝)) := by
  wp_start; iintro ⟨%strP, %chk, %hargs, _, Hbuf, Hchk⟩; obtain ⟨rfl, _, _⟩ := hargs
  icases curlStrBuf_open $$ Hbuf with ⟨%sz, %blo, %bhi, %w, %ob, %olo, %ohi, %ooff, %hbuf, Hosz, Hos, Hol, Hsh, Hbs⟩
  obtain ⟨hbufOk, hlen64, rfl, hopOk⟩ := hbuf; obtain ⟨hfl, hslen, hbo, hblo, hbhi, hsz, hbhi63⟩ := id hbufOk; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  cases chk? with
  | none =>
    dsimp only [c99OptCStr]; icases Hchk with %hnull; subst hnull; wp_straight
    by_cases hl0 : len = 0
    · subst hl0; wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); isplitr; (ipureintro; trivial); isplitl [Hosz Hos Hol Hsh Hbs]; (iapply curlStrBuf_pack hbufOk hopOk hlen64; iframe); ipureintro; rfl
    · wp_run; iexists 1; isplitr; (ipureintro; exact ⟨by simp [hl0], .inr rfl⟩); isplitr; (ipureintro; trivial); isplitl [Hosz Hos Hol Hsh Hbs]; (iapply curlStrBuf_pack hbufOk hopOk hlen64; iframe); ipureintro; rfl
  | some cs =>
    dsimp only [c99OptCStr]; icases Hchk with ⟨%cb, %csz, %clo, %chi, %coff, %cw, %hcp, Hcsh, Hcbs⟩
    obtain ⟨rfl, hcnn, hcl, hco0, hclo, hchi, hcsz, hchi63⟩ := hcp; wp_straight; wp_strlen hMemStr; wp_straight
    by_cases heq : len = cs.length
    · subst heq; wp_straight; wp_strncmp hStrncmp
      · iapply reads_and; isplit
        · iapply reads_strnReadable_of_slice (baseOff := baseOff) (bs := fullBs) (by omega) (by omega) (by omega) hbo (by omega) (by omega); isplit; (iapply reads_live_of_shared hsz; iexact Hsh); iexact Hbs
        · iapply reads_strnReadable_of_cstrReadable; iapply reads_cstrReadable_of_cstr hco0 hclo hchi hcnn; isplit; (iapply reads_live_of_shared hcsz; iexact Hcsh); iexact Hcbs
      · iintro %r %hr; by_cases hr0 : r = 0 <;>
          ((try subst hr0); wp_run; iexists _; isplitr; (ipureintro; exact ⟨rfl, by simp⟩); isplitr; (ipureintro; trivial); isplitr [Hcsh Hcbs]; (iapply curlStrBuf_pack hbufOk hopOk hlen64; iframe); iexists cb, csz, clo, chi, coff, cw; wp_post)
    · wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); isplitr; (ipureintro; trivial); isplitr [Hcsh Hcbs]; (iapply curlStrBuf_pack hbufOk hopOk hlen64; iframe); iexists cb, csz, clo, chi, coff, cw; wp_post

theorem curlx_str_nudge_holds (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len num : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[18]! (strNudgeSpec prog.tags b baseOff fullBs start len num) := by
  wp_start; iintro ⟨%strP, %hargs, Hbuf⟩; obtain ⟨rfl, hnum⟩ := hargs
  icases curlStrBuf_open $$ Hbuf with ⟨%sz, %blo, %bhi, %w, %ob, %olo, %ohi, %ooff, %hbuf, Hosz, Hos, Hol, Hsh, Hbs⟩
  obtain ⟨hbufOk, hlen64, rfl, hopOk⟩ := hbuf; obtain ⟨hfl, hslen, hbo, hblo, hbhi, hsz, hbhi63⟩ := id hbufOk; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  wp_straight; by_cases hle : num ≤ len
  · wp_run; iexists 0, (start + num), (len - num); isplitr; (ipureintro; exact ⟨rfl, by omega, by omega⟩)
    iapply curlStrBuf_pack ⟨hfl, by omega, hbo, hblo, hbhi, hsz, hbhi63⟩ hopOk (by omega); rw [show baseOff + ((start + num : Nat) : Int) = baseOff + (start : Int) + (num : Int) by omega, Int.ofNat_sub hle]; iframe
  · wp_run; iexists 7, start, len; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega⟩); iapply curlStrBuf_pack hbufOk hopOk hlen64; iframe

theorem curlx_str_cspn_holds (bs : Nat) (baseOff : Int) (s : List UInt8) (pos : Nat) (sv? lv? : Option AbsVal)
    (br szr : Nat) (offr : Int) (wr : Bool) (rej : List UInt8) (hInit : prog.findFn? ⟨none, "curlx_str_init"⟩ = some tu.fns[0]!)
    (hExtStrcspn : prog.findFn? ⟨none, "strcspn"⟩ = none) (hStrcspn : StrcspnValid ext) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[19]! (strCspnSpec prog.tags bs baseOff s pos sv? lv? br szr offr wr rej) := by
  have hInitH := curlx_str_init_holds (GF := GF) prog ext sv? lv?
  wp_start; iintro ⟨%linep, %out, %rlo, %rhi, %hargs, Hfuel, Hlc, Hout, Hrsh, Hrbs⟩
  obtain ⟨rfl, _, hrnn, hrl, hro0, hrlo, hrhi, hrsz, hrhi63⟩ := hargs
  icases lineCursor_open $$ Hlc with ⟨%bp, %lo, %hi, %poff, %slo, %shi, %sz, %w, %hlc, Hbsz, Hlp, Hsh, Hbs⟩
  obtain ⟨rfl, hlpOk, hcsOk⟩ := hlc; obtain ⟨hpoff, hlo, hhi, hhi63⟩ := id hlpOk; obtain ⟨hnn, hsl, hpos, hbo, hslo, hshi, hsz, hshi63⟩ := id hcsOk
  have hsDropNn : (s.drop pos).all (· != 0) = true := List.all_eq_true.mpr fun c hc => List.all_eq_true.mp hnn c (List.mem_of_mem_drop hc)
  have hsMap : s.map some ++ [some (0 : UInt8)] = (s ++ [0]).map some := by simp
  wp_straight; wp_strcspn hStrcspn (s.drop pos)
  · iapply reads_and; isplit
    · iapply reads_cstrReadable_of_slice (baseOff := baseOff) (off := baseOff + pos) (lo := slo) (hi := shi) (bs := s ++ [0]) (str := s.drop pos) (by omega) (by omega) (by simp; omega) hbo (by omega)
        (by rw [show (baseOff + (pos : Int)).toNat - baseOff.toNat = pos by omega, List.drop_append_of_le_length hpos, show pos + (s.drop pos).length + 1 = (s ++ [0]).length by simp; omega, List.drop_length, List.append_nil]) hsDropNn
      isplit; (iapply reads_live_of_shared hsz; iexact Hsh); rw [← hsMap]; iexact Hbs
    · iapply reads_cstrReadable_of_cstr hro0 hrlo hrhi hrnn; isplit; (iapply reads_live_of_shared hrsz; iexact Hrsh); iexact Hrbs
  · iintro !> %idx %hidx; obtain ⟨hidxEq, hidxLe⟩ := hidx; clear hidxEq; simp only [List.length_drop] at hidxLe; wp_straight
    by_cases hi0 : idx = 0
    · subst hi0; wp_straight; wp_call tu.fns[0]! hInitH; isplitl [Hout]; (iexists out; wp_post); iintro %_ ⟨%_, Hout⟩; wp_bind; iintro Hfuel
      wp_run; iexists 2, pos, .null, 0; isplitr; (ipureintro; exact ⟨rfl, by omega, hpos⟩); isplitl [Hfuel]; iexact Hfuel; isplitl [Hbsz Hlp Hsh Hbs]; (iapply lineCursor_pack hlpOk hcsOk; iframe); iframe
    · icases curlStrOpt_open $$ Hout with ⟨%ob, %olo, %ohi, %ooff, %hop, Hosz, Hos, Hol⟩; obtain ⟨rfl, hopOk⟩ := hop; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
      wp_run; iexists 0, (pos + idx), (.ptr bs (baseOff + pos) slo shi), idx; isplitr; (ipureintro; exact ⟨rfl, by omega, by omega⟩); isplitl [Hfuel]; iexact Hfuel
      isplitl [Hbsz Hlp Hsh Hbs]; (iapply lineCursor_pack hlpOk ⟨hnn, hsl, by omega, hbo, hslo, hshi, hsz, hshi63⟩; rw [show baseOff + ((pos + idx : Nat) : Int) = baseOff + (pos : Int) + (idx : Int) by omega]; iframe)
      isplitl [Hosz Hos Hol]; (iapply curlStr_pack (.ptr bs (baseOff + pos) slo shi) hopOk trivial (by omega); iframe); iframe

theorem curlx_str_trimblanks_holds (b : Nat) (baseOff : Int) (fullBs : List UInt8) (start len : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[20]! (strTrimBlanksSpec prog.tags b baseOff fullBs start len) := by
  wp_start; iintro ⟨%out, %hargs, Hbuf⟩; subst hargs
  icases curlStrBuf_open $$ Hbuf with ⟨%sz, %blo, %bhi, %w, %ob, %olo, %ohi, %ooff, %hbuf, Hosz, Hos, Hol, Hsh, Hbs⟩
  obtain ⟨hbufOk, hlen64, rfl, hopOk⟩ := hbuf; obtain ⟨hfl, hslen, hbo, hblo, hbhi, hsz, hbhi63⟩ := id hbufOk; obtain ⟨ho0, holo, hohi, hohi63⟩ := id hopOk
  let inv : Interface.AbsEnv → IProp GF := fun _ => iprop(∃ st ln : Nat, ⌜start ≤ st ∧ st + ln ≤ start + len⌝ ∗ lift (c99BlkSizeGe ob ohi) ∗ fieldPt prog.tags ob ooff olo ohi "Curl_str" "str" constCharPtrTy (some (.ptr b (baseOff + st) blo bhi)) ∗ fieldPt prog.tags ob ooff olo ohi "Curl_str" "len" (.int .u64) (some (.int .u64 ln)) ∗ lift (c99SharedBlock b sz w) ∗ lift (c99ByteSlice b baseOff (fullBs.map some)))
  wp_straight; wp_while inv inv
  · iexists start, len; isplitr; (ipureintro; exact ⟨by omega, by omega⟩); iframe
  · iintro ⟨%st, %ln, %hinv, Hosz, Hos, Hol, Hsh, Hbs⟩ IH; obtain ⟨hst, hstln⟩ := hinv; wp_step; wp_straight
    by_cases hln0 : ln = 0
    · subst hln0; wp_run; iexists st, 0; isplitr; (ipureintro; exact ⟨hst, hstln⟩); iframe
    · have hstLt : st < fullBs.length := (by omega); have _ : (fullBs.map some)[st]? = some (some (fullBs[st]'hstLt)) := (by simp [hstLt]); wp_straight
      by_cases hsp : u8ToI8 (fullBs[st]'hstLt) = 32 ∨ u8ToI8 (fullBs[st]'hstLt) = 9
      · rcases hsp with hsp | htb <;> (wp_straight; wp_next IH; iexists (st + 1), (ln - 1); isplitr; (ipureintro; omega); rw [show baseOff + ((st + 1 : Nat) : Int) = baseOff + (st : Int) + 1 by omega, show ((ln - 1 : Nat) : Int) = (ln : Int) - 1 by omega]; iframe)
      · have ⟨h1, h2⟩ := not_or.mp hsp; wp_run; iexists st, ln; isplitr; (ipureintro; exact ⟨hst, hstln⟩); iframe
  · iintro ⟨%st1, %ln1, %hinv1, Hosz, Hos, Hol, Hsh, Hbs⟩; obtain ⟨hst1, hstln1⟩ := hinv1; wp_straight; wp_while inv inv
    · iexists st1, ln1; isplitr; (ipureintro; exact ⟨hst1, hstln1⟩); iframe
    · iintro ⟨%st, %ln, %hinv, Hosz, Hos, Hol, Hsh, Hbs⟩ IH; obtain ⟨hst, hstln⟩ := hinv; wp_step; wp_straight
      by_cases hln0 : ln = 0
      · subst hln0; wp_run; iexists st, 0; isplitr; (ipureintro; exact ⟨hst, hstln⟩); iframe
      · have hidxLt : st + (ln - 1) < fullBs.length := (by omega); have _ : (fullBs.map some)[st + (ln - 1)]? = some (some (fullBs[st + (ln - 1)]'hidxLt)) := (by simp [hidxLt]); wp_straight
        by_cases hsp : u8ToI8 (fullBs[st + (ln - 1)]'hidxLt) = 32 ∨ u8ToI8 (fullBs[st + (ln - 1)]'hidxLt) = 9
        · rcases hsp with hsp | htb <;> (wp_straight; wp_next IH; iexists st, (ln - 1); isplitr; (ipureintro; omega); rw [show ((ln - 1 : Nat) : Int) = (ln : Int) - 1 by omega]; iframe)
        · have ⟨h1, h2⟩ := not_or.mp hsp; wp_run; iexists st, ln; isplitr; (ipureintro; exact ⟨hst, hstln⟩); iframe
    · iintro ⟨%st2, %ln2, %hinv2, Hosz, Hos, Hol, Hsh, Hbs⟩; obtain ⟨hst2, hstln2⟩ := hinv2
      wp_run; iexists st2, ln2; isplitr; (ipureintro; exact ⟨rfl, hst2, hstln2⟩); iapply curlStrBuf_pack ⟨hfl, by omega, hbo, hblo, hbhi, hsz, hbhi63⟩ hopOk (by omega); iframe

end Proofs
end
end Curl.IrisProof.Strparse
