import Libpsl.Proof.Psl.Sep.LoaderVector
import Libpsl.Proof.External.SuffixCompare
import Libpsl.Proof.External.Sort
import Libpsl.Proof.Spec
import SepLogic.BitField

/-!
# `qsort` Callback Soundness, `vector_sort`, `add_punycode_if_needed`, & Owned `psl_free`
(`Libpsl.Proof.Psl.Sep.LoaderSort`)

Proves:
1. Full terminating VCGen proofs for `suffix_compare` and `suffix_compare_array` against
   `StringsContracts ext`, discharging `Libpsl.External.Sort.ComparatorCall` (`Safe` + finite
   `Star` execution preserving all memory blocks and `OSState`).
2. `qsort_entries_fnValid`: verified `FnValid` for `"qsort"` against `SortContracts` on
   `[EntryPtrArr ab cap entries] ++ entries.map (OwnedEntry tags)`, returning a permutation
   `entries'` with `EntryPtrArr ab cap entries'` and `entries'.map (OwnedEntry tags)`.
3. `vector_sort_body`: `BodyValid` for `pslTU_fn_vector_sort` on `OwnedVec`.
4. `add_punycode_if_needed_body`: `BodyValid` for `pslTU_fn_add_punycode_if_needed`, taking
   owned `VecShell` and frame `EntryInitBlk` (supporting reading `suffixp` while mutating `v`).
5. `psl_free_owned_body`: `BodyValid` for `pslTU_fn_psl_free` on `OwnedPartialCtx` (used by
   `psl_load_fp`'s `fail:` and `fail_idna:` cleanup paths).
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Spec C99.Logic C99.Proof Libpsl.Psl Libpsl.External
open Libpsl.External.Sort Libpsl.External.Strings Libpsl.Proof.External
open scoped SepLogic.Stepper

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-! ## 1. Permutation & `WPTerm` Helpers -/

theorem sepList_map_perm {α : Type} {f : α → HProp} {xs ys : List α} {h : PMem}
    (hp : xs.Perm ys) : sepList (xs.map f) h ↔ sepList (ys.map f) h := by
  induction hp generalizing h with
  | nil => exact Iff.rfl
  | cons a _ ih =>
    simp only [List.map_cons, sepList]
    constructor
    · rintro ⟨h1, h2, hd, rfl, ha, hrest⟩
      exact ⟨h1, h2, hd, rfl, ha, (ih (h := h2)).mp hrest⟩
    · rintro ⟨h1, h2, hd, rfl, ha, hrest⟩
      exact ⟨h1, h2, hd, rfl, ha, (ih (h := h2)).mpr hrest⟩
  | swap x y l =>
    simp only [List.map_cons, sepList]
    constructor <;>
    · rintro ⟨h1, h23, hd1, rfl, hx, ⟨h2, h3, hd2, rfl, hy, hl⟩⟩
      have hd13 : PMem.Disj h1 h3 := fun b => by
        rcases hd1 b with h' | h'
        · exact .inl h'
        · rw [PMem.union_none] at h'; exact .inr h'.2
      have hd2_13 : PMem.Disj h2 (PMem.union h1 h3) := fun b => by
        rcases hd2 b with h' | h'
        · exact .inl h'
        · rcases hd1 b with h1n | h23n
          · rw [PMem.union_none]; exact .inr ⟨h1n, h'⟩
          · rw [PMem.union_none] at h23n; exact .inl h23n.1
      have hunion : PMem.union h1 (PMem.union h2 h3) = PMem.union h2 (PMem.union h1 h3) := by
        funext b
        rcases hd1 b with h1n | h23n
        · simp [PMem.union, h1n]
        · rw [PMem.union_none] at h23n
          simp [PMem.union, h23n.1, h23n.2]
      exact ⟨h2, PMem.union h1 h3, hd2_13, hunion, hy, ⟨h1, h3, hd13, rfl, hx, hl⟩⟩
  | trans _ _ ih1 ih2 => exact (ih1 (h := h)).trans (ih2 (h := h))

theorem perm_map_exists {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (hp : ys.Perm (xs.map f)) : ∃ xs' : List α, xs'.Perm xs ∧ ys = xs'.map f := by
  generalize hz : xs.map f = zs at hp
  induction hp generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons _ _ => cases hz
  | cons a _ ih =>
    cases xs with
    | nil => cases hz
    | cons x rest =>
      injection hz with ha hrest
      obtain ⟨rest', hperm, rfl⟩ := ih hrest
      exact ⟨x :: rest', .cons x hperm, by simp [ha]⟩
  | swap a b l =>
    cases xs with
    | nil => cases hz
    | cons x xs1 =>
      cases xs1 with
      | nil => cases hz
      | cons y rest =>
        injection hz with h1 hrest
        injection hrest with h2 h3
        exact ⟨y :: x :: rest, .swap x y rest, by simp [h1, h2, h3]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs2, hp2, rfl⟩ := ih2 hz
    obtain ⟨xs1, hp1, rfl⟩ := ih1 rfl
    exact ⟨xs1, hp1.trans hp2, rfl⟩

private theorem star_cons {α : Type} {R : α → α → Prop} {x y z : α}
    (h1 : R x y) (h2 : Star R y z) : Star R x z := by
  induction h2 with
  | refl => exact Star.tail (.refl x) h1
  | tail _ hstep ih => exact Star.tail ih hstep

theorem wpTerm_safe_and_star {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {s0 : RunState}
    (hw : WPTerm prog cfg ext Q s0) :
    Safe prog cfg ext s0 ∧
    ∃ rv m' os', Star (Step prog cfg ext) s0 (.returned rv m' os') ∧ Q rv m' os' := by
  refine ⟨hw.safe, ?_⟩
  induction hw with
  | returned hq => exact ⟨_, _, _, .refl _, hq⟩
  | step _ hex _ ih =>
    obtain ⟨s1, hst⟩ := hex
    obtain ⟨rv, m', os', hstar, hq⟩ := ih s1 hst
    exact ⟨rv, m', os', star_cons hst hstar, hq⟩

/-! ## 2. VCGen Termination & `ComparatorCall` for `suffix_compare_array` -/

private theorem entryReadable_stack_mono {tags : TypeEnv} {bs : List BlockId} {mClean m : Mem}
    {p : Val} (hslot : VCGen.StackSlotExt bs mClean m)
    (he : Libpsl.Contract.entryReadable tags mClean p) :
    Libpsl.Contract.entryReadable tags m p := by
  obtain ⟨⟨b, blk, rfl, hb, hk, hin, hal⟩, label, len, nl, fl, hflLbl, hflLen, hread, hflNl, hflFl⟩ := he
  have hnotb : b ∉ bs := hslot.not_mem_of_some hb
  have hb' : m.blocks b = some blk := (hslot.agree b hnotb).trans hb
  have hreadEq : ∀ o ty, readVal tags m b o ty = readVal tags mClean b o ty := fun o ty => by
    unfold readVal
    simp only [Mem.readBytes, hb', hb]
  obtain ⟨lb, lo, lblk, rfl, hlb, hlin, hlbytes⟩ := hread
  have hnotlb : lb ∉ bs := hslot.not_mem_of_some hlb
  have hlb' : m.blocks lb = some lblk := (hslot.agree lb hnotlb).trans hlb
  refine ⟨⟨b, blk, rfl, hb', hk, hin, hal⟩, .ptr lb lo, len, nl, fl, ?_, ?_,
    ⟨lb, lo, lblk, rfl, hlb', hlin, hlbytes⟩, ?_, ?_⟩
  · simpa [Libpsl.Contract.field?, hreadEq] using hflLbl
  · simpa [Libpsl.Contract.natField?, Libpsl.Contract.field?, hreadEq] using hflLen
  · simpa [Libpsl.Contract.field?, hreadEq] using hflNl
  · simpa [Libpsl.Contract.field?, hreadEq] using hflFl

private def suffixComparePre (tags : TypeEnv) (m : Mem) (args : List Val) : Prop :=
  ∃ b1 b2 : BlockId, args = [.ptr b1 0, .ptr b2 0] ∧
    Libpsl.Contract.entryReadable tags m (.ptr b1 0) ∧
    Libpsl.Contract.entryReadable tags m (.ptr b2 0)

private def suffixCompareRet (_ : List Val) (rv : Val) : Prop :=
  ∃ r : BitVec 32, rv = .int .i32 r

/-- Typed `strncmp` `CallSpec` for `suffix_compare` (recording `∃ r : BitVec 32, rv = .int .i32 r`). -/
private def suffixCompareStrncmpTypedSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "strncmp" = none) (hc : StringsContracts ext) :
    VCGen.CallSpec prog cfg ext := by
  let base := suffixCompareStrncmpCallSpec (prog := prog) (cfg := cfg) hnfn hc
  refine {
    sym := "strncmp"
    paramTys := base.paramTys
    retTy := base.retTy
    variadic := false
    pre := base.pre
    post := fun m os _ rv m' os' => os' = os ∧ VCGen.MemUnchanged m m' ∧ ∃ r : BitVec 32, rv = .int .i32 r
    pre_mono := base.pre_mono
    post_stack := fun _ _ _ _ _ _ _ hpost => by
      obtain ⟨hnext', hstack'⟩ := VCGen.MemUnchanged.post_stack hpost.2.1
      exact ⟨hnext', fun b _ blk hblk hk => hstack' b blk hblk hk,
        fun b blk hblk hk => ⟨blk, hstack' b blk hblk hk, hk⟩⟩
    post_drop := fun _ hnext habs hagree _ _ _ hpost =>
      ⟨hpost.1, VCGen.MemUnchanged.post_drop hnext habs hagree hpost.2.1, hpost.2.2⟩
    sound := ?_
    sound_safe := ?_ }
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals = some args :=
      (VCGen.Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨b1, b2, o1, o2, n, expected, rfl, hread⟩
    let ret : Val := .int .i32 expected.toBitVec
    have hstep : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m os :=
      .strncmp b1 b2 o1 o2 n expected expected m os hread rfl
    have hok : ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os (.ok ret m os) :=
      (hc.strncmp _ _ _ _).mpr (by simpa [StringOutcome] using hstep)
    have hno : ¬ ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os .ub := fun hub =>
      ((hc.strncmp _ _ _ _).mp hub) ⟨ret, m, os, hstep⟩
    apply WPTerm.of_call_ext hd hnfn hsig hco' ⟨ret, m, os, hok⟩ hno
    intro rv m' os' hout
    have hst : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os rv m' os' := by
      simpa [StringOutcome] using (hc.strncmp _ _ _ _).mp hout
    generalize hnm : "strncmp" = nm at hst
    cases hst with
    | strncmp _ _ _ _ _ _ res _ _ _ _ =>
      exact hcont _ m os ⟨rfl, VCGen.MemUnchanged.refl m, res.toBitVec, rfl⟩
    | _ => simp at hnm
  · intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd hsig hptys hco hpre hcont
    have hco' : coerceCallArgs m ptys false argVals = some args :=
      (VCGen.Refines.coerceCallArgs_of_dispatchParameters hptys).trans hco
    rcases hpre with ⟨b1, b2, o1, o2, n, expected, rfl, hread⟩
    let ret : Val := .int .i32 expected.toBitVec
    have hstep : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m os :=
      .strncmp b1 b2 o1 o2 n expected expected m os hread rfl
    have hno : ¬ ext "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os .ub := fun hub =>
      ((hc.strncmp _ _ _ _).mp hub) ⟨ret, m, os, hstep⟩
    apply VCGen.SafeUntil.of_call_ext hd hnfn hsig hco' hno
    intro rv m' os' hout
    have hst : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os rv m' os' := by
      simpa [StringOutcome] using (hc.strncmp _ _ _ _).mp hout
    generalize hnm : "strncmp" = nm at hst
    cases hst with
    | strncmp _ _ _ _ _ _ res _ _ _ _ =>
      exact hcont _ m os ⟨rfl, VCGen.MemUnchanged.refl m, res.toBitVec, rfl⟩
    | _ => simp at hnm

private theorem canon_u16_eq {v : Val} (h : Canon (.int .u16) v) :
    ∃ bv : BitVec 16, v = .int .u16 bv := by
  unfold Canon at h
  rcases v with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _
  · cases h
  · cases h
  · cases h; exact ⟨bv, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases h

private theorem canon_u8_eq {v : Val} (h : Canon (.int .u8) v) :
    ∃ bv : BitVec 8, v = .int .u8 bv := by
  unfold Canon at h
  rcases v with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _
  · cases h
  · cases h
  · cases h; exact ⟨bv, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases h

set_option maxHeartbeats 1500000 in
private theorem suffix_compare_vcFn {prog : Prog} {ext : ExtHandler}
    (hnfn : prog.fns "strncmp" = none)
    (hprotoStrncmp : prog.fnProtos "strncmp" = some (.int .i32, [strP, strP, sizeT], false))
    (henumStrncmp : enumConst? prog.tags "strncmp" = none)
    (hunbound : (prog.fnStatics "suffix_compare" ++ prog.globalEnv).lookup "strncmp" = none)
    (hc : StringsContracts ext) :
    VCGen.vcFn prog strictC17
      (VCGen.SpecEnv.insert (suffixCompareStrncmpTypedSpec hnfn hc) (VCGen.SpecEnv.empty prog strictC17 ext))
      pslTU_fn_suffix_compare
      (VCGen.annotateCStmt {} pslTU_fn_suffix_compare.body)
      (fun m _ args => suffixComparePre prog.tags m args)
      (fun m os args rv m' os' => os' = os ∧ VCGen.MemUnchanged m m' ∧ suffixCompareRet args rv) := by
  intro m os args hvt hlen hpre
  obtain ⟨b1, b2, rfl, he1, he2⟩ := hpre
  obtain ⟨⟨_, blk1, h1eq, hb1, _, _, _⟩, lab1, len1, nl1, _, hflLab1, hflLen1, hrd1, hflNl1, _⟩ := he1
  injection h1eq with hb1eq; subst hb1eq
  obtain ⟨⟨_, blk2, h2eq, hb2, _, _, _⟩, lab2, len2, nl2, _, hflLab2, hflLen2, hrd2, hflNl2, _⟩ := he2
  injection h2eq with hb2eq; subst hb2eq
  have hflLbl := entryT_field_label prog.tags
  have hflLen := entryT_field_length prog.tags
  have hflNl := entryT_field_nlabels prog.tags
  have hflLblC : fieldLayout? prog.tags Libpsl.Contract.entryTy "label" = some (128, strP) := hflLbl
  have hflLenC : fieldLayout? prog.tags Libpsl.Contract.entryTy "length" = some (136, .int .u16) := hflLen
  have hflNlC : fieldLayout? prog.tags Libpsl.Contract.entryTy "nlabels" = some (138, .int .u8) := hflNl
  have hrdNl1 : readVal prog.tags m b1 (Int64.ofInt ((138 : Nat) : Int)) (.int .u8) = some nl1 := by
    simpa [Libpsl.Contract.field?, hflNlC, Int64.toInt_zero] using hflNl1
  have hrdNl2 : readVal prog.tags m b2 (Int64.ofInt ((138 : Nat) : Int)) (.int .u8) = some nl2 := by
    simpa [Libpsl.Contract.field?, hflNlC, Int64.toInt_zero] using hflNl2
  have hrdLen1_aux : ∃ bv1 : BitVec 16,
      readVal prog.tags m b1 (Int64.ofInt ((136 : Nat) : Int)) (.int .u16) = some (.int .u16 bv1) ∧ bv1.toNat = len1 := by
    simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflLenC, Int64.toInt_zero,
      Int.zero_add, bind, Option.bind] at hflLen1
    cases h : readVal prog.tags m b1 (Int64.ofInt ((136 : Nat) : Int)) (.int .u16) with
    | none => rw [h] at hflLen1; cases hflLen1
    | some v =>
      rw [h] at hflLen1
      obtain ⟨bv, rfl⟩ := canon_u16_eq (readVal_canon (tags := prog.tags) (ty := .int .u16) (sk := .int .u16) rfl h)
      simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hflLen1
      exact ⟨bv, rfl, hflLen1⟩
  have hrdLen2_aux : ∃ bv2 : BitVec 16,
      readVal prog.tags m b2 (Int64.ofInt ((136 : Nat) : Int)) (.int .u16) = some (.int .u16 bv2) ∧ bv2.toNat = len2 := by
    simp only [Libpsl.Contract.natField?, Libpsl.Contract.field?, hflLenC, Int64.toInt_zero,
      Int.zero_add, bind, Option.bind] at hflLen2
    cases h : readVal prog.tags m b2 (Int64.ofInt ((136 : Nat) : Int)) (.int .u16) with
    | none => rw [h] at hflLen2; cases hflLen2
    | some v =>
      rw [h] at hflLen2
      obtain ⟨bv, rfl⟩ := canon_u16_eq (readVal_canon (tags := prog.tags) (ty := .int .u16) (sk := .int .u16) rfl h)
      simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hflLen2
      exact ⟨bv, rfl, hflLen2⟩
  obtain ⟨bvLen1, hrdLen1, hbvLen1⟩ := hrdLen1_aux
  obtain ⟨bvLen2, hrdLen2, hbvLen2⟩ := hrdLen2_aux
  obtain ⟨x1, rfl⟩ := canon_u8_eq (readVal_canon (tags := prog.tags) (ty := .int .u8) (sk := .int .u8) rfl hrdNl1)
  obtain ⟨x2, rfl⟩ := canon_u8_eq (readVal_canon (tags := prog.tags) (ty := .int .u8) (sk := .int .u8) rfl hrdNl2)
  obtain ⟨lb1, lo1, lblk1, rfl, hlb1, hlin1, hlby1⟩ := hrd1
  obtain ⟨lb2, lo2, lblk2, rfl, hlb2, hlin2, hlby2⟩ := hrd2
  have hrdLab1 : readVal prog.tags m b1 (Int64.ofInt ((128 : Nat) : Int)) strP = some (.ptr lb1 lo1) := by
    simpa [Libpsl.Contract.field?, hflLblC, Int64.toInt_zero] using hflLab1
  have hrdLab2 : readVal prog.tags m b2 (Int64.ofInt ((128 : Nat) : Int)) strP = some (.ptr lb2 lo2) := by
    simpa [Libpsl.Contract.field?, hflLblC, Int64.toInt_zero] using hflLab2
  have hflLbl' : fieldLayout? prog.tags entryT.const_ "label" = some (128, strP) := hflLbl
  have hflLen' : fieldLayout? prog.tags entryT.const_ "length" = some (136, .int .u16) := hflLen
  have hflNl' : fieldLayout? prog.tags entryT.const_ "nlabels" = some (138, .int .u8) := hflNl
  let cs := suffixCompareStrncmpTypedSpec (cfg := strictC17) hnfn hc
  have hcs_sym : cs.sym = "strncmp" := rfl
  have hcs_ptys : cs.paramTys = [strP, strP, .int .u64] := rfl
  have hcs_ret : cs.retTy = .int .i32 := rfl
  have hcs_var : cs.variadic = false := rfl
  have hcs_pre : cs.pre = fun m _ args => strncmpPre args m := rfl
  have hcs_post : cs.post = fun m os _ rv m' os' =>
      os' = os ∧ VCGen.MemUnchanged m m' ∧ ∃ r : BitVec 32, rv = .int .i32 r := rfl
  have hcs_lk : (VCGen.SpecEnv.insert cs (VCGen.SpecEnv.empty prog strictC17 ext)) "strncmp" =
      some cs := by
    simp [VCGen.SpecEnv.insert, hcs_sym]
  dsimp only [pslTU_fn_suffix_compare, VCGen.annotateCStmt, VCGen.annotateCStmtAux,
    VCGen.annotateCStmtListAux, VCGen.fnEntryState, VCGen.fnEntryPost, List.length_cons,
    List.length_nil, List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map, List.contains, List.elem]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change VCGen.vcStmtGen true prog strictC17
    (VCGen.SpecEnv.insert cs (VCGen.SpecEnv.empty prog strictC17 ext)).toContracts _ _ _ _ _
  iterate 12 vc_unfold
  refine ⟨by simp only [sizeofTy, sizeofAux, IntKind.bytes, ptrDiffLimit]; decide,
    by simp only [alignofTy, alignofAux, IntKind.align]; decide, ?_⟩
  -- `n = s2->nlabels - s1->nlabels`
  simp only [hflNl', hflLen', Int64.toInt_zero, Int.zero_add, hrdNl1, hrdNl2,
    hrdLen1, hrdLen2, CTy.unqual, CTy.decay]
  iterate 4 vc_unfold
  refine ⟨⟨blk2, hb2⟩, ⟨blk1, hb1⟩, ?_⟩
  have hx1_toInt : (BitVec.ofInt 32 (x1.toNat : Int)).toInt = (x1.toNat : Int) := by
    have h := x1.isLt; exact ofInt32_toInt_of_range (by omega)
  have hx2_toInt : (BitVec.ofInt 32 (x2.toNat : Int)).toInt = (x2.toNat : Int) := by
    have h := x2.isLt; exact ofInt32_toInt_of_range (by omega)
  have hbl1_toInt : (BitVec.ofInt 32 (bvLen1.toNat : Int)).toInt = (bvLen1.toNat : Int) := by
    have h := bvLen1.isLt; exact ofInt32_toInt_of_range (by omega)
  have hbl2_toInt : (BitVec.ofInt 32 (bvLen2.toNat : Int)).toInt = (bvLen2.toNat : Int) := by
    have h := bvLen2.isLt; exact ofInt32_toInt_of_range (by omega)
  have hvcSubU8 : ∀ K,
      VCGen.vcBinary strictC17 prog.tags m .sub (.int .u8 x2) (.int .u8) (.int .u8 x1) (.int .u8) K ↔
      (IntKind.i32.inRange ((x2.toNat : Int) - (x1.toNat : Int)) = true ∧
       K (.int .i32 (BitVec.ofInt 32 (x2.toNat : Int) - BitVec.ofInt 32 (x1.toNat : Int))) (.int .i32)) := fun K => by
    change ((true = true → IntKind.i32.inRange ((BitVec.ofInt 32 (x2.toNat : Int)).toInt -
      (BitVec.ofInt 32 (x1.toNat : Int)).toInt) = true) ∧
      K (.int .i32 (BitVec.ofInt 32 (x2.toNat : Int) - BitVec.ofInt 32 (x1.toNat : Int))) (.int .i32)) ↔ _
    rw [hx1_toInt, hx2_toInt]; simp
  have hvcSubU16 : ∀ K,
      VCGen.vcBinary strictC17 prog.tags m .sub (.int .u16 bvLen1) (.int .u16) (.int .u16 bvLen2) (.int .u16) K ↔
      (IntKind.i32.inRange ((bvLen1.toNat : Int) - (bvLen2.toNat : Int)) = true ∧
       K (.int .i32 (BitVec.ofInt 32 (bvLen1.toNat : Int) - BitVec.ofInt 32 (bvLen2.toNat : Int))) (.int .i32)) := fun K => by
    change ((true = true → IntKind.i32.inRange ((BitVec.ofInt 32 (bvLen1.toNat : Int)).toInt -
      (BitVec.ofInt 32 (bvLen2.toNat : Int)).toInt) = true) ∧
      K (.int .i32 (BitVec.ofInt 32 (bvLen1.toNat : Int) - BitVec.ofInt 32 (bvLen2.toNat : Int))) (.int .i32)) ↔ _
    rw [hbl1_toInt, hbl2_toInt]; simp
  rw [hvcSubU8]
  have hdiffNl : IntKind.i32.inRange ((x2.toNat : Int) - (x1.toNat : Int)) = true := by
    have h1 := x1.isLt; have h2 := x2.isLt
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]; omega
  refine ⟨hdiffNl, ?_⟩
  simp only [VCGen.vcCast, VCGen.vcPureCast?, VCGen.ValScalarTyped, VCGen.vcBindVal, VCGen.vcBranch,
    VCGen.vcTruthy, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.bits, ofIntCast]
  refine ⟨⟨_, rfl⟩, fun bvNl _ => ⟨fun _ => ⟨by simp, VCGen.MemUnchanged.refl m, _, rfl⟩, fun _ => ?_⟩⟩
  refine ⟨⟨blk1, hb1⟩, ⟨blk2, hb2⟩, ?_⟩
  rw [hvcSubU16]
  have hdiffLen : IntKind.i32.inRange ((bvLen1.toNat : Int) - (bvLen2.toNat : Int)) = true := by
    have h1 := bvLen1.isLt; have h2 := bvLen2.isLt
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]; omega
  refine ⟨hdiffLen, ?_⟩
  refine ⟨⟨_, rfl⟩, fun bvL hbvL => ⟨fun _ => ⟨by simp, VCGen.MemUnchanged.refl m, _, rfl⟩, fun hlenZero => ?_⟩⟩
  -- `s1->length == s2->length`: call `strncmp(s1->label ? s1->label : ..., ...)`
  have hlenEq : len1 = len2 := by
    have h1 := bvLen1.isLt; have h2 := bvLen2.isLt
    have hbv0 : bvL = 0 := Classical.byContradiction hlenZero
    have hdiff0 := hbvL.symm.trans hbv0
    simp only [VCGen.valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.ofInt_toInt] at hdiff0
    have hnat := congrArg BitVec.toNat hdiff0
    have hz0 : (0 : BitVec 32).toNat = 0 := rfl
    simp only [BitVec.toNat_sub, BitVec.ofInt_natCast, BitVec.toNat_ofNat, hz0,
      Nat.reducePow] at hnat
    omega
  simp only [hunbound, henumStrncmp, hprotoStrncmp, hcs_lk, Option.map_some,
    hcs_sym, hcs_ptys, hcs_ret, hcs_var, hcs_pre, hcs_post,
    hflLbl', Int64.toInt_zero, Int.zero_add, hrdLab1, hrdLab2]
  iterate 6 vc_unfold
  refine ⟨⟨blk1, hb1⟩, ⟨⟨⟨blk1, hb1⟩, ⟨blk2, hb2⟩,
    ⟨⟨⟨blk2, hb2⟩, ?_⟩, fun h => absurd trivial h⟩⟩, fun h => absurd trivial h⟩⟩
  simp only [hflLen', Int64.toInt_zero, Int.zero_add, hrdLen1, CTy.unqual, CTy.decay]
  refine ⟨trivial, ⟨blk1, hb1⟩, ?_, fun rv m' os' ⟨hos', hmem', r, hr⟩ => ?_⟩
  · simp only [ofIntCast, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have h64 : (BitVec.ofInt 64 (bvLen1.toNat : Int)).toNat = len1 := by
      have h1 := bvLen1.isLt
      rw [BitVec.toNat_ofInt]; simp only [Nat.reducePow]; omega
    exact strncmpPre_of_readable (BitVec.ofInt 64 (bvLen1.toNat : Int))
      (readable_mono ⟨lb1, lo1, lblk1, rfl, hlb1, hlin1, hlby1⟩ (by omega))
      (readable_mono ⟨lb2, lo2, lblk2, rfl, hlb2, hlin2, hlby2⟩ (by omega))
  · subst hr
    exact ⟨hos', hmem', _, rfl⟩

/-- Packaged `CallSpec` for `suffix_compare` (using `Libpsl.Proof.mkPureSpec`). -/
private def suffixCompareCallSpec {prog : Prog} {ext : ExtHandler}
    (hfnCmp : prog.fns "suffix_compare" = some pslTU_fn_suffix_compare)
    (hnfnStrncmp : prog.fns "strncmp" = none)
    (hprotoStrncmp : prog.fnProtos "strncmp" = some (.int .i32, [strP, strP, sizeT], false))
    (henumStrncmp : enumConst? prog.tags "strncmp" = none)
    (hunbound : (prog.fnStatics "suffix_compare" ++ prog.globalEnv).lookup "strncmp" = none)
    (hc : StringsContracts ext) :
    VCGen.CallSpec prog strictC17 ext :=
  Libpsl.Proof.mkPureSpec pslTU_fn_suffix_compare
    (VCGen.annotateCStmt {} pslTU_fn_suffix_compare.body)
    (suffixComparePre prog.tags) suffixCompareRet hfnCmp
    (VCGen.erase_annotateCStmt {} _)
    (fun p hp => by simp only [pslTU_fn_suffix_compare, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> rfl)
    rfl
    (fun _ _ _ _ hslot ⟨b1, b2, hargs, he1, he2⟩ =>
      ⟨b1, b2, hargs, entryReadable_stack_mono hslot he1, entryReadable_stack_mono hslot he2⟩)
    (suffix_compare_vcFn hnfnStrncmp hprotoStrncmp henumStrncmp hunbound hc)

private def suffixCompareArrayPre (tags : TypeEnv) (m : Mem) (args : List Val) : Prop :=
  ∃ b1 b2 eb1 eb2 : BlockId, ∃ o1 o2 : Int64,
    args = [.ptr b1 o1, .ptr b2 o2] ∧
    readVal tags m b1 o1 (.const_ (.ptr entryT)) = some (.ptr eb1 0) ∧
    readVal tags m b2 o2 (.const_ (.ptr entryT)) = some (.ptr eb2 0) ∧
    Libpsl.Contract.entryReadable tags m (.ptr eb1 0) ∧
    Libpsl.Contract.entryReadable tags m (.ptr eb2 0)

set_option maxHeartbeats 1500000 in
private theorem suffix_compare_array_vcFn {prog : Prog} {ext : ExtHandler}
    (hfnCmp : prog.fns "suffix_compare" = some pslTU_fn_suffix_compare)
    (hprotoCmp : prog.fnProtos "suffix_compare" =
      some (.int .i32, [.ptr (.const_ entryT), .ptr (.const_ entryT)], false))
    (henumCmp : enumConst? prog.tags "suffix_compare" = none)
    (hunboundCmp : (prog.fnStatics "suffix_compare_array" ++ prog.globalEnv).lookup "suffix_compare" = none)
    (hnfnStrncmp : prog.fns "strncmp" = none)
    (hprotoStrncmp : prog.fnProtos "strncmp" = some (.int .i32, [strP, strP, sizeT], false))
    (henumStrncmp : enumConst? prog.tags "strncmp" = none)
    (hunboundStrncmp : (prog.fnStatics "suffix_compare" ++ prog.globalEnv).lookup "strncmp" = none)
    (hc : StringsContracts ext) :
    VCGen.vcFn prog strictC17
      (VCGen.SpecEnv.insert
        (suffixCompareCallSpec hfnCmp hnfnStrncmp hprotoStrncmp henumStrncmp hunboundStrncmp hc)
        (VCGen.SpecEnv.empty prog strictC17 ext))
      pslTU_fn_suffix_compare_array
      (VCGen.annotateCStmt {} pslTU_fn_suffix_compare_array.body)
      (fun m _ args => suffixCompareArrayPre prog.tags m args)
      (fun m os args rv m' os' => os' = os ∧ VCGen.MemUnchanged m m' ∧ suffixCompareRet args rv) := by
  intro m os args hvt hlen hpre
  obtain ⟨b1, b2, eb1, eb2, o1, o2, rfl, hrd1, hrd2, he1, he2⟩ := hpre
  let cs := suffixCompareCallSpec hfnCmp hnfnStrncmp hprotoStrncmp henumStrncmp hunboundStrncmp hc
  have hcs_sym : cs.sym = "suffix_compare" := rfl
  have hcs_ptys : cs.paramTys = [.ptr (.const_ entryT), .ptr (.const_ entryT)] := rfl
  have hcs_ret : cs.retTy = .int .i32 := rfl
  have hcs_var : cs.variadic = false := rfl
  have hcs_pre : cs.pre = fun m _ args => suffixComparePre prog.tags m args := rfl
  have hcs_post : cs.post = fun m os args rv m' os' =>
      os' = os ∧ VCGen.MemUnchanged m m' ∧ suffixCompareRet args rv := rfl
  have hcs_lk : (VCGen.SpecEnv.insert cs (VCGen.SpecEnv.empty prog strictC17 ext)) "suffix_compare" =
      some cs := by
    simp [VCGen.SpecEnv.insert, hcs_sym]
  dsimp only [pslTU_fn_suffix_compare_array, VCGen.annotateCStmt, VCGen.annotateCStmtAux,
    VCGen.annotateCStmtListAux, VCGen.fnEntryState, VCGen.fnEntryPost, List.length_cons,
    List.length_nil, List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map]
  change VCGen.vcStmtGen true prog strictC17
    (VCGen.SpecEnv.insert cs (VCGen.SpecEnv.empty prog strictC17 ext)).toContracts _ _ _ _ _
  have hblk1 : ∃ blk, m.blocks b1 = some blk := by
    cases h : m.blocks b1 with
    | none => simp [readVal, CTy.unqual, h] at hrd1
    | some blk => exact ⟨blk, rfl⟩
  have hblk2 : ∃ blk, m.blocks b2 = some blk := by
    cases h : m.blocks b2 with
    | none => simp [readVal, CTy.unqual, h] at hrd2
    | some blk => exact ⟨blk, rfl⟩
  iterate 4 vc_unfold
  simp only [hunboundCmp, hprotoCmp, henumCmp, hcs_lk, Option.map_some,
    hcs_sym, hcs_ptys, hcs_ret, hcs_var, hcs_pre, hcs_post, hrd1, hrd2]
  iterate 4 vc_unfold
  refine ⟨hblk1, hblk2, ⟨eb1, eb2, rfl, he1, he2⟩, fun rv m' os' ⟨hos', hmem', r, hr⟩ => ?_⟩
  subst hr
  simp only [VCGen.vcCast, VCGen.vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  exact ⟨hos', hmem', _, rfl⟩

/-- Linking hypotheses needed to execute the `qsort` callback `suffix_compare_array`. -/
structure SortLinked (prog : Prog) : Prop where
  fn_suffix_compare : prog.fns "suffix_compare" = some pslTU_fn_suffix_compare
  fn_suffix_compare_array : prog.fns "suffix_compare_array" = some pslTU_fn_suffix_compare_array
  proto_suffix_compare : prog.fnProtos "suffix_compare" =
    some (.int .i32, [.ptr (.const_ entryT), .ptr (.const_ entryT)], false)
  proto_suffix_compare_array : prog.fnProtos "suffix_compare_array" =
    some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void)], false)
  fn_strncmp_none : prog.fns "strncmp" = none
  proto_strncmp : prog.fnProtos "strncmp" = some (.int .i32, [strP, strP, sizeT], false)
  enum_suffix_compare : enumConst? prog.tags "suffix_compare" = none
  enum_strncmp : enumConst? prog.tags "strncmp" = none
  unbound_cmp : (prog.fnStatics "suffix_compare_array" ++ prog.globalEnv).lookup "suffix_compare" = none
  unbound_strncmp : (prog.fnStatics "suffix_compare" ++ prog.globalEnv).lookup "strncmp" = none

/-- Discharge `ComparatorCall` for `suffix_compare_array` on any two slots `i, j` of `a`
holding pointers to `entryReadable` blocks in `m`. -/
theorem suffixCompareArray_comparatorCall {prog : Prog} {ext : ExtHandler}
    (hL : SortLinked prog) (hc : StringsContracts ext)
    {a : Region} {m : Mem} {os : OSState} {i j : Nat}
    (hi : i < a.count) (hj : j < a.count)
    {eb1 eb2 : BlockId}
    (hrd1 : readVal prog.tags m a.block (Int64.ofNat (a.offset + i * a.width)) (.ptr entryT) =
      some (.ptr eb1 0))
    (hrd2 : readVal prog.tags m a.block (Int64.ofNat (a.offset + j * a.width)) (.ptr entryT) =
      some (.ptr eb2 0))
    (he1 : Libpsl.Contract.entryReadable prog.tags m (.ptr eb1 0))
    (he2 : Libpsl.Contract.entryReadable prog.tags m (.ptr eb2 0)) :
    ComparatorCall prog strictC17 ext prog.globalEnv a "suffix_compare_array" m os i j := by
  have hcs : ∃ s0, callState prog prog.globalEnv m os "suffix_compare_array"
      [a.entryPtr i, a.entryPtr j] = some s0 := by
    unfold callState
    rw [hL.proto_suffix_compare_array]
    simp [Region.entryPtr]
  obtain ⟨s0, hs0⟩ := hcs
  have hvc := suffix_compare_array_vcFn hL.fn_suffix_compare hL.proto_suffix_compare
    hL.enum_suffix_compare hL.unbound_cmp hL.fn_strncmp_none hL.proto_strncmp
    hL.enum_strncmp hL.unbound_strncmp hc
  have hwp : WPTerm prog strictC17 ext
      (fun rv m' os' => os' = os ∧ VCGen.MemUnchanged m m' ∧
        suffixCompareRet [a.entryPtr i, a.entryPtr j] rv) s0 := by
    refine VCGen.Call.WPTerm.callState_of_vcFn hL.fn_suffix_compare_array
      hL.proto_suffix_compare_array rfl (VCGen.erase_annotateCStmt {} _)
      (fun p hp => by simp only [pslTU_fn_suffix_compare_array, List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl <;> rfl)
      (.inr ⟨rfl, fun _ _ _ _ _ _ hp => by obtain ⟨r, rfl⟩ := hp.2.2; exact ⟨r, rfl⟩⟩)
      (fun _ _ _ _ _ _ _ hle hblks hp =>
        ⟨hp.1, ⟨Nat.le_trans hp.2.1.1 hle, fun b => (hblks b).trans (hp.2.1.2 b)⟩, hp.2.2⟩)
      hvc rfl
      (fun pv hpv => by
        simp only [pslTU_fn_suffix_compare_array, List.zip, List.zipWith, List.mem_cons,
          List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl <;> exact .inr ⟨_, _, rfl⟩)
      ⟨a.block, a.block, eb1, eb2, Int64.ofNat (a.offset + i * a.width),
        Int64.ofNat (a.offset + j * a.width), rfl,
        by simpa [readVal, CTy.unqual] using hrd1,
        by simpa [readVal, CTy.unqual] using hrd2, he1, he2⟩
      hs0
  obtain ⟨hsafe, rv, m', os', hstar, hos', hmem', r, rfl⟩ := wpTerm_safe_and_star hwp
  exact ⟨hi, hj, pslTU_fn_suffix_compare_array, s0, r, m', os',
    hL.fn_suffix_compare_array, hL.proto_suffix_compare_array, rfl, rfl, rfl,
    hs0, hsafe, hstar, hos', hmem'.2⟩

/-! ## 3. Verified `FnValid` for `qsort` on Owned `psl_entry_t *` Arrays -/

structure QsortEntriesG where
  ab : BlockId
  cap : Nat
  entries : List BlockId

/-- The `__compar_fn_t` typedef used in `qsort`'s prototype (`Libc.lean`). -/
abbrev comparFnT : CTy := .typedef "__compar_fn_t" cmpT

/-- `qsort(v->entry, v->cur, sizeof(psl_entry_t *), suffix_compare_array)` on an owned
`EntryPtrArr` + its `OwnedEntry` blocks: returns a permutation `entries'` preserving
ownership of all entries. -/
def qsortEntriesSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr .void, sizeT, sizeT, comparFnT]
  retTy := .void
  ghost := QsortEntriesG
  pre := fun g args h =>
    args = [.ptr g.ab 0, .int .u64 (BitVec.ofNat 64 g.entries.length),
      .int .u64 (BitVec.ofNat 64 8), .fnPtr "suffix_compare_array"] ∧
    ValidCap g.cap ∧
    sepList ([EntryPtrArr g.ab g.cap g.entries] ++ g.entries.map (OwnedEntry tags)) h
  ro := fun _ _ _ => True
  post := fun g _ _ h =>
    ∃ entries' : List BlockId, entries'.Perm g.entries ∧
      sepList ([EntryPtrArr g.ab g.cap entries'] ++ entries'.map (OwnedEntry tags)) h

private theorem int64_ofNat_eq_ofInt (k : Nat) : Int64.ofNat k = Int64.ofInt (k : Int) := by
  apply Int64.toBitVec_inj.mp
  simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast]

private theorem int64_ofNat_toInt {k : Nat} (hk : k < 2 ^ 63) : (Int64.ofNat k).toInt = (k : Int) := by
  rw [int64_ofNat_eq_ofInt, Int64.toInt_ofInt]
  have hs : (Int64.size : Int) = 2 ^ 64 := rfl
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem entries_mapM_encodePtr {m : Mem} {ab : BlockId} {cap : Nat}
    {entries : List BlockId} {blk : Block}
    (hm : m.blocks ab = some blk) (hab : EntryPtrArrBlk cap entries blk) :
    let a : Region := ⟨ab, 0, entries.length, 8⟩
    entries? a m = some (entries.map (fun b => Mem.encodePtr b 0)) ∧
    InitializedEntries (entries.map (fun b => Mem.encodePtr b 0)) := by
  intro a
  have hlenLe := hab.lenLe
  have hsz := hab.size
  have hslot : ∀ (i : Nat) (hi : i < entries.length),
      entryBytes? a m i = some (Mem.encodePtr (entries[i]'hi) 0) := by
    intro i hi
    simp only [entryBytes?, a, hi, ↓reduceIte, Nat.zero_add]
    have hto : (Int64.ofNat (i * 8)).toInt = (i * 8 : Nat) := by
      have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
      exact int64_ofNat_toInt (by omega)
    have htoNat : (Int64.ofNat (i * 8)).toInt.toNat = i * 8 := by rw [hto]; exact Int.toNat_natCast _
    have hin : Mem.inBounds blk (Int64.ofNat (i * 8)) 8 = true := by
      rw [inBounds_iff, hto]; omega
    rw [readBytes_of_bounds hm hin]
    congr 1
    apply List.ext_getElem
    · simp [Mem.encodePtr]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, htoNat]
      have hk8 : k < 8 := by simpa [Mem.encodePtr] using hk2
      exact hab.slotBytes i hi k hk8
  have hmapM : ∀ (xs : List Nat) (hxs : ∀ i ∈ xs, i < entries.length),
      xs.mapM (entryBytes? a m) =
        some (xs.pmap (fun i hi => Mem.encodePtr (entries[i]'hi) 0) hxs) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hx : x < entries.length := hxs x (.head _)
      have hrest : ∀ i ∈ rest, i < entries.length := fun i hi => hxs i (.tail _ hi)
      simp only [List.mapM_cons, hslot x hx, ih hrest, bind, Option.bind, pure, Pure.pure,
        List.pmap]
  constructor
  · unfold entries?
    have hr := hmapM (List.range entries.length) (fun i hi => List.mem_range.mp hi)
    change (List.range entries.length).mapM (entryBytes? a m) = _
    rw [hr]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  · intro chunk hchunk byte hbyte
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hchunk
    simp only [Mem.encodePtr, List.mem_map, List.mem_range] at hbyte
    obtain ⟨k, hk, rfl⟩ := hbyte
    simp [hk]

private theorem entryPtrArrBlk_of_entries_after {m : Mem} {ab : BlockId} {cap : Nat}
    {entries' : List BlockId} {blk : Block}
    (hm : m.blocks ab = some blk) (hsz : blk.size = cap * 8) (hal : blk.baseAddr.toNat % 8 = 0)
    (hlenLe : entries'.length ≤ cap)
    (hent : entries? ⟨ab, 0, entries'.length, 8⟩ m = some (entries'.map (fun b => Mem.encodePtr b 0))) :
    EntryPtrArrBlk cap entries' blk := by
  refine ⟨hsz, hal, hlenLe, ?_⟩
  intro i hi k hk
  -- Extract `entryBytes? ⟨ab, 0, entries'.length, 8⟩ m i = some (Mem.encodePtr entries'[i] 0)`
  have hmapM_get : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
      xs.mapM f = some ys →
      ∃ hlen : xs.length = ys.length, ∀ idx (hidx : idx < xs.length),
        f (xs[idx]'hidx) = some (ys[idx]'(hlen ▸ hidx)) := by
    intro α β f xs ys h
    induction xs generalizing ys with
    | nil => cases h; exact ⟨rfl, fun _ hidx => by cases hidx⟩
    | cons x rest ih =>
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases hfx : f x with
      | none => rw [hfx] at h; cases h
      | some y =>
        rw [hfx] at h
        cases hfr : rest.mapM f with
        | none => rw [hfr] at h; cases h
        | some ys' =>
          rw [hfr] at h; cases h
          obtain ⟨hlen, hget⟩ := ih hfr
          refine ⟨by simp [hlen], fun idx hidx => ?_⟩
          cases idx with
          | zero => exact hfx
          | succ idx' => exact hget idx' (by simp at hidx; omega)
  obtain ⟨_, hget⟩ := hmapM_get hent
  have hslotI := hget i (by simp [hi])
  simp only [List.getElem_range, List.getElem_map] at hslotI
  simp only [entryBytes?, hi, ↓reduceIte, Nat.zero_add] at hslotI
  have hto : (Int64.ofNat (i * 8)).toInt = (i * 8 : Nat) := by
    have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
    exact int64_ofNat_toInt (by omega)
  have htoNat : (Int64.ofNat (i * 8)).toInt.toNat = i * 8 := by rw [hto]; exact Int.toNat_natCast _
  have hin : Mem.inBounds blk (Int64.ofNat (i * 8)) 8 = true := by
    rw [inBounds_iff, hto]; omega
  rw [readBytes_of_bounds hm hin, Option.some.injEq] at hslotI
  have hk_eq := congrArg (fun l => l[k]?) hslotI
  simp only [List.getElem?_map, List.getElem?_range, hk, htoNat, Option.map_some] at hk_eq
  rw [List.getElem?_eq_getElem (by simp [Mem.encodePtr]; omega)] at hk_eq
  exact Option.some.inj hk_eq

/-- `FnValid` for `qsort` on an owned `EntryPtrArr` + `OwnedEntry` list, parameterized by
`hok`/`hub` so it works on both full `ext` and `restrictExtErrnoGlobal ext syms eBlk`. -/
theorem qsort_entries_fnValid {prog : Prog} {ext extReal : ExtHandler} {G : PMem}
    (hL : SortLinked prog)
    (hnfn : prog.fns "qsort" = none)
    (hStr : StringsContracts extReal)
    (hSort : SortContracts prog strictC17 extReal)
    (hok : ∀ args m os ret m' os', ext "qsort" args m os (.ok ret m' os') →
      extReal "qsort" args m os (.ok ret m' os'))
    (hub : ∀ args m os, ext "qsort" args m os .ub →
      extReal "qsort" args m os .ub) (n : Nat) :
    FnValid prog strictC17 ext G n "qsort" (qsortEntriesSpec prog.tags) := by
  intro j _ s fnTy argVals fs ctx env blks m os k args g h F hd hsig hco hpre _ hH _ hk
  obtain ⟨rfl, hcap, hl⟩ := hpre
  obtain ⟨hArr, hEnts, hdAE, rfl, hArr', hEnts'⟩ := sepList_append_iff.mp hl
  have hArr'' : EntryPtrArr g.ab g.cap g.entries hArr := by simpa [sepList, sep_emp_right] using hArr'
  obtain ⟨ablk, rfl, hakind, haperm, hablk⟩ := hArr''
  have hcapMax := hcap.le_max
  have hlenLe := hablk.lenLe
  have hmb : m.blocks g.ab = some ablk :=
    hH.2 g.ab ablk (.inl (PMem.union_some.mpr (.inl (PMem.single_self _ _))))
  let a : Region := ⟨g.ab, 0, g.entries.length, 8⟩
  obtain ⟨hEntries, hInit⟩ := entries_mapM_encodePtr hmb hablk
  have hValid : ValidRegion a m := by
    refine ⟨by simp [a], by simp [a, ptrDiffLimit_val], ?_, ablk, hmb, haperm, ?_, ?_, _, hEntries, hInit⟩
    · simp only [Region.bytes, a, ptrDiffLimit_val]; omega
    · rw [inBounds_iff]; simp only [a, Region.bytes, hablk.size]
      have h0 : (Int64.ofNat 0).toInt = 0 := by decide
      rw [h0]; omega
    · rw [hEntries]; rfl
  -- Prove `ComparatorSafeOnArray` for `suffix_compare_array` on all permutations of `entries`
  have hCompSafe : ComparatorSafeOnArray prog strictC17 extReal prog.globalEnv a
      "suffix_compare_array" m os := by
    refine ⟨g.entries.map (fun b => Mem.encodePtr b 0), hEntries, hInit, ?_⟩
    intro current mNow osNow rfl hCur hPerm hFrame i j hi hj
    obtain ⟨entriesNow, hPermNow, rfl⟩ := perm_map_exists hPerm
    have hLenNow : entriesNow.length = g.entries.length := hPermNow.length_eq
    obtain ⟨hOther, before, after, hbBef, hbAft, hszA, _, hpermA, _, hbaA, _⟩ := hFrame
    rw [hmb] at hbBef; cases hbBef
    have hablkNow : EntryPtrArrBlk g.cap entriesNow after :=
      entryPtrArrBlk_of_entries_after hbAft (hszA.trans hablk.size) (hbaA ▸ hablk.align)
        (by omega) (by simpa [a, hLenNow] using hCur)
    have hi' : i < entriesNow.length := by simpa [a, hLenNow] using hi
    have hj' : j < entriesNow.length := by simpa [a, hLenNow] using hj
    have hEntryNow : ∀ (idx : Nat) (hidx : idx < entriesNow.length),
        Libpsl.Contract.entryReadable prog.tags mNow (.ptr (entriesNow[idx]'hidx) 0) := by
      intro idx hidx
      have hmem : entriesNow[idx]'hidx ∈ g.entries :=
        hPermNow.subset (List.getElem_mem hidx)
      obtain ⟨eblk, h2e, ⟨fl, eblk', heq, hek, _, ⟨hob⟩⟩⟩ :=
        sepList_map_mem_block (bOf := id) (fun _ _ ⟨_, blk, heq, _⟩ => ⟨blk, heq⟩) hEnts' hmem
      dsimp only [id] at h2e heq hob
      have hneAb : entriesNow[idx]'hidx ≠ g.ab := by
        intro hEq; rw [hEq] at h2e
        rcases hdAE g.ab with h' | h'
        · simp [PMem.single] at h'
        · rw [h2e] at h'; cases h'
      have h1n : PMem.single g.ab ablk (entriesNow[idx]'hidx) = none := by
        simp [PMem.single, hneAb]
      have hmOrig : m.blocks (entriesNow[idx]'hidx) = some eblk :=
        hH.2 _ eblk (.inl (PMem.union_some.mpr (.inr ⟨h1n, h2e⟩)))
      have hmNowB : mNow.blocks (entriesNow[idx]'hidx) = some eblk :=
        (hOther _ hneAb).trans hmOrig
      have heblkEq : eblk = eblk' := by
        have := PMem.single_self (entriesNow[idx]'hidx) eblk
        rw [heq] at this; rw [PMem.single_self] at this; exact Option.some.inj this.symm
      subst heblkEq
      exact hob.toContractEntryReadable hmNowB hek
    have hrdI : readVal prog.tags mNow a.block (Int64.ofNat (a.offset + i * a.width)) (.ptr entryT) =
        some (.ptr (entriesNow[i]'hi') 0) := by
      have h1 := hablkNow.readVal_slot (tags := prog.tags) hbAft hi'
      simpa [a, int64_ofNat_eq_ofInt, Int.natCast_mul] using h1
    have hrdJ : readVal prog.tags mNow a.block (Int64.ofNat (a.offset + j * a.width)) (.ptr entryT) =
        some (.ptr (entriesNow[j]'hj') 0) := by
      have h1 := hablkNow.readVal_slot (tags := prog.tags) hbAft hj'
      simpa [a, int64_ofNat_eq_ofInt, Int.natCast_mul] using h1
    exact suffixCompareArray_comparatorCall hL hStr hi hj hrdI hrdJ
      (hEntryNow i hi') (hEntryNow j hj')
  have hQPre : qsortPre prog strictC17 extReal prog.globalEnv
      [.ptr g.ab 0, .int .u64 (BitVec.ofNat 64 g.entries.length),
       .int .u64 (BitVec.ofNat 64 8), .fnPtr "suffix_compare_array"] m os :=
    ⟨a, "suffix_compare_array", rfl, hValid, hCompSafe⟩
  refine SafeN.of_call_ext hd hnfn hsig hco ?_ ?_
  · intro hbad
    exact ((hSort.qsort _ _ _ .ub).mp (hub _ _ _ hbad)) hQPre
  · intro ret m' os' hext
    obtain ⟨_, ⟨a', cmp', before, after, hargs', rfl, rfl, _, hBef, _, hAft, hPerm, hFrame⟩, _⟩ :=
      (hSort.qsort _ _ _ (.ok ret m' os')).mp (hok _ _ _ _ _ _ hext)
    injection hargs' with h1 h2; injection h2 with h3 h4; injection h4 with h5 _
    injection h1 with hab hoff
    injection h3 with _ hcnt
    injection h5 with _ hwid
    -- `a'.block = g.ab`, `Int64.ofNat a'.offset = 0`, `a'.count % 2^64 = g.entries.length`, `a'.width % 2^64 = 8`
    have habEq : a'.block = g.ab := hab.symm
    have hcntMod : a'.count % 2 ^ 64 = g.entries.length := by
      have := congrArg BitVec.toNat hcnt
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : g.entries.length < 2 ^ 64)] at this
      exact this.symm
    have hwidMod : a'.width % 2 ^ 64 = 8 := by
      have := congrArg BitVec.toNat hwid
      simp only [BitVec.toNat_ofNat] at this
      exact this.symm
    have hoffMod : a'.offset % 2 ^ 64 = 0 := by
      have := congrArg (fun x : Int64 => x.toBitVec.toNat) hoff
      simpa [Int64.toBitVec_ofNat, BitVec.toNat_ofNat] using this.symm
    obtain ⟨hOther, beforeB, afterB, hbBef, hbAft, hszA, _, hpermA, hkindA, hbaA, _⟩ := hFrame
    rw [habEq, hmb] at hbBef; cases hbBef
    rw [habEq] at hbAft hOther
    -- Derive `entries'`, `hPerm'`, and `hablk'` cleanly for both `a'.count = 0` and `a'.count > 0`
    have hRes : ∃ entries' : List BlockId, entries'.Perm g.entries ∧
        EntryPtrArrBlk g.cap entries' afterB := by
      by_cases hc0 : a'.count = 0
      · have hlen0 : g.entries.length = 0 := by rw [← hcntMod, hc0]
        have hnil : g.entries = [] := List.eq_nil_of_length_eq_zero hlen0
        exact ⟨[], by rw [hnil], hszA.trans hablk.size, hbaA ▸ hablk.align, Nat.zero_le _,
          fun _ hi => by cases hi⟩
      · -- `a'.count > 0`: extract `a'.width = 8`, `a'.count = g.entries.length`, and `entries? a' = entries? a`
        have hmapM_some : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
            xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y := by
          intro α β f xs ys h x hx
          induction xs generalizing ys with
          | nil => cases hx
          | cons hd tl ih =>
            simp only [List.mapM_cons, bind, Option.bind] at h
            cases hfh : f hd with
            | none => rw [hfh] at h; cases h
            | some y0 =>
              rw [hfh] at h
              cases hft : tl.mapM f with
              | none => rw [hft] at h; cases h
              | some ys0 =>
                rw [hft] at h; cases h
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact ⟨y0, hfh⟩
                · exact ih hft hmem
        have hread0 := hmapM_some hBef 0 (List.mem_range.mpr (Nat.pos_of_ne_zero hc0))
        obtain ⟨bs0, hbs0⟩ := hread0
        simp only [entryBytes?, Nat.pos_of_ne_zero hc0, ↓reduceIte, Nat.zero_mul, Nat.add_zero,
          habEq, Mem.readBytes, hmb, bind, Option.bind] at hbs0
        have hin0 : Mem.inBounds ablk (Int64.ofNat a'.offset) a'.width = true := by
          cases h : Mem.inBounds ablk (Int64.ofNat a'.offset) a'.width with
          | true => rfl
          | false => rw [h] at hbs0; simp [guard] at hbs0
        have hwidLt : a'.width < 2 ^ 64 := by
          have h1 := (inBounds_iff.mp hin0).2
          rw [← hoff, Int64.toInt_zero] at h1
          have h2 := ablk.sizeLt; rw [ptrDiffLimit_val] at h2; omega
        have hwidEq : a'.width = 8 := by rw [← hwidMod, Nat.mod_eq_of_lt hwidLt]
        have hoffShift : ∀ i : Nat, Int64.ofNat (a'.offset + i * 8) = Int64.ofNat (i * 8) := fun i => by
          apply Int64.toBitVec_inj.mp
          apply BitVec.eq_of_toNat_eq
          change (a'.offset + i * 8) % 2 ^ 64 = (i * 8) % 2 ^ 64
          rw [Nat.add_mod, hoffMod, Nat.zero_add, Nat.mod_mod]
        have hcntLt : a'.count < 2 ^ 64 := by
          by_cases hlt : a'.count < 2 ^ 64
          · exact hlt
          · exfalso
            let badIdx : Nat := ablk.size / 8 + 1
            have hbadLt : badIdx < a'.count := by
              have hszEq := hablk.size; omega
            obtain ⟨bsB, hbsB⟩ := hmapM_some hBef badIdx (List.mem_range.mpr hbadLt)
            simp only [entryBytes?, hbadLt, ↓reduceIte, habEq, hwidEq, hoffShift,
              Mem.readBytes, hmb, bind, Option.bind] at hbsB
            have hinB : Mem.inBounds ablk (Int64.ofNat (badIdx * 8)) 8 = true := by
              cases h : Mem.inBounds ablk (Int64.ofNat (badIdx * 8)) 8 with
              | true => rfl
              | false => rw [h] at hbsB; simp [guard] at hbsB
            have hbadToInt : (Int64.ofNat (badIdx * 8)).toInt = ((badIdx * 8 : Nat) : Int) := by
              have hszEq := hablk.size
              exact int64_ofNat_toInt (by omega)
            have h2 := (inBounds_iff.mp hinB).2
            rw [hbadToInt] at h2
            omega
        have hcntEq : a'.count = g.entries.length := by rw [← hcntMod, Nat.mod_eq_of_lt hcntLt]
        have hentEq : ∀ m1 : Mem, entries? a' m1 = entries? a m1 := fun m1 => by
          unfold entries?
          rw [hcntEq]
          congr 1; funext i
          simp only [entryBytes?, a, habEq, hcntEq, hwidEq, Nat.zero_add, hoffShift]
        rw [hentEq m, hEntries] at hBef; cases hBef
        rw [hentEq m'] at hAft
        obtain ⟨entries', hPerm', rfl⟩ := perm_map_exists hPerm
        have hLenEq : entries'.length = g.entries.length := hPerm'.length_eq
        exact ⟨entries', hPerm', entryPtrArrBlk_of_entries_after hbAft (hszA.trans hablk.size)
          (hbaA ▸ hablk.align) (by omega) (by simpa [a, hLenEq] using hAft)⟩
    obtain ⟨entries', hPerm', hablk'⟩ := hRes
    have hH' : Holds m' (PMem.union (PMem.single g.ab afterB) hEnts) F := by
      refine ⟨?_, ?_⟩
      · intro x
        rcases hH.1 x with hl1 | hr1
        · left
          rw [PMem.union_none] at hl1 ⊢
          refine ⟨?_, hl1.2⟩
          by_cases hx : x = g.ab
          · subst hx; simp [PMem.single] at hl1
          · simp [PMem.single, hx]
        · exact .inr hr1
      · intro x bx hmem
        rcases hmem with hl1 | hr1
        · rcases PMem.union_some.mp hl1 with h1 | ⟨h1n, h2⟩
          · by_cases hx : x = g.ab
            · subst hx; rw [PMem.single_self] at h1; cases h1; exact hbAft
            · simp [PMem.single, hx] at h1
          · have hne : x ≠ g.ab := by
              intro hEq; subst hEq; simp [PMem.single] at h1n
            exact (hOther x hne).trans (hH.2 x bx (.inl (PMem.union_some.mpr
              (.inr ⟨by simp [PMem.single, hne], h2⟩))))
        · have hne : x ≠ g.ab := by
            intro hEq; subst hEq
            rcases hH.1 g.ab with h1 | h2
            · rw [PMem.union_none] at h1; simp [PMem.single] at h1
            · rw [h2] at hr1; cases hr1
          exact (hOther x hne).trans (hH.2 x bx (.inr hr1))
    have hPost : (qsortEntriesSpec prog.tags).post g
        [.ptr g.ab 0, .int .u64 (BitVec.ofNat 64 g.entries.length),
         .int .u64 (BitVec.ofNat 64 8), .fnPtr "suffix_compare_array"] .void
        (PMem.union (PMem.single g.ab afterB) hEnts) := by
      refine ⟨entries', hPerm', sepList_append_iff.mpr ⟨PMem.single g.ab afterB, hEnts, ?_, rfl, ?_, ?_⟩⟩
      · intro x
        rcases hdAE x with h1 | h2
        · by_cases hx : x = g.ab
          · subst hx; simp [PMem.single] at h1
          · exact .inl (by simp [PMem.single, hx])
        · exact .inr h2
      · simp only [sepList, sep_emp_right]
        exact ⟨afterB, rfl, hkindA.trans hakind, hpermA.trans haperm, hablk'⟩
      · exact (sepList_map_perm hPerm').mpr hEnts'
    exact hk .void m' os' (PMem.union (PMem.single g.ab afterB) hEnts) hPost hH'

/-! ## 4. `vector_sort` Spec & Body Proof -/

def vectorSortSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr vectorT]
  retTy := .void
  ghost := Option (BlockId × List BlockId)
  pre := fun g args h =>
    match g with
    | none => args = [.null] ∧ sepList [] h
    | some (vb, entries) => args = [.ptr vb 0] ∧ sepList [OwnedVec tags vb entries] h
  ro := fun _ _ _ => True
  post := fun g _ _ h =>
    match g with
    | none => sepList [] h
    | some (vb, entries) => ∃ entries' : List BlockId, entries'.Perm entries ∧
        sepList [OwnedVec tags vb entries'] h

/-! ## 5. `add_punycode_if_needed` Spec & Body Proof -/

structure AddPunyG where
  idnaVal : Val
  vb : BlockId
  entries : List BlockId
  eb : BlockId
  fl : BitVec 8

/-- `add_punycode_if_needed(idna, v, e)`: takes owned `VecShell` and reads `e` from the frame,
returning `extra : List BlockId` (empty or `[bNew]`) of newly added `OwnedEntry` blocks. -/
def addPunycodeSpec (tags : TypeEnv) (eBlk? : Option BlockId) : FnSpec where
  paramTys := [idnaP, .ptr vectorT, .ptr entryT]
  retTy := .void
  ghost := AddPunyG
  pre := fun g args h =>
    args = [.null, .ptr g.vb 0, .ptr g.eb 0] ∧ sepList [VecShell tags g.vb g.entries] h
  ro := fun g _ F =>
    NoGlobalAt eBlk? F ∧
    ∃ eblk, F g.eb = some eblk ∧ Nonempty (EntryInitBlk tags g.eb true (some g.fl) eblk)
  post := fun g _ _ h =>
    ∃ extra : List BlockId,
      sepList ([VecShell tags g.vb (g.entries ++ extra)] ++ extra.map (OwnedEntry tags)) h

/-! ## 6. Extended `psl_ctx_t` Layout & Owned `psl_free` -/

/-- Full layout of `struct psl_ctx_st`, adding the 1-bit `utf8` bit-field's containing byte at 36. -/
def ctxFullL : SLayout where
  size := 40
  align := 8
  cells := [("suffixes", 0, .ptr vectorT), ("dafsa", 8, .ptr (.int .u8)), ("dafsa_size", 16, sizeT),
    ("nsuffixes", 24, .int .i32), ("nexceptions", 28, .int .i32), ("nwildcards", 32, .int .i32),
    ("utf8_byte", 36, .int .u8)]

theorem ctxFullL_ok : ctxFullL.OK = true := by decide

/-- Convert a `sobj` on `ctxFullL` to `ctxL` by forgetting `"utf8_byte"`. -/
theorem sobj_ctxFull_to_ctxL {tags : TypeEnv} {kd : AllocKind} {cb : BlockId}
    {vals : String → Option Val} {h : PMem}
    (hs : sobj tags kd cb ctxFullL vals h) : sobj tags kd cb ctxL vals h := by
  unfold sobj at hs ⊢
  obtain ⟨blk, rfl, hperm, hkind, hob⟩ := hs
  refine ⟨blk, rfl, hperm, hkind, hob.size, hob.align, by decide, ?_⟩
  intro o f ty x hc hx m hm
  have hcFull : ctxFullL.cellAt o = some (f, ty) := by
    simp only [SLayout.cellAt, ctxL, ctxFullL, cellAtList] at hc ⊢
    by_cases h0 : 0 = o
    · simpa [h0] using hc
    · by_cases h8 : 8 = o
      · simpa [h0, h8] using hc
      · by_cases h16 : 16 = o
        · simpa [h0, h8, h16] using hc
        · by_cases h24 : 24 = o
          · simpa [h0, h8, h16, h24] using hc
          · by_cases h28 : 28 = o
            · simpa [h0, h8, h16, h24, h28] using hc
            · by_cases h32 : 32 = o
              · simpa [h0, h8, h16, h24, h28, h32] using hc
              · simp [h0, h8, h16, h24, h28, h32] at hc
  exact hob.read o f ty x hcFull hx m hm

/-- Any heap `psl_ctx_t` state reachable at `psl_load_fp`'s `fail:` / `fail_idna:` labels,
with its owned sub-allocations (`dafsa` OR `suffixes` OR neither), ready for `psl_free`. -/
def OwnedPartialCtx (tags : TypeEnv) (bBuiltin cb : BlockId) : HProp := fun h =>
  cb ≠ bBuiltin ∧
  ∃ vals : String → Option Val,
    (vals "dafsa" = some .null ∧ vals "suffixes" = some .null ∧
      sepList [sobj tags .heap cb ctxL vals] h) ∨
    (∃ (db : BlockId) (dsz : Nat),
      vals "dafsa" = some (.ptr db 0) ∧ vals "suffixes" = some .null ∧
      sepList [sobj tags .heap cb ctxL vals, heapBlock db dsz] h) ∨
    (∃ (vb : BlockId) (entries : List BlockId),
      vals "dafsa" = some .null ∧ vals "suffixes" = some (.ptr vb 0) ∧
      sepList [sobj tags .heap cb ctxL vals, OwnedVecHeap tags vb entries] h)

/-- Owned `psl_free(psl)` specification for internal cleanup in `psl_load_fp`. -/
def pslFreeOwnedSpec (tags : TypeEnv) (bBuiltin : BlockId) : FnSpec where
  paramTys := [.ptr (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))]
  retTy := .void
  ghost := BlockId
  pre := fun g args h => args = [.ptr g 0] ∧ sepList [OwnedPartialCtx tags bBuiltin g] h
  ro := fun _ _ _ => True
  post := fun _ _ _ h => sepList [] h

/-! ## 7. Stepping Helpers, `SortBodyLinked`, and `sortΓ` -/

/-- Step `e->flags` reading from an `EntryInitBlk` living in the read-only frame `F`. -/
theorem SafeN.entryInit_arrow_flags_frame {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {eb : BlockId} {eblk : Block} {fl : BitVec 8} {pty : CTy}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {kc : Cont}
    (hS : St m atoms F) (hFeb : F eb = some eblk)
    (heob : EntryInitBlk prog.tags eb true (some fl) eblk)
    (hpty : pty.unqual = .ptr entryT)
    (hmods : mods.conflicts eb (Int64.ofInt 139) 1 = false)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u8 fl) (.int .u8)) fs) ctx mods) env blks m os kc)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr eb 0) pty) (.arrowF .rval "flags" :: fs)) ctx mods)
        env blks m os kc) := by
  obtain ⟨_, _, hH⟩ := hS
  have hbm : m.blocks eb = some eblk := hH.2 eb eblk (.inr hFeb)
  have hfl := entryT_field_flags prog.tags
  have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have hrd := readVal_u8_of_entryFl (tags := prog.tags) hbm heob.size (heob.fl fl rfl)
  change readVal prog.tags m eb (Int64.ofInt ((139 : Nat) : Int)) (.int .u8) = some (.int .u8 fl) at hrd
  have hmods' : mods.conflicts eb (Int64.ofInt ((139 : Nat) : Int)) 1 = false := hmods
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp only [hpty, hfl, Int64.toInt_zero, Int.zero_add, readPlace, CTy.unqual, CTy.decay,
    hsz1, hmods', Bool.not_false, guard_true, hrd, Option.map_some, bind, Option.bind,
    pure, Pure.pure]

theorem EntryInit.toSlot {tags : TypeEnv} {kd : AllocKind} {b : BlockId} {sl : Bool}
    {fl? : Option (BitVec 8)} {h : PMem}
    (he : EntryInit tags kd b sl fl? h) : slot tags kd b entryT none h :=
  entryRaw_to_slot he.toEntryRaw

def sortCallers : List String :=
  ["vector_sort", "add_punycode_if_needed", "psl_free"]

def sortCallees : List String :=
  ["qsort", "str_is_ascii", "psl_idna_toASCII", "strcmp", "strlen", "suffix_init",
   "vector_add", "vector_get", "vector_free", "free"]

structure SortBodyLinked (prog : Prog) (bBuiltin : BlockId) : Prop where
  no_enum : ∀ x, x ∈ sortCallees → enumConst? prog.tags x = none
  unbound : ∀ f, f ∈ sortCallers → ∀ x, x ∈ sortCallees →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none
  builtin_psl_free : (prog.fnStatics "psl_free" ++ prog.globalEnv).lookup "builtin_psl" =
    some (bBuiltin, builtinTy)
  no_enum_builtin : enumConst? prog.tags "builtin_psl" = none
  ctx_layout : HasLayout prog.tags (.structTy "psl_ctx_st") ctxL
  proto_qsort : prog.fnProtos "qsort" =
    some (.void, [.ptr .void, sizeT, sizeT, comparFnT], false)
  proto_str_is_ascii : prog.fnProtos "str_is_ascii" = some (.int .i32, [strP], false)
  proto_psl_idna_toASCII : prog.fnProtos "psl_idna_toASCII" =
    some (.int .i32, [idnaP, strP, .ptr (.ptr (.int .i8))], false)
  proto_strcmp : prog.fnProtos "strcmp" = some (.int .i32, [strP, strP], false)
  proto_strlen : prog.fnProtos "strlen" = some (.int .u64, [strP], false)
  proto_suffix_init : prog.fnProtos "suffix_init" =
    some (.int .i32, [.ptr entryT, strP, sizeT], false)
  proto_vector_add : prog.fnProtos "vector_add" =
    some (.int .i32, [.ptr vectorT, .ptr (.const_ entryT)], false)
  proto_vector_get : prog.fnProtos "vector_get" =
    some (.ptr entryT, [.ptr (.const_ vectorT), .int .i32], false)
  proto_vector_free : prog.fnProtos "vector_free" =
    some (.void, [.ptr (.ptr vectorT)], false)
  proto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false)

def sortSpecs (tags : TypeEnv) (eBlk? : Option BlockId) : List (String × FnSpec) :=
  [("qsort", qsortEntriesSpec tags),
   ("str_is_ascii", strIsAsciiSpec tags),
   ("psl_idna_toASCII", idnaToASCIISpec eBlk? tags),
   ("strcmp", strcmpSpec),
   ("strlen", strlenSpec),
   ("suffix_init", suffixInitSpec tags),
   ("vector_add", vectorAddSpec tags eBlk?),
   ("vector_get", vectorGetShellSpec tags),
   ("vector_free", vectorFreeSpec tags),
   ("free", freeSpec)]

def sortΓ (tags : TypeEnv) (eBlk? : Option BlockId) : SpecTable :=
  fun f => (sortSpecs tags eBlk?).lookup f

/-! ## 8. `vector_sort` Body Proof -/

set_option maxHeartbeats 1200000 in
theorem vector_sort_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} {bBuiltin : BlockId}
    (hL : SortBodyLinked prog bBuiltin) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (sortΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "vector_sort" pslTU_fn_vector_sort
      (vectorSortSpec prog.tags) := by
  have hfl := hasLayout_vecL prog.tags
  have hp_qsort := hL.proto_qsort
  have he_qsort := hL.no_enum "qsort" (by simp [sortCallees])
  have hu_qsort := hL.unbound "vector_sort" (by simp [sortCallers]) "qsort" (by simp [sortCallees])
  c_intro
  cases g with
  | none =>
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => hl)
  | some vb_ent =>
    obtain ⟨vb, entries⟩ := vb_ent
    obtain ⟨rfl, hl⟩ := hpre
    obtain ⟨h0, h0e, _, heq0, hOv, h0emp⟩ := hl
    have h0eq : h0e = PMem.empty := h0emp
    rw [h0eq, PMem.union_empty_right] at heq0
    obtain ⟨hsh, hent, hd1, heq1, hsh', hent'⟩ := sepList_append_iff.mp hOv
    have hsh'' : VecShell prog.tags vb entries hsh := by simpa [sepList, sep_emp_right] using hsh'
    obtain ⟨ab, cap, hcap, hle, hshList⟩ := hsh''
    have hcapMax := hcap.le_max
    have hcurToInt : (BitVec.ofInt 32 (entries.length : Int)).toInt = (entries.length : Int) :=
      ofInt32_toInt_of_range (by omega)
    have hcurNat : (BitVec.ofNat 32 entries.length).toInt = (entries.length : Int) := by
      simpa [BitVec.ofInt_natCast] using hcurToInt
    have hlUnpack : sepList [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
        EntryPtrArr ab cap entries, sepList (entries.map (OwnedEntry prog.tags))] h := by
      rw [heq0, heq1]
      have := sepList_append_iff.mpr ⟨hsh, hent, hd1, rfl, hshList,
        show sepList [sepList (entries.map (OwnedEntry prog.tags))] hent by
          simpa [sepList, sep_emp_right] using hent'⟩
      simpa [List.cons_append, List.nil_append] using this
    refine body_enter (atoms0 := [sobj prog.tags .heap vb vecL (vecRec ab cap entries.length),
        EntryPtrArr ab cap entries, sepList (entries.map (OwnedEntry prog.tags))])
      rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hlUnpack ?_
    intro m1 hS
    -- `if (v && v->cmp)` (both true: `v = .ptr vb 0`, `v->cmp = .fnPtr "suffix_compare_array"`)
    c_steps
    c_fn_name []
    c_steps
    -- Call `qsort(v->entry, v->cur, sizeof(*v->entry), v->cmp)` consuming indices 2 and 3
    have hqCur : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt 32 (entries.length : Int)).toInt =
        BitVec.ofNat 64 entries.length := by
      rw [hcurToInt]; rfl
    have hqPtr : sizeofTy prog.tags (.ptr entryT) = 8 :=
      sizeofTy_scalar prog.tags (sk := .ptr) rfl
    c_call [2, 3] (⟨ab, cap, entries⟩ : QsortEntriesG)
      (fun _ hl => by
        refine ⟨?_, hcap, ?_⟩
        · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            ofIntCast, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
          change [Val.ptr ab 0,
            Val.int .u64 (BitVec.ofInt IntKind.u64.bits (BitVec.ofInt 32 (entries.length : Int)).toInt),
            Val.int .u64 (BitVec.ofInt IntKind.u64.bits (BitVec.ofNat 64 (sizeofTy prog.tags (.ptr entryT))).toNat),
            Val.fnPtr "suffix_compare_array"] = _
          rw [hqCur, hqPtr]; rfl
        · obtain ⟨hA, hE, hdAE, rfl, ha, he⟩ := hl
          have he' : sepList (entries.map (OwnedEntry prog.tags)) hE := by
            simpa [sepList, sep_emp_right] using he
          exact sepList_append_iff.mpr ⟨hA, hE, hdAE, rfl,
            by simpa [sepList, sep_emp_right] using ha, he'⟩)
    obtain ⟨wQ, ⟨entries', hPerm, hPostQ⟩, hre⟩ := hS.head_elim
    have hLenEq : entries'.length = entries.length := hPerm.length_eq
    replace hS := St.flat_head (hre (sepList [sepList ([EntryPtrArr ab cap entries'] ++
        entries'.map (OwnedEntry prog.tags))]) (by simpa [sepList, sep_emp_right] using hPostQ))
    clear hre; simp only [List.cons_append, List.nil_append] at hS
    c_steps
    c_exit (fun _ hl => ⟨entries', hPerm, by
      obtain ⟨hAE, hV, hdAEV, rfl, hAEp, hVp⟩ := hl
      have hV' : sobj prog.tags .heap vb vecL (vecRec ab cap entries'.length) hV := by
        rw [hLenEq]; simpa [sepList, sep_emp_right] using hVp
      obtain ⟨hA, hE, hdAE, rfl, hA', hEp⟩ := hAEp
      have hdVA : PMem.Disj hV hA := fun x => by
        rcases hdAEV x with h1 | h2
        · rw [PMem.union_none] at h1; exact .inr h1.1
        · exact .inl h2
      have hdVAE : PMem.Disj (PMem.union hV hA) hE := fun x => by
        rcases hdAE x with h1 | h2
        · rcases hdAEV x with h1' | h2'
          · rw [PMem.union_none] at h1'; exact .inr h1'.2
          · rw [PMem.union_none]; exact .inl ⟨h2', h1⟩
        · exact .inr h2
      have hShell : VecShell prog.tags vb entries' (PMem.union hV hA) :=
        ⟨ab, cap, hcap, by omega,
          ⟨hV, hA, hdVA, rfl, hV', by simpa [sepList, sep_emp_right] using hA'⟩⟩
      have heqU : PMem.union (PMem.union hA hE) hV = PMem.union (PMem.union hV hA) hE := by
        funext x
        rw [PMem.union_comm hdAEV, ← PMem.union_assoc]
      simp only [sepList, sep_emp_right, OwnedVec]
      rw [sepList_append_iff]
      exact ⟨PMem.union hV hA, hE, hdVAE, heqU,
        by simpa [sepList, sep_emp_right] using hShell, hEp⟩⟩)

/-! ## 9. `add_punycode_if_needed` Body Proof -/

set_option maxHeartbeats 2500000 in
theorem add_punycode_if_needed_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} {bBuiltin : BlockId}
    (hL : SortBodyLinked prog bBuiltin) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (sortΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "add_punycode_if_needed" pslTU_fn_add_punycode_if_needed
      (addPunycodeSpec prog.tags eBlk?) := by
  have hflE := hasLayout_entryL prog.tags
  have ha128 : alignofTy prog.tags (CTy.array (.int .i8) (some 128)) = 1 := by
    rw [alignofTy_array, alignofTy_scalar prog.tags (sk := .int .i8) rfl]; rfl
  have hp_ascii := hL.proto_str_is_ascii
  have hp_toascii := hL.proto_psl_idna_toASCII
  have hp_strcmp := hL.proto_strcmp
  have hp_strlen := hL.proto_strlen
  have hp_sinit := hL.proto_suffix_init
  have hp_vadd := hL.proto_vector_add
  have hp_vget := hL.proto_vector_get
  have hp_free := hL.proto_free
  have he_ascii := hL.no_enum "str_is_ascii" (by simp [sortCallees])
  have he_toascii := hL.no_enum "psl_idna_toASCII" (by simp [sortCallees])
  have he_strcmp := hL.no_enum "strcmp" (by simp [sortCallees])
  have he_strlen := hL.no_enum "strlen" (by simp [sortCallees])
  have he_sinit := hL.no_enum "suffix_init" (by simp [sortCallees])
  have he_vadd := hL.no_enum "vector_add" (by simp [sortCallees])
  have he_vget := hL.no_enum "vector_get" (by simp [sortCallees])
  have he_free := hL.no_enum "free" (by simp [sortCallees])
  have hu_ascii := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "str_is_ascii" (by simp [sortCallees])
  have hu_toascii := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "psl_idna_toASCII" (by simp [sortCallees])
  have hu_strcmp := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "strcmp" (by simp [sortCallees])
  have hu_strlen := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "strlen" (by simp [sortCallees])
  have hu_sinit := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "suffix_init" (by simp [sortCallees])
  have hu_vadd := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "vector_add" (by simp [sortCallees])
  have hu_vget := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "vector_get" (by simp [sortCallees])
  have hu_free := hL.unbound "add_punycode_if_needed" (by simp [sortCallers]) "free" (by simp [sortCallees])
  c_intro
  obtain ⟨idnaVal, vb, entries, eb, fl⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨hNoGlob, eblk, hFeb, ⟨heob⟩⟩ := hro
  refine body_enter (atoms0 := [VecShell prog.tags vb entries]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  let bIdna : BlockId := m.nextBlock
  let bV : BlockId := m.nextBlock + 1
  let bE : BlockId := m.nextBlock + 2
  -- Allocate `char *lookupname;` and evaluate `if (str_is_ascii(e->label_buf)) return;`
  c_steps
  rename_i mLookA
  let bLook : BlockId := m1.nextBlock
  c_fn_name []
  c_steps
  c_call [] (⟨eb, 0, heob.len⟩ : StrG)
    (fun _ hl => ⟨by simp [ha128, memberBit, CTy.bitWidth?, alignUp], hl⟩)
    (fun _ hs => ⟨(heob.toCStr hFeb).fstr.mono hs⟩)
  c_open ⟨⟨rAscii, rfl⟩, hl⟩
  c_steps
  · -- `str_is_ascii(e->label_buf) != 0`: return with `extra = []`
    c_exit (fun _ hl => ⟨[], by simpa [List.append_nil] using hl⟩)
  · -- Not ASCII: `if (psl_idna_toASCII(idna, e->label_buf, &lookupname) == 0)`
    dsimp only [Option.getD]
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [0] (⟨eb, 0, heob.len, bLook, .stack, none⟩ : ToAsciiG)
      (fun _ hl => ⟨⟨.null, by simp [ha128, memberBit, CTy.bitWidth?, alignUp, bLook]⟩, by simp, hl⟩)
      (fun _ hl2 hs => ⟨⟨(heob.toCStr hFeb).fstr.mono hs⟩,
        noGlobalAt_of_sepList hl2
          (show AllNonGlobal _ from ⟨slot_nonGlobal (by decide), slot_nonGlobal (by decide),
            slot_nonGlobal (by decide), vecShell_nonGlobal, trivial⟩) hNoGlob⟩)
    obtain ⟨wAsc, ⟨rToA, rfl, hToACase⟩, hre⟩ := hS.head_elim
    rcases hToACase with ⟨rfl, hb, cap, vals, pn, hpn, ⟨hz, hnz⟩, hlA⟩ | ⟨hne0, sv', hlA⟩
    · -- `psl_idna_toASCII` returned 0: `[slot bLook (some (.ptr hb 0)), arr .heap hb (.int .i8) cap vals]`
      replace hS := St.flat_head (hre _ hlA)
      clear hre hlA; simp only [List.cons_append, List.nil_append] at hS
      -- Atoms: 0:slot bLook, 1:arr hb, 2:slot bE, 3:slot bV, 4:slot bIdna, 5:VecShell vb entries
      c_to_if
      simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
      -- Add empty `sepList ([].map OwnedEntry)` to match join family before `if (strcmp(...))`
      rename_i mToA _
      have hS_preJoin : St mToA
          [slot prog.tags .stack bLook (.ptr (.int .i8)) (some (.ptr hb 0)),
           arr prog.tags .heap hb (.int .i8) cap vals,
           slot prog.tags .stack bE (.ptr entryT) (some (.ptr eb 0)),
           slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
           slot prog.tags .stack bIdna idnaP (some .null),
           VecShell prog.tags vb (entries ++ []),
           sepList (([] : List BlockId).map (OwnedEntry prog.tags))] F := by
        obtain ⟨hAll, hlAll, hHAll⟩ := hS
        refine ⟨hAll, ?_, hHAll⟩
        rw [List.append_nil]
        have hEmp : sepList [sepList (([] : List BlockId).map (OwnedEntry prog.tags))] PMem.empty :=
          ⟨PMem.empty, PMem.empty, PMem.disj_empty_left _, (PMem.union_empty_left _).symm, rfl, rfl⟩
        have := sepList_append_iff.mpr ⟨hAll, PMem.empty, PMem.disj_empty_right hAll,
          (PMem.union_empty_right hAll).symm, hlAll, hEmp⟩
        simpa [List.cons_append, List.nil_append] using this
      replace hS := hS_preJoin; clear hS_preJoin
      c_join (fun (extra : List BlockId) =>
        [slot prog.tags .stack bLook (.ptr (.int .i8)) (some (.ptr hb 0)),
         arr prog.tags .heap hb (.int .i8) cap vals,
         slot prog.tags .stack bE (.ptr entryT) (some (.ptr eb 0)),
         slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
         slot prog.tags .stack bIdna idnaP (some .null),
         VecShell prog.tags vb (entries ++ extra),
         sepList (extra.map (OwnedEntry prog.tags))])
        []
      · -- After `if (strcmp(...))`: call `free(lookupname)` consuming `arr .heap hb` (idx 1) and exit!
        c_steps
        c_fn_name []
        c_steps
        c_call [1] () (fun _ hh =>
          let ⟨sz, hhb⟩ := arr_heapBlock (sep_emp_right.mp hh)
          .inr ⟨hb, sz, rfl, hhb⟩)
        replace hS := hS.drop_emp (fun _ hh => hh)
        c_steps
        c_exit (fun _ hl => ⟨a, by
          obtain ⟨hSh, hEx, hdSE, rfl, hShp, hExp⟩ := hl
          have hExp' : sepList (a.map (OwnedEntry prog.tags)) hEx := by
            simpa [sepList, sep_emp_right] using hExp
          exact sepList_append_iff.mpr ⟨hSh, hEx, hdSE, rfl,
            by simpa [sepList, sep_emp_right] using hShp, hExp'⟩⟩)
      · -- Before join: evaluate `if (strcmp(e->label_buf, lookupname))`
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨eb, 0, heob.len, hb, 0, pn⟩ : StrCmpG)
          (fun _ hl => ⟨by simp [ha128, memberBit, CTy.bitWidth?, alignUp], hl⟩)
          (fun hLent hl2 hsub =>
            ⟨(heob.toFStr hFeb).mono hsub,
             (arr_cstr hl2 (i := 1) rfl ⟨rfl, rfl⟩ hpn hz hnz
               (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr⟩)
        c_open ⟨⟨cmpR, rfl⟩, hl⟩
        c_steps
        · -- `strcmp != 0`: enter inner block `{ psl_entry_t suffix; psl_entry_t *suffixp; ... }`
          refine SafeN.decl_storage rfl hS (by rw [entryT_sizeof]; decide) ?_
          intro mSuf hS
          -- Declare `psl_entry_t *suffixp;` and convert `slot` at index 1 to `EntryRaw`
          c_steps
          obtain ⟨hSuf, hRestS, hSufSlot, hRestL, hdS, hHS⟩ := hS.focus (i := 1) rfl
          replace hS := St.of_replace (i := 1) rfl (slot_to_entryRaw hSufSlot) hRestL hdS hHS
          dsimp only [replaceAt] at hS
          -- Atoms: 0:slot bSp, 1:EntryRaw bSuf, 2:slot bLook, 3:arr hb, 4:slot bE, 5:slot bV, 6:slot bIdna, 7:VecShell, 8:sepList []
          -- Evaluate `suffix_init(&suffix, lookupname, strlen(lookupname))`
          c_fn_name []
          c_steps
          c_fn_name []
          c_steps
          c_call_lend [] (⟨hb, 0, pn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
            (fun hLent hl2 _ =>
              (arr_cstr hl2 (i := 3) rfl ⟨rfl, rfl⟩ hpn hz hnz
                (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr)
          c_open ⟨⟨slenBv, rfl, hslen⟩, hl⟩
          c_steps
          c_call_lend [1] (⟨_, .stack, none, hb, 0, pn⟩ : SuffixInitG)
            (fun _ hl => ⟨⟨_, rfl, by simpa [IntKind.signed, IntKind.bits, BitVec.ofInt_natCast, BitVec.ofNat_toNat] using hslen⟩, hl⟩)
            (fun hLent hl2 _ =>
              (arr_cstr hl2 (i := 2) rfl ⟨rfl, rfl⟩ hpn hz hnz
                (fun x bx hx => PMem.union_some.mpr (.inl hx))).fstr)
          obtain ⟨wSi, hSiPost, hre⟩ := hS.head_elim
          rcases hSiPost with ⟨rfl, hSiInit⟩ | ⟨rSi, rfl, hrSiNe, hSiRaw⟩
          · -- `suffix_init == 0`: `EntryInit prog.tags .stack bSuf true none`
            replace hS := St.flat_head (hre _ hSiInit)
            clear hre; simp only [List.cons_append, List.nil_append] at hS
            -- Atoms: 0:EntryInit bSuf, 1:slot bSp, 2:slot bLook, 3:arr hb, 4:slot bE, 5:slot bV, 6:slot bIdna, 7:VecShell, 8:sepList []
            -- Step `if (0 == 0)` then `suffix.flags = e->flags;`
            c_steps
            refine SafeN.entryInit_arrow_flags_frame hS hFeb heob rfl (by simp [ModSet.conflicts]) ?_
            refine SafeN.entryInit_assign_flags hS (by c_nth) (by
              simp only [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
                IntKind.bits, Bool.false_eq_true, ↓reduceIte, ofIntCast, BitVec.ofInt_natCast,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)
              (by simp [ModSet.conflicts]) ?_
            intro mFl hS
            dsimp only [replaceAt] at hS
            -- Now `if ((suffixp = vector_get(v, vector_add(v, &suffix)))) suffixp->label = suffixp->label_buf;`
            c_steps
            c_fn_name []
            c_steps
            c_fn_name []
            c_steps
            -- Call `vector_add(v, &suffix)` consuming `VecShell` (index 7), lending `EntryInit` (index 0)
            c_call_lend [7] (⟨vb, entries ++ [], _, fl⟩ : VecAddG)
              (fun _ hl => ⟨rfl, hl⟩)
              (fun hLent hl2 _ => by
                refine ⟨noGlobalAt_of_sepList hl2
                  (show AllNonGlobal _ from ⟨entryInit_nonGlobal (by decide),
                    slot_nonGlobal (by decide), slot_nonGlobal (by decide),
                    arr_nonGlobal (by decide), slot_nonGlobal (by decide),
                    slot_nonGlobal (by decide), slot_nonGlobal (by decide),
                    fun _ hh _ _ hb => by cases hh; simp [PMem.empty] at hb, trivial⟩) hNoGlob, ?_⟩
                obtain ⟨h1, h2, _, heq, ⟨sblk, rfl, _, _, ⟨hsob⟩⟩, _⟩ :=
                  (sepList_nth (i := 0) rfl).mp hl2
                exact ⟨sblk, PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))),
                  ⟨hsob⟩⟩)
            obtain ⟨wVa, hVaPost, hre⟩ := hS.head_elim
            rcases hVaPost with ⟨rfl, hlVa⟩ | ⟨bNew, rfl, hlVa⟩
            · -- `vector_add` returned `-1`: `vector_get(v, -1)` returns `NULL`
              replace hS := St.flat_head (hre _ hlVa)
              clear hre; simp only [List.cons_append, List.nil_append] at hS
              -- Atoms: 0:VecShell, 1:EntryInit bSuf, 2:slot bSp, 3:slot bLook, 4:arr hb, 5:slot bE, 6:slot bV, 7:slot bIdna, 8:sepList []
              c_steps
              c_call_lend [] (vb, entries ++ [])
                (fun _ hl => ⟨⟨.ptr vb 0, BitVec.ofInt 32 (-1), rfl, .inr rfl⟩, hl⟩)
                (fun hLent hl2 _ _ => vecShell_to_fVecShell hl2 (i := 0) rfl
                  (fun x bx hx => PMem.union_some.mpr (.inl hx)))
              c_open ⟨hVgRes, hl⟩
              have hVgNull : rv = .null := by
                rcases hVgRes with ⟨habs, _⟩ | ⟨pos, hargs, hcase⟩
                · cases habs
                · injection hargs with _ h2; injection h2 with h3 _; injection h3 with _ hp
                  subst hp
                  rcases hcase with ⟨_, hnull⟩ | ⟨_, hge0, _⟩
                  · exact hnull
                  · exfalso; revert hge0; decide
              subst hVgNull
              -- `suffixp = NULL`, `if (suffixp)` false, convert `EntryInit` back to `slot`, pop inner block, join `[]`
              obtain ⟨hEi, hR, hEip, hRest, hdE, hHE⟩ := hS.focus (i := 1) rfl
              replace hS := St.of_replace (i := 1) rfl hEip.toSlot hRest hdE hHE
              dsimp only [replaceAt] at hS
              c_steps
              c_joined []
            · -- `vector_add` returned `entries.length`, gave `[VecShell (entries ++ [bNew]), OwnedEntryAny bNew]`
              replace hS := St.flat_head (hre _ hlVa)
              clear hre; simp only [List.cons_append, List.nil_append] at hS
              -- Atoms: 0:VecShell (entries ++ [] ++ [bNew]), 1:OwnedEntryAny bNew, 2:EntryInit bSuf, 3:slot bSp, 4:slot bLook, 5:arr hb, 6:slot bE, 7:slot bV, 8:slot bIdna, 9:sepList []
              have hLenBound : entries.length < 1073741824 := by
                obtain ⟨_, hlAll, _⟩ := hS
                obtain ⟨h0, _, _, _, ⟨_, cap0, hcap0, hle0, _⟩, _⟩ := hlAll
                have hcapMax0 := hcap0.le_max
                simp at hle0; omega
              c_steps
              c_call_lend [] (vb, (entries ++ []) ++ [bNew])
                (fun _ hl => ⟨⟨.ptr vb 0, BitVec.ofInt 32 ((entries ++ []).length : Int),
                  by simp [ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt], .inr rfl⟩, hl⟩)
                (fun hLent hl2 _ _ => vecShell_to_fVecShell hl2 (i := 0) rfl
                  (fun x bx hx => PMem.union_some.mpr (.inl hx)))
              c_open ⟨hVgRes, hl⟩
              have hVgPtr : rv = .ptr bNew 0 := by
                have hposToInt : (BitVec.ofInt 32 ((entries ++ []).length : Int)).toInt = (entries.length : Int) := by
                  simp only [List.append_nil]; exact ofInt32_toInt_of_range (by omega)
                rcases hVgRes with ⟨habs, _⟩ | ⟨pos, hargs, hcase⟩
                · cases habs
                · simp only [ofIntCast, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt, ↓reduceIte,
                    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hargs
                  injection hargs with _ h2; injection h2 with h3 _; injection h3 with _ hp
                  subst hp
                  rcases hcase with ⟨hbad, _⟩ | ⟨hi, _, hrv⟩
                  · exfalso; rw [hposToInt] at hbad; simp at hbad; omega
                  · rw [hrv]; congr 1
                    have hidx : (BitVec.ofInt 32 ((entries ++ []).length : Int)).toInt.toNat = entries.length := by
                      rw [hposToInt]; simp
                    simp only [hidx]; simp
              subst hVgPtr
              -- `suffixp = .ptr bNew 0`, `if (suffixp)` true: `suffixp->label = suffixp->label_buf;`
              c_steps
              simp only [ha128, memberBit, CTy.bitWidth?, alignUp, Int64.toInt_zero, Int.zero_add]
              refine SafeN.ownedEntryAny_set_label_self (mods := []) hS (by c_nth) (by simp [ModSet.conflicts]) ?_
              intro mLbl hS
              dsimp only [replaceAt] at hS
              -- Convert `EntryInit` (idx 2) back to `slot`, pack `OwnedEntry bNew` (idx 1) + `sepList []` (idx 9), pop block, join `[bNew]`
              obtain ⟨hEi, hR, hEip, hRest, hdE, hHE⟩ := hS.focus (i := 2) rfl
              replace hS := St.of_replace (i := 2) rfl hEip.toSlot hRest hdE hHE
              dsimp only [replaceAt] at hS
              c_steps
              -- Now inner block is popped! Atoms: 0:VecShell (entries ++ [] ++ [bNew]), 1:OwnedEntry bNew, 2:slot bLook, 3:arr hb, 4:slot bE, 5:slot bV, 6:slot bIdna, 7:sepList []
              rename_i mPack
              have hS_pack : St mPack
                  [slot prog.tags .stack bLook (.ptr (.int .i8)) (some (.ptr hb 0)),
                   arr prog.tags .heap hb (.int .i8) cap vals,
                   slot prog.tags .stack bE (.ptr entryT) (some (.ptr eb 0)),
                   slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
                   slot prog.tags .stack bIdna idnaP (some .null),
                   VecShell prog.tags vb (entries ++ [bNew]),
                   sepList ([bNew].map (OwnedEntry prog.tags))] F := by
                replace hS := St.drop_nth_nil (i := 7) rfl hS
                dsimp only [removeAt] at hS
                obtain ⟨hAll, hlAll, hHAll⟩ := hS
                refine ⟨hAll, ?_, hHAll⟩
                have hlAll' : sepList [VecShell prog.tags vb (entries ++ [bNew]),
                    sepList ([bNew].map (OwnedEntry prog.tags)),
                    slot prog.tags .stack bLook (.ptr (.int .i8)) (some (.ptr hb 0)),
                    arr prog.tags .heap hb (.int .i8) cap vals,
                    slot prog.tags .stack bE (.ptr entryT) (some (.ptr eb 0)),
                    slot prog.tags .stack bV (.ptr vectorT) (some (.ptr vb 0)),
                    slot prog.tags .stack bIdna idnaP (some .null)] hAll := by
                  obtain ⟨h0, hr0, hd0, heq0, a0, ⟨h1, hr1, hd1, heq1, a1, hrest⟩⟩ := hlAll
                  simp only [List.append_nil] at a0
                  exact ⟨h0, hr0, hd0, heq0, a0, ⟨h1, hr1, hd1, heq1,
                    by simpa [sepList, sep_emp_right] using a1, hrest⟩⟩
                exact sepList_pick_all hlAll' (by c_pick_all)
              exact hjoin [bNew] _ _ hS_pack
          · -- `suffix_init != 0`: convert `EntryRaw` back to `slot`, pop inner block, join `[]`
            replace hS := St.flat_head (hre _ hSiRaw)
            clear hre; simp only [List.cons_append, List.nil_append] at hS
            obtain ⟨hEr, hR, hErp, hRest, hdE, hHE⟩ := hS.focus (i := 0) rfl
            replace hS := St.of_replace (i := 0) rfl (entryRaw_to_slot (tags := prog.tags) hErp) hRest hdE hHE
            dsimp only [replaceAt] at hS
            c_steps
            · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hrSiNe
            · dsimp only [Option.getD]; c_steps; c_joined []
        · -- `strcmp == 0`: skip inner block, join `[]`
          c_joined []
    · -- `psl_idna_toASCII` returned non-zero: skip `if` body and return `[]`
      replace hS := St.flat_head (hre _ hlA)
      clear hre hlA; simp only [List.cons_append, List.nil_append] at hS
      c_steps
      · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hne0
      · dsimp only [Option.getD]
        c_steps
        c_exit (fun _ hl => ⟨[], by simpa [List.append_nil] using hl⟩)

/-! ## 10. Owned `psl_free` Body Proof -/

private theorem sobj_ctxL_suffixes_ro {tags : TypeEnv} {cb : BlockId} {vals : String → Option Val}
    {v : Val} {hLent F : PMem} {atoms : List HProp} {i : Nat}
    (hl : sepList atoms hLent) (hi : nth? atoms i = some (sobj tags .heap cb ctxL vals))
    (hsuf : vals "suffixes" = some v) :
    ∃ blk, (hLent.union F) cb = some blk ∧ 0 ≤ (0 : Int) ∧ (0 : Int) + 8 ≤ blk.size ∧
      ∀ m : Mem, m.blocks cb = some blk →
        readVal tags m cb (Int64.ofInt 0) (.ptr vectorT) = some v := by
  obtain ⟨h1, h2, _, heq, hs, _⟩ := (sepList_nth hi).mp hl
  unfold sobj at hs
  obtain ⟨blk, rfl, _, _, hob⟩ := hs
  refine ⟨blk, PMem.union_some.mpr (.inl (heq ▸ PMem.union_some.mpr (.inl (PMem.single_self _ _)))),
    Int.le_refl 0, by have := hob.size; dsimp [ctxL] at this; omega, ?_⟩
  intro m hm
  exact hob.read 0 "suffixes" (.ptr vectorT) v rfl hsuf m hm

set_option maxHeartbeats 1500000 in
theorem psl_free_owned_body {prog : Prog} {ext : ExtHandler} {G : PMem}
    {eBlk? : Option BlockId} {bBuiltin : BlockId}
    (hL : SortBodyLinked prog bBuiltin) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (sortΓ prog.tags eBlk?) n) :
    BodyValid prog strictC17 ext G n "psl_free" pslTU_fn_psl_free
      (pslFreeOwnedSpec prog.tags bBuiltin) := by
  have hfl := hL.ctx_layout
  have hbu := hL.builtin_psl_free
  have he_bu := hL.no_enum_builtin
  have hp_vfree := hL.proto_vector_free
  have hp_free := hL.proto_free
  have he_vfree := hL.no_enum "vector_free" (by simp [sortCallees])
  have he_free := hL.no_enum "free" (by simp [sortCallees])
  have hu_vfree := hL.unbound "psl_free" (by simp [sortCallers]) "vector_free" (by simp [sortCallees])
  have hu_free := hL.unbound "psl_free" (by simp [sortCallers]) "free" (by simp [sortCallees])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨h0, h0e, _, heq0, ⟨hcbNe, vals, hCase⟩, h0emp⟩ := hl
  have h0eq : h0e = PMem.empty := h0emp
  rw [h0eq, PMem.union_empty_right] at heq0
  subst heq0
  rcases hCase with ⟨hdaf, hsuf, hList⟩ | ⟨db, dsz, hdaf, hsuf, hList⟩ | ⟨vb, entries, hdaf, hsuf, hList⟩
  · -- Case 1: both `dafsa` and `suffixes` are NULL
    refine body_enter (atoms0 := [sobj prog.tags .heap g ctxL vals]) rfl rfl
      ⟨⟨_, rfl⟩, trivial⟩ hco hH hList ?_
    intro m1 hS
    c_steps
    c_global_lval
    c_steps
    · -- `psl != &builtin_psl`: `vector_free(&psl->suffixes); free(psl->dafsa); free(psl);`
      c_fn_name []
      c_steps
      refine SafeN.arrow_lval rfl rfl (hfl.field' rfl rfl) ?_
      c_steps
      c_call_lend [] (⟨some (g, 0), none⟩ : VecFreeG) (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => sobj_ctxL_suffixes_ro hl2 (i := 1) rfl hsuf)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      refine SafeN.arrow_read rfl rfl (hfl.field' rfl rfl)
        (ObjIn.readPlace (St.sobj_in hS (by c_nth)) rfl rfl hdaf rfl) ?_
      c_call [] () (fun _ hl => .inl ⟨rfl, hl⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      c_call [1] () (fun _ hh =>
        let ⟨sz, hhb⟩ := sobj_heapBlock (sep_emp_right.mp hh)
        .inr ⟨g, sz, rfl, hhb⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_exit (fun _ hl => hl)
    · exact absurd (beq_iff_eq.mp hc) hcbNe
  · -- Case 2: `dafsa = .ptr db 0` with `heapBlock db dsz`, `suffixes = NULL`
    refine body_enter (atoms0 := [sobj prog.tags .heap g ctxL vals, heapBlock db dsz]) rfl rfl
      ⟨⟨_, rfl⟩, trivial⟩ hco hH hList ?_
    intro m1 hS
    c_steps
    c_global_lval
    c_steps
    · c_fn_name []
      c_steps
      refine SafeN.arrow_lval rfl rfl (hfl.field' rfl rfl) ?_
      c_steps
      c_call_lend [] (⟨some (g, 0), none⟩ : VecFreeG) (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => sobj_ctxL_suffixes_ro hl2 (i := 1) rfl hsuf)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      refine SafeN.arrow_read rfl rfl (hfl.field' rfl rfl)
        (ObjIn.readPlace (St.sobj_in hS (by c_nth)) rfl rfl hdaf rfl) ?_
      c_call [2] () (fun _ hh => .inr ⟨db, dsz, rfl, sep_emp_right.mp hh⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      c_call [1] () (fun _ hh =>
        let ⟨sz, hhb⟩ := sobj_heapBlock (sep_emp_right.mp hh)
        .inr ⟨g, sz, rfl, hhb⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_exit (fun _ hl => hl)
    · exact absurd (beq_iff_eq.mp hc) hcbNe
  · -- Case 3: `dafsa = NULL`, `suffixes = .ptr vb 0` with `OwnedVecHeap vb entries`
    refine body_enter (atoms0 := [sobj prog.tags .heap g ctxL vals, OwnedVecHeap prog.tags vb entries]) rfl rfl
      ⟨⟨_, rfl⟩, trivial⟩ hco hH hList ?_
    intro m1 hS
    c_steps
    c_global_lval
    c_steps
    · c_fn_name []
      c_steps
      refine SafeN.arrow_lval rfl rfl (hfl.field' rfl rfl) ?_
      c_steps
      c_call_lend [2] (⟨some (g, 0), some (vb, entries)⟩ : VecFreeG) (fun _ hl => ⟨rfl, hl⟩)
        (fun _ hl2 _ => sobj_ctxL_suffixes_ro hl2 (i := 1) rfl hsuf)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      refine SafeN.arrow_read rfl rfl (hfl.field' rfl rfl)
        (ObjIn.readPlace (St.sobj_in hS (by c_nth)) rfl rfl hdaf rfl) ?_
      c_call [] () (fun _ hl => .inl ⟨rfl, hl⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_fn_name []
      c_steps
      c_call [1] () (fun _ hh =>
        let ⟨sz, hhb⟩ := sobj_heapBlock (sep_emp_right.mp hh)
        .inr ⟨g, sz, rfl, hhb⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_exit (fun _ hl => hl)
    · exact absurd (beq_iff_eq.mp hc) hcbNe

end Libpsl.PslSafety
