import Logic.Auto
import Curl.Code.All.Lib__slist
import Curl.IrisProof.Strdup

/-! # `curl/lib/slist.c` on the Iris-based logic (`Curl.IrisProof.Slist`)
Verifies all 5 functions of `Curl.Code.All.Lib__slist.tu`: `slist_get_last`, `Curl_slist_append_nodup`,
`curl_slist_append`, `curl_slist_free_all`, `Curl_slist_duplicate`. -/
namespace Curl.IrisProof.Slist
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness Curl.Code.All.Lib__slist Curl.IrisProof.Strdup
open Logic.Interface (AbsVal)
open Logic.Interface.Libc (AllocAxioms)
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

abbrev slistPtrTy : CTy := .ptr (.structTy "curl_slist")
abbrev cfreeTy : CTy := .fnPtr .void [.ptr .void] false
abbrev cstrdupTy : CTy := .fnPtr (.ptr (.int .i8)) [.ptr (.const_ (.int .i8))] false
def slistLayout : RecordLayout :=
  { tag := "curl_slist", isUnion := false, size := 16, align := 8
    fields := [{ name := "data", offset := 0, ty := .ptr (.int .i8) }, { name := "next", offset := 8, ty := slistPtrTy }] }
private theorem flDataOk {tags : TypeEnv} (hTag : lookupRecord? tags "curl_slist" = some slistLayout) :
    FieldOk tags 0 0 16 "curl_slist" "data" (.ptr (.int .i8)) { name := "data", offset := 0, ty := .ptr (.int .i8) } :=
  ⟨by simp [fieldLayout?, hTag, slistLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]⟩
private theorem flNextOk {tags : TypeEnv} (hTag : lookupRecord? tags "curl_slist" = some slistLayout) :
    FieldOk tags 0 0 16 "curl_slist" "next" slistPtrTy { name := "next", offset := 8, ty := slistPtrTy } :=
  ⟨by simp [fieldLayout?, hTag, slistLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]⟩

def cfreeGlobal (tags : TypeEnv) : IProp GF :=
  lift (c99GlobalPointsTo tags ⟨none, "Curl_cfree"⟩ cfreeTy (some (.fnPtr ⟨none, "free"⟩ cfreeTy)))
def heapCStr (p : AbsVal) (s : List UInt8) : IProp GF :=
  iprop(∃ b : Nat, ⌜p = .ptr b 0 0 (s.length + 1) ∧ s.all (· != 0) = true ∧ s.length + 1 < 2 ^ 63⌝ ∗
    lift (c99BlockOwned b .libcHeap (s.length + 1)) ∗ lift (c99ByteSlice b 0 (s.map some ++ [some 0])))
def strdupFnSpec (M : Heaplet → Prop) (b sz : Nat) (off : Int) (s : List UInt8) : FnSpec GF where
  pre args := iprop(∃ lo hi : Nat, ⌜args = [.ptr b off lo hi] ∧ s.all (· != 0) = true ∧
      s.length + 1 < 2 ^ 63 ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + s.length + 1 ≤ hi ∧ hi ≤ sz ∧ hi < 2 ^ 63⌝ ∗
    lift M ∗ lift (c99ByteSlice b off (s.map some ++ [some 0])))
  post _ rv := iprop((⌜rv = .null⌝ ∨ heapCStr rv s) ∗ lift M ∗ lift (c99ByteSlice b off (s.map some ++ [some 0])))
def cstrdupGlobal (prog : Program) (ext : ExtFn) : IProp GF :=
  iprop(∃ strdupFn : Core.FnDef, ⌜CallableFn prog strdupFn.sym (.ptr (.int .i8)) [.ptr (.const_ (.int .i8))] false strdupFn ∧
      ∀ (M : Heaplet → Prop) (b sz : Nat) (off : Int) (s : List UInt8),
        (∀ h, M h → c99ReadableBlock b sz h) → ⊢ fnHolds (GF := GF) prog ext strdupFn (strdupFnSpec M b sz off s)⌝ ∗
    lift (c99GlobalPointsTo prog.tags ⟨none, "Curl_cstrdup"⟩ cstrdupTy (some (.fnPtr strdupFn.sym cstrdupTy))))
def slistGlobals (prog : Program) (ext : ExtFn) : IProp GF :=
  iprop(cmallocGlobal prog.tags ∗ cfreeGlobal prog.tags ∗ cstrdupGlobal prog ext)
def slistNode (tags : TypeEnv) (b : Nat) (data nx : AbsVal) (s : List UInt8) : IProp GF :=
  iprop(⌜isPtrOrNull nx⌝ ∗ lift (c99BlockOwned b .libcHeap 16) ∗ lift (c99BlkSizeGe b 16) ∗
    fieldPt tags b 0 0 16 "curl_slist" "data" (.ptr (.int .i8)) (some data) ∗
    fieldPt tags b 0 0 16 "curl_slist" "next" slistPtrTy (some nx) ∗ heapCStr data s)
def slistMid : List (Nat × AbsVal × List UInt8) → AbsVal → AbsVal | [], tl => tl | (b, _, _) :: _, _ => .ptr b 0 0 16
abbrev slistHead (xs : List (Nat × AbsVal × List UInt8)) : AbsVal := slistMid xs .null
def slistLast : List (Nat × AbsVal × List UInt8) → AbsVal | [] => .null | [(b, _, _)] => .ptr b 0 0 16 | _ :: r => slistLast r
def slistSeg (tags : TypeEnv) : List (Nat × AbsVal × List UInt8) → AbsVal → AbsVal → IProp GF
  | [], hd, tl => iprop(⌜hd = tl⌝)
  | (b, d, s) :: rest, hd, tl => iprop(⌜hd = .ptr b 0 0 16⌝ ∗ slistNode tags b d (slistMid rest tl) s ∗ slistSeg tags rest (slistMid rest tl) tl)

@[c_vc] private theorem evalCast_slistHead (xs : List (Nat × AbsVal × List UInt8)) :
    Logic.Interface.PureEval.evalCast slistPtrTy (slistHead xs) = some (slistHead xs) := by cases xs <;> rfl
private theorem slistMid_append (xs ys : List (Nat × AbsVal × List UInt8)) (tl : AbsVal) :
    slistMid (xs ++ ys) tl = slistMid xs (slistMid ys tl) := by cases xs <;> rfl
private theorem slistHead_nonempty (xs : List (Nat × AbsVal × List UInt8)) (x : Nat × AbsVal × List UInt8) :
    ∃ bH, slistHead (xs ++ [x]) = .ptr bH 0 0 16 := by cases xs with | nil => exact ⟨x.1, rfl⟩ | cons h _ => exact ⟨h.1, rfl⟩
private theorem list_ne_nil_snoc {α : Type} (x : α) (xs : List α) : ∃ init last, x :: xs = init ++ [last] := by
  induction xs generalizing x with | nil => exact ⟨[], x, rfl⟩ | cons y ys ih => obtain ⟨i, l, h⟩ := ih y; exact ⟨x :: i, l, by simp [h]⟩
private theorem slistLast_snoc (xs : List (Nat × AbsVal × List UInt8)) (x : Nat × AbsVal × List UInt8) :
    slistLast (xs ++ [x]) = .ptr x.1 0 0 16 := by
  induction xs with | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simpa [slistLast] using ih
private theorem slistSeg_append (tags : TypeEnv) :
    ∀ (xs ys : List (Nat × AbsVal × List UInt8)) (hd tl : AbsVal),
      slistSeg (GF := GF) tags (xs ++ ys) hd tl ⊣⊢ iprop(slistSeg tags xs hd (slistMid ys tl) ∗ slistSeg tags ys (slistMid ys tl) tl)
  | [], [], hd, tl => by dsimp only [List.nil_append, slistSeg, slistMid]; exact ⟨by iintro %h; subst h; wp_post, by iintro ⟨%h1, %h2⟩; ipureintro; exact h1.trans h2⟩
  | [], (b, d, s) :: _, hd, tl => by
      dsimp only [List.nil_append, slistSeg, slistMid]
      exact ⟨by iintro ⟨%h, Hn, Hr⟩; subst h; isplitr; (ipureintro; rfl); isplitr; (ipureintro; rfl); iframe,
        by iintro ⟨%h, ⟨%_, Hn, Hr⟩⟩; subst h; isplitr; (ipureintro; rfl); iframe⟩
  | (b, d, s) :: rest, ys, hd, tl => by
      dsimp only [List.cons_append, slistSeg]; rw [slistMid_append]
      have ih := slistSeg_append tags rest ys (slistMid rest (slistMid ys tl)) tl
      exact ⟨by iintro ⟨%h, Hn, Hr⟩; icases ih.mp $$ Hr with ⟨H1, H2⟩; isplitl [Hn H1]; (isplitr; (ipureintro; exact h); iframe); iexact H2,
        by iintro ⟨⟨%h, Hn, H1⟩, H2⟩; isplitr; (ipureintro; exact h); isplitl [Hn]; iexact Hn; iapply ih.mpr; iframe⟩
private theorem slistSeg_snoc (tags : TypeEnv) (xs : List (Nat × AbsVal × List UInt8)) (b : Nat) (d : AbsVal) (s : List UInt8) (hd tl : AbsVal) :
    slistSeg (GF := GF) tags (xs ++ [(b, d, s)]) hd tl ⊣⊢ iprop(slistSeg tags xs hd (.ptr b 0 0 16) ∗ slistNode tags b d tl s) := by
  have h := slistSeg_append (GF := GF) tags xs [(b, d, s)] hd tl; dsimp only [slistSeg, slistMid] at h
  exact ⟨by iintro H; icases h.mp $$ H with ⟨H1, %_, Hn, %_⟩; iframe,
    by iintro ⟨H1, Hn⟩; iapply h.mpr; isplitl [H1]; iexact H1; isplitr; (ipureintro; rfl); isplitl [Hn]; iexact Hn; ipureintro; rfl⟩
private def outTailWand (tags : TypeEnv) (bOut tb : Nat) (toff : Int) (ys : List (Nat × AbsVal × List UInt8)) : IProp GF :=
  iprop(∀ (p : AbsVal) (_ : isPtrOrNull p), lift (c99PointsTo tags tb toff slistPtrTy (some p)) -∗
    lift (c99PointsTo tags bOut 0 slistPtrTy (some (slistMid ys p))) ∗ slistSeg tags ys (slistMid ys p) p)
private theorem outTailWand_apply (tags : TypeEnv) (bOut tb : Nat) (toff : Int) (ys : List (Nat × AbsVal × List UInt8)) (p : AbsVal) (hp : isPtrOrNull p) :
    iprop(outTailWand (GF := GF) tags bOut tb toff ys ∗ lift (c99PointsTo tags tb toff slistPtrTy (some p))) ⊢
      iprop(lift (c99PointsTo tags bOut 0 slistPtrTy (some (slistMid ys p))) ∗ slistSeg tags ys (slistMid ys p) p) := by
  unfold outTailWand; iintro ⟨Hw, Hp⟩; ihave Hw1 := BI.forall_elim p $$ Hw; ihave Hw2 := BI.forall_elim hp $$ Hw1; iapply Hw2; iexact Hp

def slistGetLastSpec (tags : TypeEnv) (xs : List (Nat × AbsVal × List UInt8)) : FnSpec GF where
  pre args := iprop(⌜args = [slistHead xs]⌝ ∗ slistSeg tags xs (slistHead xs) .null)
  post _ rv := iprop(⌜rv = slistLast xs⌝ ∗ slistSeg tags xs (slistHead xs) .null)
def slistAppendNodupSpec (tags : TypeEnv) (xs : List (Nat × AbsVal × List UInt8)) (data : AbsVal) (s : List UInt8) : FnSpec GF where
  pre args := iprop(⌜args = [slistHead xs, data]⌝ ∗ stackFuel 1 ∗ cmallocGlobal tags ∗ slistSeg tags xs (slistHead xs) .null ∗ heapCStr data s)
  post _ rv := iprop(stackFuel 1 ∗ cmallocGlobal tags ∗ ((⌜rv = .null⌝ ∗ slistSeg tags xs (slistHead xs) .null ∗ heapCStr data s) ∨
    (∃ bNew : Nat, ⌜rv = slistHead (xs ++ [(bNew, data, s)])⌝ ∗ slistSeg tags (xs ++ [(bNew, data, s)]) (slistHead (xs ++ [(bNew, data, s)])) .null)))
def slistAppendSpec (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8))
    (M : Heaplet → Prop) (bd szd : Nat) (offd : Int) (s : List UInt8) : FnSpec GF where
  pre args := iprop(∃ lo hi : Nat, ⌜args = [slistHead xs, .ptr bd offd lo hi] ∧
      s.all (· != 0) = true ∧ s.length + 1 < 2 ^ 63 ∧ 0 ≤ offd ∧ lo ≤ offd.toNat ∧ offd.toNat + s.length + 1 ≤ hi ∧ hi ≤ szd ∧ hi < 2 ^ 63⌝ ∗
    stackFuel 2 ∗ slistGlobals prog ext ∗ slistSeg prog.tags xs (slistHead xs) .null ∗ lift M ∗ lift (c99ByteSlice bd offd (s.map some ++ [some 0])))
  post _ rv := iprop(stackFuel 2 ∗ slistGlobals prog ext ∗ lift M ∗ lift (c99ByteSlice bd offd (s.map some ++ [some 0])) ∗
    ((⌜rv = .null⌝ ∗ slistSeg prog.tags xs (slistHead xs) .null) ∨ (∃ bNew dataNew, ⌜rv = slistHead (xs ++ [(bNew, dataNew, s)])⌝ ∗
        slistSeg prog.tags (xs ++ [(bNew, dataNew, s)]) (slistHead (xs ++ [(bNew, dataNew, s)])) .null)))
def slistFreeAllSpec (tags : TypeEnv) (xs : List (Nat × AbsVal × List UInt8)) : FnSpec GF where
  pre args := iprop(⌜args = [slistHead xs]⌝ ∗ cfreeGlobal tags ∗ slistSeg tags xs (slistHead xs) .null)
  post _ rv := iprop(⌜rv = .void⌝ ∗ cfreeGlobal tags)
def slistDuplicateSpec (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8)) : FnSpec GF where
  pre args := iprop(⌜args = [slistHead xs]⌝ ∗ stackFuel 3 ∗ slistGlobals prog ext ∗ slistSeg prog.tags xs (slistHead xs) .null)
  post _ rv := iprop(stackFuel 3 ∗ slistGlobals prog ext ∗ slistSeg prog.tags xs (slistHead xs) .null ∗
    (⌜rv = .null⌝ ∨ ∃ ys, ⌜rv = slistHead ys⌝ ∗ slistSeg prog.tags ys (slistHead ys) .null))

theorem slist_get_last_holds (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8)) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (slistGetLastSpec prog.tags xs) := by
  cases xs with
  | nil => wp_start; dsimp only [slistHead, slistMid, slistLast]; iintro ⟨%h, Hseg⟩; subst h; wp_run; wp_post
  | cons hd tl =>
    obtain ⟨init, ⟨bL, dL, sL⟩, hEq⟩ := list_ne_nil_snoc hd tl; rw [hEq]
    obtain ⟨bH, hbH⟩ := slistHead_nonempty init (bL, dL, sL); wp_start; rw [hbH]; iintro ⟨%h, Hseg⟩; subst h; wp_straight
    wp_while (fun e => iprop(∃ pre suf b d s, ⌜init ++ [(bL, dL, sL)] = pre ++ (b, d, s) :: suf ∧ e.vals "item" = some (.ptr b 0 0 16)⌝ ∗
        slistSeg prog.tags pre (.ptr bH 0 0 16) (.ptr b 0 0 16) ∗ slistNode prog.tags b d (slistHead suf) s ∗ slistSeg prog.tags suf (slistHead suf) .null))
      (fun e => iprop(⌜e.vals "item" = some (.ptr bL 0 0 16)⌝ ∗ slistSeg prog.tags (init ++ [(bL, dL, sL)]) (.ptr bH 0 0 16) .null))
    · cases init with
      | nil => simp only [List.nil_append, slistHead, slistMid] at hbH; cases hbH; rw [List.nil_append]; dsimp only [slistSeg]; icases Hseg with ⟨%_, Hn, _⟩
               iexists [], [], bL, dL, sL; dsimp only [slistSeg, slistHead, slistMid]; isplitr; (ipureintro; exact ⟨rfl, rfl⟩); isplitr; (ipureintro; rfl); isplitl [Hn]; iexact Hn; ipureintro; rfl
      | cons h0 r0 => rcases h0 with ⟨b0, d0, s0⟩; simp only [List.cons_append, slistHead, slistMid] at hbH; cases hbH; rw [List.cons_append]; dsimp only [slistSeg]; icases Hseg with ⟨%_, Hn, Hr⟩
                      iexists [], (r0 ++ [(bL, dL, sL)]), bH, d0, s0; dsimp only [slistSeg]; isplitr; (ipureintro; exact ⟨rfl, rfl⟩); isplitr; (ipureintro; rfl); iframe
    · iintro ⟨%pre, %suf, %b, %d, %s, %hinv, Hpre, Hn, Hsuf⟩ IH; obtain ⟨hsp, hitem⟩ := hinv
      dsimp only [slistNode]; icases Hn with ⟨%hnx, Ho, Hsz, Hda, Hnx, Hcs⟩; cases suf with
      | nil => have hEqL := congrArg List.getLast? hsp; simp at hEqL; obtain ⟨rfl, rfl, rfl⟩ := hEqL; dsimp only [slistHead, slistMid]
               wp_step; wp_run; isplitr; (ipureintro; exact hitem); rw [hsp]; iapply (slistSeg_snoc prog.tags pre bL dL sL _ .null).mpr; isplitl [Hpre]; iexact Hpre; dsimp only [slistNode]; wp_post
      | cons h1 r1 => rcases h1 with ⟨b1, d1, s1⟩; dsimp only [slistSeg, slistHead, slistMid]; icases Hsuf with ⟨%_, Hn1, Hr1⟩
                      wp_step; wp_straight; wp_next IH; iexists (pre ++ [(b, d, s)]), r1, b1, d1, s1; isplitr; (ipureintro; exact ⟨by simpa [List.append_assoc] using hsp, rfl⟩)
                      isplitl [Hpre Ho Hsz Hda Hnx Hcs]; (iapply (slistSeg_snoc prog.tags pre b d s _ (.ptr b1 0 0 16)).mpr; isplitl [Hpre]; iexact Hpre; dsimp only [slistNode]; wp_post); dsimp only [slistNode]; iframe
    · iintro ⟨%hit, Hseg⟩; wp_run; rw [slistLast_snoc]; wp_post
theorem Curl_slist_append_nodup_holds (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8)) (data : AbsVal) (s : List UInt8)
    (hTag : lookupRecord? prog.tags "curl_slist" = some slistLayout) (hGetLast : prog.findFn? ⟨some "slist.c", "slist_get_last"⟩ = some tu.fns[0]!)
    (hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none) (hAlloc : AllocAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (slistAppendNodupSpec prog.tags xs data s) := by
  wp_start; dsimp only [cmallocGlobal, heapCStr]
  iintro ⟨%hargs, Hfuel, Hmal, Hseg, ⟨%bd, %hbd, HownD, HbsD⟩⟩; subst hargs; obtain ⟨rfl, hnnD, hlD⟩ := hbd
  wp_straight; wp_malloc hAlloc
  · wp_run; iframe; ileft; isplitr; (ipureintro; rfl); isplitl [Hseg]; iexact Hseg; iexists bd; wp_post
  · iintro %bNew Hown Hbs
    icases struct2_of_malloc (flDataOk hTag) (flNextOk hTag) (by simp [sizeofTy, CTy.unqual]) (by simp [sizeofTy, CTy.unqual])
      (by simp [alignofTy, CTy.unqual]) (by simp [alignofTy, CTy.unqual]) (by simp [alignofTy, CTy.unqual]) $$ [$Hown $Hbs] with ⟨Hown, Hsz, Hda, Hnx⟩
    wp_straight; cases xs with
    | nil => dsimp only [slistHead, slistMid]; wp_run; iframe; iright; iexists bNew; dsimp only [List.nil_append, slistHead, slistMid, slistSeg, slistNode, heapCStr]
             isplitr; (ipureintro; rfl); isplitr; (ipureintro; rfl); isplitr [Hseg]; (isplitr; (ipureintro; trivial); iframe; wp_post); ipureintro; rfl
    | cons hd tl =>
      obtain ⟨init, ⟨bL, dL, sL⟩, hEq⟩ := list_ne_nil_snoc hd tl; rw [hEq]
      have hLast := slist_get_last_holds (GF := GF) prog ext (init ++ [(bL, dL, sL)]); obtain ⟨bH, hbH⟩ := slistHead_nonempty init (bL, dL, sL); rw [hbH]
      wp_straight; wp_call tu.fns[0]! hLast; isplitl [Hseg]; (isplitr; (ipureintro; simp [hbH]); rw [hbH]; iexact Hseg)
      iintro %rv ⟨%hrv, Hseg⟩; rw [slistLast_snoc] at hrv; subst hrv; wp_bind; iintro Hfuel; rw [hbH]
      icases (slistSeg_snoc prog.tags init bL dL sL _ .null).mp $$ Hseg with ⟨Hinit, Hlast⟩
      dsimp only [slistNode]; icases Hlast with ⟨%_, Hlo, Hlsz, Hlda, Hlnx, Hlcs⟩; wp_run; iframe; iright; iexists bNew
      rw [show slistHead ((init ++ [(bL, dL, sL)]) ++ [(bNew, .ptr bd 0 0 (s.length + 1), s)]) = .ptr bH 0 0 16 by rw [← hbH]; cases init <;> rfl]
      isplitr; (ipureintro; rfl); iapply (slistSeg_snoc prog.tags (init ++ [(bL, dL, sL)]) bNew _ s _ .null).mpr
      isplitl [Hinit Hlo Hlsz Hlda Hlnx Hlcs]
      · iapply (slistSeg_snoc prog.tags init bL dL sL _ (.ptr bNew 0 0 16)).mpr; isplitl [Hinit]; iexact Hinit; dsimp only [slistNode]; wp_post
      · dsimp only [slistNode, heapCStr]; isplitr; (ipureintro; trivial); iframe; wp_post

theorem curl_slist_append_holds (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8))
    (M : Heaplet → Prop) (bd szd : Nat) (offd : Int) (s : List UInt8) (hM : ∀ h, M h → c99ReadableBlock bd szd h)
    (hTag : lookupRecord? prog.tags "curl_slist" = some slistLayout) (hGetLast : prog.findFn? ⟨some "slist.c", "slist_get_last"⟩ = some tu.fns[0]!)
    (hAppNodup : prog.findFn? ⟨none, "Curl_slist_append_nodup"⟩ = some tu.fns[1]!) (hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none)
    (hExtFree : prog.findFn? ⟨none, "free"⟩ = none) (hAlloc : AllocAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (slistAppendSpec prog ext xs M bd szd offd s) := by
  wp_start; dsimp only [slistGlobals, cstrdupGlobal, cfreeGlobal]
  iintro ⟨%lo, %hi, %hp, Hfuel, ⟨Hmal, Hfr, ⟨%strdupFn, ⟨%hcf, %hStrdup⟩, HsdPt⟩⟩, Hseg, HM, Hbs⟩
  obtain ⟨rfl, hnn, hl, hoff, hlo, hhi, hsz, hhi63⟩ := hp; have hSD := hStrdup M bd szd offd s hM
  wp_straight; wp_call strdupFn hSD; isplitl [HM Hbs]; (iexists lo, hi; wp_post)
  iintro %dup ⟨Hdup, HM, Hbs⟩; dsimp only [heapCStr]
  icases Hdup with (%hnull | ⟨%bDup, %hbd, HownD, HbsD⟩)
  · subst hnull; wp_bind; iintro Hfuel1; wp_run; wp_merge_fuel; iframe; isplitr; (ipureintro; exact ⟨hcf, hStrdup⟩); ileft; wp_post
  · obtain ⟨rfl, _, _⟩ := hbd; wp_bind; iintro Hfuel1
    have hNodup := Curl_slist_append_nodup_holds (GF := GF) prog ext xs (.ptr bDup 0 0 (s.length + 1)) s hTag hGetLast hExtMalloc hAlloc
    wp_straight; wp_call tu.fns[1]! hNodup; isplitl [Hfuel1 Hmal Hseg HownD HbsD]; (isplitr; (ipureintro; rfl); iframe; dsimp only [heapCStr]; iexists bDup; wp_post)
    iintro %rv ⟨Hfuel1, Hmal, Hres⟩; dsimp only [heapCStr]
    icases Hres with (⟨%hrv, Hseg, ⟨%bDup', %hbd', HownD', HbsD'⟩⟩ | ⟨%bNew, %hrv, Hseg'⟩)
    · subst hrv; wp_bind; iintro Hfuel2; obtain ⟨⟨rfl, _, _, _⟩, _, _⟩ := hbd'; wp_straight; wp_free hAlloc; wp_run; wp_merge_fuel; iframe; isplitr; (ipureintro; exact ⟨hcf, hStrdup⟩); ileft; wp_post
    · subst hrv; obtain ⟨bH, hbH⟩ := slistHead_nonempty xs (bNew, .ptr bDup 0 0 (s.length + 1), s); rw [hbH]; wp_bind; iintro Hfuel2; wp_run; wp_merge_fuel; iframe
      isplitr; (ipureintro; exact ⟨hcf, hStrdup⟩); iright; iexists bNew, (.ptr bDup 0 0 (s.length + 1)); rw [hbH]; wp_post

theorem curl_slist_free_all_holds (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8))
    (hTag : lookupRecord? prog.tags "curl_slist" = some slistLayout) (hExtFree : prog.findFn? ⟨none, "free"⟩ = none)
    (hAlloc : AllocAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (slistFreeAllSpec prog.tags xs) := by
  cases xs with
  | nil => wp_start; dsimp only [slistHead, slistMid]; iintro ⟨%h, Hfr, _⟩; subst h; wp_run; wp_post
  | cons hd tl =>
    wp_start; dsimp only [slistHead, slistMid]; iintro ⟨%h, Hfr, Hseg⟩; subst h; wp_straight
    wp_while (fun e => iprop(∃ b d s rem, ⌜e.vals "item" = some (.ptr b 0 0 16)⌝ ∗ cfreeGlobal prog.tags ∗
        slistSeg prog.tags ((b, d, s) :: rem) (.ptr b 0 0 16) .null)) (fun _ => cfreeGlobal prog.tags)
    · rcases hd with ⟨b0, d0, s0⟩; iexists b0, d0, s0, tl; isplitr; (ipureintro; rfl); iframe
    · iintro ⟨%b, %d, %s, %rem, %hit, Hfr, Hseg⟩ IH; dsimp only [slistSeg, slistNode, heapCStr, cfreeGlobal]
      icases Hseg with ⟨%_, ⟨%_, Hown, Hsz, Hda, Hnx, ⟨%bd, %hbd, HownD, HbsD⟩⟩, Hrem⟩; obtain ⟨rfl, _, _⟩ := hbd
      wp_step; wp_straight; wp_free hAlloc; wp_straight
      ihave Hbs16 := struct2_to_byteSlice (flDataOk hTag) (flNextOk hTag) (by simp [sizeofTy, CTy.unqual]) (by simp [sizeofTy, CTy.unqual]) $$ [$Hda $Hnx]; wp_free hAlloc
      cases rem with
      | nil => dsimp only [slistMid]; wp_run; iexact Hfr
      | cons h1 r1 => rcases h1 with ⟨b1, d1, s1⟩; dsimp only [slistMid]; wp_straight; wp_next IH; iexists b1, d1, s1, r1; isplitr; (ipureintro; rfl); isplitl [Hfr]; iexact Hfr; dsimp only [slistSeg, slistNode, heapCStr, slistMid]; iexact Hrem
    · iintro Hfr; wp_run; wp_post

theorem Curl_slist_duplicate_holds (prog : Program) (ext : ExtFn) (xs : List (Nat × AbsVal × List UInt8))
    (hTag : lookupRecord? prog.tags "curl_slist" = some slistLayout) (hGetLast : prog.findFn? ⟨some "slist.c", "slist_get_last"⟩ = some tu.fns[0]!)
    (hAppNodup : prog.findFn? ⟨none, "Curl_slist_append_nodup"⟩ = some tu.fns[1]!) (hAppend : prog.findFn? ⟨none, "curl_slist_append"⟩ = some tu.fns[2]!)
    (hFreeAll : prog.findFn? ⟨none, "curl_slist_free_all"⟩ = some tu.fns[4]!) (hExtMalloc : prog.findFn? ⟨none, "malloc"⟩ = none)
    (hExtFree : prog.findFn? ⟨none, "free"⟩ = none) (hAlloc : AllocAxioms (c99Logic (extRel ext))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (slistDuplicateSpec prog ext xs) := by
  have hFlNEq : fieldLayout? prog.tags "curl_slist" "next" = some { name := "next", offset := 8, ty := slistPtrTy } := by simp [fieldLayout?, hTag, slistLayout]
  wp_start; iintro ⟨⟨%hargs, Hfuel, Hgl, Hseg⟩, Hstk⟩; subst hargs
  cases newBlks with | nil => simp at hblksLen | cons bOut rest => cases rest with | cons _ _ => simp at hblksLen | nil =>
  simp only [stackLocalsHeap_cons_false, stackLocalsHeap_cons_true, stackLocalsHeap_nil, updateAddrs_cons_false, updateAddrs_cons_true, updateAddrs_nil, sizeofTy, alignofTy, show max 1 8 = 8 by decide] at *
  ihave Hsl := lift_stackLocal_single $$ Hstk
  icases stackSlot_of_alloc (tags := prog.tags) (ty := slistPtrTy) (by simp [sizeofTy, CTy.unqual]) (by omega) (by simp [alignofTy, CTy.unqual]) $$ Hsl with ⟨HownOut, HoutPt⟩
  wp_straight
  wp_while (fun e => iprop(∃ done rem outYs tb toff, ⌜xs = done ++ rem ∧ e.vals "inlist" = some (slistHead rem) ∧
      0 ≤ toff ∧ e.vals "tail" = some (.ptr tb toff toff.toNat (toff.toNat + 8)) ∧ e.addrs "outlist" = some (bOut, 8)⌝ ∗
      stackFuel 3 ∗ slistGlobals prog ext ∗ lift (c99BlockOwned bOut .stack 8) ∗ slistSeg prog.tags done (slistHead xs) (slistHead rem) ∗
      slistSeg prog.tags rem (slistHead rem) .null ∗ lift (c99PointsTo prog.tags tb toff slistPtrTy (some .null)) ∗ outTailWand prog.tags bOut tb toff outYs))
    (fun e => iprop(∃ outYs, ⌜e.addrs "outlist" = some (bOut, 8)⌝ ∗ stackFuel 3 ∗ slistGlobals prog ext ∗
      lift (c99BlockOwned bOut .stack 8) ∗ lift (c99PointsTo prog.tags bOut 0 slistPtrTy (some (slistHead outYs))) ∗
      slistSeg prog.tags xs (slistHead xs) .null ∗ slistSeg prog.tags outYs (slistHead outYs) .null))
  · iexists [], xs, [], bOut, 0; isplitr; (ipureintro; exact ⟨rfl, rfl, by omega, rfl, rfl⟩)
    dsimp only [slistSeg]; iframe; isplitr; (ipureintro; rfl); unfold outTailWand; iintro %p %_ Hp; dsimp only [slistSeg, slistMid]; wp_post
  · iintro ⟨%done, %rem, %outYs, %tb, %toff, %hinv, Hfuel, Hgl, HownOut, Hdone, Hrem, HtailPt, Hwand⟩ IH
    obtain ⟨hsp, hinl, htoff0, htl, houtAddr⟩ := hinv; cases rem with
    | nil =>
      dsimp only [slistHead, slistMid] at hinl
      icases (outTailWand_apply prog.tags bOut tb toff outYs .null trivial) $$ [$Hwand $HtailPt] with ⟨HoutPt, HoutSeg⟩
      wp_step; wp_run; iexists outYs; isplitr; (ipureintro; exact houtAddr); rw [hsp, List.append_nil]; dsimp only [slistHead]; rw [show slistMid [] .null = .null from rfl]; iframe
    | cons hd rem' =>
      rcases hd with ⟨b, d, s⟩; dsimp only [slistHead, slistMid] at hinl
      rw [show slistHead ((b, d, s) :: rem') = .ptr b 0 0 16 from rfl]; dsimp only [slistSeg, slistNode, heapCStr]
      icases Hrem with ⟨%_, ⟨%_, Hbo, Hbsz, Hbda, Hbnx, ⟨%bd, %hbd, HownD, HbsD⟩⟩, Hrem'⟩; obtain ⟨rfl, hnn, hl⟩ := hbd
      have hApp := curl_slist_append_holds (GF := GF) prog ext [] (c99BlockOwned bd .libcHeap (s.length + 1)) bd (s.length + 1) 0 s
        (fun _ h => c99Writable_readable _ _ _ (c99BlockOwned_writable _ _ _ _ h)) hTag hGetLast hAppNodup hExtMalloc hExtFree hAlloc
      wp_step; wp_straight; wp_call tu.fns[2]! hApp; isplitl [Hfuel Hgl HownD HbsD]
      · iexists 0, (s.length + 1); isplitr; (ipureintro; exact ⟨rfl, hnn, hl, by omega, by omega, by omega, by omega, by omega⟩); iframe; dsimp only [slistSeg, slistMid]; ipureintro; rfl
      iintro %tmp ⟨Hfuel, Hgl, HownD, HbsD, Hres⟩; icases Hres with (⟨%htmp, _⟩ | ⟨%bNew, %dNew, %htmp, HnewSeg⟩)
      · subst htmp; wp_bind; iintro Hfuel1
        icases (outTailWand_apply prog.tags bOut tb toff outYs .null trivial) $$ [$Hwand $HtailPt] with ⟨HoutPt, HoutSeg⟩
        have hFree := curl_slist_free_all_holds (GF := GF) prog ext outYs hTag hExtFree hAlloc; dsimp only [slistGlobals]; icases Hgl with ⟨Hmal, Hfr, Hsd⟩
        wp_straight; wp_call tu.fns[4]! hFree; iintro %_ ⟨%_, Hfr⟩; wp_bind; iintro Hfuel2
        ihave Hsr := stackSlot_to_stackRes (ty := slistPtrTy) (by simp [sizeofTy, CTy.unqual]) $$ [$HownOut $HoutPt]
        wp_run; isplitl [Hsr]; iexact Hsr; wp_merge_fuel; iframe
        isplitl [Hdone Hbo Hbsz Hbda Hbnx HownD HbsD Hrem']
        · rw [hsp]; iapply (slistSeg_append prog.tags done ((b, .ptr bd 0 0 (s.length + 1), s) :: rem') _ .null).mpr; dsimp only [slistMid]
          isplitl [Hdone]; iexact Hdone; dsimp only [slistSeg, slistNode, heapCStr, slistMid]; isplitr; (ipureintro; rfl)
          isplitr [Hrem']; (isplitr; (ipureintro; cases rem' <;> trivial); iframe; wp_post); iexact Hrem'
        · ileft; ipureintro; rfl
      · dsimp only [List.nil_append, slistHead, slistMid] at htmp; subst htmp; wp_bind; iintro Hfuel1
        rw [show slistHead ([] ++ [(bNew, dNew, s)]) = .ptr bNew 0 0 16 from rfl]
        dsimp only [List.nil_append, slistSeg, slistNode]; icases HnewSeg with ⟨%_, ⟨%_, Hno, Hnsz, Hnda, Hnnx, Hncs⟩, _⟩; wp_straight
        icases (outTailWand_apply prog.tags bOut tb toff outYs (.ptr bNew 0 0 16) trivial) $$ [$Hwand $HtailPt] with ⟨HoutPt, HsegOut⟩
        ihave HnewTailPt := fieldPt_elim (flNextOk hTag) $$ Hnnx
        wp_next IH; iexists (done ++ [(b, .ptr bd 0 0 (s.length + 1), s)]), rem', (outYs ++ [(bNew, dNew, s)]), bNew, 8
        isplitr; (ipureintro; exact ⟨by simpa [List.append_assoc] using hsp, rfl, by omega, rfl, houtAddr⟩); wp_merge_fuel; iframe
        isplitl [Hdone Hbo Hbsz Hbda Hbnx HownD HbsD]
        · iapply (slistSeg_snoc prog.tags done b (.ptr bd 0 0 (s.length + 1)) s _ _).mpr
          isplitl [Hdone]; iexact Hdone; dsimp only [slistNode, heapCStr]; isplitr; (ipureintro; cases rem' <;> trivial); iframe; wp_post
        isplitl [HnewTailPt]; (dsimp only [slistMid]; rw [show ((Int.toNat 0 + 8 : Nat) : Int) = 8 by decide] at *; iexact HnewTailPt)
        unfold outTailWand; iintro %p %hp Hp; rw [slistMid_append]; dsimp only [slistMid]; isplitl [HoutPt]; iexact HoutPt
        iapply (slistSeg_snoc prog.tags outYs bNew dNew s _ p).mpr; isplitl [HsegOut]; iexact HsegOut
        dsimp only [slistNode]; isplitr; (ipureintro; exact hp); iframe; unfold fieldPt; iexists { name := "next", offset := 8, ty := slistPtrTy }; isplitr; (ipureintro; exact flNextOk hTag); dsimp only; rw [show ((Int.toNat 0 + 8 : Nat) : Int) = 8 by decide]; iexact Hp
  · iintro ⟨%outYs, %houtAddr, Hfuel, Hgl, HownOut, HoutPt, Hseg, HoutSeg⟩; wp_straight
    ihave Hsr := stackSlot_to_stackRes (ty := slistPtrTy) (by simp [sizeofTy, CTy.unqual]) $$ [$HownOut $HoutPt]
    wp_run; isplitl [Hsr]; iexact Hsr; iframe; iright; iexists outYs; wp_post

end
end Curl.IrisProof.Slist
