import Logic.Auto
import Curl.Code.All.Lib__splay

/-!
# Core Splay Tree Verification for `curl/lib/splay.c` (`Curl.IrisProof.Splay.Tree`)

Pure BST model (`SplayModel`), Iris heap representation (`splayTree`), zipper invariants
(`splayZip`, `sameZip`), and verification of all 4 static tree routines in
`Curl.Code.All.Lib__splay.tu`: `splay`, `splayinsert`, `splaygetbest`, `splayremove`.
-/

namespace Curl.IrisProof.Splay

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Curl.Code.All.Lib__splay

local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

/-! ## Layouts, `same` chain, and `SplayModel` -/

abbrev treePtrTy : CTy := .ptr (.structTy "Curl_tree")

def curlTreeLayout : RecordLayout where
  tag := "Curl_tree"; isUnion := false; size := 40; align := 8
  fields := [{ name := "smaller", offset := 0, ty := treePtrTy }, { name := "larger", offset := 8, ty := treePtrTy },
    { name := "same", offset := 16, ty := treePtrTy }, { name := "key", offset := 24, ty := .int .i64 },
    { name := "id", offset := 32, ty := .int .u32 }, { name := "registered", offset := 36, ty := .int .u32, bitOffset? := some (0, 1) }]

abbrev sameSlot (s : Slot) : Slot := ⟨s.b, ((s.off.toNat + 16 : Nat) : Int), s.off.toNat + 16, s.off.toNat + 24⟩

private theorem sameSlot_ptr_eq {s : Slot} : AbsVal.ptr s.b (max s.off 0 + 16) (s.off.toNat + 16) (s.off.toNat + 24) = (sameSlot s).toPtr := by
  dsimp only [sameSlot, Slot.toPtr]; congr 1; omega

def sameHead : List (Slot × Nat) → AbsVal | [] => .null | (s, _) :: _ => s.toPtr
@[c_vc] theorem sameHead_nil : sameHead [] = .null := rfl
@[c_vc] theorem sameHead_cons (s : Slot) (id : Nat) (xs : List (Slot × Nat)) : sameHead ((s, id) :: xs) = s.toPtr := rfl

def sameMem (s : Slot) (xs : List (Slot × Nat)) : Prop := ∃ id, (s, id) ∈ xs
@[simp] theorem sameMem_nil (s : Slot) : sameMem s [] ↔ False := by simp [sameMem]
@[simp] theorem sameMem_cons (s s0 : Slot) (id0 : Nat) (xs : List (Slot × Nat)) : sameMem s ((s0, id0) :: xs) ↔ s = s0 ∨ sameMem s xs := by
  simp only [sameMem, List.mem_cons, Prod.mk.injEq]
  exact ⟨by rintro ⟨id, ⟨rfl, _⟩ | h⟩; exact .inl rfl; exact .inr ⟨id, h⟩, by rintro (rfl | ⟨id, h⟩); exact ⟨id0, .inl ⟨rfl, rfl⟩⟩; exact ⟨id, .inr h⟩⟩

inductive SplayModel where
  | leaf
  | node (root : Slot) (key : Int) (id : Nat) (same : List (Slot × Nat)) (smaller larger : SplayModel)

def SplayModel.rootPtr : SplayModel → AbsVal | .leaf => .null | .node s _ _ _ _ _ => s.toPtr
@[c_vc] theorem SplayModel.rootPtr_leaf : SplayModel.leaf.rootPtr = .null := rfl
@[c_vc] theorem SplayModel.rootPtr_node (s : Slot) (k : Int) (id : Nat) (sm : List (Slot × Nat)) (l r : SplayModel) : (SplayModel.node s k id sm l r).rootPtr = s.toPtr := rfl

def SplayModel.bst (lo hi : Int) : SplayModel → Prop
  | .leaf => True
  | .node _ k id same l r => -9223372036854775808 ≤ k ∧ k ≤ 9223372036854775807 ∧ lo < k ∧ k < hi ∧ id < 2 ^ 32 ∧ (∀ p ∈ same, p.2 < 2 ^ 32) ∧ l.bst lo k ∧ r.bst k hi

def SplayModel.hasKey (s : Slot) (k : Int) : SplayModel → Prop
  | .leaf => False
  | .node r rk _ same l r' => (s = r ∧ rk = k) ∨ (sameMem s same ∧ rk = k) ∨ l.hasKey s k ∨ r'.hasKey s k

@[c_vc] theorem evalCast_ptr_sameHead {ty : CTy} (xs : List (Slot × Nat)) : Interface.PureEval.evalCast (.ptr ty) (sameHead xs) = some (sameHead xs) := evalCast_ptr_of_isPtrOrNull (by cases xs <;> trivial)
@[c_vc] theorem evalCast_ptr_rootPtr {ty : CTy} (t : SplayModel) : Interface.PureEval.evalCast (.ptr ty) t.rootPtr = some t.rootPtr := evalCast_ptr_of_isPtrOrNull (by cases t <;> trivial)

theorem SplayModel.bst_mono {lo lo' hi hi' : Int} {t : SplayModel} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : t.bst lo hi) : t.bst lo' hi' := by
  induction t generalizing lo lo' hi hi' with | leaf => trivial | node _ k _ _ _ _ ihl ihr => obtain ⟨h1, h2, h3, h4, h5, h6, hl, hr⟩ := h; exact ⟨h1, h2, by omega, by omega, h5, h6, ihl hlo (Int.le_refl k) hl, ihr (Int.le_refl k) hhi hr⟩

theorem SplayModel.bst_empty_of_le {lo hi : Int} {t : SplayModel} (hle : hi ≤ lo + 1) (h : t.bst lo hi) : t = .leaf := by
  cases t with | leaf => rfl | node _ _ _ _ _ _ => obtain ⟨_, _, h1, h2, _⟩ := h; omega

theorem SplayModel.hasKey_props {lo hi : Int} {t : SplayModel} {s : Slot} {k : Int} (hbst : t.bst lo hi) (hmem : t.hasKey s k) :
    lo < k ∧ k < hi ∧ -9223372036854775808 ≤ k ∧ k ≤ 9223372036854775807 := by
  induction t generalizing lo hi with
  | leaf => cases hmem
  | node _ _ _ _ _ _ ihl ihr =>
    obtain ⟨h1, h2, hlo, hhi, _, _, hl, hr⟩ := hbst
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hL | hR
    · exact ⟨hlo, hhi, h1, h2⟩
    · exact ⟨hlo, hhi, h1, h2⟩
    · have := ihl hl hL; omega
    · have := ihr hr hR; omega

/-! ## Heap representation (`treeNodeRaw`, `sameChain`, `splayTree`) & focus -/

def treeNodeRaw (tags : TypeEnv) (s : Slot) (sm? lg? sa? k? id? reg? : Option AbsVal) : IProp GF :=
  iprop(lift (c99BlkSizeGe s.b s.hi) ∗ fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "smaller" treePtrTy sm? ∗
    fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "larger" treePtrTy lg? ∗ fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "same" treePtrTy sa? ∗
    fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "key" (.int .i64) k? ∗ fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "id" (.int .u32) id? ∗
    bitfieldPt tags s.b s.off s.lo s.hi "Curl_tree" "registered" 0 1 (.int .u32) reg?)

def treeNodeUnreg (tags : TypeEnv) (s : Slot) : IProp GF := iprop(∃ sm? lg? sa? k? id?, treeNodeRaw tags s sm? lg? sa? k? id? (some (.int .u32 0)))

def sameChain (tags : TypeEnv) (k : Int) : List (Slot × Nat) → IProp GF
  | [] => iprop(emp)
  | (s, id) :: rest => iprop((∃ sm? lg?, treeNodeRaw tags s sm? lg? (some (sameHead rest)) (some (.int .i64 k)) (some (.int .u32 id)) (some (.int .u32 1))) ∗ sameChain tags k rest)

def splayTree (tags : TypeEnv) : SplayModel → IProp GF
  | .leaf => iprop(emp)
  | .node s k id sm l r => iprop(treeNodeRaw tags s (some l.rootPtr) (some r.rootPtr) (some (sameHead sm)) (some (.int .i64 k)) (some (.int .u32 id)) (some (.int .u32 1)) ∗ sameChain tags k sm ∗ splayTree tags l ∗ splayTree tags r)

def nodeKeyReg (tags : TypeEnv) (s : Slot) (k : Int) : IProp GF :=
  iprop(lift (c99BlkSizeGe s.b s.hi) ∗ fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "key" (.int .i64) (some (.int .i64 k)) ∗ bitfieldPt tags s.b s.off s.lo s.hi "Curl_tree" "registered" 0 1 (.int .u32) (some (.int .u32 1)))

private abbrev zipFld (isL : Bool) : String := if isL then "larger" else "smaller"

local macro "splay_pack" : tactic =>
  `(tactic| ((try dsimp only [splayTree, sameChain, zipFld]); (try unfold treeNodeRaw); (try unfold nodeKeyReg); (try simp only [SplayModel.rootPtr_leaf]); (try simp only [SplayModel.rootPtr_node]); (try simp only [sameHead_nil]); (try simp only [sameHead_cons]); (try simp only [Bool.false_eq_true, ↓reduceIte]); (try simp only [↓reduceIte]); iframe))

private theorem mem_rotR {kL kR tgt : Slot → Int → Prop} {c y : Slot} {ck yk : Int} {cid yid : Nat} {csm ysm : List (Slot × Nat)} {yL yR cR : SplayModel}
    (h : ∀ s k, kL s k ∨ kR s k ∨ (SplayModel.node c ck cid csm (.node y yk yid ysm yL yR) cR).hasKey s k ↔ tgt s k) :
    (∀ s k, kL s k ∨ kR s k ∨ (SplayModel.node y yk yid ysm yL (.node c ck cid csm yR cR)).hasKey s k ↔ tgt s k) ∧
    (∀ s k, kL s k ∨ (kR s k ∨ (s = y ∧ yk = k) ∨ (sameMem s ysm ∧ yk = k) ∨ (SplayModel.node c ck cid csm yR cR).hasKey s k) ∨ yL.hasKey s k ↔ tgt s k) :=
  ⟨fun s k => by have := h s k; simp only [SplayModel.hasKey] at this ⊢; grind, fun s k => by have := h s k; simp only [SplayModel.hasKey] at this ⊢; grind⟩
private theorem mem_rotL {kL kR tgt : Slot → Int → Prop} {c y : Slot} {ck yk : Int} {cid yid : Nat} {csm ysm : List (Slot × Nat)} {cL yL yR : SplayModel}
    (h : ∀ s k, kL s k ∨ kR s k ∨ (SplayModel.node c ck cid csm cL (.node y yk yid ysm yL yR)).hasKey s k ↔ tgt s k) :
    (∀ s k, kL s k ∨ kR s k ∨ (SplayModel.node y yk yid ysm (.node c ck cid csm cL yL) yR).hasKey s k ↔ tgt s k) ∧
    (∀ s k, (kL s k ∨ (s = y ∧ yk = k) ∨ (sameMem s ysm ∧ yk = k) ∨ (SplayModel.node c ck cid csm cL yL).hasKey s k) ∨ kR s k ∨ yR.hasKey s k ↔ tgt s k) :=
  ⟨fun s k => by have := h s k; simp only [SplayModel.hasKey] at this ⊢; grind, fun s k => by have := h s k; simp only [SplayModel.hasKey] at this ⊢; grind⟩
private theorem mem_step {kL kR tgt : Slot → Int → Prop} {c : Slot} {ck : Int} {cid : Nat} {csm : List (Slot × Nat)} {cL cR : SplayModel}
    (h : ∀ s k, kL s k ∨ kR s k ∨ (SplayModel.node c ck cid csm cL cR).hasKey s k ↔ tgt s k) :
    (∀ s k, kL s k ∨ (kR s k ∨ (s = c ∧ ck = k) ∨ (sameMem s csm ∧ ck = k) ∨ cR.hasKey s k) ∨ cL.hasKey s k ↔ tgt s k) ∧
    (∀ s k, (kL s k ∨ (s = c ∧ ck = k) ∨ (sameMem s csm ∧ ck = k) ∨ cL.hasKey s k) ∨ kR s k ∨ cR.hasKey s k ↔ tgt s k) :=
  ⟨fun s k => by have := h s k; simp only [SplayModel.hasKey] at this ⊢; grind, fun s k => by have := h s k; simp only [SplayModel.hasKey] at this ⊢; grind⟩

local macro "splay_mem " h:ident : tactic => `(tactic| (intro s k; have h_ := $h s k; simp only [SplayModel.hasKey, sameMem_nil, sameMem_cons] at h_ ⊢; grind))

private theorem treeNodeRaw_to_unreg {tags : TypeEnv} {s : Slot} {sm? lg? sa? k? id? : Option AbsVal} :
    treeNodeRaw (GF := GF) tags s sm? lg? sa? k? id? (some (.int .u32 0)) ⊢ treeNodeUnreg tags s := by
  iintro H; unfold treeNodeUnreg; iexists sm?, lg?, sa?, k?, id?; iexact H

private theorem sameChain_focus {tags : TypeEnv} {k : Int} {s : Slot} : ∀ {xs : List (Slot × Nat)}, sameMem s xs →
    sameChain (GF := GF) tags k xs ⊢ iprop(nodeKeyReg tags s k ∗ (nodeKeyReg tags s k -∗ sameChain tags k xs))
  | [], h => by simp at h
  | (_, _) :: _, hmem => by
    rcases (sameMem_cons _ _ _ _).mp hmem with rfl | hTail
    · dsimp only [sameChain, treeNodeRaw]; iintro ⟨⟨%sm?, %lg?, Hge, Hsm, Hlg, Hsa, Hk, Hid, Hreg⟩, Hrest⟩
      isplitl [Hge Hk Hreg]; (· splay_pack); iintro Hkr; dsimp only [nodeKeyReg]; icases Hkr with ⟨Hge, Hk, Hreg⟩; isplitr [Hrest]; (· iexists sm?, lg?; splay_pack); iexact Hrest
    · dsimp only [sameChain]; iintro ⟨Hn0, Hrest⟩; icases sameChain_focus hTail $$ Hrest with ⟨Hkr, Hw⟩; isplitl [Hkr]; (· iexact Hkr); iintro Hkr; ihave Hrest := Hw $$ Hkr; iframe

theorem splayTree_focus {tags : TypeEnv} {s : Slot} {k : Int} : ∀ {t : SplayModel}, t.hasKey s k →
    splayTree (GF := GF) tags t ⊢ iprop(nodeKeyReg tags s k ∗ (nodeKeyReg tags s k -∗ splayTree tags t))
  | .leaf, h => by cases h
  | .node _ _ _ _ _ _, hmem => by
    rcases hmem with ⟨rfl, rfl⟩ | ⟨hsm, rfl⟩ | hL | hR
    · dsimp only [splayTree, treeNodeRaw]; iintro ⟨⟨Hge, Hsm, Hlg, Hsa, Hk, Hid, Hreg⟩, Hch, Hl, Hr⟩; isplitl [Hge Hk Hreg]; (· splay_pack); iintro Hkr; dsimp only [nodeKeyReg]; icases Hkr with ⟨Hge, Hk, Hreg⟩; splay_pack
    · dsimp only [splayTree]; iintro ⟨Hn, Hch, Hl, Hr⟩; icases sameChain_focus hsm $$ Hch with ⟨Hkr, Hw⟩; isplitl [Hkr]; (· iexact Hkr); iintro Hkr; ihave Hch := Hw $$ Hkr; iframe
    · dsimp only [splayTree]; iintro ⟨Hn, Hch, Hl, Hr⟩; icases splayTree_focus hL $$ Hl with ⟨Hkr, Hw⟩; isplitl [Hkr]; (· iexact Hkr); iintro Hkr; ihave Hl := Hw $$ Hkr; iframe
    · dsimp only [splayTree]; iintro ⟨Hn, Hch, Hl, Hr⟩; icases splayTree_focus hR $$ Hr with ⟨Hkr, Hw⟩; isplitl [Hkr]; (· iexact Hkr); iintro Hkr; ihave Hr := Hw $$ Hkr; iframe

/-! ## Unified zippers for `splay` (`splayZip`) and `same` chains (`sameZip`) -/

private abbrev splayZipWand (tags : TypeEnv) (bN : Nat) (isL : Bool) (bnd key : Int) (slot : Slot) (cur : Int) (isE : Bool) (ks : Slot → Int → Prop) : IProp GF :=
  iprop(∀ (mid : Int) (tC : SplayModel) (_ : if isL then (isE = true ∨ cur < mid) ∧ mid ≤ key ∧ tC.bst cur mid else (isE = true ∨ mid < cur) ∧ key ≤ mid ∧ tC.bst mid cur),
    fieldPt tags slot.b slot.off slot.lo slot.hi "Curl_tree" (zipFld isL) treePtrTy (some tC.rootPtr) -∗ splayTree tags tC -∗
    ∃ T' : SplayModel, ⌜(if isL then T'.bst bnd (min mid key) else T'.bst (max mid key) bnd) ∧ (∀ s k, T'.hasKey s k ↔ ks s k ∨ tC.hasKey s k)⌝ ∗
      fieldPt tags bN 0 0 40 "Curl_tree" (zipFld isL) treePtrTy (some T'.rootPtr) ∗ splayTree tags T')

private abbrev splayZipBody (tags : TypeEnv) (bN : Nat) (isL : Bool) (bnd key : Int) (slot : Slot) (cur : Int) (isE : Bool) (ks : Slot → Int → Prop) : IProp GF :=
  iprop(⌜if isL then (isE = false → cur < key) ∧ bnd ≤ cur else (isE = false → key < cur) ∧ cur ≤ bnd⌝ ∗ lift (c99BlkSizeGe slot.b slot.hi) ∗
    (∃ v?, fieldPt tags slot.b slot.off slot.lo slot.hi "Curl_tree" (zipFld isL) treePtrTy v?) ∗ splayZipWand tags bN isL bnd key slot cur isE ks)

private def splayZip (tags : TypeEnv) (bN : Nat) (isL : Bool) (bnd key : Int) (slot : Slot) (cur : Int) (isE : Bool) (ks : Slot → Int → Prop) : IProp GF :=
  splayZipBody tags bN isL bnd key slot cur isE ks

private theorem splayZip_open {tags : TypeEnv} {bN : Nat} {isL : Bool} {bnd key : Int} {slot : Slot} {cur : Int} {isE : Bool} {ks : Slot → Int → Prop} :
    splayZip (GF := GF) tags bN isL bnd key slot cur isE ks ⊢ splayZipBody tags bN isL bnd key slot cur isE ks := by unfold splayZip; iintro H; iexact H

private theorem splayZip_init {tags : TypeEnv} {bN : Nat} (isL : Bool) (bnd key : Int) {v? : Option AbsVal} :
    iprop(lift (GF := GF) (c99BlkSizeGe bN 40) ∗ fieldPt tags bN 0 0 40 "Curl_tree" (zipFld isL) treePtrTy v?)
    ⊢ splayZip tags bN isL bnd key ⟨bN, 0, 0, 40⟩ bnd true (fun _ _ => False) := by
  iintro ⟨Hge, Hf⟩; unfold splayZip splayZipBody splayZipWand
  wp_pure (by cases isL <;> exact ⟨(fun h => by cases h), Int.le_refl bnd⟩); isplitl [Hge]; (· iexact Hge); isplitl [Hf]; (· iexists v?; iexact Hf)
  iintro %mid %tC %hc Hf' HtC; iexists tC; isplitr
  · ipureintro; cases isL
    · obtain ⟨_, h, hbt⟩ := hc; exact ⟨by change tC.bst (max mid key) bnd; rwa [show max mid key = mid by omega], fun _ _ => by grind⟩
    · obtain ⟨_, h, hbt⟩ := hc; exact ⟨by change tC.bst bnd (min mid key); rwa [show min mid key = mid by omega], fun _ _ => by grind⟩
  · iframe

private theorem splayZip_step {tags : TypeEnv} (bN : Nat) (isL : Bool) (slot r : Slot) (ks : Slot → Int → Prop) (v? : Option AbsVal) {bnd key cur rk : Int}
    {isE : Bool} {rid : Nat} {rsm : List (Slot × Nat)} {sub : SplayModel}
    (hZ : if isL then (isE = false → cur < key) ∧ bnd ≤ cur else (isE = false → key < cur) ∧ cur ≤ bnd)
    (hkLo : -9223372036854775808 ≤ rk) (hkHi : rk ≤ 9223372036854775807) (hOrd : if isL then cur < rk ∧ rk < key else rk < cur ∧ key < rk)
    (hid : rid < 2 ^ 32) (hsm : ∀ p ∈ rsm, p.2 < 2 ^ 32) (hSub : if isL then sub.bst cur rk else sub.bst rk cur) :
    iprop(fieldPt tags slot.b slot.off slot.lo slot.hi "Curl_tree" (zipFld isL) treePtrTy (some r.toPtr) ∗ splayZipWand tags bN isL bnd key slot cur isE ks ∗
      treeNodeRaw tags r (if isL then some sub.rootPtr else v?) (if isL then v? else some sub.rootPtr) (some (sameHead rsm)) (some (.int .i64 rk)) (some (.int .u32 rid)) (some (.int .u32 1)) ∗
      sameChain tags rk rsm ∗ splayTree tags sub)
    ⊢ splayZip (GF := GF) tags bN isL bnd key r rk false (fun s k => ks s k ∨ (s = r ∧ rk = k) ∨ (sameMem s rsm ∧ rk = k) ∨ sub.hasKey s k) := by
  iintro ⟨Hf0, Hw, Hn, HrCh, Hsub⟩; simp only [treeNodeRaw]; icases Hn with ⟨HgeR, HrSm, HrLg, HrSa, HrK, HrId, HrReg⟩; icases lift_blkSizeGe_dup $$ HgeR with ⟨HgeR1, HgeR2⟩
  cases isL <;> simp only [zipFld, Bool.false_eq_true, ↓reduceIte] at hZ hOrd hSub ⊢ <;> (unfold splayZip splayZipBody splayZipWand; simp only [zipFld, Bool.false_eq_true, ↓reduceIte]; wp_pure ⟨fun _ => hOrd.2, by omega⟩; isplitl [HgeR1]; (· iexact HgeR1))
  · isplitl [HrSm]; (· iexists v?; iexact HrSm); iintro %mid %tC %hc HrSm HtC; obtain ⟨hlt, hge, hbt⟩ := hc; have hLtRk : mid < rk := by rcases hlt with h | h; cases h; exact h
    ihave HT : splayTree tags (.node r rk rid rsm tC sub) $$ [HgeR2 HrSm HrLg HrSa HrK HrId HrReg HrCh HtC Hsub]; · splay_pack
    icases Hw $$ %mid %(.node r rk rid rsm tC sub) %⟨.inr (by omega), hge, hkLo, hkHi, hLtRk, hOrd.1, hid, hsm, hbt, hSub⟩ [Hf0] HT with ⟨%R', ⟨%hRbst, %hRmem⟩, HnSm, HR'⟩; · (dsimp only [SplayModel.rootPtr]; iexact Hf0)
    iexists R'; wp_pure ⟨hRbst, by splay_mem hRmem⟩; iframe
  · isplitl [HrLg]; (· iexists v?; iexact HrLg); iintro %mid %tC %hc HrLg HtC; obtain ⟨hgt, hle, hbt⟩ := hc; have hRkLt : rk < mid := by rcases hgt with h | h; cases h; exact h
    ihave HT : splayTree tags (.node r rk rid rsm sub tC) $$ [HgeR2 HrSm HrLg HrSa HrK HrId HrReg HrCh Hsub HtC]; · splay_pack
    icases Hw $$ %mid %(.node r rk rid rsm sub tC) %⟨.inr (by omega), hle, hkLo, hkHi, hOrd.1, hRkLt, hid, hsm, hSub, hbt⟩ [Hf0] HT with ⟨%L', ⟨%hLbst, %hLmem⟩, HnLg, HL'⟩; · (dsimp only [SplayModel.rootPtr]; iexact Hf0)
    iexists L'; wp_pure ⟨hLbst, by splay_mem hLmem⟩; iframe

private abbrev sameZipWand (tags : TypeEnv) (k : Int) (r p : Slot) (P Q : List (Slot × Nat) → Prop) : IProp GF :=
  iprop(∀ (xs' : List (Slot × Nat)) (_ : (∀ q ∈ xs', q.2 < 2 ^ 32) ∧ P xs'),
    lift (c99PointsTo tags p.b p.off treePtrTy (some (sameHead xs'))) -∗ sameChain tags k xs' -∗
    ∃ sm' : List (Slot × Nat), ⌜(∀ q ∈ sm', q.2 < 2 ^ 32) ∧ Q sm'⌝ ∗ lift (c99BlkSizeGe r.b r.hi) ∗ fieldPt tags r.b r.off r.lo r.hi "Curl_tree" "same" treePtrTy (some (sameHead sm')) ∗ sameChain tags k sm')

private def sameZip (tags : TypeEnv) (k : Int) (r p : Slot) (P Q : List (Slot × Nat) → Prop) : IProp GF :=
  iprop(⌜0 ≤ p.off ∧ p.lo ≤ p.off.toNat ∧ p.off.toNat + 8 ≤ p.hi⌝ ∗ lift (c99BlkSizeGe p.b p.hi) ∗ sameZipWand tags k r p P Q)

private theorem sameField_open {tags : TypeEnv} {s : Slot} {v? : Option AbsVal} (hTr : lookupRecord? tags "Curl_tree" = some curlTreeLayout) :
    iprop(lift (GF := GF) (c99BlkSizeGe s.b s.hi) ∗ fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "same" treePtrTy v?)
    ⊢ iprop(⌜0 ≤ (sameSlot s).off ∧ (sameSlot s).lo ≤ (sameSlot s).off.toNat ∧ (sameSlot s).off.toNat + 8 ≤ (sameSlot s).hi⌝ ∗
        lift (c99BlkSizeGe (sameSlot s).b (sameSlot s).hi) ∗ lift (c99BlkSizeGe s.b s.hi) ∗ lift (c99PointsTo tags (sameSlot s).b (sameSlot s).off treePtrTy v?) ∗
        (∀ w?, lift (c99PointsTo tags (sameSlot s).b (sameSlot s).off treePtrTy w?) -∗ fieldPt tags s.b s.off s.lo s.hi "Curl_tree" "same" treePtrTy w?)) := by
  have hFl : fieldLayout? tags "Curl_tree" "same" = some { name := "same", offset := 16, ty := treePtrTy } := by simp [fieldLayout?, hTr, curlTreeLayout]
  have hSz8 : sizeofTy tags treePtrTy = 8 := by simp [sizeofTy]
  iintro ⟨Hge, Hsa⟩; icases lift_blkSizeGe_dup $$ Hge with ⟨Hge1, Hge2⟩; icases fieldPt_open_ptr hFl $$ Hsa with ⟨⟨%ho0, %hlo, %hhi⟩, Hp, Hw⟩; simp only [hSz8] at hhi
  wp_pure (by dsimp only [sameSlot]; exact ⟨by omega, by omega, by omega⟩); ihave Hge1 := lift_blkSizeGe_mono (hi' := (sameSlot s).hi) (by dsimp only [sameSlot]; omega) $$ Hge1; iframe

private theorem sameZip_init {tags : TypeEnv} {k : Int} {r : Slot} {rsm : List (Slot × Nat)} {Q : List (Slot × Nat) → Prop} (hTr : lookupRecord? tags "Curl_tree" = some curlTreeLayout) :
    iprop(lift (GF := GF) (c99BlkSizeGe r.b r.hi) ∗ fieldPt tags r.b r.off r.lo r.hi "Curl_tree" "same" treePtrTy (some (sameHead rsm)))
    ⊢ iprop(lift (c99PointsTo tags (sameSlot r).b (sameSlot r).off treePtrTy (some (sameHead rsm))) ∗ sameZip tags k r (sameSlot r) Q Q) := by
  iintro H; icases sameField_open hTr $$ H with ⟨%hb, Hge1, Hge2, Hp0, Hw0⟩; isplitl [Hp0]; (· iexact Hp0); unfold sameZip sameZipWand; wp_pure hb; isplitl [Hge1]; (· iexact Hge1)
  iintro %xs' %hP Hp' Hxs'; iexists xs'; wp_pure hP; isplitl [Hge2]; (· iexact Hge2); isplitl [Hw0 Hp']; (· iapply Hw0 $$ Hp'); iexact Hxs'

private theorem sameZip_step {tags : TypeEnv} {k : Int} (r p sHd : Slot) {idHd : Nat} {tl : List (Slot × Nat)} (P P' Q : List (Slot × Nat) → Prop) {smH? lgH? : Option AbsVal}
    (hTr : lookupRecord? tags "Curl_tree" = some curlTreeLayout) (hid : idHd < 2 ^ 32) (hStep : ∀ xs', P' xs' → P ((sHd, idHd) :: xs')) :
    iprop(sameZipWand tags k r p P Q ∗ lift (c99PointsTo tags p.b p.off treePtrTy (some sHd.toPtr)) ∗ treeNodeRaw tags sHd smH? lgH? (some (sameHead tl)) (some (.int .i64 k)) (some (.int .u32 idHd)) (some (.int .u32 1)))
    ⊢ iprop(lift (c99PointsTo tags (sameSlot sHd).b (sameSlot sHd).off treePtrTy (some (sameHead tl))) ∗ sameZip tags k r (sameSlot sHd) P' Q) := by
  iintro ⟨Hw, HpP, Hn⟩; simp only [treeNodeRaw]; icases Hn with ⟨HgeH, HhSm, HhLg, HhSa, HhK, HhId, HhReg⟩; icases sameField_open hTr $$ [$HgeH $HhSa] with ⟨%hb, Hge1, Hge2, Hp', HwH⟩
  isplitl [Hp']; (· iexact Hp'); unfold sameZip sameZipWand; wp_pure hb; isplitl [Hge1]; (· iexact Hge1); iintro %xs' %hxs Hp'' Hxs'; obtain ⟨hxsId, hxsP'⟩ := hxs
  ihave Hch : sameChain tags k ((sHd, idHd) :: xs') $$ [Hge2 HhSm HhLg HwH Hp'' HhK HhId HhReg Hxs']; · (dsimp only [sameChain]; isplitr [Hxs']; (· iexists smH?, lgH?; ihave HhSa := HwH $$ Hp''; splay_pack); iexact Hxs')
  iapply Hw $$ %((sHd, idHd) :: xs') %(⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact hid; exact hxsId q hq, hStep xs' hxsP'⟩) [HpP] Hch; dsimp only [sameHead]; iexact HpP

/-! ## Specifications & Proofs of the 4 Static Tree Functions -/

def splaySpec (tags : TypeEnv) (lo hi key : Int) (t : SplayModel) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [.int .i64 key, t.rootPtr] ∧ -9223372036854775808 ≤ key ∧ key ≤ 9223372036854775807 ∧ t.bst lo hi⌝ ∗ splayTree tags t)
  post _ rv := iprop((⌜t = .leaf ∧ rv = .null⌝) ∨ (∃ (r : Slot) (rk : Int) (rid : Nat) (rsm : List (Slot × Nat)) (L' R' : SplayModel), ⌜rv = r.toPtr ∧ (SplayModel.node r rk rid rsm L' R').bst lo hi ∧ L'.bst lo (min rk key) ∧ R'.bst (max rk key) hi ∧ (∀ s k, (SplayModel.node r rk rid rsm L' R').hasKey s k ↔ t.hasKey s k)⌝ ∗ splayTree tags (.node r rk rid rsm L' R')))

def splayinsertSpec (tags : TypeEnv) (lo hi key : Int) (t : SplayModel) (node : Slot) (id : Nat) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [.int .i64 key, t.rootPtr, node.toPtr, .int .u32 id] ∧ -9223372036854775808 ≤ key ∧ key ≤ 9223372036854775807 ∧ lo < key ∧ key < hi ∧ id < 2 ^ 32 ∧ t.bst lo hi⌝ ∗ stackFuel 1 ∗ splayTree tags t ∗ treeNodeUnreg tags node)
  post _ rv := iprop(∃ t' : SplayModel, ⌜rv = t'.rootPtr ∧ t'.bst lo hi ∧ (∀ s k, t'.hasKey s k ↔ (s = node ∧ k = key) ∨ t.hasKey s k)⌝ ∗ stackFuel 1 ∗ splayTree tags t')

def splaygetbestSpec (tags : TypeEnv) (lo hi key : Int) (t : SplayModel) (remP : Slot) (oldRem? : Option AbsVal) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [.int .i64 key, t.rootPtr, remP.toPtr] ∧ -9223372036854775808 ≤ key ∧ key ≤ 9223372036854775807 ∧ -9223372036854775809 ≤ lo ∧ t.bst lo hi ∧ 0 ≤ remP.off ∧ remP.lo ≤ remP.off.toNat ∧ remP.off.toNat + 8 ≤ remP.hi⌝ ∗ stackFuel 1 ∗ splayTree tags t ∗ lift (c99BlkSizeGe remP.b remP.hi) ∗ lift (c99PointsTo tags remP.b remP.off treePtrTy oldRem?))
  post _ rv := iprop(∃ t' : SplayModel, ⌜rv = t'.rootPtr ∧ t'.bst lo hi⌝ ∗ stackFuel 1 ∗ splayTree tags t' ∗ lift (c99BlkSizeGe remP.b remP.hi) ∗ ((⌜∀ s k, t'.hasKey s k ↔ t.hasKey s k⌝ ∗ lift (c99PointsTo tags remP.b remP.off treePtrTy (some .null))) ∨ (∃ (rem : Slot) (remK : Int) (remId : Nat) (sm? lg? : Option AbsVal), ⌜remId < 2 ^ 32 ∧ t.hasKey rem remK ∧ remK ≤ key ∧ (∀ s k, t'.hasKey s k ∨ (s = rem ∧ k = remK) ↔ t.hasKey s k)⌝ ∗ lift (c99PointsTo tags remP.b remP.off treePtrTy (some rem.toPtr)) ∗ treeNodeRaw tags rem sm? lg? (some .null) (some (.int .i64 remK)) (some (.int .u32 remId)) (some (.int .u32 0)))))

def splayremoveSpec (tags : TypeEnv) (lo hi : Int) (t : SplayModel) (rem : Slot) (remK : Int) (newP : Slot) (oldNew? : Option AbsVal) : FnSpec (GF := GF) where
  pre args := iprop(⌜args = [t.rootPtr, rem.toPtr, newP.toPtr] ∧ t.bst lo hi ∧ t.hasKey rem remK ∧ 0 ≤ newP.off ∧ newP.lo ≤ newP.off.toNat ∧ newP.off.toNat + 8 ≤ newP.hi⌝ ∗ stackFuel 1 ∗ splayTree tags t ∗ lift (c99BlkSizeGe newP.b newP.hi) ∗ lift (c99PointsTo tags newP.b newP.off treePtrTy oldNew?))
  post _ rv := iprop(∃ t' : SplayModel, ⌜rv = .int .i32 0 ∧ t'.bst lo hi ∧ (∀ s k, t'.hasKey s k ∨ (s = rem ∧ k = remK) ↔ t.hasKey s k)⌝ ∗ stackFuel 1 ∗ splayTree tags t' ∗ treeNodeUnreg tags rem ∗ lift (c99BlkSizeGe newP.b newP.hi) ∗ lift (c99PointsTo tags newP.b newP.off treePtrTy (some t'.rootPtr)))

section Proofs
variable (prog : Program) (ext : ExtFn)

theorem splay_localsFit (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout) : localsFit prog.tags tu.fns[4]!.locals :=
  localsFit_of_ty (ty := .structTy "Curl_tree") (sz := 40) (by simp [sizeofTy, hTr, curlTreeLayout]) (by decide) (by decide)

theorem splay_holds (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout) (lo hi key : Int) (t : SplayModel) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (splaySpec prog.tags lo hi key t) := by
  have hSzTr : sizeofTy prog.tags (.structTy "Curl_tree") = 40 := by simp [sizeofTy, hTr, curlTreeLayout]
  have hAlTr : alignofTy prog.tags (.structTy "Curl_tree") = 8 := by simp [alignofTy, hTr, curlTreeLayout]
  have hOkSm : FieldOk prog.tags 0 0 40 "Curl_tree" "smaller" treePtrTy { name := "smaller", offset := 0, ty := treePtrTy } := ⟨by simp [fieldLayout?, hTr, curlTreeLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]⟩
  have hOkLg : FieldOk prog.tags 0 0 40 "Curl_tree" "larger" treePtrTy { name := "larger", offset := 8, ty := treePtrTy } := ⟨by simp [fieldLayout?, hTr, curlTreeLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy]⟩
  wp_start; iintro ⟨⟨⟨%ha, %hkLo, %hkHi, %hBst⟩, Ht⟩, Hstk⟩; subst ha; wp_stack1 newBlks hblksLen Hstk => bN (HoN, HaN, HbsN)
  cases t with
  | leaf => ihave HstkRes := stackRes_singleton (b := bN) (sz := 40) (by decide) $$ [$HoN $HbsN]; wp_run; isplitl [HstkRes]; (· iexact HstkRes); ileft; ipureintro; exact ⟨rfl, rfl⟩
  | node r0 k0 id0 sm0 l0 rr0 =>
    icases struct2_prefix_of_alloc (s0 := 8) (s1 := 8) (pad := 24) hOkSm hOkLg (by simp [sizeofTy, CTy.unqual]) (by simp [sizeofTy, CTy.unqual]) (by omega) (by omega) rfl (by simp [alignofTy, CTy.unqual]) (by simp [alignofTy, CTy.unqual]) (by simp [alignofTy, CTy.unqual]) $$ [$HoN $HaN $HbsN] with ⟨HoN, _, HgeN, HnSm, HnLg, HnTail⟩
    icases lift_blkSizeGe_dup $$ HgeN with ⟨HgeN1, HgeN2⟩; wp_to_while; let nSlot : Slot := ⟨bN, 0, 0, 40⟩
    let inv (done : Bool) (e : AbsEnv) : IProp GF := iprop(
      ∃ (lSlot rSlot cRoot : Slot) (loCur hiCur cKey : Int) (cId : Nat) (cSm : List (Slot × Nat)) (cL cR : SplayModel) (lE rE : Bool) (kL kR : Slot → Int → Prop),
        ⌜(SplayModel.node cRoot cKey cId cSm cL cR).bst loCur hiCur ∧ (done = true → (key < cKey ∧ cL = .leaf) ∨ (cKey < key ∧ cR = .leaf) ∨ key = cKey) ∧ (∀ s k, (kL s k ∨ kR s k ∨ (SplayModel.node cRoot cKey cId cSm cL cR).hasKey s k) ↔ (SplayModel.node r0 k0 id0 sm0 l0 rr0).hasKey s k) ∧ e.vals "l" = some lSlot.toPtr ∧ e.vals "r" = some rSlot.toPtr ∧ e.vals "root" = some cRoot.toPtr⌝ ∗
        splayZip prog.tags bN true lo key lSlot loCur lE kL ∗ splayZip prog.tags bN false hi key rSlot hiCur rE kR ∗ splayTree prog.tags (.node cRoot cKey cId cSm cL cR))
    wp_while (inv false) (inv true) keep [HgeN1 HgeN2 HnSm HnLg Ht]
    · ihave HLz : splayZip prog.tags bN true lo key nSlot lo true (fun _ _ => False) $$ [HgeN1 HnLg]; · (iapply splayZip_init (bN := bN) (v? := some .null) true lo key; simp only [zipFld, ↓reduceIte]; iframe)
      ihave HRz : splayZip prog.tags bN false hi key nSlot hi true (fun _ _ => False) $$ [HgeN2 HnSm]; · (iapply splayZip_init (bN := bN) (v? := some .null) false hi key; simp only [zipFld, Bool.false_eq_true, ↓reduceIte]; iframe)
      iexists nSlot, nSlot, r0, lo, hi, k0, id0, sm0, l0, rr0, true, true, (fun _ _ => False), (fun _ _ => False); wp_pure ⟨hBst, (fun h => by cases h), (fun _ _ => by grind), by wp_env_val, by wp_env_val, by wp_env_val⟩; iframe
    · iintro ⟨%lSlot, %rSlot, %cRoot, %loCur, %hiCur, %cKey, %cId, %cSm, %cL, %cR, %lE, %rE, %kL, %kR, ⟨%hCurBst, _, %hMemEq, %hlV, %hrV, %hrootV⟩, HLz, HRz, Hcur⟩ IH
      obtain ⟨hcKLo, hcKHi, hcLo, hcHi, hcId, hcSm, hcLBst, hcRBst⟩ := hCurBst
      dsimp only [splayTree]; simp only [treeNodeRaw]; icases Hcur with ⟨⟨HgeC, HcSm, HcLg, HcSa, HcK, HcId, HcReg⟩, HcCh, HcL, HcR⟩; wp_step; wp_straight
      by_cases hLt : key < cKey
      · cases cL with
        | leaf => wp_run; iexists lSlot, rSlot, cRoot, loCur, hiCur, cKey, cId, cSm, .leaf, cR, lE, rE, kL, kR; wp_pure ⟨⟨hcKLo, hcKHi, hcLo, hcHi, hcId, hcSm, trivial, hcRBst⟩, fun _ => .inl ⟨hLt, rfl⟩, hMemEq, hlV, hrV, hrootV⟩; splay_pack
        | node y yk yid ysm yL yR =>
          obtain ⟨hyKLo, hyKHi, hyLo, hyHi, hyId, hySm, hyLBst, hyRBst⟩ := hcLBst; dsimp only [splayTree]; simp only [treeNodeRaw]; icases HcL with ⟨⟨HgeY, HySm, HyLg, HySa, HyK, HyId, HyReg⟩, HyCh, HyL, HyR⟩; wp_straight
          by_cases hLtY : key < yk
          · cases yL with
            | leaf => wp_run; iexists lSlot, rSlot, y, loCur, hiCur, yk, yid, ysm, .leaf, (.node cRoot cKey cId cSm yR cR), lE, rE, kL, kR; wp_pure ⟨⟨hyKLo, hyKHi, hyLo, by omega, hyId, hySm, trivial, ⟨hcKLo, hcKHi, hyHi, hcHi, hcId, hcSm, hyRBst, hcRBst⟩⟩, fun _ => .inl ⟨hLtY, rfl⟩, (mem_rotR hMemEq).1, by wp_env_val, by wp_env_val, by wp_env_val⟩; splay_pack
            | node z zk zid zsm zL zR =>
              icases splayZip_open $$ HRz with ⟨%hRzP, HgeR, ⟨%rv?, HrSm⟩, HRw⟩; simp only [zipFld, Bool.false_eq_true, ↓reduceIte] at hRzP ⊢; wp_straight
              ihave HRz' := splayZip_step bN false rSlot y kR (some (SplayModel.node z zk zid zsm zL zR).rootPtr) hRzP hyKLo hyKHi ⟨by omega, hLtY⟩ hyId hySm (sub := .node cRoot cKey cId cSm yR cR) ⟨hcKLo, hcKHi, hyHi, hcHi, hcId, hcSm, hyRBst, hcRBst⟩ $$ [HrSm HRw HgeY HySm HyLg HySa HyK HyId HyReg HyCh HgeC HcSm HcLg HcSa HcK HcId HcReg HcCh HyR HcR]; · splay_pack
              wp_next IH; iexists lSlot, y, z, loCur, yk, zk, zid, zsm, zL, zR, lE, false, kL, (fun s k => kR s k ∨ (s = y ∧ yk = k) ∨ (sameMem s ysm ∧ yk = k) ∨ (SplayModel.node cRoot cKey cId cSm yR cR).hasKey s k); wp_pure ⟨hyLBst, (fun h => by cases h), (mem_rotR hMemEq).2, by wp_env_val, by wp_env_val, by wp_env_val⟩; iframe
          · icases splayZip_open $$ HRz with ⟨%hRzP, HgeR, ⟨%rv?, HrSm⟩, HRw⟩; simp only [zipFld, Bool.false_eq_true, ↓reduceIte] at hRzP ⊢; wp_straight
            ihave HRz' := splayZip_step bN false rSlot cRoot kR (some (SplayModel.node y yk yid ysm yL yR).rootPtr) hRzP hcKLo hcKHi ⟨hcHi, hLt⟩ hcId hcSm hcRBst $$ [HrSm HRw HgeC HcSm HcLg HcSa HcK HcId HcReg HcCh HcR]; · splay_pack
            wp_next IH; iexists lSlot, cRoot, y, loCur, cKey, yk, yid, ysm, yL, yR, lE, false, kL, (fun s k => kR s k ∨ (s = cRoot ∧ cKey = k) ∨ (sameMem s cSm ∧ cKey = k) ∨ cR.hasKey s k); wp_pure ⟨⟨hyKLo, hyKHi, hyLo, hyHi, hyId, hySm, hyLBst, hyRBst⟩, (fun h => by cases h), (mem_step hMemEq).1, by wp_env_val, by wp_env_val, by wp_env_val⟩; splay_pack
      · wp_straight; by_cases hGt : key > cKey
        · cases cR with
          | leaf => wp_run; iexists lSlot, rSlot, cRoot, loCur, hiCur, cKey, cId, cSm, cL, .leaf, lE, rE, kL, kR; wp_pure ⟨⟨hcKLo, hcKHi, hcLo, hcHi, hcId, hcSm, hcLBst, trivial⟩, fun _ => .inr (.inl ⟨hGt, rfl⟩), hMemEq, hlV, hrV, hrootV⟩; splay_pack
          | node y yk yid ysm yL yR =>
            obtain ⟨hyKLo, hyKHi, hyLo, hyHi, hyId, hySm, hyLBst, hyRBst⟩ := hcRBst; dsimp only [splayTree]; simp only [treeNodeRaw]; icases HcR with ⟨⟨HgeY, HySm, HyLg, HySa, HyK, HyId, HyReg⟩, HyCh, HyL, HyR⟩; wp_straight
            by_cases hGtY : key > yk
            · cases yR with
              | leaf => wp_run; iexists lSlot, rSlot, y, loCur, hiCur, yk, yid, ysm, (.node cRoot cKey cId cSm cL yL), .leaf, lE, rE, kL, kR; wp_pure ⟨⟨hyKLo, hyKHi, by omega, hyHi, hyId, hySm, ⟨hcKLo, hcKHi, hcLo, hyLo, hcId, hcSm, hcLBst, hyLBst⟩, trivial⟩, fun _ => .inr (.inl ⟨hGtY, rfl⟩), (mem_rotL hMemEq).1, by wp_env_val, by wp_env_val, by wp_env_val⟩; splay_pack
              | node z zk zid zsm zL zR =>
                icases splayZip_open $$ HLz with ⟨%hLzP, HgeL, ⟨%lv?, HlLg⟩, HLw⟩; simp only [zipFld, ↓reduceIte] at hLzP ⊢; wp_straight
                ihave HLz' := splayZip_step bN true lSlot y kL (some (SplayModel.node z zk zid zsm zL zR).rootPtr) hLzP hyKLo hyKHi ⟨by omega, hGtY⟩ hyId hySm (sub := .node cRoot cKey cId cSm cL yL) ⟨hcKLo, hcKHi, hcLo, hyLo, hcId, hcSm, hcLBst, hyLBst⟩ $$ [HlLg HLw HgeY HySm HyLg HySa HyK HyId HyReg HyCh HgeC HcSm HcLg HcSa HcK HcId HcReg HcCh HcL HyL]; · splay_pack
                wp_next IH; iexists y, rSlot, z, yk, hiCur, zk, zid, zsm, zL, zR, false, rE, (fun s k => kL s k ∨ (s = y ∧ yk = k) ∨ (sameMem s ysm ∧ yk = k) ∨ (SplayModel.node cRoot cKey cId cSm cL yL).hasKey s k), kR; wp_pure ⟨hyRBst, (fun h => by cases h), (mem_rotL hMemEq).2, by wp_env_val, by wp_env_val, by wp_env_val⟩; iframe
            · icases splayZip_open $$ HLz with ⟨%hLzP, HgeL, ⟨%lv?, HlLg⟩, HLw⟩; simp only [zipFld, ↓reduceIte] at hLzP ⊢; wp_straight
              ihave HLz' := splayZip_step bN true lSlot cRoot kL (some (SplayModel.node y yk yid ysm yL yR).rootPtr) hLzP hcKLo hcKHi ⟨hcLo, hGt⟩ hcId hcSm hcLBst $$ [HlLg HLw HgeC HcSm HcLg HcSa HcK HcId HcReg HcCh HcL]; · splay_pack
              wp_next IH; iexists cRoot, rSlot, y, cKey, hiCur, yk, yid, ysm, yL, yR, false, rE, (fun s k => kL s k ∨ (s = cRoot ∧ cKey = k) ∨ (sameMem s cSm ∧ cKey = k) ∨ cL.hasKey s k), kR; wp_pure ⟨⟨hyKLo, hyKHi, hyLo, hyHi, hyId, hySm, hyLBst, hyRBst⟩, (fun h => by cases h), (mem_step hMemEq).2, by wp_env_val, by wp_env_val, by wp_env_val⟩; splay_pack
        · wp_run; iexists lSlot, rSlot, cRoot, loCur, hiCur, cKey, cId, cSm, cL, cR, lE, rE, kL, kR; wp_pure ⟨⟨hcKLo, hcKHi, hcLo, hcHi, hcId, hcSm, hcLBst, hcRBst⟩, fun _ => .inr (.inr (by omega)), hMemEq, hlV, hrV, hrootV⟩; splay_pack
    iintro ⟨%lSlot, %rSlot, %cRoot, %loCur, %hiCur, %cKey, %cId, %cSm, %cL, %cR, %lE, %rE, %kL, %kR, ⟨%hCurBst, %hDone, %hMemEq, %hlV, %hrV, %hrootV⟩, HLz, HRz, Hcur⟩
    obtain ⟨hcKLo, hcKHi, hcLo, hcHi, hcId, hcSm, hcLBst, hcRBst⟩ := hCurBst; have hExit := hDone rfl
    dsimp only [splayTree]; unfold splayZip splayZipBody splayZipWand treeNodeRaw zipFld; simp only [Bool.false_eq_true, ↓reduceIte]
    icases HLz with ⟨⟨%hLEmp, %hLoLe⟩, HgeL, ⟨%lv?, HlLg⟩, HLw⟩; icases HRz with ⟨⟨%hREmp, %hHiLe⟩, HgeR, ⟨%rv?, HrSm⟩, HRw⟩
    icases Hcur with ⟨⟨HgeC, HcSm, HcLg, HcSa, HcK, HcId, HcReg⟩, HcCh, HcL, HcR⟩; wp_straight
    have hLcond : (lE = true ∨ loCur < min cKey key) ∧ min cKey key ≤ key ∧ cL.bst loCur (min cKey key) := ⟨by cases lE with | true => exact .inl rfl | false => exact .inr (by have := hLEmp rfl; omega), by omega, by rcases hExit with ⟨_, rfl⟩ | ⟨hgt, _⟩ | rfl; exact trivial; rwa [show min cKey key = cKey by omega]; rwa [show min key key = key by omega]⟩
    have hRcond : (rE = true ∨ max cKey key < hiCur) ∧ key ≤ max cKey key ∧ cR.bst (max cKey key) hiCur := ⟨by cases rE with | true => exact .inl rfl | false => exact .inr (by have := hREmp rfl; omega), by omega, by rcases hExit with ⟨hlt, _⟩ | ⟨_, rfl⟩ | rfl; rwa [show max cKey key = cKey by omega]; exact trivial; rwa [show max key key = key by omega]⟩
    icases HLw $$ %(min cKey key) %cL %hLcond HlLg HcL with ⟨%L', ⟨%hLBst, %hLMem⟩, HnLg, HL'⟩; icases HRw $$ %(max cKey key) %cR %hRcond HrSm HcR with ⟨%R', ⟨%hRBst, %hRMem⟩, HnSm, HR'⟩; wp_straight
    ihave HstkRes := struct2_prefix_to_stackRes (s0 := 8) (s1 := 8) hOkSm hOkLg (by simp [sizeofTy, CTy.unqual]) (by simp [sizeofTy, CTy.unqual]) (by decide) $$ [$HoN $HnSm $HnLg $HnTail]
    wp_run; isplitl [HstkRes]; (· iexact HstkRes); iright; iexists cRoot, cKey, cId, cSm, L', R'
    wp_pure ⟨rfl, ⟨hcKLo, hcKHi, by omega, by omega, hcId, hcSm, SplayModel.bst_mono (Int.le_refl lo) (by omega) hLBst, SplayModel.bst_mono (by omega) (Int.le_refl hi) hRBst⟩, by simpa using hLBst, by simpa using hRBst, fun s k => by have h1 := hMemEq s k; have h2 := hLMem s k; have h3 := hRMem s k; dsimp only [SplayModel.hasKey] at h1 h2 h3 ⊢; grind⟩; splay_pack

theorem splayinsert_holds (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout) (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (lo hi key : Int) (t : SplayModel) (node : Slot) (id : Nat) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (splayinsertSpec prog.tags lo hi key t node id) := by
  have hSplayFit := splay_localsFit prog hTr
  have hFlSame : fieldLayout? prog.tags "Curl_tree" "same" = some { name := "same", offset := 16, ty := treePtrTy } := by simp [fieldLayout?, hTr, curlTreeLayout]
  have hNotUnion : (lookupRecord? prog.tags "Curl_tree").map (·.isUnion) ≠ some true := by simp [hTr, curlTreeLayout]
  have hSz8 : sizeofTy prog.tags treePtrTy = 8 := by simp [sizeofTy]
  wp_start; iintro ⟨⟨%ha, %hkLo, %hkHi, %hlo, %hhi, %hid, %hBst⟩, Hfuel, Ht, Hnode⟩; subst ha
  dsimp only [treeNodeUnreg, treeNodeRaw]; icases Hnode with ⟨%sm?, %lg?, %sa?, %k?, %id?, HgeN, HnSm, HnLg, HnSa, HnK, HnId, HnReg⟩; wp_straight
  cases t with
  | leaf => wp_run; iexists (.node node key id [] .leaf .leaf); wp_pure ⟨rfl, ⟨hkLo, hkHi, hlo, hhi, hid, (fun _ h => by cases h), trivial, trivial⟩, fun s k => by simp [SplayModel.hasKey]; grind⟩; splay_pack
  | node r0 k0 id0 sm0 l0 rr0 =>
    wp_straight; have hSplayH := splay_holds (GF := GF) prog ext hTr lo hi key (.node r0 k0 id0 sm0 l0 rr0)
    wp_call tu.fns[4]! hSplayH; iintro %rv Hres; icases Hres with (⟨%hLeaf, _⟩ | ⟨%r, %rk, %rid, %rsm, %L', %R', ⟨%hrv, %ht'Bst, %hLBst, %hRBst, %hMemEq⟩, Ht'⟩)
    · cases hLeaf
    · wp_bind; iintro Hfuel; subst hrv; obtain ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, hrLBst, hrRBst⟩ := ht'Bst
      dsimp only [splayTree]; simp only [treeNodeRaw]; icases Ht' with ⟨⟨HgeR, HrSm, HrLg, HrSa, HrK, HrId, HrReg⟩, HrCh, HL', HR'⟩; wp_straight
      by_cases hEq : key = rk
      · subst hEq; ihave %hBndR := fieldPt_bounds hFlSame hSz8 $$ HrSa; obtain ⟨hoR0, hloR, hhiR⟩ := hBndR; wp_to_while
        let Q : List (Slot × Nat) → Prop := fun sm' => ∀ s, sameMem s sm' ↔ s = node ∨ sameMem s rsm; icases sameZip_init (k := key) (Q := Q) hTr $$ [$HgeR $HrSa] with ⟨Hp0, Hzip0⟩
        let inv (done : Bool) (e : AbsEnv) : IProp GF := iprop(∃ (p : Slot) (rem : List (Slot × Nat)), ⌜(done = true → rem = []) ∧ (∀ q ∈ rem, q.2 < 2 ^ 32) ∧ e.vals "panchor" = some p.toPtr⌝ ∗ lift (c99PointsTo prog.tags p.b p.off treePtrTy (some (sameHead rem))) ∗ sameChain prog.tags key rem ∗ sameZip prog.tags key r p (fun xs' => ∀ s, sameMem s xs' ↔ s = node ∨ sameMem s rem) Q)
        wp_while (inv false) (inv true) keep [Hp0 Hzip0 HrCh]
        · iexists sameSlot r, rsm; wp_pure ⟨(fun h => by cases h), hrSm, by wp_env_val; exact congrArg some sameSlot_ptr_eq⟩; iframe
        · iintro ⟨%p, %rem, ⟨_, %hremId, %hpV⟩, HpP, Hrem, Hzip⟩ IH; simp only [sameZip]; icases Hzip with ⟨⟨%hp0, %hplo, %hphi⟩, HgeP, Hw⟩; wp_step
          cases rem with
          | nil => wp_run; iexists p, []; wp_pure ⟨fun _ => rfl, hremId, hpV⟩; isplitl [HpP]; (· iexact HpP); isplitl [Hrem]; (· iexact Hrem); unfold sameZip; wp_pure ⟨hp0, hplo, hphi⟩; iframe
          | cons hd tl =>
            rcases hd with ⟨sHd, idHd⟩; dsimp only [sameChain]; simp only [treeNodeRaw]; icases Hrem with ⟨⟨%smH?, %lgH?, HgeH, HhSm, HhLg, HhSa, HhK, HhId, HhReg⟩, Htl⟩
            ihave %hBndH := fieldPt_bounds hFlSame hSz8 $$ HhSa; obtain ⟨hoH0, hloH, hhiH⟩ := hBndH; wp_straight
            icases sameZip_step r p sHd (fun xs' => ∀ s, sameMem s xs' ↔ s = node ∨ sameMem s ((sHd, idHd) :: tl)) (fun xs' => ∀ s, sameMem s xs' ↔ s = node ∨ sameMem s tl) Q hTr (hremId _ (.head _)) (fun xs' hxs' s => by have := hxs' s; simp; grind) $$ [Hw HpP HgeH HhSm HhLg HhSa HhK HhId HhReg] with ⟨Hp', Hzip'⟩; · splay_pack
            wp_next IH; iexists sameSlot sHd, tl; wp_pure ⟨(fun h => by cases h), (fun q hq => hremId q (.tail _ hq)), by wp_env_val; exact congrArg some sameSlot_ptr_eq⟩; iframe
        iintro ⟨%p, %rem, ⟨%hDone, _, %hpV⟩, HpP, _, Hzip⟩; obtain rfl := hDone rfl; simp only [sameZip]; icases Hzip with ⟨⟨%hp0, %hplo, %hphi⟩, HgeP, Hw⟩; wp_run
        ihave Hch1 : sameChain prog.tags key [(node, id)] $$ [HgeN HnSm HnLg HnSa HnK HnId HnReg]; · (dsimp only [sameChain]; isplitl; (· iexists sm?, lg?; splay_pack); iempintro)
        icases Hw $$ %([(node, id)]) %(⟨fun q hq => by cases List.mem_singleton.mp hq; exact hid, fun s => by simp⟩) [HpP] Hch1 with ⟨%sm', ⟨%hsm'Id, %hsm'Q⟩, HgeR, HrSa, Hsm'⟩; · (dsimp only [sameHead]; iexact HpP)
        iexists (.node r key rid sm' L' R'); wp_pure ⟨rfl, ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hsm'Id, hrLBst, hrRBst⟩, fun s k => by have h1 := hMemEq s k; have h2 := hsm'Q s; dsimp only [SplayModel.hasKey] at h1 h2 ⊢; grind⟩; splay_pack
      · wp_straight; by_cases hLt : key < rk
        · wp_run; iexists (.node node key id [] L' (.node r rk rid rsm .leaf R')); wp_pure ⟨rfl, ⟨hkLo, hkHi, hlo, hhi, hid, (fun _ h => by cases h), by rwa [show min rk key = key by omega] at hLBst, ⟨hrKLo, hrKHi, hLt, hrHi, hrId, hrSm, trivial, hrRBst⟩⟩, by splay_mem hMemEq⟩; splay_pack
        · wp_run; iexists (.node node key id [] (.node r rk rid rsm L' .leaf) R'); wp_pure ⟨rfl, ⟨hkLo, hkHi, hlo, hhi, hid, (fun _ h => by cases h), ⟨hrKLo, hrKHi, hrLo, by omega, hrId, hrSm, hrLBst, trivial⟩, by rwa [show max rk key = key by omega] at hRBst⟩, by splay_mem hMemEq⟩; splay_pack

theorem splaygetbest_holds (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout) (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (lo hi key : Int) (t : SplayModel) (remP : Slot) (oldRem? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[7]! (splaygetbestSpec prog.tags lo hi key t remP oldRem?) := by
  have hSplayFit := splay_localsFit prog hTr; wp_start; iintro ⟨⟨%ha, %hkLo, %hkHi, %hloMin, %hBst, %hoffR, %hloR, %hhiR⟩, Hfuel, Ht, HgeRem, HptRem⟩; subst ha
  cases t with
  | leaf => wp_run; iexists .leaf; wp_pure ⟨rfl, trivial⟩; dsimp only [splayTree]; iframe; ileft; wp_pure (fun _ _ => Iff.rfl); iexact HptRem
  | node r0 k0 id0 sm0 l0 rr0 =>
    wp_straight; have hSplayH := splay_holds (GF := GF) prog ext hTr lo hi (-9223372036854775808) (.node r0 k0 id0 sm0 l0 rr0)
    wp_call tu.fns[4]! hSplayH; iintro %rv Hres; icases Hres with (⟨%hLeaf, _⟩ | ⟨%r, %rk, %rid, %rsm, %L', %R', ⟨%hrv, %ht'Bst, %hLBst, %hRBst, %hMemEq⟩, Ht'⟩)
    · cases hLeaf
    · wp_bind; iintro Hfuel; subst hrv; obtain ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, hrLBst, hrRBst⟩ := ht'Bst; obtain rfl : L' = .leaf := SplayModel.bst_empty_of_le (by omega) hLBst
      dsimp only [splayTree]; simp only [treeNodeRaw]; icases Ht' with ⟨⟨HgeR, HrSm, HrLg, HrSa, HrK, HrId, HrReg⟩, HrCh, _, HR'⟩; wp_straight
      by_cases hLt : key < rk
      · wp_run; iexists (.node r rk rid rsm .leaf R'); wp_pure ⟨rfl, ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, trivial, hrRBst⟩⟩; dsimp only [splayTree]; simp only [treeNodeRaw]; iframe; ileft; wp_pure hMemEq; iexact HptRem
      · cases rsm with
        | cons hd tl =>
          rcases hd with ⟨x, xid⟩; dsimp only [sameChain]; simp only [treeNodeRaw]; icases HrCh with ⟨⟨%xsm?, %xlg?, HgeX, HxSm, HxLg, HxSa, HxK, HxId, HxReg⟩, Htl⟩
          wp_run; iexists (.node x rk xid tl .leaf R'); wp_pure ⟨rfl, ⟨hrKLo, hrKHi, hrLo, hrHi, hrSm _ (.head _), fun q hq => hrSm q (.tail _ hq), trivial, hrRBst⟩⟩
          dsimp only [splayTree]; simp only [treeNodeRaw, SplayModel.rootPtr_leaf]; iframe; iright; iexists r, rk, rid, (some .null), (some R'.rootPtr); wp_pure ⟨hrId, (hMemEq r rk).mp (.inl ⟨rfl, rfl⟩), by omega, by splay_mem hMemEq⟩; splay_pack
        | nil => wp_run; iexists R'; wp_pure ⟨rfl, SplayModel.bst_mono (by omega) (Int.le_refl hi) hrRBst⟩; iframe; iright; iexists r, rk, rid, (some .null), (some R'.rootPtr); wp_pure ⟨hrId, (hMemEq r rk).mp (.inl ⟨rfl, rfl⟩), by omega, by splay_mem hMemEq⟩; splay_pack

theorem splayremove_holds (hTr : lookupRecord? prog.tags "Curl_tree" = some curlTreeLayout) (hSplay : prog.findFn? ⟨some "splay.c", "splay"⟩ = some tu.fns[4]!) (lo hi : Int) (t : SplayModel) (rem : Slot) (remK : Int) (newP : Slot) (oldNew? : Option AbsVal) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (splayremoveSpec prog.tags lo hi t rem remK newP oldNew?) := by
  have hSplayFit := splay_localsFit prog hTr
  have hFlSame : fieldLayout? prog.tags "Curl_tree" "same" = some { name := "same", offset := 16, ty := treePtrTy } := by simp [fieldLayout?, hTr, curlTreeLayout]
  have hNotUnion : (lookupRecord? prog.tags "Curl_tree").map (·.isUnion) ≠ some true := by simp [hTr, curlTreeLayout]
  have hSz8 : sizeofTy prog.tags treePtrTy = 8 := by simp [sizeofTy]
  wp_start; iintro ⟨⟨%ha, %hBst, %hHasRem, %hoffN, %hloN, %hhiN⟩, Hfuel, Ht, HgeNew, HptNew⟩; subst ha
  cases t with
  | leaf => cases hHasRem
  | node r0 k0 id0 sm0 l0 rr0 =>
    icases splayTree_focus hHasRem $$ Ht with ⟨Hkr, HwFocus⟩; simp only [nodeKeyReg]; icases Hkr with ⟨HgeRem, HkRem, HregRem⟩; wp_straight
    ihave Ht := HwFocus $$ [HgeRem HkRem HregRem]; (· splay_pack); obtain ⟨_, _, hRemLo, hRemHi⟩ := SplayModel.hasKey_props hBst hHasRem
    have hSplayH := splay_holds (GF := GF) prog ext hTr lo hi remK (.node r0 k0 id0 sm0 l0 rr0); wp_call tu.fns[4]! hSplayH; iintro %rv Hres
    icases Hres with (⟨%hLeaf, _⟩ | ⟨%r, %rk, %rid, %rsm, %L', %R', ⟨%hrv, %ht'Bst, %hLBst, %hRBst, %hMemEq⟩, Ht'⟩)
    · cases hLeaf
    · wp_bind; iintro Hfuel; subst hrv; obtain ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hrSm, hrLBst, hrRBst⟩ := ht'Bst
      have hAtRoot : rk = remK ∧ (rem = r ∨ sameMem rem rsm) := by
        rcases (hMemEq rem remK).mpr hHasRem with ⟨rfl, rfl⟩ | ⟨hsm, rfl⟩ | hL | hR
        · exact ⟨rfl, .inl rfl⟩
        · exact ⟨rfl, .inr hsm⟩
        · have := SplayModel.hasKey_props hLBst hL; omega
        · have := SplayModel.hasKey_props hRBst hR; omega
      obtain ⟨rfl, hRemLoc⟩ := hAtRoot; dsimp only [splayTree]; simp only [treeNodeRaw]; icases Ht' with ⟨⟨HgeR, HrSm, HrLg, HrSa, HrK, HrId, HrReg⟩, HrCh, HL', HR'⟩
      ihave %hOkR := fieldPt_ok $$ HrK; obtain ⟨_, ⟨_, _, _, hoR, _, _⟩, _⟩ := hOkR
      rcases hRemLoc with rfl | hInSame
      · wp_straight; cases rsm with
        | cons hd tl =>
          rcases hd with ⟨x, xid⟩; dsimp only [sameChain]; simp only [treeNodeRaw]; icases HrCh with ⟨⟨%xsm?, %xlg?, HgeX, HxSm, HxLg, HxSa, HxK, HxId, HxReg⟩, Htl⟩
          wp_run; iexists (.node x rk xid tl L' R'); wp_pure ⟨rfl, ⟨hrKLo, hrKHi, hrLo, hrHi, hrSm _ (.head _), fun q hq => hrSm q (.tail _ hq), hrLBst, hrRBst⟩, by splay_mem hMemEq⟩; ihave Hunreg := treeNodeRaw_to_unreg $$ [HgeR HrSm HrLg HrSa HrK HrId HrReg]; (· splay_pack); splay_pack
        | nil => cases L' with
          | leaf => wp_run; iexists R'; wp_pure ⟨rfl, SplayModel.bst_mono (by omega) (Int.le_refl hi) hrRBst, by splay_mem hMemEq⟩; ihave Hunreg := treeNodeRaw_to_unreg $$ [HgeR HrSm HrLg HrSa HrK HrId HrReg]; (· splay_pack); splay_pack
          | node lR lK lId lSm lL lRr =>
            wp_straight; have hSplayL := splay_holds (GF := GF) prog ext hTr lo rk rk (.node lR lK lId lSm lL lRr); wp_call tu.fns[4]! hSplayL; iintro %rvL HresL
            icases HresL with (⟨%hLeafL, _⟩ | ⟨%x, %xk, %xid, %xsm, %XL, %XR, ⟨%hrvL, %hXBst, _, %hXRBst, %hXMem⟩, HX⟩)
            · cases hLeafL
            · wp_bind; iintro Hfuel; subst hrvL; obtain ⟨hxKLo, hxKHi, hxLo, hxHi, hxId, hxSm, hxLBst, _⟩ := hXBst; obtain rfl : XR = .leaf := SplayModel.bst_empty_of_le (by omega) hXRBst
              dsimp only [splayTree]; simp only [treeNodeRaw]; icases HX with ⟨⟨HgeX, HxSm, HxLg, HxSa, HxK, HxId, HxReg⟩, HxCh, HXL, _⟩
              wp_run; iexists (.node x xk xid xsm XL R'); wp_pure ⟨rfl, ⟨hxKLo, hxKHi, hxLo, by omega, hxId, hxSm, hxLBst, SplayModel.bst_mono (by omega) (Int.le_refl hi) hrRBst⟩, fun s k => by have h1 := hMemEq s k; have h2 := hXMem s k; simp [SplayModel.hasKey] at h1 h2 ⊢; grind⟩
              ihave Hunreg := treeNodeRaw_to_unreg $$ [HgeR HrSm HrLg HrSa HrK HrId HrReg]; (· splay_pack); splay_pack
      · icases sameChain_focus hInSame $$ HrCh with ⟨Hkr', HwSame⟩; simp only [nodeKeyReg]; icases Hkr' with ⟨HgeRem', HkRem', HregRem'⟩
        ihave %hOkRem := fieldPt_ok $$ HkRem'; obtain ⟨_, ⟨_, _, _, hoRem, _, _⟩, _⟩ := hOkRem; icases fieldPt_ne_pair $$ [$HrK $HkRem'] with ⟨%hneRR, HrK, HkRem'⟩
        ihave %hBndR := fieldPt_bounds hFlSame hSz8 $$ HrSa; obtain ⟨hoR0, hloR, hhiR⟩ := hBndR; wp_to_while; ihave HrCh := HwSame $$ [HgeRem' HkRem' HregRem']; · splay_pack
        let Q : List (Slot × Nat) → Prop := fun sm' => ∀ s, sameMem s sm' ∨ s = rem ↔ sameMem s rsm; icases sameZip_init (k := rk) (Q := Q) hTr $$ [$HgeR $HrSa] with ⟨Hp0, Hzip0⟩
        let inv (e : AbsEnv) : IProp GF := iprop(∃ (p : Slot) (remL : List (Slot × Nat)), ⌜(∀ q ∈ remL, q.2 < 2 ^ 32) ∧ sameMem rem remL ∧ e.vals "panchor" = some p.toPtr⌝ ∗ lift (c99BlkSizeGe newP.b newP.hi) ∗ lift (c99PointsTo prog.tags newP.b newP.off treePtrTy oldNew?) ∗ lift (c99PointsTo prog.tags p.b p.off treePtrTy (some (sameHead remL))) ∗ sameChain prog.tags rk remL ∗ sameZip prog.tags rk r p (fun xs' => ∀ s, sameMem s xs' ∨ s = rem ↔ sameMem s remL) Q)
        wp_while inv (fun _ => iprop(⌜False⌝)) keep [HgeNew HptNew Hp0 Hzip0 HrCh]
        · iexists sameSlot r, rsm; wp_pure ⟨hrSm, hInSame, by wp_env_val; exact congrArg some sameSlot_ptr_eq⟩; iframe
        · iintro ⟨%p, %remL, ⟨%hremId, %hMemRem, %hpV⟩, HgeNew, HptNew, HpP, Hrem, Hzip⟩ IH; simp only [sameZip]; icases Hzip with ⟨⟨%hp0, %hplo, %hphi⟩, HgeP, Hw⟩
          cases remL with
          | nil => simp at hMemRem
          | cons hd tl =>
            rcases hd with ⟨sHd, idHd⟩; dsimp only [sameChain]; simp only [treeNodeRaw]; icases Hrem with ⟨⟨%smH?, %lgH?, HgeH, HhSm, HhLg, HhSa, HhK, HhId, HhReg⟩, Htl⟩
            by_cases hFound : sHd = rem
            · subst sHd; wp_step; wp_run; icases Hw $$ %tl %(⟨fun q hq => hremId q (.tail _ hq), fun s => by simp; grind⟩) HpP Htl with ⟨%sm', ⟨%hsm'Id, %hsm'Q⟩, HgeR, HrSa, Hsm'⟩
              iexists (.node r rk rid sm' L' R'); wp_pure ⟨rfl, ⟨hrKLo, hrKHi, hrLo, hrHi, hrId, hsm'Id, hrLBst, hrRBst⟩, fun s k => by have h1 := hMemEq s k; have h2 := hsm'Q s; dsimp only [SplayModel.hasKey] at h1 h2 ⊢; grind⟩
              ihave Hunreg := treeNodeRaw_to_unreg $$ [HgeH HhSm HhLg HhSa HhK HhId HhReg]; (· splay_pack); splay_pack
            · have hInTl : sameMem rem tl := by rcases (sameMem_cons _ _ _ _).mp hMemRem with h | h; exact absurd h.symm hFound; exact h
              icases sameChain_focus hInTl $$ Htl with ⟨Hkr2, HwTl⟩; simp only [nodeKeyReg]; icases Hkr2 with ⟨HgeR2, HkR2, HregR2⟩
              ihave %hOkH := fieldPt_ok $$ HhK; obtain ⟨_, ⟨_, _, _, hoH, _, _⟩, _⟩ := hOkH; ihave %hBndH := fieldPt_bounds hFlSame hSz8 $$ HhSa; obtain ⟨hoH0, hloH, hhiH⟩ := hBndH
              icases fieldPt_ne_pair $$ [$HhK $HkR2] with ⟨%hneHR, HhK, HkR2⟩; wp_step; wp_straight; ihave Htl := HwTl $$ [HgeR2 HkR2 HregR2]; · splay_pack
              icases sameZip_step r p sHd (fun xs' => ∀ s, sameMem s xs' ∨ s = rem ↔ sameMem s ((sHd, idHd) :: tl)) (fun xs' => ∀ s, sameMem s xs' ∨ s = rem ↔ sameMem s tl) Q hTr (hremId _ (.head _)) (fun xs' hxs' s => by have := hxs' s; simp; grind) $$ [Hw HpP HgeH HhSm HhLg HhSa HhK HhId HhReg] with ⟨Hp', Hzip'⟩; · splay_pack
              wp_next IH; iexists sameSlot sHd, tl; wp_pure ⟨fun q hq => hremId q (.tail _ hq), hInTl, by wp_env_val; exact congrArg some sameSlot_ptr_eq⟩; iframe
        · iintro %hF; cases hF

end Proofs
end
end Curl.IrisProof.Splay
