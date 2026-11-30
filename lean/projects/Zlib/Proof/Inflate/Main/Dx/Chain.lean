import Zlib.Proof.Inflate.Main.Loop
import Zlib.Proof.Inflate.Main.Head.Hdr
import Zlib.Proof.Inflate.Main.Tbl.Exit
import Zlib.Proof.Inflate.Main.Tbl.Cl

/-!
# `Zlib.Proof.InflateMainDxChain` — the fall-through chain `LENEXT → DIST → DISTEXT → MATCH`

Switch items (`ifCaseTbl`): `case LENEXT:` 143, body 144..146; `case DIST:` 147, body 148..155;
`case DISTEXT:` 156, body 157..158; `case MATCH:` 159, body 160..168 (ends in `break`);
`case LIT:` 169.

Each body is an obligation `DxBody` (one fixed annotation `B`, erasing to the body items, with no
labels) that, from the shared loop head `IfHead` in its mode at a measure `≤ n`, reaches the
loop's `break` / `inf_leave` / `return` obligations of `kp`, or the next mode's `IfHead`
(continuation `DxModeStep`).  MATCH (`DxMatchBody`) ends in `break`.  From the four bodies:
* `dxa_lenext_of`, `dxa_dist_of`, `dxa_distext_of`, `dxa_match_of`: the four switch arms (`IfArmOK`);
* `dx_lenext_chain_of`: the list from `case LENEXT:` on (erasing to `ifSwitchList.drop 143`) in the
  form the `LEN` arm consumes (`DxLenextStep`, the analogue of `LnLenStep`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (erase_annotateInfbackList annotateInfbackListAux)

set_option maxRecDepth 200000

/-- From the shared head in mode `M` (measure `≤ n`), the list `L` satisfies `kp`. -/
def DxModeStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost)
    (M : Nat) (L : List AnnStmt) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = M → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s L

/-- The `LEN` arm's continuation: the list from `case LENEXT:` on. -/
abbrev DxLenextStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost)
    (restLenext : List AnnStmt) : Prop :=
  DxModeStep ctx strict contracts n kp 16201 restLenext

/-- A falling-through body (mode `M`, next mode `M'`). -/
def DxBody (ctx : IfCtx) (strict : Bool) (M M' : Nat) (items : List CStmt) : Prop :=
  ∃ B : List AnnStmt, AnnStmt.eraseList B = items ∧ (∀ lbl, AnnStmt.annHasLabelList lbl B = false) ∧
    B ≠ [] ∧
    ∀ n kp (R : List AnnStmt), IfStepK ctx strict n kp → IfRetKG ctx kp →
      (∀ lbl, AnnStmt.annHasLabelList lbl R = false) →
      DxModeStep ctx strict (ctx.contracts strict) n kp M' R →
      DxModeStep ctx strict (ctx.contracts strict) n kp M (B ++ R)

/-- The MATCH body (ends in `break`). -/
def DxMatchBody (ctx : IfCtx) (strict : Bool) (items : List CStmt) : Prop :=
  ∃ B : List AnnStmt, AnnStmt.eraseList B = items ∧ (∀ lbl, AnnStmt.annHasLabelList lbl B = false) ∧
    B ≠ [] ∧
    ∀ n kp (R : List AnnStmt), IfStepK ctx strict n kp → IfRetKG ctx kp →
      (∀ lbl, AnnStmt.annHasLabelList lbl R = false) →
      DxModeStep ctx strict (ctx.contracts strict) n kp 16204 (B ++ R)

def dxLenextItems : List CStmt := (ifSwitchList.drop 144).take 3
def dxDistItems : List CStmt := (ifSwitchList.drop 148).take 8
def dxDistextItems : List CStmt := (ifSwitchList.drop 157).take 2
def dxMatchItems : List CStmt := (ifSwitchList.drop 160).take 9

/-- The switch list after MATCH (`case LIT:` onwards), with the default annotation. -/
def dxR169 : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop 169)).1

theorem dx_R169_erase : AnnStmt.eraseList dxR169 = ifSwitchList.drop 169 := by
  unfold dxR169; exact erase_annotateInfbackList _ _ _ _

theorem dx_R169_nolabel (lbl : String) : AnnStmt.annHasLabelList lbl dxR169 = false := by
  unfold dxR169; rfl

theorem dx_split144 : ifSwitchList.drop 144 = dxLenextItems ++ ifSwitchList.drop 147 := rfl
theorem dx_split147 : ifSwitchList.drop 147 = .caseStmt 16202 .nop :: ifSwitchList.drop 148 := rfl
theorem dx_split148 : ifSwitchList.drop 148 = dxDistItems ++ ifSwitchList.drop 156 := rfl
theorem dx_split156 : ifSwitchList.drop 156 = .caseStmt 16203 .nop :: ifSwitchList.drop 157 := rfl
theorem dx_split157 : ifSwitchList.drop 157 = dxDistextItems ++ ifSwitchList.drop 159 := rfl
theorem dx_split159 : ifSwitchList.drop 159 = .caseStmt 16204 .nop :: ifSwitchList.drop 160 := rfl
theorem dx_split160 : ifSwitchList.drop 160 = dxMatchItems ++ ifSwitchList.drop 169 := rfl
theorem dx_split143 : ifSwitchList.drop 143 = .caseStmt 16201 .nop :: ifSwitchList.drop 144 := rfl

theorem dx_eraseList_append (a b : List AnnStmt) :
    AnnStmt.eraseList (a ++ b) = AnnStmt.eraseList a ++ AnnStmt.eraseList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, AnnStmt.eraseList_cons, AnnStmt.eraseList_cons, ih]; rfl

theorem dx_add_case0 {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState} {v : Int} {hd : AnnStmt}
    {tl : List AnnStmt}
    (h : vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl)) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (.caseStmt v .nop :: hd :: tl) := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  exact h

theorem dx_add_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat} {kp : ContPost}
    {M : Nat} {v : Int} {L : List AnnStmt} (hne : L ≠ [])
    (h : DxModeStep ctx strict contracts n kp M L) :
    DxModeStep ctx strict contracts n kp M (.caseStmt v .nop :: L) := by
  intro rv sf sv s hh hm hn
  obtain ⟨a, tl, rfl⟩ : ∃ a tl, L = a :: tl := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a tl => exact ⟨a, tl, rfl⟩
  exact dx_add_case0 (h rv sf sv s hh hm hn)

theorem dx_nolabel_append {A B : List AnnStmt} (ha : ∀ lbl, AnnStmt.annHasLabelList lbl A = false)
    (hb : ∀ lbl, AnnStmt.annHasLabelList lbl B = false) :
    ∀ lbl, AnnStmt.annHasLabelList lbl (A ++ B) = false := by
  intro lbl
  induction A with
  | nil => exact hb lbl
  | cons a tl ih =>
    have h := ha lbl
    simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, AnnStmt.annHasLabelList, Bool.or_eq_false_iff]
    exact ⟨h.1, ih (fun l => by
      have h' := ha l
      simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at h'
      exact h'.2)⟩

theorem dx_nolabel_case {v : Int} {B : List AnnStmt} (hb : ∀ lbl, AnnStmt.annHasLabelList lbl B = false) :
    ∀ lbl, AnnStmt.annHasLabelList lbl (.caseStmt v .nop :: B) = false := by
  intro lbl
  simp only [AnnStmt.annHasLabelList, AnnStmt.annHasLabel, Bool.false_or]
  exact hb lbl

section
variable {ctx : IfCtx} {strict : Bool}

/-- The annotated list from MATCH's first body statement on. -/
noncomputable def dxAnnM (hM : DxMatchBody ctx strict dxMatchItems) : List AnnStmt :=
  hM.choose ++ dxR169

noncomputable def dxAnnX (hX : DxBody ctx strict 16203 16204 dxDistextItems)
    (hM : DxMatchBody ctx strict dxMatchItems) : List AnnStmt :=
  hX.choose ++ (.caseStmt 16204 .nop :: dxAnnM hM)

noncomputable def dxAnnD (hD : DxBody ctx strict 16202 16203 dxDistItems)
    (hX : DxBody ctx strict 16203 16204 dxDistextItems) (hM : DxMatchBody ctx strict dxMatchItems) :
    List AnnStmt :=
  hD.choose ++ (.caseStmt 16203 .nop :: dxAnnX hX hM)

noncomputable def dxAnnL (hL : DxBody ctx strict 16201 16202 dxLenextItems)
    (hD : DxBody ctx strict 16202 16203 dxDistItems)
    (hX : DxBody ctx strict 16203 16204 dxDistextItems) (hM : DxMatchBody ctx strict dxMatchItems) :
    List AnnStmt :=
  hL.choose ++ (.caseStmt 16202 .nop :: dxAnnD hD hX hM)

variable (hL : DxBody ctx strict 16201 16202 dxLenextItems)
  (hD : DxBody ctx strict 16202 16203 dxDistItems)
  (hX : DxBody ctx strict 16203 16204 dxDistextItems) (hM : DxMatchBody ctx strict dxMatchItems)

theorem dx_erase_M : AnnStmt.eraseList (dxAnnM hM) = ifSwitchList.drop 160 := by
  unfold dxAnnM; rw [dx_eraseList_append, hM.choose_spec.1, dx_R169_erase, dx_split160]
theorem dx_erase_X : AnnStmt.eraseList (dxAnnX hX hM) = ifSwitchList.drop 157 := by
  unfold dxAnnX
  rw [dx_eraseList_append, AnnStmt.eraseList_cons, hX.choose_spec.1, dx_erase_M, dx_split157, dx_split159]
  rfl
theorem dx_erase_D : AnnStmt.eraseList (dxAnnD hD hX hM) = ifSwitchList.drop 148 := by
  unfold dxAnnD
  rw [dx_eraseList_append, AnnStmt.eraseList_cons, hD.choose_spec.1, dx_erase_X, dx_split148, dx_split156]
  rfl
theorem dx_erase_L : AnnStmt.eraseList (dxAnnL hL hD hX hM) = ifSwitchList.drop 144 := by
  unfold dxAnnL
  rw [dx_eraseList_append, AnnStmt.eraseList_cons, hL.choose_spec.1, dx_erase_D, dx_split144, dx_split147]
  rfl

theorem dx_nl_M : ∀ lbl, AnnStmt.annHasLabelList lbl (dxAnnM hM) = false :=
  dx_nolabel_append hM.choose_spec.2.1 dx_R169_nolabel
theorem dx_nl_X : ∀ lbl, AnnStmt.annHasLabelList lbl (dxAnnX hX hM) = false :=
  dx_nolabel_append hX.choose_spec.2.1 (dx_nolabel_case (dx_nl_M hM))
theorem dx_nl_D : ∀ lbl, AnnStmt.annHasLabelList lbl (dxAnnD hD hX hM) = false :=
  dx_nolabel_append hD.choose_spec.2.1 (dx_nolabel_case (dx_nl_X hX hM))

theorem dx_ne {A B : List AnnStmt} (h : A ≠ []) : A ++ B ≠ [] := by
  intro e; exact h (List.append_eq_nil_iff.mp e).1

theorem dx_step_M {n : Nat} {kp : ContPost} (hK : IfStepK ctx strict n kp) (hR : IfRetKG ctx kp) :
    DxModeStep ctx strict (ctx.contracts strict) n kp 16204 (dxAnnM hM) :=
  hM.choose_spec.2.2.2 n kp dxR169 hK hR dx_R169_nolabel
theorem dx_step_X {n : Nat} {kp : ContPost} (hK : IfStepK ctx strict n kp) (hR : IfRetKG ctx kp) :
    DxModeStep ctx strict (ctx.contracts strict) n kp 16203 (dxAnnX hX hM) :=
  hX.choose_spec.2.2.2 n kp _ hK hR (dx_nolabel_case (dx_nl_M hM))
    (dx_add_case (dx_ne hM.choose_spec.2.2.1) (dx_step_M hM hK hR))
theorem dx_step_D {n : Nat} {kp : ContPost} (hK : IfStepK ctx strict n kp) (hR : IfRetKG ctx kp) :
    DxModeStep ctx strict (ctx.contracts strict) n kp 16202 (dxAnnD hD hX hM) :=
  hD.choose_spec.2.2.2 n kp _ hK hR (dx_nolabel_case (dx_nl_X hX hM))
    (dx_add_case (dx_ne hX.choose_spec.2.2.1) (dx_step_X hX hM hK hR))
theorem dx_step_L {n : Nat} {kp : ContPost} (hK : IfStepK ctx strict n kp) (hR : IfRetKG ctx kp) :
    DxModeStep ctx strict (ctx.contracts strict) n kp 16201 (dxAnnL hL hD hX hM) :=
  hL.choose_spec.2.2.2 n kp _ hK hR (dx_nolabel_case (dx_nl_D hD hX hM))
    (dx_add_case (dx_ne hD.choose_spec.2.2.1) (dx_step_D hD hX hM hK hR))

theorem dx_arm_of {M : Nat} {i : Nat} {ann : List AnnStmt} (he : AnnStmt.eraseList ann = ifSwitchList.drop i)
    (hs : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      DxModeStep ctx strict (ctx.contracts strict) n kp M ann) :
    IfArmOK ctx strict (ifSwitchList.drop i) M :=
  IfArmOK.of_list ann he (fun n kp rv sf sv s hK hR hh hm hn =>
    hs n kp hK hR rv sf sv s hh hm (fun h => Nat.le_of_eq (hn h).symm))

include hL hD hX hM in
theorem dxa_lenext_of : IfArmOK ctx strict (ifSwitchList.drop 144) 16201 :=
  dx_arm_of (dx_erase_L hL hD hX hM) (fun _ _ hK hR => dx_step_L hL hD hX hM hK hR)
include hD hX hM in
theorem dxa_dist_of : IfArmOK ctx strict (ifSwitchList.drop 148) 16202 :=
  dx_arm_of (dx_erase_D hD hX hM) (fun _ _ hK hR => dx_step_D hD hX hM hK hR)
include hX hM in
theorem dxa_distext_of : IfArmOK ctx strict (ifSwitchList.drop 157) 16203 :=
  dx_arm_of (dx_erase_X hX hM) (fun _ _ hK hR => dx_step_X hX hM hK hR)
include hM in
theorem dxa_match_of : IfArmOK ctx strict (ifSwitchList.drop 160) 16204 :=
  dx_arm_of (dx_erase_M hM) (fun _ _ hK hR => dx_step_M hM hK hR)

include hL hD hX hM in
/-- The `LEN` arm's fall-through target: one annotated list from `case LENEXT:` on. -/
theorem dx_lenext_chain_of : ∃ restLenext : List AnnStmt,
    AnnStmt.eraseList restLenext = ifSwitchList.drop 143 ∧
    (∀ lbl, AnnStmt.annHasLabelList lbl restLenext = false) ∧
    ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      DxLenextStep ctx strict (ctx.contracts strict) n kp restLenext :=
  ⟨.caseStmt 16201 .nop :: dxAnnL hL hD hX hM,
    by rw [AnnStmt.eraseList_cons, dx_erase_L, dx_split143]; rfl,
    dx_nolabel_case (dx_nolabel_append hL.choose_spec.2.1 (dx_nolabel_case (dx_nl_D hD hX hM))),
    fun _ _ hK hR => dx_add_case (dx_ne hL.choose_spec.2.2.1) (dx_step_L hL hD hX hM hK hR)⟩

end

end Zlib.Proof.InflateMain.Dx
