import Zlib.Proof.Infback.Modes.Len.Len36

/-!
# `Zlib.Proof.InfbackMain1` — switch dispatch facts and the `TYPE` case at the `ModeW` level
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_fsl_step {x : Int} (k : Nat) (hk : k < ibSwitchList.length)
    (h : Sem.findSwitchStmt x false (ibSwitchList[k]'hk) = none) :
    Sem.findSwitchList x false (ibSwitchList.drop k) =
      Sem.findSwitchList x false (ibSwitchList.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]
  show (match Sem.findSwitchStmt x false (ibSwitchList[k]'hk) with
    | some found => some (found :: ibSwitchList.drop (k + 1))
    | none => Sem.findSwitchList x false (ibSwitchList.drop (k + 1))) = _
  rw [h]

theorem ib_fss_case {x v : Int} {s : CStmt} (hs : s = .caseStmt v .nop) (hv : v ≠ x) :
    Sem.findSwitchStmt x false s = none := by
  subst hs
  have hb : (!false && v == x) = false := by simp; exact hv
  show (if (!false && v == x) = true then some CStmt.nop else Sem.findSwitchStmt x false .nop) = none
  rw [hb]; rfl

theorem ib_switch_none (x : Int)
    (hx : 16191 ≠ x ∧ 16193 ≠ x ∧ 16196 ≠ x ∧ 16200 ≠ x ∧ 16208 ≠ x ∧ 16209 ≠ x) :
    Sem.findSwitchList x false ibSwitchList = none := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  rw [show ibSwitchList = ibSwitchList.drop 0 from rfl]
  rw [ib_fsl_step 0 (by decide) (ib_fss_case (v := 16191) rfl h1)]
  rw [ib_fsl_step 1 (by decide) rfl]
  rw [ib_fsl_step 2 (by decide) rfl]
  rw [ib_fsl_step 3 (by decide) rfl]
  rw [ib_fsl_step 4 (by decide) rfl]
  rw [ib_fsl_step 5 (by decide) rfl]
  rw [ib_fsl_step 6 (by decide) rfl]
  rw [ib_fsl_step 7 (by decide) rfl]
  rw [ib_fsl_step 8 (by decide) (ib_fss_case (v := 16193) rfl h2)]
  rw [ib_fsl_step 9 (by decide) rfl]
  rw [ib_fsl_step 10 (by decide) rfl]
  rw [ib_fsl_step 11 (by decide) rfl]
  rw [ib_fsl_step 12 (by decide) rfl]
  rw [ib_fsl_step 13 (by decide) rfl]
  rw [ib_fsl_step 14 (by decide) rfl]
  rw [ib_fsl_step 15 (by decide) rfl]
  rw [ib_fsl_step 16 (by decide) rfl]
  rw [ib_fsl_step 17 (by decide) (ib_fss_case (v := 16196) rfl h3)]
  rw [ib_fsl_step 18 (by decide) rfl]
  rw [ib_fsl_step 19 (by decide) rfl]
  rw [ib_fsl_step 20 (by decide) rfl]
  rw [ib_fsl_step 21 (by decide) rfl]
  rw [ib_fsl_step 22 (by decide) rfl]
  rw [ib_fsl_step 23 (by decide) rfl]
  rw [ib_fsl_step 24 (by decide) rfl]
  rw [ib_fsl_step 25 (by decide) rfl]
  rw [ib_fsl_step 26 (by decide) rfl]
  rw [ib_fsl_step 27 (by decide) rfl]
  rw [ib_fsl_step 28 (by decide) rfl]
  rw [ib_fsl_step 29 (by decide) rfl]
  rw [ib_fsl_step 30 (by decide) rfl]
  rw [ib_fsl_step 31 (by decide) rfl]
  rw [ib_fsl_step 32 (by decide) rfl]
  rw [ib_fsl_step 33 (by decide) rfl]
  rw [ib_fsl_step 34 (by decide) rfl]
  rw [ib_fsl_step 35 (by decide) rfl]
  rw [ib_fsl_step 36 (by decide) rfl]
  rw [ib_fsl_step 37 (by decide) rfl]
  rw [ib_fsl_step 38 (by decide) rfl]
  rw [ib_fsl_step 39 (by decide) rfl]
  rw [ib_fsl_step 40 (by decide) rfl]
  rw [ib_fsl_step 41 (by decide) rfl]
  rw [ib_fsl_step 42 (by decide) rfl]
  rw [ib_fsl_step 43 (by decide) rfl]
  rw [ib_fsl_step 44 (by decide) rfl]
  rw [ib_fsl_step 45 (by decide) rfl]
  rw [ib_fsl_step 46 (by decide) rfl]
  rw [ib_fsl_step 47 (by decide) rfl]
  rw [ib_fsl_step 48 (by decide) (ib_fss_case (v := 16200) rfl h4)]
  rw [ib_fsl_step 49 (by decide) rfl]
  rw [ib_fsl_step 50 (by decide) rfl]
  rw [ib_fsl_step 51 (by decide) rfl]
  rw [ib_fsl_step 52 (by decide) rfl]
  rw [ib_fsl_step 53 (by decide) rfl]
  rw [ib_fsl_step 54 (by decide) rfl]
  rw [ib_fsl_step 55 (by decide) rfl]
  rw [ib_fsl_step 56 (by decide) rfl]
  rw [ib_fsl_step 57 (by decide) rfl]
  rw [ib_fsl_step 58 (by decide) rfl]
  rw [ib_fsl_step 59 (by decide) rfl]
  rw [ib_fsl_step 60 (by decide) rfl]
  rw [ib_fsl_step 61 (by decide) rfl]
  rw [ib_fsl_step 62 (by decide) rfl]
  rw [ib_fsl_step 63 (by decide) rfl]
  rw [ib_fsl_step 64 (by decide) rfl]
  rw [ib_fsl_step 65 (by decide) rfl]
  rw [ib_fsl_step 66 (by decide) rfl]
  rw [ib_fsl_step 67 (by decide) rfl]
  rw [ib_fsl_step 68 (by decide) rfl]
  rw [ib_fsl_step 69 (by decide) (ib_fss_case (v := 16208) rfl h5)]
  rw [ib_fsl_step 70 (by decide) rfl]
  rw [ib_fsl_step 71 (by decide) rfl]
  rw [ib_fsl_step 72 (by decide) (ib_fss_case (v := 16209) rfl h6)]
  rw [ib_fsl_step 73 (by decide) rfl]
  rw [ib_fsl_step 74 (by decide) rfl]
  rw [ib_fsl_step 75 (by decide) rfl]
  rw [ib_fsl_step 76 (by decide) rfl]
  rw [ib_fsl_step 77 (by decide) rfl]
  rfl

theorem ib_switch_default (x : Int)
    (hx : 16191 ≠ x ∧ 16193 ≠ x ∧ 16196 ≠ x ∧ 16200 ≠ x ∧ 16208 ≠ x ∧ 16209 ≠ x) :
    Sem.findSwitchTarget x (.block ibSwitchList) =
      some (.block (.nop :: ibSwitchList.drop 76)) := by
  unfold Sem.findSwitchTarget
  have h1 : Sem.findSwitchStmt x false (.block ibSwitchList) = none := by
    show (Sem.findSwitchList x false ibSwitchList).map CStmt.block = none
    rw [ib_switch_none x hx]; rfl
  rw [h1]
  rfl

theorem ib_switch_type : Sem.findSwitchTarget 16191 (.block ibSwitchList) =
    some (.block (.nop :: ibSwitchList.drop 1)) := rfl
theorem ib_switch_stored : Sem.findSwitchTarget 16193 (.block ibSwitchList) =
    some (.block (.nop :: ibSwitchList.drop 9)) := rfl
theorem ib_switch_table : Sem.findSwitchTarget 16196 (.block ibSwitchList) =
    some (.block (.nop :: ibSwitchList.drop 18)) := rfl
theorem ib_switch_len : Sem.findSwitchTarget 16200 (.block ibSwitchList) =
    some (.block (.nop :: ibSwitchList.drop 49)) := rfl
theorem ib_switch_done : Sem.findSwitchTarget 16208 (.block ibSwitchList) =
    some (.block (.nop :: ibSwitchList.drop 70)) := rfl
theorem ib_switch_bad : Sem.findSwitchTarget 16209 (.block ibSwitchList) =
    some (.block (.nop :: ibSwitchList.drop 73)) := rfl

end Zlib.Proof.Infback
