import Zlib.Proof.Inflate.Main.Leave

/-!
# `Zlib.Proof.InflateMainDispatch` — switch targets of `switch (state->mode)` in `inflate()`

`if_switch_<v>`: for each of the 32 case labels `v`, `Sem.findSwitchTarget v (.block ifSwitchList)`
is the block of the statements after the label (`ifSwitchList.drop (i + 1)`, `i` the label's
index); `if_switch_default`: every other value dispatches to `default:` (`drop 191`).
Hand-off: the per-case `ModeW` bridge (`ib_case_block`) and the `for (;;) switch` rule as in
`InfbackMain3.vc_for_switch`, over `IfLoopInvS` / `ifMeas`.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem

set_option maxRecDepth 200000

theorem if_switch_16180 : Sem.findSwitchTarget 16180 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 1)) := rfl
theorem if_switch_16181 : Sem.findSwitchTarget 16181 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 18)) := rfl
theorem if_switch_16182 : Sem.findSwitchTarget 16182 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 27)) := rfl
theorem if_switch_16183 : Sem.findSwitchTarget 16183 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 33)) := rfl
theorem if_switch_16184 : Sem.findSwitchTarget 16184 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 39)) := rfl
theorem if_switch_16185 : Sem.findSwitchTarget 16185 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 42)) := rfl
theorem if_switch_16186 : Sem.findSwitchTarget 16186 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 46)) := rfl
theorem if_switch_16187 : Sem.findSwitchTarget 16187 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 50)) := rfl
theorem if_switch_16188 : Sem.findSwitchTarget 16188 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 53)) := rfl
theorem if_switch_16189 : Sem.findSwitchTarget 16189 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 59)) := rfl
theorem if_switch_16190 : Sem.findSwitchTarget 16190 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 64)) := rfl
theorem if_switch_16191 : Sem.findSwitchTarget 16191 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 68)) := rfl
theorem if_switch_16192 : Sem.findSwitchTarget 16192 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 70)) := rfl
theorem if_switch_16193 : Sem.findSwitchTarget 16193 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 78)) := rfl
theorem if_switch_16194 : Sem.findSwitchTarget 16194 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 86)) := rfl
theorem if_switch_16195 : Sem.findSwitchTarget 16195 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 88)) := rfl
theorem if_switch_16196 : Sem.findSwitchTarget 16196 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 93)) := rfl
theorem if_switch_16197 : Sem.findSwitchTarget 16197 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 104)) := rfl
theorem if_switch_16198 : Sem.findSwitchTarget 16198 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 114)) := rfl
theorem if_switch_16199 : Sem.findSwitchTarget 16199 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 129)) := rfl
theorem if_switch_16200 : Sem.findSwitchTarget 16200 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 131)) := rfl
theorem if_switch_16201 : Sem.findSwitchTarget 16201 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 144)) := rfl
theorem if_switch_16202 : Sem.findSwitchTarget 16202 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 148)) := rfl
theorem if_switch_16203 : Sem.findSwitchTarget 16203 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 157)) := rfl
theorem if_switch_16204 : Sem.findSwitchTarget 16204 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 160)) := rfl
theorem if_switch_16205 : Sem.findSwitchTarget 16205 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 170)) := rfl
theorem if_switch_16206 : Sem.findSwitchTarget 16206 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 176)) := rfl
theorem if_switch_16207 : Sem.findSwitchTarget 16207 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 179)) := rfl
theorem if_switch_16208 : Sem.findSwitchTarget 16208 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 182)) := rfl
theorem if_switch_16209 : Sem.findSwitchTarget 16209 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 185)) := rfl
theorem if_switch_16210 : Sem.findSwitchTarget 16210 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 188)) := rfl
theorem if_switch_16211 : Sem.findSwitchTarget 16211 (.block ifSwitchList) =
    some (.block (.nop :: ifSwitchList.drop 190)) := rfl


/-- The 32 case labels of the main switch. -/
def ifCaseVals : List Int := [16180, 16181, 16182, 16183, 16184, 16185, 16186, 16187, 16188, 16189, 16190, 16191, 16192, 16193, 16194, 16195, 16196, 16197, 16198, 16199, 16200, 16201, 16202, 16203, 16204, 16205, 16206, 16207, 16208, 16209, 16210, 16211]


theorem if_fsl_step {x : Int} (k : Nat) (hk : k < ifSwitchList.length)
    (h : Sem.findSwitchStmt x false (ifSwitchList[k]'hk) = none) :
    Sem.findSwitchList x false (ifSwitchList.drop k) =
      Sem.findSwitchList x false (ifSwitchList.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]
  show (match Sem.findSwitchStmt x false (ifSwitchList[k]'hk) with
    | some found => some (found :: ifSwitchList.drop (k + 1))
    | none => Sem.findSwitchList x false (ifSwitchList.drop (k + 1))) = _
  rw [h]

theorem if_fss_case {x v : Int} {s : CStmt} (hs : s = .caseStmt v .nop) (hv : v ≠ x) :
    Sem.findSwitchStmt x false s = none := by
  subst hs
  have hb : (!false && v == x) = false := by simp; exact hv
  show (if (!false && v == x) = true then some CStmt.nop else Sem.findSwitchStmt x false .nop) = none
  rw [hb]; rfl

theorem if_switch_none (x : Int) (hx : ∀ v ∈ ifCaseVals, v ≠ x) :
    Sem.findSwitchList x false ifSwitchList = none := by
  rw [show ifSwitchList = ifSwitchList.drop 0 from rfl]
  rw [if_fsl_step 0 (by decide) (if_fss_case (v := 16180) rfl (hx 16180 (by simp [ifCaseVals])))]
  rw [if_fsl_step 1 (by decide) rfl]
  rw [if_fsl_step 2 (by decide) rfl]
  rw [if_fsl_step 3 (by decide) rfl]
  rw [if_fsl_step 4 (by decide) rfl]
  rw [if_fsl_step 5 (by decide) rfl]
  rw [if_fsl_step 6 (by decide) rfl]
  rw [if_fsl_step 7 (by decide) rfl]
  rw [if_fsl_step 8 (by decide) rfl]
  rw [if_fsl_step 9 (by decide) rfl]
  rw [if_fsl_step 10 (by decide) rfl]
  rw [if_fsl_step 11 (by decide) rfl]
  rw [if_fsl_step 12 (by decide) rfl]
  rw [if_fsl_step 13 (by decide) rfl]
  rw [if_fsl_step 14 (by decide) rfl]
  rw [if_fsl_step 15 (by decide) rfl]
  rw [if_fsl_step 16 (by decide) rfl]
  rw [if_fsl_step 17 (by decide) (if_fss_case (v := 16181) rfl (hx 16181 (by simp [ifCaseVals])))]
  rw [if_fsl_step 18 (by decide) rfl]
  rw [if_fsl_step 19 (by decide) rfl]
  rw [if_fsl_step 20 (by decide) rfl]
  rw [if_fsl_step 21 (by decide) rfl]
  rw [if_fsl_step 22 (by decide) rfl]
  rw [if_fsl_step 23 (by decide) rfl]
  rw [if_fsl_step 24 (by decide) rfl]
  rw [if_fsl_step 25 (by decide) rfl]
  rw [if_fsl_step 26 (by decide) (if_fss_case (v := 16182) rfl (hx 16182 (by simp [ifCaseVals])))]
  rw [if_fsl_step 27 (by decide) rfl]
  rw [if_fsl_step 28 (by decide) rfl]
  rw [if_fsl_step 29 (by decide) rfl]
  rw [if_fsl_step 30 (by decide) rfl]
  rw [if_fsl_step 31 (by decide) rfl]
  rw [if_fsl_step 32 (by decide) (if_fss_case (v := 16183) rfl (hx 16183 (by simp [ifCaseVals])))]
  rw [if_fsl_step 33 (by decide) rfl]
  rw [if_fsl_step 34 (by decide) rfl]
  rw [if_fsl_step 35 (by decide) rfl]
  rw [if_fsl_step 36 (by decide) rfl]
  rw [if_fsl_step 37 (by decide) rfl]
  rw [if_fsl_step 38 (by decide) (if_fss_case (v := 16184) rfl (hx 16184 (by simp [ifCaseVals])))]
  rw [if_fsl_step 39 (by decide) rfl]
  rw [if_fsl_step 40 (by decide) rfl]
  rw [if_fsl_step 41 (by decide) (if_fss_case (v := 16185) rfl (hx 16185 (by simp [ifCaseVals])))]
  rw [if_fsl_step 42 (by decide) rfl]
  rw [if_fsl_step 43 (by decide) rfl]
  rw [if_fsl_step 44 (by decide) rfl]
  rw [if_fsl_step 45 (by decide) (if_fss_case (v := 16186) rfl (hx 16186 (by simp [ifCaseVals])))]
  rw [if_fsl_step 46 (by decide) rfl]
  rw [if_fsl_step 47 (by decide) rfl]
  rw [if_fsl_step 48 (by decide) rfl]
  rw [if_fsl_step 49 (by decide) (if_fss_case (v := 16187) rfl (hx 16187 (by simp [ifCaseVals])))]
  rw [if_fsl_step 50 (by decide) rfl]
  rw [if_fsl_step 51 (by decide) rfl]
  rw [if_fsl_step 52 (by decide) (if_fss_case (v := 16188) rfl (hx 16188 (by simp [ifCaseVals])))]
  rw [if_fsl_step 53 (by decide) rfl]
  rw [if_fsl_step 54 (by decide) rfl]
  rw [if_fsl_step 55 (by decide) rfl]
  rw [if_fsl_step 56 (by decide) rfl]
  rw [if_fsl_step 57 (by decide) rfl]
  rw [if_fsl_step 58 (by decide) (if_fss_case (v := 16189) rfl (hx 16189 (by simp [ifCaseVals])))]
  rw [if_fsl_step 59 (by decide) rfl]
  rw [if_fsl_step 60 (by decide) rfl]
  rw [if_fsl_step 61 (by decide) rfl]
  rw [if_fsl_step 62 (by decide) rfl]
  rw [if_fsl_step 63 (by decide) (if_fss_case (v := 16190) rfl (hx 16190 (by simp [ifCaseVals])))]
  rw [if_fsl_step 64 (by decide) rfl]
  rw [if_fsl_step 65 (by decide) rfl]
  rw [if_fsl_step 66 (by decide) rfl]
  rw [if_fsl_step 67 (by decide) (if_fss_case (v := 16191) rfl (hx 16191 (by simp [ifCaseVals])))]
  rw [if_fsl_step 68 (by decide) rfl]
  rw [if_fsl_step 69 (by decide) (if_fss_case (v := 16192) rfl (hx 16192 (by simp [ifCaseVals])))]
  rw [if_fsl_step 70 (by decide) rfl]
  rw [if_fsl_step 71 (by decide) rfl]
  rw [if_fsl_step 72 (by decide) rfl]
  rw [if_fsl_step 73 (by decide) rfl]
  rw [if_fsl_step 74 (by decide) rfl]
  rw [if_fsl_step 75 (by decide) rfl]
  rw [if_fsl_step 76 (by decide) rfl]
  rw [if_fsl_step 77 (by decide) (if_fss_case (v := 16193) rfl (hx 16193 (by simp [ifCaseVals])))]
  rw [if_fsl_step 78 (by decide) rfl]
  rw [if_fsl_step 79 (by decide) rfl]
  rw [if_fsl_step 80 (by decide) rfl]
  rw [if_fsl_step 81 (by decide) rfl]
  rw [if_fsl_step 82 (by decide) rfl]
  rw [if_fsl_step 83 (by decide) rfl]
  rw [if_fsl_step 84 (by decide) rfl]
  rw [if_fsl_step 85 (by decide) (if_fss_case (v := 16194) rfl (hx 16194 (by simp [ifCaseVals])))]
  rw [if_fsl_step 86 (by decide) rfl]
  rw [if_fsl_step 87 (by decide) (if_fss_case (v := 16195) rfl (hx 16195 (by simp [ifCaseVals])))]
  rw [if_fsl_step 88 (by decide) rfl]
  rw [if_fsl_step 89 (by decide) rfl]
  rw [if_fsl_step 90 (by decide) rfl]
  rw [if_fsl_step 91 (by decide) rfl]
  rw [if_fsl_step 92 (by decide) (if_fss_case (v := 16196) rfl (hx 16196 (by simp [ifCaseVals])))]
  rw [if_fsl_step 93 (by decide) rfl]
  rw [if_fsl_step 94 (by decide) rfl]
  rw [if_fsl_step 95 (by decide) rfl]
  rw [if_fsl_step 96 (by decide) rfl]
  rw [if_fsl_step 97 (by decide) rfl]
  rw [if_fsl_step 98 (by decide) rfl]
  rw [if_fsl_step 99 (by decide) rfl]
  rw [if_fsl_step 100 (by decide) rfl]
  rw [if_fsl_step 101 (by decide) rfl]
  rw [if_fsl_step 102 (by decide) rfl]
  rw [if_fsl_step 103 (by decide) (if_fss_case (v := 16197) rfl (hx 16197 (by simp [ifCaseVals])))]
  rw [if_fsl_step 104 (by decide) rfl]
  rw [if_fsl_step 105 (by decide) rfl]
  rw [if_fsl_step 106 (by decide) rfl]
  rw [if_fsl_step 107 (by decide) rfl]
  rw [if_fsl_step 108 (by decide) rfl]
  rw [if_fsl_step 109 (by decide) rfl]
  rw [if_fsl_step 110 (by decide) rfl]
  rw [if_fsl_step 111 (by decide) rfl]
  rw [if_fsl_step 112 (by decide) rfl]
  rw [if_fsl_step 113 (by decide) (if_fss_case (v := 16198) rfl (hx 16198 (by simp [ifCaseVals])))]
  rw [if_fsl_step 114 (by decide) rfl]
  rw [if_fsl_step 115 (by decide) rfl]
  rw [if_fsl_step 116 (by decide) rfl]
  rw [if_fsl_step 117 (by decide) rfl]
  rw [if_fsl_step 118 (by decide) rfl]
  rw [if_fsl_step 119 (by decide) rfl]
  rw [if_fsl_step 120 (by decide) rfl]
  rw [if_fsl_step 121 (by decide) rfl]
  rw [if_fsl_step 122 (by decide) rfl]
  rw [if_fsl_step 123 (by decide) rfl]
  rw [if_fsl_step 124 (by decide) rfl]
  rw [if_fsl_step 125 (by decide) rfl]
  rw [if_fsl_step 126 (by decide) rfl]
  rw [if_fsl_step 127 (by decide) rfl]
  rw [if_fsl_step 128 (by decide) (if_fss_case (v := 16199) rfl (hx 16199 (by simp [ifCaseVals])))]
  rw [if_fsl_step 129 (by decide) rfl]
  rw [if_fsl_step 130 (by decide) (if_fss_case (v := 16200) rfl (hx 16200 (by simp [ifCaseVals])))]
  rw [if_fsl_step 131 (by decide) rfl]
  rw [if_fsl_step 132 (by decide) rfl]
  rw [if_fsl_step 133 (by decide) rfl]
  rw [if_fsl_step 134 (by decide) rfl]
  rw [if_fsl_step 135 (by decide) rfl]
  rw [if_fsl_step 136 (by decide) rfl]
  rw [if_fsl_step 137 (by decide) rfl]
  rw [if_fsl_step 138 (by decide) rfl]
  rw [if_fsl_step 139 (by decide) rfl]
  rw [if_fsl_step 140 (by decide) rfl]
  rw [if_fsl_step 141 (by decide) rfl]
  rw [if_fsl_step 142 (by decide) rfl]
  rw [if_fsl_step 143 (by decide) (if_fss_case (v := 16201) rfl (hx 16201 (by simp [ifCaseVals])))]
  rw [if_fsl_step 144 (by decide) rfl]
  rw [if_fsl_step 145 (by decide) rfl]
  rw [if_fsl_step 146 (by decide) rfl]
  rw [if_fsl_step 147 (by decide) (if_fss_case (v := 16202) rfl (hx 16202 (by simp [ifCaseVals])))]
  rw [if_fsl_step 148 (by decide) rfl]
  rw [if_fsl_step 149 (by decide) rfl]
  rw [if_fsl_step 150 (by decide) rfl]
  rw [if_fsl_step 151 (by decide) rfl]
  rw [if_fsl_step 152 (by decide) rfl]
  rw [if_fsl_step 153 (by decide) rfl]
  rw [if_fsl_step 154 (by decide) rfl]
  rw [if_fsl_step 155 (by decide) rfl]
  rw [if_fsl_step 156 (by decide) (if_fss_case (v := 16203) rfl (hx 16203 (by simp [ifCaseVals])))]
  rw [if_fsl_step 157 (by decide) rfl]
  rw [if_fsl_step 158 (by decide) rfl]
  rw [if_fsl_step 159 (by decide) (if_fss_case (v := 16204) rfl (hx 16204 (by simp [ifCaseVals])))]
  rw [if_fsl_step 160 (by decide) rfl]
  rw [if_fsl_step 161 (by decide) rfl]
  rw [if_fsl_step 162 (by decide) rfl]
  rw [if_fsl_step 163 (by decide) rfl]
  rw [if_fsl_step 164 (by decide) rfl]
  rw [if_fsl_step 165 (by decide) rfl]
  rw [if_fsl_step 166 (by decide) rfl]
  rw [if_fsl_step 167 (by decide) rfl]
  rw [if_fsl_step 168 (by decide) rfl]
  rw [if_fsl_step 169 (by decide) (if_fss_case (v := 16205) rfl (hx 16205 (by simp [ifCaseVals])))]
  rw [if_fsl_step 170 (by decide) rfl]
  rw [if_fsl_step 171 (by decide) rfl]
  rw [if_fsl_step 172 (by decide) rfl]
  rw [if_fsl_step 173 (by decide) rfl]
  rw [if_fsl_step 174 (by decide) rfl]
  rw [if_fsl_step 175 (by decide) (if_fss_case (v := 16206) rfl (hx 16206 (by simp [ifCaseVals])))]
  rw [if_fsl_step 176 (by decide) rfl]
  rw [if_fsl_step 177 (by decide) rfl]
  rw [if_fsl_step 178 (by decide) (if_fss_case (v := 16207) rfl (hx 16207 (by simp [ifCaseVals])))]
  rw [if_fsl_step 179 (by decide) rfl]
  rw [if_fsl_step 180 (by decide) rfl]
  rw [if_fsl_step 181 (by decide) (if_fss_case (v := 16208) rfl (hx 16208 (by simp [ifCaseVals])))]
  rw [if_fsl_step 182 (by decide) rfl]
  rw [if_fsl_step 183 (by decide) rfl]
  rw [if_fsl_step 184 (by decide) (if_fss_case (v := 16209) rfl (hx 16209 (by simp [ifCaseVals])))]
  rw [if_fsl_step 185 (by decide) rfl]
  rw [if_fsl_step 186 (by decide) rfl]
  rw [if_fsl_step 187 (by decide) (if_fss_case (v := 16210) rfl (hx 16210 (by simp [ifCaseVals])))]
  rw [if_fsl_step 188 (by decide) rfl]
  rw [if_fsl_step 189 (by decide) (if_fss_case (v := 16211) rfl (hx 16211 (by simp [ifCaseVals])))]
  rw [if_fsl_step 190 (by decide) rfl]
  rw [if_fsl_step 191 (by decide) rfl]
  rfl

/-- `default:` dispatch for every mode value without a case label. -/
theorem if_switch_default (x : Int) (hx : ∀ v ∈ ifCaseVals, v ≠ x) :
    Sem.findSwitchTarget x (.block ifSwitchList) =
      some (.block (.nop :: ifSwitchList.drop 191)) := by
  unfold Sem.findSwitchTarget
  have h1 : Sem.findSwitchStmt x false (.block ifSwitchList) = none := by
    show (Sem.findSwitchList x false ifSwitchList).map CStmt.block = none
    rw [if_switch_none x hx]; rfl
  rw [h1]
  rfl

end Zlib.Proof.InflateMain
