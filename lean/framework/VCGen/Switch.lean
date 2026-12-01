import VCGen.AnnAST

namespace VCGen.AnnStmt

/-- Dispatch in a flat C switch with case labels, a default label, and returns. -/
theorem findSwitch_block (n : Int) (ss : List AnnStmt) :
    findSwitchAnnTarget n (.block ss) =
      ((findSwitchAnnList n false ss).map .block).orElse
        (fun _ => (findSwitchAnnList n true ss).map .block) := rfl

theorem findSwitch_case (n v : Int) (d : Bool) (tl : List AnnStmt) :
    findSwitchAnnList n d (.caseStmt v .nop :: tl) =
      if !d && n == v then some (.nop :: tl) else findSwitchAnnList n d tl := by
  rw [Bool.beq_comm (a := n) (b := v)]
  change (match (if !d && v == n then some AnnStmt.nop else none) with
    | some found => some (found :: tl) | none => findSwitchAnnList n d tl) = _
  cases (!d && v == n) <;> rfl

theorem findSwitch_case_hit (n : Int) (tl : List AnnStmt) :
    findSwitchAnnList n false (.caseStmt n .nop :: tl) = some (.nop :: tl) := by
  simp [findSwitch_case]

theorem findSwitch_case_miss (n v : Int) (tl : List AnnStmt) (h : n ≠ v) :
    findSwitchAnnList n false (.caseStmt v .nop :: tl) = findSwitchAnnList n false tl := by
  simp [findSwitch_case, h]

theorem findSwitch_case_skip (n v : Int) (tl : List AnnStmt) :
    findSwitchAnnList n true (.caseStmt v .nop :: tl) = findSwitchAnnList n true tl := by
  simp [findSwitch_case]

theorem findSwitch_default (n : Int) (d : Bool) (tl : List AnnStmt) :
    findSwitchAnnList n d (.defaultStmt .nop :: tl) =
      if d then some (.nop :: tl) else findSwitchAnnList n d tl := by
  cases d <;> rfl

theorem findSwitch_return (n : Int) (d : Bool) (e : Option C99.CExpr) (tl : List AnnStmt) :
    findSwitchAnnList n d (.returnStmt e :: tl) = findSwitchAnnList n d tl := rfl

theorem findSwitch_nil (n : Int) (d : Bool) : findSwitchAnnList n d [] = none := rfl

end VCGen.AnnStmt
