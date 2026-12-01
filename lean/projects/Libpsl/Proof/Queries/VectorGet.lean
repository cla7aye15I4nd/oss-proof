import Libpsl.Proof.Spec
import VCGen.AutoCore

namespace Libpsl.Proof

open C99 Machine C99.Sem VCGen VCGen.Call Libpsl.Spec Libpsl.Psl

set_option linter.unusedSimpArgs false in
/-- A missing vector returns a null entry for every signed index. -/
theorem vector_get_null_vc (p : Prog) {cfg : PointerConfig} {ext : ExtHandler} :
    vcFn p cfg (SpecEnv.empty p cfg ext) pslTU_fn_vector_get
      (annotateCStmt {} pslTU_fn_vector_get.body)
      (fun _ _ args => ∃ i : BitVec 32, args = [.null, .int .i32 i])
      (fun m os _ rv m' os' => rv = .null ∧ m' = m ∧ os' = os) := by
  rintro m os args typed len ⟨i, rfl⟩
  dsimp only [pslTU_fn_vector_get, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_unfold
  have cmp : vcIntBinOp .lt .i32 i .i32 0 = (True,
      .int .i32 (if i.toInt < 0 then 1 else 0), .int .i32) := by
    unfold vcIntBinOp
    simp [valIntNum, cmpOrd, IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.signed, IntKind.bits]
  by_cases neg : i.toInt < 0
  iterate 5
    all_goals vc_unfold <;> try simp [vcVarCont, RegEnv.lookup, vcBinary, cmp, vcBranch, vcTruthy, neg,
      IntKind.bits, vcUnary, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, SymState.exitFn]
  all_goals erw [cmp]
  all_goals simp [neg, IntKind.bits]
  all_goals simp [evalUnary, isTruthy, IntKind.bits]

end Libpsl.Proof
