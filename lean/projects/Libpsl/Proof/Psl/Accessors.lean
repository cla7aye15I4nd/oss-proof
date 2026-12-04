import Libpsl.Proof.Basic

/-! Body VCs for the small public accessors in `src/psl.c`. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Psl

set_option maxRecDepth 2000000

theorem pslBuiltin_vcFn (prog : Prog)
    (objectType : ∀ b ty, (prog.fnStatics "psl_builtin" ++ prog.globalEnv).lookup "builtin_psl" =
      some (b, ty) → bindingFn? prog.fnProtos ty = none) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_builtin
      (annotateCStmt {} pslTU_fn_psl_builtin.body)
      (fun _ _ _ => (List.lookup "builtin_psl" (prog.fnStatics "psl_builtin" ++ prog.globalEnv)).isSome = true)
      (fun _ _ _ _ _ _ => True) := by
  intro m os args hvt hlen hpre
  simp only [pslTU_fn_psl_builtin] at hlen hvt
  match args, hlen with
  | [], _ =>
    have hglobal := hpre
    dsimp only [pslTU_fn_psl_builtin, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_nil,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux,
      List.map]
    vc_unfold
    simp only [Option.isSome] at hglobal ⊢
    cases bound : (prog.fnStatics "psl_builtin" ++ prog.globalEnv).lookup "builtin_psl" with
    | none => simp [bound] at hglobal
    | some entry =>
      obtain ⟨b, ty⟩ := entry
      simp [addressOf, objectType b ty bound, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]

theorem pslGetVersion_vcFn (prog : Prog) :
    vcFn prog strictPointerConfig (noSpecs prog) pslTU_fn_psl_get_version
      (annotateCStmt {} pslTU_fn_psl_get_version.body)
      (fun _ _ _ => True) (fun _ _ _ _ _ _ => True) := by
  intro m os args hvt hlen hpre
  simp only [pslTU_fn_psl_get_version] at hlen hvt
  match args, hlen with
  | [], _ =>
    dsimp only [pslTU_fn_psl_get_version, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_nil,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux,
      List.map]
    vc_unfold
    unfold vcStrLit
    refine ⟨by decide, ?_⟩
    intro bid hle base
    unfold vcCast
    simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]

end Libpsl.Proof
