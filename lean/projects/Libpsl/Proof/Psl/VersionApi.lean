import Libpsl.Proof.InitBuiltin
import Libpsl.Safety
import VCGen.AutoCore
import VCGen.StringLiteral

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Psl Libpsl.Spec

private def versionString : String := "0.23.3 (no IDNA support)"

private theorem version_vc {p : Prog} {ext : ExtHandler} :
    vcFn p strictPointerConfig (SpecEnv.empty p strictPointerConfig ext) pslTU_fn_psl_get_version
      (annotateCStmt {} pslTU_fn_psl_get_version.body)
      (fun _ _ _ => True)
      (fun m os _ rv m' os' => CString m' rv ∧ ROExt m m' ∧ os' = os) := by
  intro m os args _ hlen _
  simp only [pslTU_fn_psl_get_version] at hlen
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
    let m' := allocAt m bid hle (versionString.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((versionString.toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)
    have hstr := allocAt_strLit_cString hle (base := base) (str := versionString)
      (by decide) (by decide) (by decide)
    have hcast : vcCast m' (CTy.ptr (.const_ (.int .i8))) (.ptr bid 0) fun cv _ =>
        CString m' cv ∧ ROExt m m' := by
      unfold vcCast
      simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
      exact ⟨hstr.2, hstr.1⟩
    simpa [versionString, m'] using hcast

private theorem initVersion_definition_and_prototype
    {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {p : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState}
    (init : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (p, gEnv, m₀, os₀)) :
    p.fns "psl_get_version" = some pslTU_fn_psl_get_version ∧
    p.fnProtos "psl_get_version" = some (pslTU_fn_psl_get_version.retTy,
      pslTU_fn_psl_get_version.params.map (·.ty), false) := by
  have h := initProg_progOfTUs init
  constructor
  · rw [h.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]
    rfl
  · rw [h.2.2.1, C99.Sem.progOfTUs, Libpsl.Proof.allFiles_noFunctionAliases]
    rfl

/-- The linked public version getter returns its actual terminated source literal, preserves errno,
    and preserves the declared caller frame. -/
theorem psl_get_version_api_safe {gb sb lb : Nat → UInt64} {eb : UInt64}
    {p : Prog} {gEnv : Env} {m₀ : Mem} {os₀ : OSState} {view : Libpsl.Contract.ApiView}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (p, gEnv, m₀, os₀))
    (ext : ExtHandler) (m : Mem) :
    ApiCallSafeAt p gEnv ext view m psl_get_version_contract := by
  obtain ⟨found, sig⟩ := initVersion_definition_and_prototype init
  intro os args s herrno hpre typed enter
  have nil : args = [] := List.eq_nil_of_length_eq_zero typed.1
  subst args
  have call : WPTerm p strictPointerConfig ext
      (fun rv m' os' => CString m' rv ∧ ROExt m m' ∧ os' = os) s := by
    apply WPTerm.callState_of_vcFn (fn := pslTU_fn_psl_get_version) found sig rfl
      (erase_annotateCStmt {} _) _ _ _ (version_vc) _ _ trivial enter
    · intro param member
      cases member
    · refine Or.inr ⟨by decide, ?_⟩
      intro _ _ _ rv _ _ post
      rcases post with ⟨hcs, _, _⟩
      rcases hcs with ⟨b, off, len, hptr, _⟩
      rw [hptr]
      simp [ValScalarTyped, pslTU_fn_psl_get_version, CTy.unqual]
    · intro _ _ _ _ _ _ _ hnext hblocks post
      rcases post with ⟨hcs, hro, hos⟩
      refine ⟨?_, ?_, hos⟩
      · rcases hcs with ⟨b, off, len, hptr, hstr⟩
        refine ⟨b, off, len, hptr, ?_⟩
        unfold Mem.strlenAt at hstr ⊢
        rw [hblocks b]
        exact hstr
      · refine ⟨Nat.le_trans hro.1 hnext, ?_, ?_⟩
        · intro b hb
          rw [hblocks b, hro.2.1 b hb]
        · intro b blk hge hs
          rw [hblocks b] at hs
          exact hro.2.2 b blk hge hs
    · rfl
    · intro _ member
      cases member
  refine ⟨call.safe, ?_⟩
  intro rv m' os' exec
  obtain ⟨hcs, hro, rfl⟩ := call.post exec
  refine ⟨herrno, ?_, ?_⟩
  · exact ⟨hcs, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro b hb _
      rcases Option.isSome_iff_exists.mp hb with ⟨blk, hblk⟩
      exact hro.2.1 b (lt_nextBlock_of_some hblk)
    · intro b blk hnone hnew hallowed
      by_cases hge : m.nextBlock ≤ b
      · exact hro.2.2 b blk hge hnew
      · have hlt : b < m.nextBlock := Nat.lt_of_not_ge hge
        rw [hro.2.1 b hlt, hnone] at hnew
        cases hnew

end Libpsl.Proof
