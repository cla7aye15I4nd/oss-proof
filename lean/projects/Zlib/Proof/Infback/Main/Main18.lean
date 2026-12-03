import Zlib.Proof.Infback.Main.Main17

/-!
# `Zlib.Proof.InfbackMain18` — building `IbCtx` from the `inflateBack` precondition (after the
declarations)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Facts about the arguments of `inflateBack` (strm non-NULL). -/
theorem ib_arg_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {a1 a2 a3 a4 : Val}
    {ibw : InflateBackWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hpre : inflateBack_contract.pre prog.tags owned v m [.ptr sb soff, a1, a2, a3, a4])
    (hawt : Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false [.ptr sb soff, a1, a2, a3, a4])
    (hhas : ((sb, soff), .inflateBack) ∈ v.streams)
    (hibw : InflateBackInv prog.tags m (.ptr sb soff) ibw) :
    owned ibw.stBid ∧ ¬ owned sb ∧ TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧
    (∃ inSym, a1 = .fnPtr inSym ∧ prog.fns inSym = none ∧ inSym ≠ "LSEEK" ∧ isStdLibcSym inSym = false) ∧
    (∃ outSym, a3 = .fnPtr outSym ∧ prog.fns outSym = none ∧ outSym ≠ "LSEEK" ∧
      isStdLibcSym outSym = false) ∧
    ValScalarTyped (.ptr .void) a2 ∧ ValScalarTyped (.ptr .void) a4 := by
  have hpre' := hpre
  dsimp only [inflateBack_contract] at hpre'
  obtain ⟨hsr, hfn, _⟩ := hpre'
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, hnot_sb, hsw_own, _⟩ := hInv.lookup_stream hhas
  cases sw with
  | deflate _ | inflate _ => cases hkind
  | inflateBack ibw' =>
  have hibw' : InflateBackInv prog.tags m (.ptr sb soff) ibw' := hsw_inv
  have heq := hibw'.unique hibw
  subst heq
  have hown : owned ibw'.stBid := hsw_own _ (by simp [StreamWit.ownedList, InflateBackWitness.ownedList])
  rcases hsr.1 with hnull | ⟨_, htc, _⟩
  · cases hnull
  rcases hfn with hnull | ⟨⟨inSym, rfl⟩, ⟨outSym, rfl⟩⟩
  · cases hnull
  have h1 := hawt.2.2 1 (by decide)
  have h3 := hawt.2.2 3 (by decide)
  have h2 := hawt.2.1 2 (by decide)
  have h4 := hawt.2.1 4 (by decide)
  simp [inflateBack_contract] at h1 h3 h2 h4
  refine ⟨hown, hnot_sb, htc, ⟨inSym, rfl, h1⟩, ⟨outSym, rfl, h3⟩, ?_, ?_⟩
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, infbackTU_fn_inflateBack] using h2
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, infbackTU_fn_inflateBack] using h4

end Zlib.Proof.Infback
