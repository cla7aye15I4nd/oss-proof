import Zlib.Proof.Gzwrite.Comp.Spec
import Zlib.Proof.Gzwrite.Zero.Preds

/-! # `gz_comp` against the coherent post `GzCompPostC` (`Zlib.Proof.GzwriteCompSpecC`)

The frame lemmas of `FrozenCallSpec.of_vcFn_local` for `GzCompPostC`, and the spec constructor. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzCompPostC_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzCompPostC prog gEnv m0 os0 m os args rv m1 os') :
    GzCompPostC prog gEnv m0 os0 m os args rv m2 os' := by
  refine ⟨gzCompPostW_ext hle hblks hpo.1, fun gw flush ha hp sz hs hpos => ?_⟩
  obtain ⟨gw', hg, hin, hib, F⟩ := hpo.2 gw flush ha hp sz hs hpos
  exact ⟨gw', hg, hin, fun ib h => (hblks ib).trans (hib ib h), F.post_ext hle hblks⟩

theorem gzCompPostC_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzCompPostC prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) :=
  gzCompPostW_stack hslot hp hpo.1

theorem gzCompPostC_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzCompPostC prog gEnv m0 os0 m os args rv m_after os') :
    GzCompPostC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzCompPostW_drop hslot hstk hp hpo.1, fun gw flush ha hpc sz hs hpos => ?_⟩
  obtain ⟨gblk, hgb, _⟩ := hpc.2.1.2.1
  have hgzw : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  obtain ⟨gw', hg, hin, hib, F⟩ := hpo.2 gw flush ha (hslot.gzWriteStepPreCore hpc) sz
    (by rw [readNatField?_congr_block prog.tags hAg]; exact hs) hpos
  refine ⟨gw', hg, hin, fun ib hi => ?_, F.drop hslot hstk hpc.1⟩
  have hown : ib ∈ gw.ownedList := by simp [GzWitness.ownedList, hi]
  obtain ⟨blk, hb, _⟩ := hpc.2.1.owned_heap ib hown
  have hnb : ib ∉ bs := hslot.not_mem_of_some hb
  rw [dropBlks_blocks_not_mem _ _ hnb, hib ib hi]; exact hslot.agree ib hnb

private theorem gz_comp_params_scalarC : ∀ q ∈ gzwriteTU_fn_gz_comp.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_comp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl

/-- `gz_comp` against the coherent post `GzCompPostC`, from a `vcFn` proof of its body. -/
noncomputable def gzCompSpecOfVCC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (cfg : AnnConfig)
    (hvc : vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_comp
      (annotateCStmt cfg gzwriteTU_fn_gz_comp.body)
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local specs gzwriteTU_fn_gz_comp
    (annotateCStmt cfg gzwriteTU_fn_gz_comp.body) _ _
    h.prog_fns_gz_comp (erase_annotateCStmt _ _) gz_comp_params_scalarC (Or.inl rfl)
    gzCompPostC_ext gzCompPre_mono gzCompPostC_stack
    (fun hslot hp hpo => gzCompPostC_drop hslot (gzCompPostC_stack hslot hp hpo).2.1 hp hpo) hvc

end Zlib.Proof
