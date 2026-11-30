import Zlib.Proof.Gzwrite.Wr.Base
import Zlib.Proof.Gzwrite.ResetMain

/-! # `gz_comp` against the upper layer's `GzwriteWr.GzCompPostC2` (`Zlib.Proof.GzwriteCompPostC2W`)

`GzCompPostC2` adds the coherent step for `size = 0` on entry (`gz_comp` runs `gz_init` itself).  That clause is
not yet proved: it is the named hypothesis `GzwCompInitCohHyp` (to discharge it, the `gz_init` coherence step
`m → m1` from `FrozenGzInitPostC` must be threaded through `GzwCompLoopEntry` and composed with each exit's step
`m1 → m'`). -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- Open obligation (W2): the `size = 0` coherence clause of `GzCompPostC2`. -/
def GzwCompInitCohHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args rv m' os', GzCompPre prog gEnv m0 os0 m os args → GzCompPostC prog gEnv m0 os0 m os args rv m' os' →
  ∀ (gw : GzWitness) (flush : BitVec 32), args = [.ptr gw.gzBid 0, .int .i32 flush] →
    GzWriteStepPreCore false prog gEnv m0 os0 m os gw →
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw'

theorem gzw_compPostC2_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m os args rv m_after os') :
    GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzCompPostC_drop hslot hstk hp hpo.1, fun gw flush ha hpc hs => ?_⟩
  obtain ⟨gblk, hgb, _⟩ := hpc.2.1.2.1
  have hgzw : gw.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgzw
  obtain ⟨gw', hg, F⟩ := hpo.2 gw flush ha (hslot.gzWriteStepPreCore hpc)
    (by rw [readNatField?_congr_block prog.tags hAg]; exact hs)
  exact ⟨gw', hg, F.drop hslot hstk hpc.1⟩

/-- **`gz_comp` against `GzwriteWr.GzCompPostC2`**: `gzCompSpec5` plus the open `size = 0` coherence `HI`. -/
noncomputable def gzCompSpecC2H {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (HL : GzwCompLoopHyp prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT))
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts LI)
    (HI : GzwCompInitCohHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0) :=
  (gzCompSpec5 h userExt hInit2 D R A2 LI HT HL).weakenPost
    (fun _ _ _ _ _ _ hp hpo => ⟨hpo, HI _ _ _ _ _ _ hp hpo⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_compPostC2_drop ⟨h1, h2, h3, h4, h5⟩
      (gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp hpo)

end Zlib.Proof.Gzwrite
