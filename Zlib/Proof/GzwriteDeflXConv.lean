import Zlib.Proof.GzwriteDeflXDef
import Zlib.Proof.GzwriteCompExit
import Zlib.Proof.DeflateMainXLem

/-! # `deflate` specs against `GzwDeflPostX` (`Zlib.Proof.GzwriteDeflXConv`)

* `gzwDeflXOfW D hLFO hFin`: from `DeflatePostW` and the two named facts.  `GzwLFOHyp` reads `DeflateStateInv`
  at the post-state, the frozen `DeflateLastFlushOut` at the pre-state; the two witnesses are the same by
  `deflateStateInv_unique_de` (the post's success branch gives one witness `dw` with the invariant at both states).
* `gzwDeflXOfWF D hFin`: from the frozen `FrozenDeflatePost` (`= DeflatePostWF`): `DeflateLastFlushOut` is a
  projection; `GzwFinHyp` (the entry check, pre-state) is still a named fact (the frozen `DeflateNotFinishState`
  states the post-state). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- The two extra clauses under the stack-slot drop. -/
theorem gzw_deflX_extra_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hx : DeflateMain.DeflateLastFlushOut prog gEnv m args rv m_after ∧ GzwDeflFinPre prog gEnv m args rv) :
    DeflateMain.DeflateLastFlushOut prog gEnv m_clean args rv (dropBlks m_after bs) ∧
      GzwDeflFinPre prog gEnv m_clean args rv := by
  obtain ⟨_, sp, fl, rfl, hst⟩ := hpre
  rcases hst with rfl | ⟨sb, soff, dw0, _, _, _, _, _, _, rfl, htc, hinv0, _⟩
  · refine ⟨fun _ _ _ _ _ _ ha => ?_, fun _ _ _ _ _ ha => ?_⟩ <;> cases ha
  obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
  have hsbn := hslot.not_mem_of_some hsb
  have hSd := dropBlks_blocks_not_mem m_after bs hsbn
  have hstn : dw0.stBid ∉ bs := by
    obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList])
    exact hslot.not_mem_of_some hblk
  have hT : m.blocks dw0.stBid = m_clean.blocks dw0.stBid := hslot.agree _ hstn
  have hTd := dropBlks_blocks_not_mem m_after bs hstn
  have hinvm := DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0
  refine ⟨fun sb' soff' fl' r dw aO' ha hr hr2 hi h1 h2 => ?_, fun sb' soff' fl' r dw ha hr hr2 hf hi => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    rw [readIntField?_congr_block _ hTd]
    exact hx.1 _ _ _ r dw0 aO' rfl hr hr2 hinvm ((readNatField?_congr_block _ hSd).symm.trans h1) h2
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    rw [← readIntField?_congr_block _ hT]
    exact hx.2 _ _ _ r dw0 rfl hr hr2 hf hinvm

theorem gzw_deflX_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwDeflPostX prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨mr, mb, a, f, heff, hdisj⟩ := dm_heffC hslot hp hpo.1.1
  refine heff.post_stack (fun x hx => ?_)
  obtain ⟨h1, h2⟩ := hdisj x hx
  refine ⟨h1, h2, fun hf => ?_⟩
  obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack x hx
  obtain ⟨fblk, hfblk, hfk, _⟩ := heff.2.2.2.2.1 x hf
  rw [hsblk] at hfblk; cases hfblk; rw [hsk] at hfk; cases hfk

theorem gzw_deflX_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hpo : GzwDeflPostX prog gEnv m0 os0 m os args rv m_after os') :
    GzwDeflPostX prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' :=
  ⟨⟨dm_dropC hslot (gzw_deflX_stack hslot hp hpo).2.1 hp hpo.1.1, dmX_drop hslot hp hpo.1.2⟩,
    gzw_deflX_extra_drop hslot hp hpo.2⟩

/-- `deflate` against `GzwDeflPostX` from a `DeflatePostW` spec and the two named facts. -/
noncomputable def gzwDeflXOfW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0) :=
  D.weakenPost
    (fun m os args rv m' os' _ hpo => ⟨hpo, fun sb soff fl r dw aO' ha hr hr2 hinv h1 h2 hl => by
        have hpo0 := hpo
        obtain ⟨⟨_, _, strm, fl0, r0, hargs, _, hor⟩, _⟩ := hpo0.1
        rcases hor with ⟨hnull, _⟩ | ⟨sb1, soff1, dw1, _, _, _, _, _, _, _, _, _, _, hstr, hinvA, hinvB, _⟩
        · subst hnull; rw [ha] at hargs; cases hargs
        · subst hstr
          rw [ha] at hargs
          obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj hargs
          have e := deflateStateInv_unique_de hinvA hinv; subst e
          refine hLFO m os _ rv m' os' hpo sb soff dw1 fl aO' ha ?_ hinvB h1 h2 hl
          intro he; apply hr2; rw [hr] at he
          have e2 := dm_ret_inj he; rw [e2]; decide,
      fun sb soff fl r dw ha hr hr2 hf hinv => hFin m os args rv m' os' hpo sb soff fl r dw ha hr hr2 hf hinv⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_deflX_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_deflX_drop ⟨h1, h2, h3, h4, h5⟩ hp hpo)

/-- `deflate` against `GzwDeflPostX` from the frozen `deflate` spec (`FrozenDeflatePost`) and `GzwFinHyp`. -/
noncomputable def gzwDeflXOfWF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0))
    (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0) :=
  D.weakenPost
    (fun m os args rv m' os' _ hpo => ⟨hpo.1, hpo.2.1,
      fun sb soff fl r dw ha hr hr2 hf hinv => hFin m os args rv m' os' hpo.1 sb soff fl r dw ha hr hr2 hf hinv⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_deflX_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_deflX_drop ⟨h1, h2, h3, h4, h5⟩ hp hpo)

end Zlib.Proof
