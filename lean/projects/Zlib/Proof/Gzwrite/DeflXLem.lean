import Zlib.Proof.Deflate.Main.FrameC
import Zlib.Proof.Deflate.Init.Init2FP

/-! # Local copies of four `deflate()` consumer-clause lemmas (`Zlib.Proof.GzwriteDeflXLem`)

`gzwx_args_inj`, `gzwx_ret_inj`, `gzwx_meas_congr`, `gzwx_X_drop`: verbatim copies of `dm_args_inj`, `dm_ret_inj`,
`dm_meas_congr`, `dmX_drop` (`DeflateMainXLem`), so that the gzwrite chain does not depend on the in-flight
`DeflateMainXLem` module. -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem gzwx_args_inj {a a' : BlockId} {b b' : Int64} {f f' : BitVec IntKind.i32.bits}
    (h : [Val.ptr a b, Val.int IntKind.i32 f] = [Val.ptr a' b', Val.int IntKind.i32 f']) :
    a = a' ∧ b = b' ∧ f = f' := by
  injection h with e1 e2; injection e1 with e3 e4; injection e2 with e5 _; injection e5 with _ e6
  exact ⟨e3, e4, e6⟩

theorem gzwx_ret_inj {r r' : BitVec IntKind.i32.bits} (h : Val.int IntKind.i32 r = Val.int IntKind.i32 r') :
    r = r' := by
  injection h

theorem gzwx_meas_congr {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {a : Nat} {f : Int}
    (h : m2.blocks dw.stBid = m1.blocks dw.stBid) :
    deflateFlushMeasure tags m2 dw a f = deflateFlushMeasure tags m1 dw a f := by
  unfold deflateFlushMeasure
  rw [dm_tuple_congr h]
  simp only [readNatField?_congr_block tags h, readIntField?_congr_block tags h]


/-- `DeflateX` under the stack-slot drop of `FrozenCallSpec.of_vcFn_localEffect`. -/
theorem gzwx_X_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflatePre prog gEnv m0 os0 m_clean os args)
    (hx : DeflateX prog gEnv m args rv m_after) : DeflateX prog gEnv m_clean args rv (dropBlks m_after bs) := by
  obtain ⟨_, sp, fl, rfl, hst⟩ := hpre
  rcases hst with rfl | ⟨sb, soff, dw0, _, _, _, _, _, _, rfl, htc, hinv0, _⟩
  · refine ⟨fun _ _ _ _ _ _ ha => ?_, fun _ _ _ _ _ _ _ _ ha => ?_, fun _ _ _ _ _ ha => ?_, fun _ _ _ _ _ _ _ ha => ?_⟩ <;> cases ha
  obtain ⟨_, _, sblk, hpt2, hsb, _⟩ := htc; cases hpt2
  have hsbn := hslot.not_mem_of_some hsb
  have hS : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsbn
  have hSd := dropBlks_blocks_not_mem m_after bs hsbn
  have hnot_own : ∀ b ∈ dw0.ownedList, b ∉ bs := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap b hb; exact hslot.not_mem_of_some hblk
  have hstn := hnot_own _ (by simp [DeflateWitness.ownedList] : dw0.stBid ∈ dw0.ownedList)
  have hT : m.blocks dw0.stBid = m_clean.blocks dw0.stBid := hslot.agree _ hstn
  have hTd := dropBlks_blocks_not_mem m_after bs hstn
  have hinvm := DeflateApi.DeflateStateInv.slot hslot ⟨sblk, hsb⟩ hinv0
  refine ⟨fun sb' soff' fl' r aI' aO' ha hr hf hr2 h1 h2 h3 => ?_,
    fun sb' soff' dw fl' aI aI' aO aO' ha hi hg f0 f5 h1 h2 h3 h4 hlt hgd hgd2 => ?_,
    fun sb' soff' fl' dw aO ha hi f0 f5 f4 hlf hai hpd hao hpos => ?_,
    fun sb' soff' fl' r dw aO' p' ha hr hr2 hi h1 h2 h3 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := gzwx_args_inj ha
    exact hx.1 _ _ _ r aI' aO' rfl hr hf hr2 ((readNatField?_congr_block _ hSd).symm.trans h1)
      ((readNatField?_congr_block _ hSd).symm.trans h2) h3
  · obtain ⟨rfl, rfl, rfl⟩ := gzwx_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    have := hx.2.1 _ _ dw0 _ aI aI' aO aO' rfl hinvm ((readField?_congr_block _ hT).trans hg) f0 f5
      ((readNatField?_congr_block _ hS).trans h1) ((readNatField?_congr_block _ hSd).symm.trans h2)
      ((readNatField?_congr_block _ hS).trans h3) ((readNatField?_congr_block _ hSd).symm.trans h4) hlt
      (fun hl => hgd ((readIntField?_congr_block _ hT).symm.trans hl))
      (fun hl f1 f4 p hp hp0 => hgd2 ((readIntField?_congr_block _ hT).symm.trans hl) f1 f4 p
        ((readNatField?_congr_block _ hT).symm.trans hp) hp0)
    rw [gzwx_meas_congr hTd, ← gzwx_meas_congr (m2 := m) (m1 := m_clean) hT]; exact this
  · obtain ⟨rfl, rfl, rfl⟩ := gzwx_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    obtain ⟨h1, h2⟩ := hx.2.2.1 _ _ _ dw0 aO rfl hinvm f0 f5 f4 ((readIntField?_congr_block _ hT).trans hlf)
      ((readNatField?_congr_block _ hS).trans hai) ((readNatField?_congr_block _ hT).trans hpd)
      ((readNatField?_congr_block _ hS).trans hao) hpos
    exact ⟨h1, (readNatField?_congr_block _ hSd).trans h2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := gzwx_args_inj ha
    have e := deflateStateInv_unique_de hinv0 hi; subst e
    exact hx.2.2.2 _ _ _ r dw0 aO' p' rfl hr hr2 hinvm ((readNatField?_congr_block _ hSd).symm.trans h1) h2
      ((readNatField?_congr_block _ hTd).symm.trans h3)


end Zlib.Proof
