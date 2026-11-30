import Zlib.Proof.Deflate.Main.CompIn
import Zlib.Proof.Deflate.Main.Trl.Step
import Zlib.Proof.Deflate.Main.Trl.Local

/-!
# `deflate()` — the block call as a `DMStepIn` (`Zlib.Proof.DeflateMainDBStep`)

`dm_stepIn_of_blk`: a block function's frozen post is a `DMStepIn`. `dm_stepIn_local`: a `DMStepIn` followed by
a local state-block step (`DMLocal`: the `status` / `last_flush` writes) is a `DMStepIn`.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dm_le_perm {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (heff : LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False)) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : ∃ blk', m'.blocks b = some blk' ∧ blk'.perm = blk.perm := by
  by_cases hT : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hm, _⟩ := heff.2.2.2.1 b blk hb hT id
    exact ⟨blk', hb', hm.2.2.1⟩
  · exact ⟨blk, (heff.2.2.1 b (by simp [hb]) (fun ht => hT (Or.inl ht)) (fun h => hT (Or.inr h)) id).trans hb, rfl⟩

theorem dm_stepIn_of_blk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits} {ret : Val}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hsbp : ∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw)
    (hobw : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 → Writable mm nO aO)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] ret m1 os1) :
    os1 = os ∧ DMStepIn prog gEnv m0 os0 mm m1 os sb soff dw := by
  obtain ⟨⟨hos, hlib, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, _, _, hinvA, hinvB, hacc, hmsg, s_ni, s_ai, s_no, s_ao, t_ni, t_ai, t_no, t_ao, _, _, _, haI, haO, hniEq,
    hniLt, hnoEq, hnoLt, _, _, _, _, _, _, _, _, _, _, hflds, hpor, hfp, hspp, _, hslk⟩,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hleF, _, hbE⟩ := hbp
  subst hos hsp hsP
  injection hargs with e1 _
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e1, hs1] at hs2
  simp only [Option.some.injEq, Val.ptr.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  have e3 := deflateStateInv_unique_de hinv hinvA
  subst e3
  refine ⟨rfl, hlib, hinvB, hacc, hmsg, ⟨nI, nI', aI, aI', s_ni, s_ai, t_ni, t_ai, haI, hniEq, hniLt⟩,
    hflds "gzhead" (by simp), fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hflds "wrap" (by simp)]; exact hw,
    hw0⟩, fun b blk hb hp => ?_, nO, nO', aO, aO', s_no, s_ao, t_no, t_ao, haO, hnoEq, hnoLt, hpor, hspp,
    localEffect_tighten_gen hleF hfp, hslk, hbE⟩
  by_cases hS : b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b)
  · exfalso
    rcases hS with rfl | hO | ⟨hlt, hpb⟩
    · obtain ⟨blk', hb', hp'⟩ := hsbp; rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp'
    · obtain ⟨blk', hb', _, hp'⟩ := hinv.owned_heap b hO; rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp'
    · obtain ⟨ob, oo, oblk, hpo, hob, hperm, _⟩ := hobw nO aO s_no s_ao (by omega)
      subst hpo; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
      rw [hb] at hob; cases hob; rw [hp] at hperm; cases hperm
  · rw [hfp.1 b (by simp [hb]) hS]; exact hb

theorem dm_stepIn_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB mC : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h1 : DMStepIn prog gEnv m0 os0 mA mB os sb soff dw) (hl : DMLocal prog gEnv m0 os0 mB mC os sb soff dw)
    (hsbB : (mB.blocks sb).isSome = true) (hsbo : sb ∉ dw.ownedList)
    (hdO : ∀ nO aO, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hdI : ∀ nI aI, readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      aI = 0 ∨ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb)) :
    DMStepIn prog gEnv m0 os0 mA mC os sb soff dw := by
  have hinvB := h1.2.1
  obtain ⟨_, _, hacc1, hmsg1, ⟨nI, nI', aI, aI', s_ni, s_ai, t_ni, t_ai, haI, hiEq, hiLt⟩, hgz1, hwr1, hro1, nO, nO',
    aO, aO', s_no, s_ao, t_no, t_ao, haO, hnoEq, hnoLt, hpor1, hspp1, heff1, _, hE1⟩ := h1
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hS : mC.blocks sb = mB.blocks sb :=
    dmt_local_blk hl hsbB (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))
  have hblk : ∀ p, (∀ b, PtrBlock p = some b → ¬ (b ∈ dw.ownedList ∨ b = sb)) →
      ∀ b, PtrBlock p = some b → (mB.blocks b).isSome = true → mC.blocks b = mB.blocks b := by
    intro p hp b hb hs
    exact dmt_local_blk hl hs (fun e => hp b hb (Or.inl (e ▸ hstO))) (fun e => hp b hb (Or.inl (e ▸ hpbO)))
  have hrd : ∀ p n, (∀ b, PtrBlock p = some b → ¬ (b ∈ dw.ownedList ∨ b = sb)) → Readable mB p n →
      Readable mC p n := by
    intro p n hp hr
    refine readable_congr_dr (fun b hb => hblk p hp b hb ?_) hr
    rcases hr with ⟨b', o, blk, rfl, hb', _⟩
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb; simp [hb']
  have hwrt : ∀ p n, (∀ b, PtrBlock p = some b → ¬ (b ∈ dw.ownedList ∨ b = sb)) → Writable mB p n →
      Writable mC p n := by
    intro p n hp hr
    refine writable_congr_dr (fun b hb => hblk p hp b hb ?_) hr
    rcases hr with ⟨b', o, blk, rfl, hb', _⟩
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb; simp [hb']
  refine ⟨hl.1, hl.2.1, fun h => StreamAccumulatorsInit.congr_block hS (hacc1 h),
    (readField?_congr_block _ hS).trans hmsg1,
    ⟨nI, nI', aI, aI', s_ni, s_ai, (readField?_congr_block _ hS).trans t_ni,
      (readNatField?_congr_block _ hS).trans t_ai, haI, hiEq, fun h => ?_⟩,
    hl.2.2.2.1.trans hgz1, fun w hw hw0 => ?_, fun b blk hb hp => dmt_local_ro hl hinvB (hro1 b blk hb hp) hp,
    nO, nO', aO, aO', s_no, s_ao, (readField?_congr_block _ hS).trans t_no, (readNatField?_congr_block _ hS).trans t_ao,
    haO, hnoEq, fun h => ?_, hpor1.trans (PreservesOutsideRange.of_blocks_eq hS),
    stackPost_trans_bl hspp1 hl.2.2.2.2.2.2 (fun _ h => h) (fun _ h => h.elim),
    LocalEffect.trans_noAlloc heff1 hl.2.2.2.2.2.1 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun b hb => ?_), hl.2.2.1, fun h => dmLocal_errno hl (hE1 h)⟩
  · obtain ⟨ib, ioff, g1, g2, g3⟩ := hiLt h
    refine ⟨ib, ioff, g1, g2, g3.imp id (fun hr => hrd _ _ ?_ hr)⟩
    rcases hdI nI aI s_ni s_ai with h0 | hd
    · omega
    intro b hb; rw [g2] at hb; apply hd b; rw [g1]; exact hb
  · obtain ⟨w1, a, b⟩ := hwr1 w hw hw0
    exact hl.2.2.2.2.1 w1 a b
  · obtain ⟨ob, ooff, g1, g2, g3, g4, g5⟩ := hnoLt h
    have hd : ∀ b, PtrBlock (Val.ptr ob ooff) = some b → ¬ (b ∈ dw.ownedList ∨ b = sb) := by
      intro b hb; exact hdO nO aO s_no s_ao (by omega) b (by rw [g1]; exact hb)
    have hd' : ∀ b, PtrBlock nO' = some b → ¬ (b ∈ dw.ownedList ∨ b = sb) := by
      intro b hb; rw [g2] at hb; exact hd b hb
    have hobS : (mB.blocks ob).isSome = true := by
      rcases g3 with ⟨b', o, blk, hp', hb', _⟩; rw [g1] at hp'
      simp only [Val.ptr.injEq] at hp'; rw [hp'.1]; simp [hb']
    refine ⟨ob, ooff, g1, g2, hrd _ _ (by rw [g1]; exact hd) g3,
      g4.trans (PreservesOutsideRange.of_blocks_eq (hblk _ hd ob rfl hobS)), g5.imp id (hwrt _ _ hd')⟩
  · rcases hb with rfl | rfl
    · exact Or.inr (Or.inl hstO)
    · exact Or.inr (Or.inl hpbO)

end Zlib.Proof.DeflateMain
