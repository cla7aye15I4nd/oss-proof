import Zlib.Proof.Gzread.Pub.Close.R11

/-! # `gzclose_r` semantics: helpers for the chain (`Zlib.Proof.GzreadPubCloseR12`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A dead block below `nextBlock` stays dead across an `OSLocalEffect`. -/
theorem gzrp_none_stays {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {b : BlockId} (heff : OSLocalEffect m m' os os' mr mb a f) (hn : m.blocks b = none) (hlt : b < m.nextBlock) :
    m'.blocks b = none ∧ b < m'.nextBlock := by
  refine ⟨?_, Nat.lt_of_lt_of_le hlt heff.1⟩
  cases h' : m'.blocks b with
  | none => rfl
  | some blk =>
    have := (heff.2.2.2.2.2.2.2.2.2 b blk hn h').1
    exact absurd (Nat.lt_of_lt_of_le hlt this) (Nat.lt_irrefl _)

/-- `LibGlobalsOk` after the accumulated effect of the handle's fresh blocks. -/
theorem gzrp_eff_lib {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {gw : GzWitness} {m m' : Mem}
    {os os' : OSState} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (E : GzrpEff gw m m' os os') : LibGlobalsOk prog gEnv m0 os0 m' os' := by
  obtain ⟨mr, mb, al, fr, heff, hmod, hfr, _, _, hstr⟩ := E
  have hno : ∀ b, (m0.blocks b).isSome = true → b ∉ gw.ownedList := fun b hm0 hb => by
    have h1 := (hfresh b hb).1
    cases h0 : m0.blocks b <;> simp [h0] at h1 hm0
  exact OSLocalEffect.to_libGlobalsOk hlib heff (fun b hm0 _ =>
    ⟨fun ht => hno b hm0 (hmod b (Or.inl ht)), fun hm => hno b hm0 (hmod b (Or.inr hm)),
      fun hf => hno b hm0 (hfr b hf), fun _ => hstr⟩) (fun _ => hstr)

theorem gzrp_eff_errno {gw : GzWitness} {m m' : Mem} {os os' : OSState} (E : GzrpEff gw m m' os os') :
    os'.errnoBlk = os.errnoBlk := by
  obtain ⟨_, _, _, _, heff, _⟩ := E; exact heff.2.1

theorem gzrp_eff_strerror {gw : GzWitness} {m m' : Mem} {os os' : OSState} (E : GzrpEff gw m m' os os') :
    os'.strerrorBlk = os.strerrorBlk := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := E; exact h

end Zlib.Proof.GzreadPub
