import Zlib.Proof.Deflate.Blocks.Slow.S2Fl
import Zlib.Proof.Deflate.Blocks.Slow.S2G

/-!
# `deflate_slow` prev-match arm: obligation 1 from the insert loop's exit hash state
(`Zlib.Proof.DeflateBlocksSlowS2Top`)

`dbQ1_PrevFlushObl2` holds as soon as the insert loop's exit predicate `dbH2_LoopExit` carries
`dbS2_LoopHead` (the pinned `dbD4_P` content plus the strict-head / horizon bounds of the `head` entries).
The register clause is `dbH2_LoopExit_regs`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbS2_blockMetaEq_symm {b1 b2 : Block} (h : BlockMetaEq b1 b2) : BlockMetaEq b2 b1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

/-- The loop exit carries the pinned hash state and the head bounds. -/
theorem dbS2_loopHead_of_exit {prog : Prog} {s0 s1 : SymState} (hx : dbH2_LoopExit prog s0 s1) :
    dbS2_LoopHead prog s0 s1 := by
  intro stBid hb pb hblk pblk c0 j0 la ins hs ws hsl hc0 hj0 hla hins hhd hpv hhs hws hhb hpb
  obtain ⟨_, _, _, _, _, st', hb', pb', hs', ws', c0', j0', hblk0, pblk0, hsl', hc0', hj0', _, _, hF, hP, hPin,
    hHd⟩ := hx
  rw [hsl] at hsl'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hsl'
  subst hsl'
  have e1 := Option.some.inj (hc0.symm.trans hc0'); have e2 := Option.some.inj (hj0.symm.trans hj0')
  subst c0' j0'
  obtain ⟨phd, ppv, phs, pws, ⟨hblkS, hhbS, hmS⟩, ⟨pblkS, hpbS, hpmS⟩⟩ := hPin
  have e3 := Option.some.inj (hhs.symm.trans phs); have e4 := Option.some.inj (hws.symm.trans pws)
  subst e3 e4
  have e5 : hb' = hb := by have := Option.some.inj (phd.symm.trans hhd); injection this
  have e6 : pb' = pb := by have := Option.some.inj (ppv.symm.trans hpv); injection this
  subst e5 e6
  rw [hhb, Option.some.injEq] at hhbS; subst hhbS
  rw [hpb, Option.some.injEq] at hpbS; subst hpbS
  obtain ⟨_, _, _, _, _, ⟨hblk1, hhb1, hme1⟩, ⟨pblk1, hpb1, hpme1⟩, hnp1, hHG1, hih1⟩ := hP
  exact ⟨⟨hblk1, hhb1, (dbS2_blockMetaEq_symm hmS).trans hme1⟩, ⟨pblk1, hpb1, (dbS2_blockMetaEq_symm hpmS).trans hpme1⟩,
    hnp1, hHG1, hih1, hHd ins la hins hla⟩

/-- Obligation 1 (`dbQ1_PrevFlushObl2`), closed. -/
theorem dbS2_prevFlushObl2_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbQ1_PrevFlushObl2 prog gEnv m0 os0 :=
  dbS2_prevFlushObl2_of (fun _ _ hx => dbH2_LoopExit_regs hx)
    (dbS2_prevFlushObl_of (dbS2_prevMemObl_of
      (fun _ _ hx => dbS2_loopHead_of_exit hx)
      (dbS2_prevMem2_holds h)))

end Zlib.Proof
