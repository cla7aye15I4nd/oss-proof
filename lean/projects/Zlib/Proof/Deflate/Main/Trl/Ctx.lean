import Zlib.Proof.Deflate.Main.Trl.Step

/-!
# `deflate()` — context facts at a boundary memory (`Zlib.Proof.DeflateMainTrlCtx`)

`dmt_ctx`: from the entry context of the body parts (`DeflatePre` at `m`, the `last_flush` write `mc → m3`)
and `DMMid m3 mm`, the facts the header / trailer steps need: the output / input disjointness at `m3`
(for `dmt_compose`), the stream cell typed and read-write at `mm`, `total_out` readable at `mm`, the output
window at `mm`, and the state block fresh from the library.
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- The facts collected by `dmt_ctx`. -/
def DMCtxFacts (prog : Prog) (m0 : Mem) (m3 mm : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (dw : DeflateWitness) : Prop :=
  (∀ nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO ≠ 0 ∧ Writable m3 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
  (∀ nI aI nO aO, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aI = 0 ∨ (Readable m3 nI aI ∧ DisjointFrom nI (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
        SeparatedSlices nI aI nO aO)) ∧
  TypedCell prog.tags mm (.ptr sb soff) (.structTy "z_stream_s") ∧
  (∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw) ∧
  (∃ to_, readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "total_out" = some to_) ∧
  (∃ ti, readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "total_in" = some ti) ∧
  (∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) ∧ (aO = 0 ∨ Writable mm nO aO)) ∧
  sb ∉ dw.ownedList ∧ (m0.blocks dw.stBid).isNone = true ∧ dw.stBid ≠ os.errnoBlk

theorem dmt_ctx0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hao0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (hmut : MemMutRange mc m3 dw.stBid 76 80)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hmid1 : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) mm os) :
    DMCtxFacts prog m0 m3 mm os sb soff dw := by
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, hown, _, _, hsbo, hfr, _, _, hni, hai, hno, hao, hrdi, hwro, hio, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hob3 : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hx => (hmut.2.1 x hx).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS3 := hob3 sb hsbne
  have r3 : ∀ fld, readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS3
  have r3N : ∀ fld, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS3
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  -- the accumulated post at `mm`
  obtain ⟨⟨⟨_, _, sp', fl', r0, hargs', _, hor⟩, _⟩, _⟩ : _ ∧ True := ⟨hmid1, trivial⟩
  cases hargs'
  rcases hor with ⟨hbad, _⟩ | ⟨sb'', soff'', dw', nI3, nIm, nO3, nOm, aI3, aIm, aO3, aOm, wrap0, hd0, e, hinvA, _,
    hacc, _, _, _, _, s_ni, s_ai, s_no, s_ao, s_nim, s_aim, s_nom, s_aom, _, haOm, _, _, hnoEq, hnoLt, _, _, _, _,
    _, hpres1, hfp1, _, _, _⟩
  · cases hbad
  cases e
  have e2 := deflateStateInv_unique_de hinv3 hinvA; subst e2
  have eN : nO3 = nO := by rw [r3] at s_no; rw [hno] at s_no; exact (Option.some.inj s_no).symm
  have eA : aO3 = aO := by rw [r3N] at s_ao; rw [hao] at s_ao; exact (Option.some.inj s_ao).symm
  have eNI : nI3 = nI := by rw [r3] at s_ni; rw [hni] at s_ni; exact (Option.some.inj s_ni).symm
  have eAI : aI3 = aI := by rw [r3N] at s_ai; rw [hai] at s_ai; exact (Option.some.inj s_ai).symm
  subst eN eA eNI eAI
  have htc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hS3.trans hb, h1, h2, h3⟩
  have htcm := typedCell_of_meta_dr hpres1.1 htc3
  have hacc3 : StreamAccumulatorsInit prog.tags m3 (.ptr sb soff) := by
    obtain ⟨ad, had⟩ := hinv3.1.2.2.2.2.2.2.1
    exact ⟨⟨ti, (r3N _).trans hti⟩, ⟨to_, (r3N _).trans hto⟩, ⟨ad, had⟩,
      ⟨dt, by unfold readIntField? at hdt ⊢; rw [r3]; exact hdt⟩⟩
  obtain ⟨⟨ti', hti'⟩, ⟨to', hto'⟩, _, _⟩ := hacc hacc3
  -- the output block
  have hwr3 : aO3 ≠ 0 ∧ Writable m3 nO3 aO3 ∧ DisjointFrom nO3 (fun b => b ∈ dw0.ownedList ∨ b = sb) := by
    have hA : aO3 ≠ 0 := fun h0 => hao0 (by rw [hao, h0])
    rcases hwro with h0 | ⟨hw, hdj⟩
    · exact absurd h0 hA
    · refine ⟨hA, ?_, hdj⟩
      rcases hw with ⟨b, o, blk, rfl, hb, hp, hin⟩
      have hbne : b ≠ dw0.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨b, o, blk, rfl, (hob3 b hbne).trans hb, hp, hin⟩
  refine ⟨fun nO' aO' h1 h2 => ?_, fun nI' aI' nO' aO' h1 h2 h3 h4 => ?_, htcm, ?_, ⟨to', hto'⟩, ⟨ti', hti'⟩,
    fun nO' aO' h1 h2 => ?_, hsbo, (hfr _ hstO).1, hne⟩
  · rw [s_no] at h1; rw [s_ao] at h2
    injection h1 with h1; injection h2 with h2; subst h1 h2; exact hwr3
  · rw [s_ni] at h1; rw [s_ai] at h2; rw [s_no] at h3; rw [s_ao] at h4
    injection h1 with h1; injection h2 with h2; injection h3 with h3; injection h4 with h4
    subst h1 h2 h3 h4
    rcases hrdi with h0 | ⟨hr, hdI⟩
    · exact Or.inl h0
    · refine Or.inr ⟨readable_congr_dr (fun b hb => hob3 b (fun e => hdI b hb (Or.inl (by rw [e]; exact hstO)))) hr,
        hdI, hio⟩
  · rcases htcm with ⟨b, o, blk, hp, hb, hperm, _⟩; cases hp; exact ⟨blk, hb, hperm⟩
  · rw [s_nom] at h1; rw [s_aom] at h2
    injection h1 with h1; injection h2 with h2; subst h1 h2
    obtain ⟨_, ⟨ob, ooff, oblk, hnOeq, hob, hop, hoin⟩, hdj⟩ := hwr3
    subst hnOeq
    by_cases hq : aOm = aO3
    · rw [hnoEq hq]
      refine ⟨hdj, Or.inr ?_⟩
      have hobS : ob ≠ sb := fun e => hdj ob rfl (Or.inr e)
      have hobO : ob ∉ dw0.ownedList := fun h => hdj ob rfl (Or.inl h)
      have hm : mm.blocks ob = m3.blocks ob := hfp1.1 ob (by simp [hob]) (by
        rintro (h | h | ⟨h, _⟩)
        · exact hobS h
        · exact hobO h
        · omega)
      rw [hq]
      exact ⟨ob, ooff, oblk, rfl, hm.trans hob, hop, hoin⟩
    · obtain ⟨ob', ooff', g1, g2, _, _, g5⟩ := hnoLt (by omega)
      injection g1 with g1 _; subst g1
      rw [g2]
      refine ⟨fun b hb => ?_, g5.imp id (fun hw => by rw [g2] at hw; exact hw)⟩
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact hdj _ rfl

theorem dmt_ctx {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hao0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (hmut : MemMutRange mc m3 dw.stBid 76 80)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hmid : DMMid prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    DMCtxFacts prog m0 m3 mm os sb soff dw :=
  dmt_ctx0 hpre hao0 hmu hlibc hmut hinv hinv3 hmid.1

theorem dmt_ctxL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
    (hao0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0)
    (hmu : MemBlocksUnchanged m mc) (hlibc : LibGlobalsOk prog gEnv m0 os0 mc os)
    (hmut : MemMutRange mc m3 dw.stBid 76 80)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw)
    (hmid : DMMidL prog gEnv m0 os0 m3 mm os sb soff flush dw lf) :
    DMCtxFacts prog m0 m3 mm os sb soff dw :=
  dmt_ctx0 hpre hao0 hmu hlibc hmut hinv hinv3 hmid.1

end Zlib.Proof.DeflateMainTrl
