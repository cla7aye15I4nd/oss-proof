import Zlib.Proof.Gzwrite.Comp.TopC
import Zlib.Proof.Gzwrite.WitUnique
import Zlib.Proof.Gzwrite.Zero.Help
import Zlib.Proof.Gzwrite.Comp.EntryRet

/-! # `gz_comp`: entry, `gz_init` failure and the `reset` early return against `GzCompPostC`
(`Zlib.Proof.GzwriteCompEntryC`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

private theorem gzw_args_gz {gw : GzWitness} {gz : BlockId} {fl fl' : BitVec 32}
    (h : [Val.ptr gz 0, Val.int .i32 fl'] = [Val.ptr gw.gzBid 0, Val.int .i32 fl]) : gw.gzBid = gz := by
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at h; exact h.1.symm

/-- `gz_init` failed: the coherence clause is vacuous (`size = 0` at entry). -/
theorem gzw_compPostC_of_initFail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz : BlockId} {flush : BitVec 32} {m1 : Mem} {os1 : OSState}
    (h0 : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some 0)
    (hpo : FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) :
    GzCompPostC prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 flush] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1 := by
  refine ⟨gzCompPostW_of_initFail h0 hpo, fun gw fl ha _ sz hs hpos => ?_⟩
  rw [gzw_args_gz ha, h0] at hs; cases hs; omega

/-- `if (state->reset) { if (flush == Z_NO_FLUSH && strm->avail_in == 0) return 0; … }`: the early return. -/
theorem gzw_compPostC_early {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1))))
    (hav : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) :
    GzCompPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 0) m1 os1 := by
  have hpre0 := hpre
  obtain ⟨gwP, flP, hargsP, hpP, _⟩ := hpre0
  have hgP : gwP.gzBid = gw.gzBid := gzw_args_gz hargsP
  have hflP : flP = flush := by
    have e := hargsP; simp only [List.cons.injEq] at e; obtain ⟨_, e2, _⟩ := e; cases e2; rfl
  subst hflP
  rcases hc1 with ⟨hne, rfl, rfl⟩ | ⟨h0, rv, hpo, hrv⟩
  · have F := gzw_frozenStep_refl hpP
    refine ⟨⟨⟨⟨gwP, flP, 0, gwP, hargsP, rfl, Or.inl (by decide), rfl, fun _ _ => rfl, fun h => absurd h (by decide),
      fun h0 => ?_, fun sz' nI aI hs hp hni hav' => ⟨rfl, hs, fun _ _ => rfl, nI, aI, hni, hav', Nat.le_refl _,
        fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ _ => ?_⟩, F.1⟩, gwP, flP, gwP, hargsP, F⟩,
      fun _ _ _ _ _ => rfl⟩, gzw_compCoh_of_own hargsP hpP rfl rfl (fun _ _ => rfl) F⟩
    · rw [hgP, hsz] at h0; cases h0; exact absurd rfl hne
    · rw [hgP, hav] at hav'; cases hav'; rfl
  · obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, hflds, hposa, _, _⟩, gwb, gwb', hargsb, hfz⟩ := hpo
    have hga : gwa.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hgb : gwb.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsb; exact hargsb.symm
    have hga' : gwa'.gzBid = gw.gzBid := hsta.2.2.2.1.trans hga
    have hgb' : gwb'.gzBid = gw.gzBid := hfz.1.2.2.2.1.trans hgb
    rw [h0] at hsz
    have Fw : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gwb m1 os1 gwb' := ⟨hfz.1.weaken_in, hfz.2⟩
    refine ⟨⟨⟨⟨gwb, flP, 0, gwb', by rw [hgb], rfl, Or.inl (by decide), ?_, fun fld hf => ?_, fun h => absurd h (by decide),
      fun _ => hfz.1.2.2.2.2.2.1, fun sz' nI aI hs hp _ _ => ?_, Fw.1⟩, gwb, flP, gwb', by rw [hgb], Fw⟩,
      fun gz' sz' hh hs hp => ?_⟩, fun gwX fl ha _ sz' hs hp => ?_⟩
    · rw [hgb', hgb]; rw [hga', hga] at hposa; exact hposa
    · rw [hgb', hgb]; have := hflds fld hf; rw [hga', hga] at this; exact this
    · rw [hgb, hsz] at hs; cases hs; omega
    · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh
      rw [← hh, hsz] at hs; cases hs; omega
    · rw [gzw_args_gz ha, hsz] at hs; cases hs; omega

end Zlib.Proof
