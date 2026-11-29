import Zlib.Proof.GzwriteCompInitRe
import Zlib.Proof.GzwriteInitCohWr

/-! # Rest-point facts on the lower gzwrite posts (`Zlib.Proof.GzwriteLowerRest`)

`GzWriteRest m gz` (`Invariant.lean`) is the per-handle rest point of `ZlibInv`. These lemmas say which lower
posts give it:

* `gz_init`: `FrozenGzInitPostC` now carries `∀ gz, args = [.ptr gz 0] → GzWriteRest m' gz`. On success the
  post has `next_in = NULL` and `avail_in = 0`; on failure `size` is still `0`. The lemmas are
  `gzw_initPostC_rest` and `gzInitSpecCWrR`.
* `gz_comp` with `size > 0` on entry: `gzw_compPostC_rest`. The rest point is kept, because input is consumed
  from the front.
* `gz_comp` with `size = 0` on entry: `GzCompPostC2R` / `gzCompSpecC2R` and `gzw_comp0Rest`.
* `gz_vacate`: `gzw_vacatePost_rest0` covers return 0. `gzw_vacatePost_r1` covers return 1, where
  `next_in = in` and `size < avail_in`. That is the state `gzvprintf` repairs with `avail_in -= len`.

The upper agent's `GzwaComp0RestHyp` is not provable over `GzCompPostC2`, and `GzwaZeroRestHyp` is not provable
over `GzZeroPostC`. Neither post constrains `next_in` beyond the `2 * size` working invariant.
`gzw_comp0Rest` is `GzwaComp0RestHyp` with `GzCompPostC2R` in place of `GzCompPostC2`. -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzw_initPostC_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gz 0] rv m' os') : GzWriteRest prog.tags m' gz :=
  hpo.2.2 gz rfl

/-- `GzwriteWr.GzInitPostC` plus the rest point. -/
def GzInitPostCWrR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzwriteWr.GzInitPostC prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gz, args = [.ptr gz 0] → GzWriteRest prog.tags m' gz

/-- **`gz_init` against `GzInitPostCWrR`** (frozen `deflateInit2_` spec parameter only). -/
noncomputable def gzInitSpecCWrR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (GzInitPostCWrR prog gEnv m0 os0) :=
  (gzInitSpecC h userExt hInit2).weakenPost
    (fun _ _ _ _ _ _ _ hpo => ⟨gzw_initPostCWr_of ⟨hpo.1, hpo.2.1⟩, hpo.2.2⟩)
    (fun _ h1 h2 h3 h4 h5 hp hpo => frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo =>
      let d := gzw_frozenInitPostC_drop ⟨h1, h2, h3, h4, h5⟩
        (frozenGzInitPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1.1).2.1 hp
        ⟨(gzw_initPostCWr_to hpo.1).1, (gzw_initPostCWr_to hpo.1).2, hpo.2⟩
      ⟨gzw_initPostCWr_of ⟨d.1, d.2.1⟩, d.2.2⟩)

/-- The upper agent's `GzwaComp0RestHyp`, over `GzCompPostC2R` (the post of `gzCompSpecC2R`). -/
theorem gzw_comp0Rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (rv : Val) (m' : Mem) (os' : OSState),
      GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzCompPostC2R prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 fl] rv m' os' →
      GzWriteRest prog.tags m' gw.gzBid :=
  fun _ _ gw fl _ _ _ _ h0 hpo => hpo.2 gw.gzBid fl rfl h0

/-- `gz_vacate` returning `0` ends at a rest point. -/
theorem gzw_vacatePost_rest0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} {m' : Mem} {os' : OSState}
    (hpo : FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 0) m' os') :
    GzWriteRest prog.tags m' gz := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, _, hstep, _, _, _, _, h0c, _⟩, _⟩ := hpo
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hg' : gw'.gzBid = gz := hstep.2.2.2.1.trans hg
  have hr0 : r.toInt = 0 := by cases hrv; rfl
  intro size hs hpos hmd inBid hin nI aI hni hai
  rw [← hg'] at hs hmd hin hni hai
  obtain ⟨hinw, _⟩ := gzw_in_of_field hstep.2.2.2.2.2.1 hmd hs hpos hin
  obtain ⟨nI', aI', hni', hai', hc⟩ := h0c hr0 size hs hpos
  rw [hni] at hni'; cases hni'
  rw [hai] at hai'; cases hai'
  rcases hc with ⟨hn, ha⟩ | ⟨o', ib', hin', hn, hle⟩
  · exact Or.inl ⟨ha, Or.inl hn⟩
  · rw [hinw] at hin'; cases hin'
    exact Or.inr ⟨o', hn, hle⟩

/-- `gz_vacate` returning `1`: `next_in` is the start of the handle's own `in` buffer (`gw'.in? = some ib`), and
`size < avail_in`. This is the state `gzvprintf` repairs with `avail_in -= len`. -/
theorem gzw_vacatePost_r1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} {m' : Mem} {os' : OSState}
    (hpo : FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 1) m' os') :
    ∃ gw' : GzWitness, ∃ sz ib a, gw'.gzBid = gz ∧ gw'.in? = some ib ∧
      readNatField? prog.tags m' (.ptr gz 0) "gz_state" "size" = some sz ∧
      readField? prog.tags m' (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0) ∧
      readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a ∧ sz < a := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, _, hstep, _, _, _, _, _, h1c⟩, _⟩ := hpo
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hg' : gw'.gzBid = gz := hstep.2.2.2.1.trans hg
  have hr1 : r.toInt = 1 := by cases hrv; rfl
  obtain ⟨_, sz, ib, a, _, _, hsz, hinw, hni, hai, hlt⟩ := h1c hr1
  rw [hg'] at hsz hni hai
  exact ⟨gw', sz, ib, a, hg', hinw, hsz, hni, hai, hlt⟩


/-- `GzwriteWr.GzZeroPostC` plus: a call at a rest point ends at a rest point (on every return). -/
def GzZeroPostCR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzwriteWr.GzZeroPostC prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gz, args = [.ptr gz 0] → GzWriteRest prog.tags m gz → GzWriteRest prog.tags m' gz

private theorem gzw_zeroCQ_to_R {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : GzwZeroPostCQ True prog gEnv m0 os0 m os args rv m' os') : GzZeroPostCR prog gEnv m0 os0 m os args rv m' os' :=
  ⟨by rw [← gzw_zeroPostC_eq_wr]; exact hpo.1, hpo.2 trivial⟩

private theorem gzw_zeroR_to_CQ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : GzZeroPostCR prog gEnv m0 os0 m os args rv m' os') : GzwZeroPostCQ True prog gEnv m0 os0 m os args rv m' os' :=
  ⟨by rw [gzw_zeroPostC_eq_wr]; exact hpo.1, fun _ => hpo.2⟩

/-- **`gz_zero`, closed, with the rest point**: parameters the `deflate`-family specs and the two `deflate` facts
only. -/
noncomputable def gzZeroSpecCFR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzZeroPostCR prog gEnv m0 os0) :=
  (gzZeroSpecCQ h userExt (gzInitSpecC h userExt hInit2) (fun _ _ _ _ _ _ hp => ⟨hp.1, hp.2.1⟩)
      (fun _ _ gz _ _ _ hp => hp.2.2 gz rfl) (gzCompSpecC h userExt hInit2 D R hLFO hFin)).weakenPost
    (fun _ _ _ _ _ _ _ hpo => gzw_zeroCQ_to_R hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hp (gzw_zeroR_to_CQ hpo).1.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_zeroCQ_to_R (gzw_zeroPostCQ_drop ⟨h1, h2, h3, h4, h5⟩
      (gzw_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hp (gzw_zeroR_to_CQ hpo).1.1).2.1 hp (gzw_zeroR_to_CQ hpo)))

/-- The upper agent's `GzwaZeroRestHyp` over `GzZeroPostCR` (the post of `gzZeroSpecCFR`); `GzwaRest` is
`GzWriteRest` (same body). -/
theorem gzw_zeroRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ (m : Mem) (os : OSState) (gw : GzWitness) (rv : Val) (m' : Mem) (os' : OSState),
      GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzZeroPostCR prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' →
      GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m' gw.gzBid :=
  fun _ _ gw _ _ _ _ hpo hr => hpo.2 gw.gzBid rfl hr

end Zlib.Proof.Gzwrite
