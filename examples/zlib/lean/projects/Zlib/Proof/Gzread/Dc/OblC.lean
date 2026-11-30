import Zlib.Proof.Gzread.Dc.Ctx

/-! # `gz_decomp` (c): the `inflate` call obligation `GzdOblC` (`Zlib.Proof.GzreadDcOblC`)

## Hand-off (state at the end of the first session)

Proved (all compiling, no placeholders, 0 warnings):
* `GzreadDcInv`: findings D1–D4 (header), the corrected body VC `GzdDecompBodyVC` (one annotation per mode),
  `gzd_bodyVC_of_shared`, `gzd_vcFnSafeSplit`, `gzdDecompSpecCohV` (spec through `gzrDecompSpecCohOfVC`),
  the measure `gzdMeas`.
* `GzreadDcLoop`: invariant `GzdEntry` / `GzdState` / `GzdInvCore` / `gzdInvS` / `gzdInvT`, the entry
  `gzd_entry_of_pre` (proves `HI`), and `gzd_bodyVC_of_iter` (`had` store + loop rule).
* `GzreadDcIterA..F`, `GzreadDcCond`: every statement of the loop body as a VC lemma (`gzd_segA`, `gzd_segB`,
  `gzd_segC`, `gzd_segJ`, `gzd_segD`, `gzd_segE` with `gzd_junkBlock` / `gzd_dataErrCall`, `gzd_cond`).
* `GzreadDcIter`: the iteration VC from the loop-head obligation (`gzd_iter_of : GzdOblA X m os → …`),
  with the program-point obligations `GzdOblA → GzdOblB → GzdOblC → GzdOblJ → GzdOblD → GzdOblE →
  GzdOblCond`, `GzdTail` (break / exit) and `GzdBack` (back edge).
* `GzreadDcTail1..3`, `GzreadDcTail`: the tail VC from `GzdTailObl` (`gzd_tail_of`).
* `GzreadDcSpec`, `GzreadDcSpec2`: `gzdDecompSpecCohI h userExt A Inf IS IT` and
  `gzdDecompSpecCohL h userExt A Inf OS OT` (`OS OT : GzdLoopObl h userExt A Inf false/true`).
* `GzreadDcInfPre`: `gzd_inflatePre` (`InflatePre` at the call); `GzreadDcReads`: `gzd_readsB`;
  `GzreadDcCtx`: pre/post of the context contracts; this file: `gzd_oblC_of`.

Remaining (exactly the hypotheses `OS` / `OT` of `gzdDecompSpecCohL`): `GzdLoopObl h userExt A Inf strict`,
i.e. from the invariant at the loop head produce `GzdOblA`. Its semantic content:
1. transfer of `GzdState` across `gz_avail` (`FrozenGzAvailPostE` via `gzr_availCoh_of_E`) to get `GzdOblB`;
2. `GzdOblJ` after `inflate` from `GzrInflatePostL` (`gzd_oblC_of` takes it as `HJ`): the new witness
   (stream `iw'`, possibly a new window), `GzReadStepPre` at the post state, `GzStrmMsgSafe` via
   `gzr_strmMsgSafe_after_inflate`, the output-block facts and `PreservesOutsideRange`, then the frames of the
   `junk` / `avail_in` / `eof` / `how` stores (ranges are concrete: `junk 68..72`, `how 72..76`,
   `eof 88..92`, `strm.avail_in 144..148`, `x.have 0..4`, `x.next 8..16`);
3. the measure decrease (`gzr_decompMeas_iter`; `Z_BUF_ERROR` is excluded by the no-flush return clause since
   `avail_in > 0` and `avail_out > 0` at the call);
4. `GzdTailObl` at every exit and the coherent post (`FrozenGzDecompPostCoh`), which needs D3 (`err ≠ 1`)
   on the `gz_avail` failure path in termination mode. -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- `GzdOblC` from the facts at the call and the obligation `HJ` after the call. -/
theorem gzd_oblC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    {strict : Bool} {m : Mem} {os : OSState} {had n : Nat} {m1 : Mem} {os1 : OSState} {gw : GzWitness}
    (hb : strict = true → os1.readBudget.isSome = true)
    (hstep : GzReadStepPre prog gEnv m0 os0 m1 os1 gw)
    {sz : Nat} (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    {a : Nat} (hav : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) (ha : 0 < a)
    {ob : BlockId} {o : Int64} {ao : Nat}
    (hno : readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob o))
    (hao : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao) (hao0 : 0 < ao)
    (hwr : Writable m1 (.ptr ob o) ao)
    (hdj : ¬ (ob = gw.gzBid ∨ ob = gw.pathBid ∨ gw.msg? = some ob ∨ ob = os1.errnoBlk ∨
      os1.strerrorBlk = some ob ∨ gw.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw.stream?))
    (HJ : ∀ (r : BitVec 32) m' os', GzrInflatePostL prog gEnv m0 os0 m1 os1
        [.ptr gw.gzBid 136, .int .i32 (BitVec.ofInt 32 0)] (.int .i32 r) m' os' →
      GzdOblJ (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) r m' os') :
    GzdOblC (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) m1 os1 := by
  refine ⟨gzd_ctx_inflatePre h userExt A Inf hb
    (gzd_inflatePre h hstep hsz hpos hav ha hno hao hao0 hwr hdj), fun rv m' os' hpo => ?_⟩
  have hL := gzd_ctx_inflatePost h userExt A Inf hpo
  obtain ⟨⟨_, _, _, _, r, _, hret, _⟩, _⟩ := hL.1.1
  subst hret
  exact ⟨r, rfl, HJ r m' os' hL⟩

end Zlib.Proof.GzreadDc
