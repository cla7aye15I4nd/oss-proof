import Zlib.Proof.Gzread.Dc.Err

/-! # `gz_decomp` (b): the obligation `GzdOblB` after the `gz_avail` test (`Zlib.Proof.GzreadDcOblB`)

## Hand-off (newest file; see also the header of `GzreadDcOblC` and the findings in `GzreadDcInv`)

Closed spec: `gzdDecompSpecCohL h userExt A Inf OS OT` (`GzreadDcSpec2`), against
`FrozenGzDecompPostCoh`, for `specs := gzrDecompSpecs h userExt A Inf`; frozen corollary
`gzdDecompSpec_frozenPost` (`GzreadDcSpec`). The remaining hypotheses are `OS : GzdLoopObl h userExt A Inf false`
and `OT : GzdLoopObl h userExt A Inf true` (loop head ⇒ `GzdOblA`). Discharged program-point pieces:
`gzd_oblC_of` (inflate call: precondition proved, post continuation `HJ`), `gzd_oblB_of` (this file: reads
and the `"unexpected end of file"` call precondition proved, continuations `HC` / `HT1` / `HT2`),
`gzd_errCall_of` (precondition of every literal `gz_error` call), `gzd_tail_of` (tail VC ⇐ `GzdTailObl`). -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_oblB_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    {strict : Bool} {m : Mem} {os : OSState} {had n : Nat} {m1 : Mem} {os1 : OSState} {gw : GzWitness}
    (hb : strict = true → os1.readBudget.isSome = true) (hstep : GzReadStepPre prog gEnv m0 os0 m1 os1 gw)
    {sz : Nat} (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (HC : ∀ a, readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzdOblC (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) m1 os1)
    (HT1 : ∀ ag, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "again" = some ag → ag ≠ 0 →
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      GzdTail (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n)
        ((gzdCtxOf h userExt A Inf strict m os gw.gzBid had n).st (.int .i32 0) m1 os1))
    (HT2 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "again" = some 0 →
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      ∀ (hsz : gzdEofStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m1.nextBlock ≤ sb) (base : UInt64)
        rv m'' os'', GzErrorCorePost prog gEnv m0 os0 (allocAt m1 sb hle (gzdEofStr.utf8ByteSize + 1) 1 .ro .global
          base (fun i => .byte ((gzdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os1
          [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] rv m'' os'' →
        GzdTail (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n)
          ((gzdCtxOf h userExt A Inf strict m os gw.gzBid had n).st (.int .i32 0) m'' os'')) :
    GzdOblB (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) m1 os1 := by
  obtain ⟨a, vals, ag, hr, ha, hai, hsat, hvag, g1, g2, hagF⟩ := gzd_readsB h hstep hsz hpos
  refine ⟨a, vals, ag, hr, ha, hsat, hvag, g1, g2, fun h0 => HC a hai h0, fun h0 hg => ?_, fun h0 hg => ?_⟩
  · subst h0; exact HT1 ag hagF hg hai
  · subst h0 hg
    exact gzd_errCall_of h userExt A Inf hb hstep gzd_lits_ok.1.1 gzd_lits_ok.1.2
      (fun hsz' sb hle base rv m'' os'' hpo => HT2 hagF hai hsz' sb hle base rv m'' os'' hpo)

end Zlib.Proof.GzreadDc
