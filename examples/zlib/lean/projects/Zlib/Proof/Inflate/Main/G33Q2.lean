import Zlib.Proof.Inflate.Main.G33Q

/-!
# `Zlib.Proof.InflateMainG33Q2` — `IfG33PostE` from the memory-transport facts at the final state

`ifg33_postE_of`: the alloc-path call post, assembled by `ifpW_post_of` (frame `IfFrameW` admitting
the window `wb`, witness `iw'`), `ifp_ret_clauses`, and `left < availOut0` from `IfWinCond` with
`wsize = 0` (`ifg_wsize0`).  The remaining input `IfG33Trans` collects the transport of the
facts at `s.mem` / `m'` / `mF` to the final memory `m''`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

/-- No window at entry ⇒ `wsize = 0` at entry. -/
theorem ifg_wsize0 {ctx : IfCtx} (hw : ctx.iw.win? = none) : ctx.wsize0 = 0 := by
  have h := ctx.hinv0
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, ws, _, _, _, _, _, _, _, hws, _, _, _, _, _, _, _, _, _, hm⟩, _⟩
  rw [hw] at hm
  obtain ⟨_, _, h0, _⟩ := hm
  rw [h0] at hws
  have e : some 0 = some ctx.wsize0 := hws.symm.trans ctx.hwsize0
  exact (Option.some.inj e).symm

/-- The facts at the final memory `m''` that `ifpW_post_of` takes (memory transport from the
`IfG33PostE` premises). -/
def IfG33Trans (ctx : IfCtx) : Prop :=
  ∀ s rv sf sv m' os' mF (wb : BlockId) (iw' : InflateWitness) (m'' : Mem),
    IfCore ctx rv (restoreFields rv sf) sv s → IfRetOk ctx rv →
    InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw → IfMsgOk ctx s.mem →
    IfRestored ctx rv s.mem → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
    FrozenUpdatewindowPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (ifUpdArgs ctx rv) (.int .i32 0) m' os' →
    ctx.iw.win? = none →
    iw'.stBid = ctx.iw.stBid → iw'.win? = some wb → (s.mem.blocks wb).isNone = true →
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm iw' →
    (∃ m1 m2, MemMutRange m' m1 ctx.sb (ctx.soff.toInt.toNat + 16) (ctx.soff.toInt.toNat + 16 + 8) ∧
      MemMutRange m1 m2 ctx.sb (ctx.soff.toInt.toNat + 40) (ctx.soff.toInt.toNat + 40 + 8) ∧
      MemMutRange m2 mF ctx.iw.stBid 48 (48 + 8)) →
    (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
    (∃ a, Sem.readVal ctx.prog.tags mF ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 a)) →
    (∃ a, Sem.readVal ctx.prog.tags mF ctx.iw.stBid (Int64.ofNat 48) (.int .u64) = some (.int .u64 a)) →
    IfMsgStrE ctx s.mem →
    readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" →
    IfPostQW ctx rv iw' mF m'' os' → IfTailE ctx mF m'' →
    IfFrameW ctx wb m'' os' ∧
    InflateStateInv ctx.prog.tags ctx.gEnv m'' ctx.strm iw' ∧
    IfMsgOk ctx m'' ∧ IfMsgStr ctx m'' ∧
    readField? ctx.prog.tags m'' ctx.strm "z_stream_s" "next_in" = some rv.next ∧
    readNatField? ctx.prog.tags m'' ctx.strm "z_stream_s" "avail_in" = some rv.have_ ∧
    readNatField? ctx.prog.tags m'' ctx.strm "z_stream_s" "avail_out" = some rv.left ∧
    IfInBuf ctx m'' rv.have_ rv.next ∧
    (∃ ti, readNatField? ctx.prog.tags m'' ctx.strm "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? ctx.prog.tags m'' ctx.strm "z_stream_s" "total_out" = some to_) ∧
    readField? ctx.prog.tags m'' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
    ctx.mIn.blocks wb = none ∧ (ctx.m0.blocks wb).isNone = true ∧ wb ≠ ctx.os0.errnoBlk ∧
    (∀ blk, m''.blocks wb = some blk → blk.kind = .heap ∧ blk.perm = .rw)

/-- **G33**: the alloc-path post from the transport facts and the `head` part of `gS`. -/
theorem ifg33_postE_of {ctx : IfCtx} (ht : IfG33Trans ctx)
    (hgSh : ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s → IfLeaveFacts ctx rv (restoreFields rv sf) s.mem →
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head") :
    IfG33PostE ctx := by
  intro kp hR s rv sf sv m' os' mF wb iw' m'' hhd hc hok hinv hmsg hres hlf hwc hpo hw hstw hww hfr
    hinvw hch hr1 hr2 hr3 hstrE _ _ hq hte
  obtain ⟨hf, hinv'', hmsg'', hstr'', hrni, hrai, hrao, hib, hti, hto, hhead, hwbIn, hwbm0, hwbe,
    hwbk⟩ :=
    ht s rv sf sv m' os' mF wb iw' m'' hc hok hinv hmsg hres hlf hpo hw hstw hww hfr hinvw hch hr1 hr2 hr3
      hstrE (hgSh s rv sf sv hc hlf) hq hte
  have hlt : rv.left < ctx.availOut0 := by
    have hws := hlf.2.1
    rw [ifg_wsize0 hw] at hws
    have hle := hc.left_le
    have hoe := hc.out_le
    rcases hwc with h | ⟨hne, _⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [hws]; rfl)) h
    · omega
  intro r r' hr h1 h2
  obtain ⟨hR1, hR2, hR3, _⟩ := ifp_ret_clauses hok hr hc.in_eq hc.left_le hc.out_le
    (fun h1 hm hb => hhd r hr h1 hm hb) h1 h2
  exact hR _ _ _ (ifpW_post_of (s := ifTailSt ctx rv m'' os') rfl hf hstw hww hw hwbIn hwbm0 hwbe hwbk
    hlt hinv'' hmsg'' hstr'' hrni hrai hq.rno hrao hib hq.ob hti hto hq.acc hhead (fun _ _ _ hn => absurd hlt hn)
    hR1 hR2 (fun hm hb h => hR3 hm hb h))

end Zlib.Proof.InflateMain
