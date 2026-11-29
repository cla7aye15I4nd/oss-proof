import Zlib.Proof.GzwriteCompHL

/-! # The compressed loop's exit (`have == 0`) into `GzCompPostC` (`Zlib.Proof.GzwriteCompExit`)

`gzw_exit_drain`: at the exit with `flush ≠ Z_FINISH` all input is consumed (from `deflate`'s post clause
"`avail_out` unchanged ⇒ `avail_in' = 0`", whose `status ≠ FINISH_STATE` premise is the `deflate` entry check
`GzwFinHyp`).  `gzw_cl_exit_nf`: the `flush ≠ Z_FINISH` exit, composing the loop-entry step with the invariant's
step; the `size = 0` (first call, `gz_init` ran) clause `GzStateInv` at the exit is the premise `HZ0`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- `deflate.c` entry check: `s->status == FINISH_STATE && flush != Z_FINISH` returns `Z_STREAM_ERROR`. -/
def GzwFinHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args rv m' os', DeflatePostW prog gEnv m0 os0 m os args rv m' os' →
  ∀ sb soff (flush r : BitVec 32) dw, args = [.ptr sb soff, .int .i32 flush] → rv = .int .i32 r →
    r ≠ BitVec.ofInt 32 (-2) → flush.toInt ≠ 4 → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666

theorem gzw_exit_drain {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (hFin : GzwFinHyp prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m1 : Mem} {os1 : OSState} {m' : Mem} {os' : OSState}
    (hli : GzwCLI prog gEnv m0 os0 gz flush mm osm m1 os1)
    (hif : GzCompIterFacts prog gEnv m0 os0 gz flush m1 os1 m' os' 0) (hf4 : flush ≠ 4) :
    readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some 0 := by
  obtain ⟨hf0, hf5, sz, b, aom, hsz, h8, hst, hbg, hbe, hgzh, haom⟩ := gzw_cli_hli hli
  obtain ⟨mp, osp, rv, ao, ao', ⟨hfo1, hfo2, hfo3, hfo4, _⟩, _, hpo, hrv, hao, hao', hhv⟩ := hif
  have hbp : mp.blocks b = m1.blocks b := hfo1 b hbg hbe
  have hstp : readField? prog.tags mp (.ptr gz 136) "z_stream_s" "state" = some (.ptr b 0) := by
    rw [hfo2 "state" (by decide) (by decide)]; exact hst
  have hpo0 := hpo
  obtain ⟨⟨_, _, strm, fl, r, hargs, hret, hor⟩, _⟩ := hpo.1
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hfl⟩ := hargs
  cases hfl
  rcases hor with ⟨hnull, _⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, hstr, hinv, hinv',
      _, _, hgz, _, _, _, hai, _, haO, _, hai', _, haO', _, hleO, _, _, _, _, _, _, _, hdr, _⟩
  · cases hnull
  cases hstr
  have hdwb : dw.stBid = b := by
    have := hinv.1.2.2.1; rw [hstp] at this; cases this; rfl
  have e1 : aO = ao := by rw [haO] at hao; cases hao; rfl
  have e2 : aO' = ao' := by rw [haO'] at hao'; cases hao'; rfl
  subst ao ao'
  have hok_z := zStreamLayoutOK_of_init h
  have hlt32 : aO < 2 ^ 32 := readNatField?_u32_lt hok_z rfl (by gz_schema_field_tac) rfl haO
  have heq : aO' = aO := by
    have := congrArg BitVec.toNat hhv
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have hz : (0 : BitVec 32).toNat = 0 := rfl
    rw [hz] at this
    have := hleO
    omega
  have hpos : 0 < aO := by
    by_cases ha0 : aom = 0
    · subst ha0
      have := hfo4 sz haom hsz; rw [haO] at this; cases this; omega
    · have := hfo3 aom haom ha0; rw [haO] at this; cases this; omega
  have hd0n : hd0 = .null := by
    rw [hdwb, readField?_congr_block prog.tags hbp, hgzh] at hgz; cases hgz; rfl
  have hr2 : r ≠ BitVec.ofInt 32 (-2) := fun e => hrv (by rw [hret, e])
  have hf4' : flush.toInt ≠ 4 := fun e => hf4 (BitVec.eq_of_toInt_eq (e.trans (by decide)))
  have hst6 := hFin _ _ _ _ _ _ hpo0 gz 136 flush r dw rfl hret hr2 hf4' hinv
  have hr2' : r.toInt ≠ -2 := fun e => hr2 (BitVec.eq_of_toInt_eq (e.trans (by decide)))
  have := hdr hd0n hf0 hf5 hpos hr2' heq hst6
  subst this
  exact hai'

/-- The common post builder at a loop state reached by the invariant, returning `0`. -/
theorem gzw_cl_post0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mE : Mem} {osE : OSState} {gw : GzWitness} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    {m' : Mem} {os' : OSState}
    (hE : GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm)
    (hli' : GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os')
    (hav : flush.toInt ≠ 4 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)
    (HZ0 : readNatField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      ∀ gwY : GzWitness, gwY.gzBid = gw.gzBid → GzStateInvBase true true false prog.tags gEnv m' gwY →
        GzStateInv prog.tags gEnv m' gwY) :
    GzCompPostC prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 0) m' os' := by
  obtain ⟨gwE, gwX, hgE, hgX, F, hS0, _, hposE, hflE, _, _, _⟩ := hE
  obtain ⟨_, _, gwM, gwY, szL, hgM, hgY, hpM, T2, hinY, hibY, hszmm, hsz', _, hinF', hrel', hpos', hfl', _⟩ := hli'
  have hMX : gwM = gwX := gzw_gw_unique hpM.2.1 F.1.2.2.2.2.2.1 (hgM.trans hgX.symm) hpM.2.2.1
  subst hMX
  have T := gzw_frozenStepPost_trans F T2
  have hargsE : [Val.ptr gw.gzBid 0, .int .i32 flush] = [.ptr gwE.gzBid 0, .int .i32 flush] := by rw [hgE]
  refine ⟨⟨⟨⟨gwE, flush, 0, gwY, hargsE, rfl, Or.inl (by decide), ?_, fun fld hf => ?_, fun h => absurd h (by decide),
    fun h0 => ?_, fun sz nI aI hs hp hni hai => ?_, T.1⟩, gwE, flush, gwY, hargsE, T⟩, fun gz' sz' hh hs hp => ?_⟩,
    fun gwQ flQ hargsQ hpQ szQ hszQ hposQ => ?_⟩
  · rw [hgY, hpos', hgE, hposE]
  · rw [hgY, hfl' fld hf, hgE, hflE fld hf]
  · rw [hgE] at h0
    exact HZ0 h0 gwY hgY T.1.2.2.2.2.2.1
  · rw [hgE] at hs hni hai
    obtain ⟨hpE, hinX, hibX, hszX, hinFX, hniE, haiE⟩ := hS0 sz hs hp
    obtain ⟨nI', aI', hni', hai', hle, heq, hlt⟩ := hrel' nI aI (by rw [hniE]; exact hni) (by rw [haiE]; exact hai)
    refine ⟨hinY.trans hinX, ?_, fun ib hi => (hibY ib (by rw [hinX]; exact hi)).trans (hibX ib hi), nI', aI',
      by rw [hgY]; exact hni', by rw [hgY]; exact hai', hle, heq,
      fun hl => let ⟨ib, ioff, h1, _, h2, h3⟩ := hlt hl; ⟨ib, ioff, h1, h2, h3⟩, fun hf4 _ => ?_⟩
    · rw [hgY, hsz']; rw [hszX] at hszmm; exact hszmm.symm
    · have := hav hf4; rw [hai'] at this; cases this; rfl
  · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh
    subst hh
    obtain ⟨_, _, _, _, hinFX, _, _⟩ := hS0 sz' hs hp
    rw [hinF', hinFX]
  · have hgQ : gwQ.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsQ; exact hargsQ.1.symm
    rw [hgQ] at hszQ
    obtain ⟨hpE, hinX, hibX, _, _, _, _⟩ := hS0 szQ hszQ hposQ
    exact gzw_compCoh_of_own hargsE hpE (hgY.trans hgE.symm) (hinY.trans hinX)
      (fun ib hi => (hibY ib (by rw [hinX]; exact hi)).trans (hibX ib hi)) T gwQ flQ hargsQ hpQ szQ
      (by rw [hgQ]; exact hszQ) hposQ

/-- Open (narrowed): on the first call (`size = 0` on entry, `gz_init` ran) the write-mode input clause holds at a
loop state; it follows from the loop entry's full invariant and the invariant's `next_in`/`avail_in` relation. -/
def GzwCLExitInHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32) (mm : Mem) (osm : OSState) (m' : Mem)
    (os' : OSState),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
    GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
    GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os' →
    readNatField? prog.tags mE (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
    ∀ gwY : GzWitness, gwY.gzBid = gw.gzBid → GzStateInvBase true true false prog.tags gEnv m' gwY →
      GzStateInv prog.tags gEnv m' gwY

/-- Open (narrowed): segment (f), `if (flush == Z_FINISH) state->reset = 1; return 0;` after the exit. -/
def GzwCLFinishTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32) (mm : Mem) (osm : OSState),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
    GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
  ∀ m1 os1 m' os', GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m1 os1 →
    GzCompIterFacts prog gEnv m0 os0 gw.gzBid flush m1 os1 m' os' 0 →
    GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os' →
    flush = 4 → ∀ m2, MemMutRange m' m2 gw.gzBid 104 108 →
      readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "reset" = some 1 →
      GzCompPostC prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 0) m2 os'

/-- **Segment (e)**: the loop exit, from the `deflate` entry check `hFin` and the two narrowed hypotheses. -/
theorem gzw_cl_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (hFin : GzwFinHyp prog gEnv m0 os0) (HIn : GzwCLExitInHyp prog gEnv m0 os0)
    (HFT : GzwCLFinishTailHyp prog gEnv m0 os0) (cfg : AnnConfig) (contracts : ContractEnv) :
    GzwCLExitHyp prog gEnv m0 os0 cfg contracts := by
  intro mE osE gw flush hpre mm osm hE m1 os1 m' os' hli1 hif hli'
  have hli0 := hli'
  obtain ⟨_, _, _, gwY, _, _, hgY, _, T2, _⟩ := hli0
  have inv := T2.1.2.2.2.2.2.1
  obtain ⟨_, _, _, hpath⟩ := inv.2.2.1
  have hS := gzState_to_structAt_empty h inv.2.1 hpath
  rw [hgY] at hS
  refine ⟨hS, fun hf4 m2 hm hr => HFT mE osE gw flush mm osm hpre hE m1 os1 m' os' hli1 hif hli' hf4 m2 hm hr,
    fun hf4 => ?_⟩
  exact gzw_cl_post0 hE hli' (fun _ => gzw_exit_drain h hFin hli1 hif hf4)
    (fun h0 gwY' hg inv' => HIn mE osE gw flush mm osm m' os' hpre hE hli' h0 gwY' hg inv')

/-- **`gz_comp` against `GzCompPostC`**: remaining the flush segment `HF`, the `deflate` segment `HD`, the two
narrowed exit hypotheses `HIn` / `HFT`, and the `deflate` facts `hLFO` / `hFin`. -/
noncomputable def gzCompSpec7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecF h userExt hInit2) D R).toContracts)
    (HD : GzwCLDeflHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecF h userExt hInit2) D R).toContracts)
    (HIn : GzwCLExitInHyp prog gEnv m0 os0) (HFT : GzwCLFinishTailHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec6 h userExt hInit2 D R hLFO HF HD (gzw_cl_exit h hFin HIn HFT _ _)

end Zlib.Proof
