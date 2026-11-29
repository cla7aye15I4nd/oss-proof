import Zlib.Proof.DeflateApiParams7
import Zlib.Proof.DeflateMainPreCongr
import Zlib.Proof.DeflateApiPrime1

/-!
# `deflateParams` segment 3c, preliminaries (`Zlib.Proof.DeflateApiParams8`)

* `dap_post_pre_mu`: `FrozenDeflateParamsPost` transfers from a memory with the same blocks as the entry memory.
* `dap_ctr_deflate`: the `deflate` contract in `dapSpecs`.
* `dap_dmextra`: `DMExtra` (the extra entry facts of `DeflatePreW`) from `DeflatePre`, `ZErrmsgReady` and the two
  facts not in the invariant (P1: `last_flush` range, M11) as explicit premises.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dap_por_pre {m mc m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hb : ∀ x, mc.blocks x = m.blocks x) (h : PreservesOutsideRange mc m' b off len) :
    PreservesOutsideRange m m' b off len :=
  ⟨fun blk hblk => h.1 blk ((hb b).trans hblk), fun blk hblk => h.2 blk ((hb b).trans hblk)⟩

theorem dap_fp_pre {m mc m' : Mem} {S : BlockSet}
    (hb : ∀ x, mc.blocks x = m.blocks x) (h : FramePreserved mc m' S) : FramePreserved m m' S :=
  ⟨fun x hs hn => (h.1 x (by rw [hb x]; exact hs) hn).trans (hb x),
   fun x blk hn h' hS => h.2 x blk ((hb x).trans hn) h' hS⟩

theorem dap_spp_pre {m mc m' : Mem} {S : BlockSet} (hmu : MemBlocksUnchanged m mc)
    (h : StackPostPreserved mc m' S) : StackPostPreserved m m' S :=
  ⟨Nat.le_trans hmu.1 h.1, fun x blk hx hk =>
    let ⟨h1, h2⟩ := h.2 x blk ((hmu.2 x).trans hx) hk; ⟨h1, h2⟩⟩

theorem dap_nhl_pre {m mc m' : Mem} {S : BlockSet}
    (hb : ∀ x, mc.blocks x = m.blocks x) (h : NoHeapLeak mc m' S) : NoHeapLeak m m' S :=
  fun x blk hx hk => by rw [← hb x]; exact h x blk hx hk

/-- `FrozenDeflateParamsPost` from a pre-memory with the same blocks. -/
theorem dap_post_pre_mu {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mc m' : Mem} {os os' : OSState} {args : List Val} {ret : Val}
    (hmu : MemBlocksUnchanged m mc)
    (hpo : FrozenDeflateParamsPost prog gEnv m0 os0 mc os args ret m' os') :
    FrozenDeflateParamsPost prog gEnv m0 os0 m os args ret m' os' := by
  have hb := hmu.2
  rcases hpo with ⟨⟨hos, hlib, strm, lv, st, r', hargs, hret, hor⟩, strm1, mr, mb, hhd, heff, hnull, hfoot⟩
  refine ⟨⟨hos, hlib, strm, lv, st, r', hargs, hret, ?_⟩, strm1, mr, mb, hhd, DeflateApi.LocalEffect.pre_mu hmu heff,
    hnull, ?_⟩
  · rcases hor with ⟨h1, h2, hmu'⟩ | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', e, hinv, hinv', hacc,
      hgz, hwr, hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, hpor, hfp, hspp,
      hnhl, hslk⟩
    · exact Or.inl ⟨h1, h2, hmu.trans hmu'⟩
    · subst e
      refine Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', rfl,
        DeflateApi.DeflateStateInv.congr_all (fun x => (hb x).symm) hinv, hinv',
        fun ha => hacc (ha.congr_block (hb sb)), hgz.trans (readField?_congr_block _ (hb _)),
        fun w0 hw0 hne => hwr w0 ((readIntField?_congr_block _ (hb _)).trans hw0) hne,
        (readField?_congr_block _ (hb sb)).symm.trans hni, (readNatField?_congr_block _ (hb sb)).symm.trans hai,
        (readField?_congr_block _ (hb sb)).symm.trans hno, (readNatField?_congr_block _ (hb sb)).symm.trans hao,
        hni', hai', hno', hao', hle1, hle2, h19, h20, h21, fun hlt => ?_,
        dap_por_pre hb hpor, dap_fp_pre hb hfp, dap_spp_pre hmu hspp, dap_nhl_pre hb hnhl, hslk⟩
      obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := h22 hlt
      exact ⟨ob, ooff, e1, e2, e3, dap_por_pre hb e4, e5⟩
  · intro sb soff dw nO aO aO' hp hinv hno hao hao' x hx
    subst hp
    exact hfoot sb soff dw nO aO aO' rfl (DeflateApi.DeflateStateInv.congr_all hb hinv)
      ((readField?_congr_block _ (hb sb)).trans hno) ((readNatField?_congr_block _ (hb sb)).trans hao) hao' x hx

theorem dap_ctr_deflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) :
    (dapSpecs h userExt fd).toContracts "deflate" = some fd.spec.toCallContract := by
  have hs : (slideHashSpec h userExt).spec.sym = "slide_hash" := (slideHashSpec h userExt).sym_eq
  have hd : fd.spec.sym = "deflate" := fd.sym_eq
  dsimp only [dapSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by show "deflate" ≠ "memset"; decide),
    Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hs]; decide)]
  rw [← hd, Zlib.Proof.SpecEnv.insert_self]
  rfl

/-- `DMExtra` for a `deflate` call on the stream of a `DeflatePre` state. -/
theorem dap_dmextra {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {fl : BitVec IntKind.i32.bits}
    (hz : ZErrmsgReady prog.tags gEnv m0)
    (hpre : DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 fl])
    (hlfr : ∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf →
        -2 ≤ lf ∧ lf ≤ 5)
    (hm11 : ∀ dw, DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
        (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw) :
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 fl] := by
  refine ⟨hz, fun sb' soff' flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
    fun sb' soff' flush dw ha hinv lf hlf => ?_, fun sb' soff' flush dw ha hinv hp => ?_,
    fun sb' soff' flush dw ha hinv lvl mt hl hm hc => ?_⟩
  · injection ha with e1 _; injection e1 with e3 e4; subst e3 e4
    have := dm_pre_slack hpre hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
    exact ⟨this.1, by have := this.2.1; omega, this.2.2.1, this.2.2.2⟩
  · injection ha with e1 _; injection e1 with e3 e4; subst e3 e4
    exact hlfr dw hinv lf hlf
  · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
      _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
    have epo : pOut = 0 := k9 epd
    subst epo; simpa using r4
  · injection ha with e1 _; injection e1 with e3 e4; subst e3 e4
    exact hm11 dw hinv lvl mt hl hm hc

end Zlib.Proof.DeflateApiParams
