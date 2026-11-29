import Zlib.Proof.GzwriteCompClosedF
import Zlib.Proof.GzwriteCompInitCoh
import Zlib.Proof.GzwriteZeroCompPre
import Zlib.Proof.GzwriteZeroHelp
import Zlib.Proof.GzwriteCompRestL

/-! # `gz_comp` against `GzwriteWr.GzCompPostC2`, closed (`Zlib.Proof.GzwriteCompInitRe`)

The `size = 0` coherence clause (formerly the hypothesis `GzwCompInitCohHyp`).  The contract environment of the
body carries the coherent `gz_init` contract (`gzInitSpecC`).  On the `size = 0` path, after `gz_init` succeeds,
the rest of the body is the closed `size > 0` residual instantiated at the post-`gz_init` state `m1` (its
`GzCompPre` is rebuilt from the `gz_init` step); its continuation (post `GzCompPostC` at entry `m1`) is lifted with
`vcStmtListGen_mono` to the continuation at the real entry `m` (post `GzCompPostC2`), composing the `gz_init` step
`m → m1` (`gzw_comp_initStep`) with each exit's step `m1 → m'`. -/

namespace Zlib.Proof.Gzwrite
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzw_args2 {a b : BlockId} {f g : BitVec 32}
    (h : [Val.ptr a 0, .int .i32 f] = [Val.ptr b 0, .int .i32 g]) : a = b ∧ f = g := by
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  cases h2
  rfl

private theorem gzw_args1 {a b : BlockId} (h : [Val.ptr a 0] = [Val.ptr b 0]) : a = b := by
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at h
  exact h

/-- Lifting the block-exit continuation of the entry post. -/
theorem gzw_kblk_le {fn : FnDef} {P1 P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    {m1 m : Mem} {os1 os : OSState} {args : List Val} {n : Nat}
    (hL : ∀ rv m' os', P1 m1 os1 args rv m' os' → P2 m os args rv m' os') :
    (gzwKBlk (fnEntryPost fn P1 m1 os1 args) n).Le (gzwKBlk (fnEntryPost fn P2 m os args) n) := by
  refine ⟨fun s hs => ?_, fun _ hs => hs, fun _ hs => hs, fun v m' os' hs => hL v m' os' hs, fun _ _ hs => hs⟩
  simp only [gzwKBlk, fnEntryPost] at hs ⊢
  cases hv : fn.retTy.isVoid <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;> exact hL _ _ _ hs

/-- The rest of the body (after the `size == 0` test) from the residual, at an entry with `size ≠ 0`. -/
theorem gzComp_rest4C {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (μ : BlockId → BitVec 32 → Mem → OSState → Nat)
    (HT : ∀ gz flush mm osm m os m' os' (hv : BitVec 32),
      LI gz flush mm osm m os → GzCompIterFacts prog gEnv m0 os0 gz flush m os m' os' hv → hv ≠ 0 →
      μ gz flush m' os' < μ gz flush m os)
    {m : Mem} {os : OSState} {gz : BlockId} {flush : BitVec 32}
    (hres : GzCompResidualC prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ) (gzCompSpecs h userExt I D R).toContracts
      LI m os gz flush)
    {s : Nat} (hs : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some s) (hs0 : s ≠ 0) :
    vcStmtListGen true prog zlibPointerConfig (gzCompSpecs h userExt I D R).toContracts gEnv (.int .i32)
      (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os [.ptr gz 0, .int .i32 flush]) 2)
      { regs := gzCompRegs gz flush, stack := [], mem := m, os := os } ((gzCompBodyList (gzCompCfg A0 A2 LI μ)).drop 4) := by
  have hj : ∀ i, (gzCompCfg A0 A2 LI μ).joins i = none := fun _ => rfl
  have hg : ∀ i, (gzCompCfg A0 A2 LI μ).gotoLoops i = none := fun _ => rfl
  have hl1 : (gzCompCfg A0 A2 LI μ).loops 1 = some (gzCompLoopAnn LI μ) := rfl
  obtain ⟨sz, _, hsz, _, _, Hmain⟩ := hres
  rw [hsz] at hs
  cases hs
  obtain ⟨vals, d, rr, a, hsat1, hvd, hvr, HD, HC⟩ := Hmain m os (Or.inl ⟨hs0, rfl, rfl⟩)
  refine gzComp_direct h hj hsat1 hvd HD (fun hd0 => ?_)
  obtain ⟨hst, hav, Hret0, HR, HN⟩ := HC hd0
  have hloop : ∀ mm osm, GzCompLoopResX prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ)
      (gzCompSpecs h userExt I D R).toContracts LI
      (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
        [.ptr gz 0, .int .i32 flush]) 2) gz flush mm osm →
      vcStmtListGen true prog zlibPointerConfig (gzCompSpecs h userExt I D R).toContracts gEnv (.int .i32)
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
          [.ptr gz 0, .int .i32 flush]) 2)
        { regs := gzCompRegsRet gz flush, stack := [], mem := mm, os := osm }
        ((gzCompBodyList (gzCompCfg A0 A2 LI μ)).drop 7) := by
    intro mm osm ⟨hrefl, HF, HDefl, HX⟩
    refine gzComp_loopX hj hg hl1 hrefl
      (gzComp_iter h hj hg hl1 D rfl rfl HF HDefl) (fun m' os' m'' os'' hv hli hif hne => HT _ _ _ _ _ _ _ _ hv hli hif hne)
      (fun m1 os1 m' os' put writ ret hli hif hli' => ?_)
    obtain ⟨hsat', Hfin, Hnf⟩ := HX m1 os1 m' os' hli hif hli'
    exact gzComp_tail h hj hsat' Hfin Hnf
  exact gzComp_reset h hj R rfl hsat1 hvr hst hav Hret0
    (fun hr hna => ⟨(HR hr hna).1, fun rv m2 os2 hpo => ⟨((HR hr hna).2 rv m2 os2 hpo).1,
      fun m3 hm3 hr3 => hloop m3 os2 (((HR hr hna).2 rv m2 os2 hpo).2 m3 hm3 hr3)⟩⟩)
    (fun hr0 => hloop m os (HN hr0))

/-- The state after a successful `gz_init` on the first call: the step, the `gz_comp` precondition at `m1`. -/
theorem gzw_comp_afterInitC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {rv : Val} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (h0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1)
    (hne : rv ≠ .int .i32 (BitVec.ofInt 32 (-1))) :
    ∃ gwP gw1 sz, gwP.gzBid = gw.gzBid ∧ gw1.gzBid = gw.gzBid ∧
      GzWriteStepPreCore false prog gEnv m0 os0 m os gwP ∧
      FrozenGzWriteStepPost prog gEnv m0 os0 m os gwP m1 os1 gw1 ∧
      GzWriteStepPreCore false prog gEnv m0 os0 m1 os1 gw1 ∧
      GzCompPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .i32 flush] ∧
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ 8 ≤ sz ∧
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
      (∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
        readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) := by
  obtain ⟨gwP, gw1, hgP, hpP, F⟩ := gzw_comp_initStep hpre h0 hpo
  have hfl := hpre
  obtain ⟨gw0, fl0, hargs0, _, hf1, hf2, _⟩ := hfl
  have hfe := (gzw_args2 hargs0).2
  subst hfe
  obtain ⟨⟨⟨gwI, r, gwI', hargsI, hrv, hr01, hstepI, hfldsI, hposI, _, hok⟩, _⟩, _⟩ := hpo
  have hgI : gwI.gzBid = gw.gzBid := (gzw_args1 hargsI).symm
  have hgI' : gwI'.gzBid = gw.gzBid := hstepI.2.2.2.1.trans hgI
  subst hrv
  have hr0 : r.toInt = 0 := by
    rcases hr01 with h1 | h1
    · exact h1
    · have e1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
      have e2 : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (h1.trans e1.symm)
      exact absurd (by rw [e2]) hne
  obtain ⟨hav0, sz, hsz, h8⟩ := hok hr0
  rw [hgI'] at hav0 hsz
  have hg1 : gw1.gzBid = gw.gzBid := F.1.2.2.2.1.trans hgP
  obtain ⟨L, _, _, _, _, inv, mo, fr, _, sv, _, _, _, _, ms⟩ := F.1
  have hp1 : GzWriteStepPreCore false prog gEnv m0 os0 m1 os1 gw1 :=
    ⟨L, GzStateInvBase.weaken id id (fun h => by cases h) inv, mo, fr, sv, ms⟩
  have hsz1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz := by rw [hg1]; exact hsz
  obtain ⟨ib, _, nI, a, _, hinF, _, _, hni, hav, hcl⟩ := gzw_inClause_of_inv inv mo hsz1 (by omega)
  have ha0 : a = 0 := by rw [hg1, hav0] at hav; cases hav; rfl
  subst ha0
  have hpre1 : GzCompPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .i32 flush] := by
    rw [← hg1]
    have hnull : nI = .null ∨ ∃ o ≤ 2 * sz, nI = .ptr ib (Int64.ofNat o) := by
      rcases hcl with ⟨_, hX⟩ | ⟨o, hnI, hoa, _⟩
      · exact hX
      · exact Or.inr ⟨o, by omega, hnI⟩
    rcases hnull with hn | ⟨o, ho, hn⟩
    · subst hn
      refine ⟨gw1, flush, rfl, hp1, hf1, hf2, Or.inr ⟨sz, .null, 0, hsz1, by omega, hni, hav, Or.inl rfl, ?_⟩⟩
      intro b hb
      simp [PtrBlock] at hb
    · subst hn
      obtain ⟨gwQ, flQ, hargsQ, hpQ, _, _, hcase⟩ :=
        gzw_compPre_of h hp1 hsz1 (by omega) hinF hni hav (by omega) (fun _ _ j hj => absurd hj (Nat.not_lt_zero j))
      have hQ := (gzw_args2 hargsQ).1
      refine ⟨gwQ, flush, by rw [hQ], hpQ, hf1, hf2, hcase⟩
  refine ⟨gwP, gw1, sz, hgP, hg1, hpP, F, hp1, hpre1, hsz, h8, hav0, ?_, ?_⟩
  · rw [hgI', hgI] at hposI; exact hposI
  · intro fld hf; have := hfldsI fld hf; rw [hgI', hgI] at this; exact this

/-- `GzCompPostC` at the post-`gz_init` entry `m1` gives `GzCompPostC2` at the real entry `m`. -/
theorem gzw_compPostC2_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {rv0 : Val} {m1 : Mem} {os1 : OSState}
    {rv : Val} {m' : Mem} {os' : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (h0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hpo : FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv0 m1 os1)
    (hne : rv0 ≠ .int .i32 (BitVec.ofInt 32 (-1)))
    (hpost : GzCompPostC prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .i32 flush] rv m' os') :
    GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] rv m' os' := by
  obtain ⟨gwP, gw1, sz1, hgP, hg1, hpP, F, hp1, _, hsz1, h8, hav1, hposE, hfldE⟩ :=
    gzw_comp_afterInitC h hpre h0 hpo hne
  obtain ⟨⟨⟨⟨gA, flA, r, gA', hargsA, hrv, hr, hposA, hfldsA, herrA, _, hcaseA, hstepA⟩, _⟩, hinW⟩, hcoh⟩ := hpost
  have hgA : gA.gzBid = gw.gzBid := (gzw_args2 hargsA).1.symm
  have hgA' : gA'.gzBid = gw.gzBid := hstepA.2.2.2.1.trans hgA
  obtain ⟨gw', hg', _, _, P⟩ := hcoh gw1 flush (by rw [hg1]) hp1 sz1 (by rw [hg1]; exact hsz1) (by omega)
  have hg'' : gw'.gzBid = gw.gzBid := hg'.trans hg1
  have inv1 := F.1.2.2.2.2.2.1
  have mo1 := F.1.2.2.2.2.2.2.1
  obtain ⟨ib, _, nI, a, _, hinF, _, _, hni, hav, hcl⟩ :=
    gzw_inClause_of_inv inv1 mo1 (by rw [hg1]; exact hsz1) (by omega)
  rw [hg1] at hinF hni hav
  have ha0 : a = 0 := by rw [hav1] at hav; cases hav; rfl
  subst ha0
  obtain ⟨_, hszM, _, nI', aI', hni', hai', hle, heq, _⟩ :=
    hcaseA sz1 nI 0 (by rw [hgA]; exact hsz1) (by omega) (by rw [hgA]; exact hni) (by rw [hgA]; exact hav)
  have haI : aI' = 0 := by omega
  subst haI
  have hnI := heq rfl
  subst hnI
  rw [hgA'] at hszM hni' hai'
  have hinM : readField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hinW gw.gzBid sz1 rfl hsz1 (by omega)]; exact hinF
  have hcl' : ∀ blk', m'.blocks ib = some blk' →
      ∃ nextIn availIn,
        readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz1, nextIn = .ptr ib (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz1 ∧
           ∀ j < availIn, ∃ u : UInt8, blk'.bytes (o + j) = .byte u)) := by
    intro _ _
    refine ⟨nI', 0, by rw [hg'']; exact hni', by rw [hg'']; exact hai', Or.inl ⟨rfl, ?_⟩⟩
    rcases hcl with ⟨_, hX⟩ | ⟨o, hnI, hoa, _⟩
    · exact hX
    · exact Or.inr ⟨o, by omega, hnI⟩
  have U := gzw_frozen_upgrade_clause P (sz := sz1) (ib := ib) (by rw [hg'']; exact hszM) (by omega)
    (by rw [hg'']; exact hinM) hcl'
  have T := gzw_frozenStepPost_trans F P
  have hz : ∀ b s, b = gw.gzBid → readNatField? prog.tags m (.ptr b 0) "gz_state" "size" = some s → s = 0 := by
    rintro b s rfl hs; rw [h0] at hs; cases hs; rfl
  have hfA := (gzw_args2 hargsA).2
  subst hfA
  refine ⟨⟨⟨⟨⟨gwP, flush, r, gw', by rw [hgP], hrv, hr, ?_, ?_, ?_, fun _ => U.1.2.2.2.2.2.1,
      fun s _ _ hs hp _ _ => absurd (hz _ s hgP hs) (by omega), T.1⟩, gwP, flush, gw', by rw [hgP], T⟩,
      fun gz s hh hs hp => absurd (hz gz s (by simp at hh; exact hh.symm) hs) (by omega)⟩,
      fun gw2 fl ha _ s hs hp => absurd (hz _ s (gzw_args2 ha).1.symm hs) (by omega)⟩,
    fun gw2 fl ha hpc _ => ?_⟩
  · rw [hg'', hgP]; rw [hgA', hgA] at hposA; exact hposA.trans hposE
  · intro fld hf; rw [hg'', hgP]; rw [hgA', hgA] at hfldsA; exact (hfldsA fld hf).trans (hfldE fld hf)
  · intro hr1; rw [hg'']; rw [hgA'] at herrA; exact herrA hr1
  · have e : gw2 = gwP := gzw_gw_unique0 hpc.2.1 hpP.2.1 ((gzw_args2 ha).1.symm.trans hgP.symm) hpc.2.2.1
    subst e
    exact ⟨gw', hg''.trans hgP.symm, T⟩



/-- `GzCompPostC2` plus: a call that ran `gz_init` itself (`size = 0` on entry) ends at a rest point. -/
def GzCompPostC2R (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gz (fl : BitVec 32), args = [.ptr gz 0, .int .i32 fl] →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some 0 → GzWriteRest prog.tags m' gz

/-- The body of `gz_comp` against `GzCompPostC2`, from the residual (at every entry, with the coherent
`gz_init` contract in the environment). -/
theorem gzComp_body_of_residualC2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (μ : BlockId → BitVec 32 → Mem → OSState → Nat)
    (HT : ∀ gz flush mm osm m os m' os' (hv : BitVec 32),
      LI gz flush mm osm m os → GzCompIterFacts prog gEnv m0 os0 gz flush m os m' os' hv → hv ≠ 0 →
      μ gz flush m' os' < μ gz flush m os)
    (Res : ∀ m os (gw : GzWitness) (flush : BitVec 32),
      GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
      GzCompResidualC prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ)
        (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts LI m os gw.gzBid flush)
    (m : Mem) (os : OSState) (gw : GzWitness) (flush : BitVec 32)
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush]) :
    GzCompRestVC (gzCompCfg A0 A2 LI μ) prog (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts
      gEnv (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC2R prog gEnv m0 os0) m os
        [.ptr gw.gzBid 0, .int .i32 flush]) m os gw.gzBid flush := by
  have hj : ∀ i, (gzCompCfg A0 A2 LI μ).joins i = none := fun _ => rfl
  have hres := Res m os gw flush hpre
  obtain ⟨sz, hsat, hsz, hpreI, Hret, _⟩ := Res m os gw flush hpre
  unfold GzCompRestVC
  refine gzComp_entry h _ hj (gzInitSpecC h userExt hInit2) (fun _ _ _ _ _ _ hp => hp.1) rfl hsat hsz hpreI
    (fun h0 rv m1 os1 hpo hrv => ?_) (fun m1 os1 hcase => ?_)
  · subst h0
    change GzCompPostC2R prog gEnv m0 os0 m os _ _ m1 os1
    refine ⟨⟨Hret rfl rv m1 os1 hpo.1 hrv, fun gw2 fl ha hpc _ => ?_⟩, fun gz fl ha _ => ?_⟩
    rotate_left
    · rw [← (gzw_args2 ha).1]; exact hpo.2.2 gw.gzBid rfl
    obtain ⟨gwP, gw1, hgP, hpP, F⟩ := gzw_comp_initStep hpre hsz hpo
    have e : gw2 = gwP := gzw_gw_unique0 hpc.2.1 hpP.2.1 ((gzw_args2 ha).1.symm.trans hgP.symm) hpc.2.2.1
    subst e
    exact ⟨gw1, F.1.2.2.2.1, ⟨F.1.weaken_in, F.2⟩⟩
  · rcases hcase with ⟨hs0, rfl, rfl⟩ | ⟨h0, rv0, hpo, hne⟩
    · refine vcStmtListGen_mono (gzw_kblk_le (fun rv m' os' hp => ?_))
        (gzComp_rest4C h userExt _ D R A0 A2 LI μ HT hres hsz hs0)
      refine ⟨⟨hp, fun gw2 fl ha _ hs => ?_⟩, fun gz fl ha hs => ?_⟩
      · exfalso
        rw [← (gzw_args2 ha).1, hsz] at hs
        exact hs0 (Option.some.inj hs)
      · exfalso
        rw [← (gzw_args2 ha).1, hsz] at hs
        exact hs0 (Option.some.inj hs)
    · subst h0
      obtain ⟨_, gw1, sz1, _, hg1, _, F, _, hpre1, hsz1, h8, _⟩ := gzw_comp_afterInitC h hpre hsz hpo hne
      have hr1 : GzWriteRest prog.tags m1 gw1.gzBid := by rw [hg1]; exact hpo.2.2 gw.gzBid rfl
      exact vcStmtListGen_mono (gzw_kblk_le (fun rv m' os' hp => ⟨gzw_compPostC2_of_init h hpre hsz hpo hne hp,
          fun gz fl ha _ => by
            have hgz : gz = gw1.gzBid := by rw [hg1]; exact (gzw_args2 ha).1.symm
            have hfl : fl = flush := (gzw_args2 ha).2.symm
            subst hgz hfl
            exact gzw_compPostC_rest h F.1.2.2.2.2.2.1 F.1.2.2.2.2.2.2.1 (by rw [hg1]; exact hsz1) (by omega)
              (by rw [hg1]; exact hp) hr1⟩))
        (gzComp_rest4C h userExt _ D R A0 A2 LI μ HT (Res m1 os1 gw flush hpre1) hsz1 (by omega))

theorem gzw_compPostC2_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m os args rv m1 os') :
    GzwriteWr.GzCompPostC2 prog gEnv m0 os0 m os args rv m2 os' := by
  refine ⟨gzCompPostC_ext hle hblks hpo.1, fun gw fl ha hp hs => ?_⟩
  obtain ⟨gw', hg, F⟩ := hpo.2 gw fl ha hp hs
  exact ⟨gw', hg, F.post_ext hle hblks⟩

theorem gzw_compPostC2R_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzCompPostC2R prog gEnv m0 os0 m os args rv m1 os') :
    GzCompPostC2R prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨gzw_compPostC2_ext hle hblks hpo.1, fun gz fl ha hs => GzWriteRest.congr_block (hblks gz) (hpo.2 gz fl ha hs)⟩

theorem gzw_compPostC2R_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzCompPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzCompPostC2R prog gEnv m0 os0 m os args rv m_after os') :
    GzCompPostC2R prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  refine ⟨gzw_compPostC2_drop hslot hstk hp hpo.1, fun gz fl ha hs => ?_⟩
  obtain ⟨gw, fl0, hargs, hpc, _⟩ := hp
  have hg : gz = gw.gzBid := by rw [ha] at hargs; exact (gzw_args2 hargs).1
  obtain ⟨gblk, hgb, _⟩ := hpc.2.1.2.1
  have hnb : gz ∉ bs := by rw [hg]; exact hslot.not_mem_of_some hgb
  have hAg : m.blocks gz = m_clean.blocks gz := hslot.agree _ hnb
  exact GzWriteRest.congr_block (dropBlks_blocks_not_mem _ _ hnb)
    (hpo.2 gz fl ha (by rw [readNatField?_congr_block prog.tags hAg]; exact hs))

private theorem gzw_comp_params_scalarC2 : ∀ q ∈ gzwriteTU_fn_gz_comp.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzwriteTU_fn_gz_comp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl

/-- `gz_comp` against `GzCompPostC2` from the residual. -/
noncomputable def gzCompSpecOfResC2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (Res : ∀ m os (gw : GzWitness) (flush : BitVec 32),
      GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
      GzCompResidualC prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI (Classical.choose HT))
        (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts LI m os gw.gzBid flush) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2R prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R) gzwriteTU_fn_gz_comp
    (annotateCStmt (gzCompCfg A0 A2 LI (Classical.choose HT)) gzwriteTU_fn_gz_comp.body) _ _
    h.prog_fns_gz_comp (erase_annotateCStmt _ _) gzw_comp_params_scalarC2 (Or.inl rfl)
    gzw_compPostC2R_ext gzCompPre_mono (fun hslot hp hpo => gzCompPostC_stack hslot hp hpo.1.1)
    (fun hslot hp hpo => gzw_compPostC2R_drop hslot (gzCompPostC_stack hslot hp hpo.1.1).2.1 hp hpo)
    (by
      rw [vcFn_nonVoid rfl rfl rfl]
      intro m os args _ _ hpre
      have hpre0 := hpre
      obtain ⟨gw, flush, rfl, _⟩ := hpre
      rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_comp.name = [] from h.prog_fnStatics_gz_comp,
        List.nil_append, h.base.globalEnv_eq]
      exact gzComp_decl h rfl (gzComp_body_of_residualC2 h userExt hInit2 D R A0 A2 LI (Classical.choose HT)
        (fun gz flush mm osm m os m' os' hv => Classical.choose_spec HT gz flush mm osm m os m' os' hv) Res
        m os gw flush hpre0))

/-- **`gz_comp` against `GzCompPostC2R`, closed**: parameters the `deflate`-family specs and the two `deflate`
facts only. -/
noncomputable def gzCompSpecC2RX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2R prog gEnv m0 os0) :=
  let C := (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts
  let HT := gzw_compTerm_cli (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0)
  let A2 := gzCompPendAnn (GzPendInv prog os0) prog.tags
  let LI := GzwCLI prog gEnv m0 os0
  have HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0) C :=
    gzw_cl_flush h userExt hInit2 D R (gzw_cl_pendErr h userExt) (gzw_cl_pendExit h)
  have HE : GzwCLCorruptHyp prog gEnv m0 os0 := gzw_cl_corrupt h
  have HD : GzwCLDeflHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0) C :=
    gzw_cl_defl h (gzw_cl_deflPre h) HE (gzw_cl_deflStep h) _ _
  have HIn : GzwCLExitInHyp prog gEnv m0 os0 := gzw_cl_exitIn
  have HFT : GzwCLFinishTailHyp prog gEnv m0 os0 := gzw_cl_finishTail h HIn
  have HX : GzwCLExitHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0) C := gzw_cl_exit h HIn HFT _ _
  have HL : GzwCompLoopHyp prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT)) C LI :=
    gzwCompLoopHyp_cli HF HD HX
  have HM3 : GzwCompMainHyp3 prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT)) C LI :=
    gzwCompMainHyp3_of h userExt _ _ LI HL (gzw_reset_holds h)
  have HM : GzwCompMainHyp prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT)) C LI :=
    gzwCompMainHyp_of2 h userExt _ D R A2 LI _ (gzwCompMainHyp2_of3 h userExt _ _ LI HM3)
  gzCompSpecOfResC2 h userExt hInit2 D R _ A2 LI HT
    (fun m os gw flush hp => gzw_comp_residualC h _ _ LI HM m os gw flush hp)

/-- **`gz_comp` against `GzCompPostC2R`, closed**. -/
noncomputable def gzCompSpecC2R {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2R prog gEnv m0 os0) :=
  gzCompSpecC2RX h userExt hInit2 (gzwDeflXOfW D hLFO hFin) R

/-- **`gz_comp` against `GzCompPostC2R`, closed**, from the frozen `deflate` spec. -/
noncomputable def gzCompSpecC2RWF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2R prog gEnv m0 os0) :=
  gzCompSpecC2RX h userExt hInit2 (gzwDeflXOfWF D hFin) R

/-- **`gz_comp` against `GzwriteWr.GzCompPostC2`, closed** (no `HI`). -/
noncomputable def gzCompSpecC2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0) :=
  (gzCompSpecC2R h userExt hInit2 D R hLFO hFin).weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_compPostC2_drop ⟨h1, h2, h3, h4, h5⟩
      (gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp hpo)

/-- **`gz_comp` against `GzwriteWr.GzCompPostC2`, closed**, from the frozen `deflate` spec. -/
noncomputable def gzCompSpecC2WF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hFin : GzwFinHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0) :=
  (gzCompSpecC2RWF h userExt hInit2 D R hFin).weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_compPostC2_drop ⟨h1, h2, h3, h4, h5⟩
      (gzCompPostC_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp hpo)

end Zlib.Proof.Gzwrite
