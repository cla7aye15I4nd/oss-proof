import Zlib.Proof.GzwriteCompCLI
import Zlib.Proof.GzwriteResetMain
import Zlib.Proof.GzwriteZeroLI
import Zlib.Proof.GzwriteVacateWPost
import Zlib.Proof.GzwritePendWire

/-! # The compressed loop of `gz_comp` with the concrete invariant `GzwCLI` (`Zlib.Proof.GzwriteCompHL`)

`gzw_cli_entry` proves the invariant at the loop entry.  The three remaining per-iteration obligations of
`GzCompLoopResX` are the named hypotheses below, each stated at the concrete invariant `GzwCLI`:
* `GzwCLFlushHyp` — segments (a)+(b): the drain test, the inner `write` loop with its `gz_error(Z_ERRNO)` exit,
  and the refill, ending in `GzCompFlushOut` (which now carries the OS state, a local effect inside `gz_state`, and
  the write-mode invariant);
* `GzwCLDeflHyp` — segments (c)+(d): `deflate`'s pre from the invariant, its `Z_STREAM_ERROR` exit, and the
  invariant after the call;
* `GzwCLExitHyp` — segments (e)+(f): the exit with `have == 0` and the `Z_FINISH` tail into `GzCompPostC`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- The fixed continuation of the loop. -/
abbrev gzwCompK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m0' : Mem) (os0' : OSState)
    (gw : GzWitness) (flush : BitVec 32) : ContPost :=
  gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m0' os0' [.ptr gw.gzBid 0, .int .i32 flush]) 2

theorem gzw_cli_entry {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hE : GzwCompLoopEntry prog gEnv m0 os0 m os gw.gzBid flush mm osm) :
    GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm mm osm := by
  obtain ⟨gwP, flP, hargsP, _, hf0, hf5, _⟩ := hpre
  have h2 := (List.cons.inj (List.cons.inj hargsP).2).1
  cases h2
  obtain ⟨gwE, gwX, _, hgX, F, _, _, _, _, hdir, _, hrd, hrds, s, hs, hsp⟩ := hE
  have hP : GzWriteStepPreCore false prog gEnv m0 os0 mm osm gwX := gzw_pre_of_post F.1
  have hs' := hs
  have inv := hP.2.1
  obtain ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, _⟩ := inv
  rw [← hgX] at hs; rw [hs] at f3; cases f3
  have h8 : 8 ≤ s := by rcases b5 with h | h <;> omega
  exact ⟨hf0, hf5, gwX, gwX, s, hgX, hgX, hP, gzw_frozenStep_refl hP, rfl, fun _ _ => rfl, hs', hs', h8, rfl,
    fun nI aI hni hav => ⟨nI, aI, hni, hav, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩,
    rfl, fun _ _ => rfl, hdir, hrd, hrds⟩

/-- Segments (a)+(b): the pending-output block, at the concrete invariant. -/
def GzwCLFlushHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (cfg : AnnConfig) (contracts : ContractEnv) :
    Prop :=
  ∀ (m0' : Mem) (os0' : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 m0' os0' [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 m0' os0' gw.gzBid flush mm osm →
  (∀ m os put hv writ (ret : BitVec 32), GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m os → ∀ kf : ContPost, kf.onReturn = (gzwCompK prog gEnv m0 os0 m0' os0' gw flush).onReturn →
    (∀ mp osp put' writ', GzCompFlushOut prog gEnv os0 gw.gzBid m os mp osp →
      kf.normal { regs := (gzCompRegsV gw.gzBid flush put' hv writ' (.int .i32 ret)), stack := [], mem := mp, os := osp }) →
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
      { regs := (gzCompRegsV gw.gzBid flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
      (gzCompFlushStmt cfg))

/-- Segments (c)+(d): `have = avail_out; ret = deflate(strm, flush);` and the `Z_STREAM_ERROR` exit. -/
def GzwCLDeflHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (_cfg : AnnConfig) (_contracts : ContractEnv) :
    Prop :=
  ∀ (m0' : Mem) (os0' : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 m0' os0' [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 m0' os0' gw.gzBid flush mm osm →
  (∀ m os mp osp, GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m os → GzCompFlushOut prog gEnv os0 gw.gzBid m os mp osp →
    StructAt prog.tags mp gw.gzBid 136 zStreamSchema true FieldVals.empty ∧
    (∃ ao, readNatField? prog.tags mp (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao) ∧
    DeflatePre prog gEnv m0 os0 mp osp [.ptr gw.gzBid 136, .int .i32 flush] ∧
    ∀ rv m' os', DeflatePostW prog gEnv m0 os0 mp osp [.ptr gw.gzBid 136, .int .i32 flush] rv m' os' →
      ∃ r : BitVec 32, rv = .int .i32 r ∧
        (r = BitVec.ofInt 32 (-2) → ∀ (sb : BlockId) (hle : m'.nextBlock ≤ sb) (base : UInt64),
          GzErrorCorePre prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
            [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] ∧
          ∀ rv2 m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
            [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] rv2 m2 os2 →
            (gzwCompK prog gEnv m0 os0 m0' os0' gw flush).onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) ∧
        (r ≠ BitVec.ofInt 32 (-2) → StructAt prog.tags m' gw.gzBid 136 zStreamSchema true FieldVals.empty ∧
          (∃ ao', readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao') ∧
          GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os'))

/-- Segments (e)+(f): the exit with `have == 0` and the `Z_FINISH` tail. -/
def GzwCLExitHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (_cfg : AnnConfig) (_contracts : ContractEnv) :
    Prop :=
  ∀ (m0' : Mem) (os0' : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 m0' os0' [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 m0' os0' gw.gzBid flush mm osm →
  (∀ m1 os1 m' os', GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m1 os1 → GzCompIterFacts prog gEnv m0 os0 gw.gzBid flush m1 os1 m' os' 0 →
    GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os' →
    StructAt prog.tags m' gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
    (flush = 4 → ∀ m2, MemMutRange m' m2 gw.gzBid 104 108 →
      readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "reset" = some 1 → (gzwCompK prog gEnv m0 os0 m0' os0' gw flush).onReturn (.int .i32 0) m2 os') ∧
    (flush ≠ 4 → (gzwCompK prog gEnv m0 os0 m0' os0' gw flush).onReturn (.int .i32 0) m' os'))

theorem gzwCompLoopHyp_cli {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {cfg : AnnConfig} {contracts : ContractEnv}
    (HF : GzwCLFlushHyp prog gEnv m0 os0 cfg contracts) (HD : GzwCLDeflHyp prog gEnv m0 os0 cfg contracts)
    (HX : GzwCLExitHyp prog gEnv m0 os0 cfg contracts) :
    GzwCompLoopHyp prog gEnv m0 os0 userExt cfg contracts (GzwCLI prog gEnv m0 os0) :=
  fun m os gw flush hpre mm osm hE =>
    ⟨gzw_cli_entry hpre hE, HF m os gw flush hpre mm osm hE, HD m os gw flush hpre mm osm hE,
      HX m os gw flush hpre mm osm hE⟩

/-- The annotation config of `gz_comp` with the concrete loop invariant and termination measure. -/
noncomputable def gzwCompCfgC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (hLFO : GzwLFOHyp prog gEnv m0 os0) : AnnConfig :=
  gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) (gzCompPendAnn (GzPendInv prog os0) prog.tags)
    (GzwCLI prog gEnv m0 os0) (Classical.choose (gzw_compTerm_cli hLFO))

/-- **`gz_comp` against `GzCompPostC`** with direct mode, `reset`, the loop entry and termination discharged;
remaining: the three per-iteration obligations of the compressed loop. -/
noncomputable def gzCompSpec6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HD : GzwCLDeflHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HX : GzwCLExitHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec5 h userExt hInit2 D R (gzCompPendAnn (GzPendInv prog os0) prog.tags) (GzwCLI prog gEnv m0 os0)
    (gzw_compTerm_cli hLFO) (gzwCompLoopHyp_cli HF HD HX)

/-- **`gz_vacate`** (frozen post) from the coherent `gz_comp` spec. -/
noncomputable def gzVacateSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpecW h userExt (C.weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostW_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzCompPostW_drop ⟨h1, h2, h3, h4, h5⟩
      (gzCompPostW_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo))

end Zlib.Proof
