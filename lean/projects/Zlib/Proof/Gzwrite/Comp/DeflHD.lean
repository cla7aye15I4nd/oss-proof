import Zlib.Proof.Gzwrite.Comp.FlushLI

/-! # Segments (c)+(d) of the compressed loop: `deflate` and its `Z_STREAM_ERROR` exit (`Zlib.Proof.GzwriteCompDeflHD`)

`gzw_cl_defl` proves `GzwCLDeflHyp` from three narrowed obligations, each stated at a loop state `mp` (after the
pending-output block; `gzw_cli_flushOut` moves the invariant there):
* `GzwCLDeflPreHyp` — `deflate`'s pre from the loop state and the `gz_comp` entry facts;
* `GzwCLCorruptHyp` — the `Z_STREAM_ERROR` exit through `gz_error` into `GzCompPostC (-1)`;
* `GzwCLDeflStepHyp` — the loop invariant after a call that does not return `Z_STREAM_ERROR`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwCLDeflPreHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
  ∀ mp osp, GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm mp osp →
    DeflatePre prog gEnv m0 os0 mp osp [.ptr gw.gzBid 136, .int .i32 flush]

def GzwCLCorruptHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
  ∀ mp osp, GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm mp osp →
  ∀ m' os', GzwDeflPostX prog gEnv m0 os0 mp osp [.ptr gw.gzBid 136, .int .i32 flush]
      (.int .i32 (BitVec.ofInt 32 (-2))) m' os' →
  ∀ (sb : BlockId) (hle : m'.nextBlock ≤ sb) (base : UInt64),
    GzErrorCorePre prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] ∧
    ∀ rv2 m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] rv2 m2 os2 →
      GzCompPostC prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2

def GzwCLDeflStepHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (mE : Mem) (osE : OSState) (gw : GzWitness) (flush : BitVec 32),
    GzCompPre prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ mm osm, GzwCompLoopEntry prog gEnv m0 os0 mE osE gw.gzBid flush mm osm →
  ∀ mp osp, GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm mp osp →
  ∀ (r : BitVec 32) m' os', GzwDeflPostX prog gEnv m0 os0 mp osp [.ptr gw.gzBid 136, .int .i32 flush]
      (.int .i32 r) m' os' → r ≠ BitVec.ofInt 32 (-2) →
    GzwCLI prog gEnv m0 os0 gw.gzBid flush mm osm m' os'

theorem gzw_cli_strm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState} {m : Mem} {os : OSState}
    (H : GzwCLI prog gEnv m0 os0 gz flush mm osm m os) :
    StructAt prog.tags m gz 136 zStreamSchema true FieldVals.empty ∧
      ∃ ao, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao := by
  obtain ⟨gwY, _, _, _, _, _, _, hgY, inv, _, _, _, _, _, _, _, _, _, _, _, hao, _⟩ := gzw_cli_defl H
  have := gzw_strm_structAt h inv
  rw [hgY] at this
  exact ⟨this, _, hao⟩

/-- **`GzwCLDeflHyp`** from the three narrowed obligations. -/
theorem gzw_cl_defl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (HP : GzwCLDeflPreHyp prog gEnv m0 os0) (HE : GzwCLCorruptHyp prog gEnv m0 os0)
    (HS : GzwCLDeflStepHyp prog gEnv m0 os0) (cfg : AnnConfig) (contracts : ContractEnv) :
    GzwCLDeflHyp prog gEnv m0 os0 cfg contracts := by
  intro mE osE gw flush hpre mm osm hE m os mp osp hli hfo
  have hlp := gzw_cli_flushOut hli hfo
  obtain ⟨hst, hao⟩ := gzw_cli_strm h hlp
  refine ⟨hst, hao, HP mE osE gw flush hpre mm osm hE mp osp hlp, fun rv m' os' hpo => ?_⟩
  obtain ⟨⟨_, _, _, _, r, _, hret, _⟩, _⟩ := hpo.1.1
  subst hret
  refine ⟨r, rfl, fun hr sb hle base => ?_, fun hr => ?_⟩
  · subst hr; exact HE mE osE gw flush hpre mm osm hE mp osp hlp m' os' hpo sb hle base
  · have hl' := HS mE osE gw flush hpre mm osm hE mp osp hlp r m' os' hpo hr
    obtain ⟨hst', hao'⟩ := gzw_cli_strm h hl'
    exact ⟨hst', hao', hl'⟩

end Zlib.Proof
