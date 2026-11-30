import Zlib.Proof.Gzwrite.Comp.Err
import Zlib.Proof.Deflate.Main.Spec

/-! # `gz_comp`, segment 5b: one iteration of the compressed loop (`Zlib.Proof.GzwriteCompIter`)

Composes the pending-output block (hypothesis `HF`, producing `GzCompFlushOut`), the `deflate` step
(`gzComp_defl`) and the `Z_STREAM_ERROR` block (`gzComp_errBlock`) into the `HB` premise of `gzComp_loop`, with
the iteration relation `GzCompIterFacts`.  Also states the isolated termination hypothesis `GzCompTermHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- What the pending-output block (`if (strm->avail_out == 0 || ...) { while (...) write(...); if (...) reset }`)
guarantees: only the `gz_state` block and `errno` change, the `z_stream` fields other than `next_out`/`avail_out`
are untouched, a nonzero `avail_out` is kept, and a zero `avail_out` is reset to `state->size`. -/
def GzCompFlushOut (prog : Prog) (gEnv : Env) (os0 : OSState) (gz : BlockId) (m : Mem) (os : OSState) (mp : Mem)
    (osp : OSState) : Prop :=
  (∀ b, b ≠ gz → b ≠ os0.errnoBlk → mp.blocks b = m.blocks b) ∧
  (∀ fld, fld ∈ (["next_in", "avail_in", "state"] : List String) →
    readField? prog.tags mp (.ptr gz 136) "z_stream_s" fld = readField? prog.tags m (.ptr gz 136) "z_stream_s" fld) ∧
  (∀ ao, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao → ao ≠ 0 →
    readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao) ∧
  (∀ sz, readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_out" = some 0 →
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz →
    readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some sz) ∧
  -- the OS state is kept, memory changes only inside `gz_state` (and `errno`), and the write-mode invariant
  -- (with its deflate branch: `x.next ≤ next_out`, `next_out + avail_out = out + size`) is kept
  osp = os ∧
  (∃ mr, OSLocalEffect m mp os os mr (fun _ => False) (fun _ => False) (fun _ => False) ∧
    ∀ b, TouchesBlock mr b → b = gz) ∧
  (∀ gw : GzWitness, gw.gzBid = gz → GzStateInvBase true true false prog.tags gEnv m gw →
    GzStateInvBase true true false prog.tags gEnv mp gw) ∧
  (∀ fld fd, gzStateSchema.field? fld = some fd → 24 ≤ fd.off → fd.off + fd.sz ≤ 136 → fld ≠ "again" →
    readField? prog.tags mp (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld) ∧
  readField? prog.tags mp (.ptr gz 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gz 0) "gzFile_s" "pos"

/-- The facts available at the end of one iteration (`have = avail_out(mp) - avail_out(m')`). -/
def GzCompIterFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (gz : BlockId) (flush : BitVec 32)
    (m : Mem) (os : OSState) (m' : Mem) (os' : OSState) (hv : BitVec 32) : Prop :=
  ∃ mp osp rv ao ao', GzCompFlushOut prog gEnv os0 gz m os mp osp ∧
    DeflatePre prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] ∧
    GzwDeflPostX prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] rv m' os' ∧
    rv ≠ .int .i32 (BitVec.ofInt 32 (-2)) ∧
    readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao ∧
    readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_out" = some ao' ∧
    hv = BitVec.ofNat 32 ao - BitVec.ofNat 32 ao'

/-- **The isolated termination hypothesis** of `gz_comp` (audit item 18): for the loop invariant `LI`, a measure on
the post-iteration state that decreases on every iteration with `have ≠ 0`. -/
def GzCompTermHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) : Prop :=
  ∃ μ : BlockId → BitVec 32 → Mem → OSState → Nat, ∀ gz flush mm osm m os m' os' (hv : BitVec 32),
    LI gz flush mm osm m os → GzCompIterFacts prog gEnv m0 os0 gz flush m os m' os' hv → hv ≠ 0 →
    μ gz flush m' os' < μ gz flush m os

/-- The pending-output statement (first statement of the loop body). -/
def gzCompFlushStmt (cfg : AnnConfig) : AnnStmt :=
  match gzCompIterList cfg with
  | s :: _ => s
  | [] => .nop

theorem gzCompIterBody_eq {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A) :
    gzCompIterBody cfg = .block (gzCompFlushStmt cfg :: (gzCompIterList cfg).drop 1) := by
  unfold gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl1]

theorem gzComp_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    {contracts : ContractEnv} (hctrD : contracts "deflate" = some D.spec.toCallContract)
    (hctrE : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop}
    {K : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (HF : ∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kf : ContPost, kf.onReturn = K.onReturn →
      (∀ mp osp put' writ', GzCompFlushOut prog gEnv os0 gz m os mp osp →
        kf.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 ret)), stack := [], mem := mp, os := osp }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
        (gzCompFlushStmt cfg))
    (HDefl : ∀ m os mp osp, LI gz flush mm osm m os → GzCompFlushOut prog gEnv os0 gz m os mp osp →
      StructAt prog.tags mp gz 136 zStreamSchema true FieldVals.empty ∧
      (∃ ao, readNatField? prog.tags mp (.ptr gz 136) "z_stream_s" "avail_out" = some ao) ∧
      DeflatePre prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] ∧
      ∀ rv m' os', GzwDeflPostX prog gEnv m0 os0 mp osp [.ptr gz 136, .int .i32 flush] rv m' os' →
        ∃ r : BitVec 32, rv = .int .i32 r ∧
          (r = BitVec.ofInt 32 (-2) → ∀ (sb : BlockId) (hle : m'.nextBlock ≤ sb) (base : UInt64),
            GzErrorCorePre prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
              [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] ∧
            ∀ rv2 m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwCorruptMem m' sb hle base) os'
              [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] rv2 m2 os2 →
              K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) ∧
          (r ≠ BitVec.ofInt 32 (-2) → StructAt prog.tags m' gz 136 zStreamSchema true FieldVals.empty ∧
            (∃ ao', readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_out" = some ao') ∧
            LI gz flush mm osm m' os')) :
    ∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kk : ContPost, kk.onReturn = K.onReturn →
      (∀ m' os' put' (hv' : BitVec 32) writ' (ret' : BitVec 32),
        GzCompIterFacts prog gEnv m0 os0 gz flush m os m' os' hv' → LI gz flush mm osm m' os' →
        kk.normal { regs := (gzCompRegsV gz flush put' (.int .u32 hv') writ' (.int .i32 ret')), stack := [],
                    mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
        (gzCompIterBody cfg) := by
  intro m os put hv writ ret hli kk hret hnorm
  obtain ⟨s2, rest, hsr⟩ : ∃ s2 rest, (gzCompIterList cfg).drop 1 = s2 :: rest := by
    unfold gzCompIterList gzCompIterBody gzCompBodyList
    dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
    simp only [List.drop, hjoins, hgl, hl1]
    exact ⟨_, _, rfl⟩
  rw [gzCompIterBody_eq hjoins hgl hl1, vcStmtGen_block_cons_mk, hsr, vcStmtListGen_cons_mk]
  refine HF m os put hv writ ret hli _ hret (fun mp osp put' writ' hfo => ?_)
  dsimp only
  rw [← hsr]
  obtain ⟨hstp, ⟨ao, hao⟩, hpre, Hpost⟩ := HDefl m os mp osp hli hfo
  refine gzComp_defl h hjoins hgl hl1 D hctrD hstp hao hpre (fun rv m' os' hpo => ?_)
  obtain ⟨r, hrv, Herr, Hok⟩ := Hpost rv m' os' hpo
  refine ⟨r, hrv, fun hr kk' hret' => gzComp_errBlock h hjoins hgl hl1 hctrE (fun sb hle base => ?_), fun hr => ?_⟩
  · obtain ⟨H1, H2⟩ := Herr hr sb hle base
    refine ⟨H1, fun rv2 m2 os2 hpo2 => ?_⟩
    rw [hret']; show kk.onReturn _ m2 os2; rw [hret]; exact H2 rv2 m2 os2 hpo2
  · obtain ⟨hst', ⟨ao', hao'⟩, hli'⟩ := Hok hr
    refine ⟨hst', ao', hao', ?_⟩
    dsimp only
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    exact hnorm m' os' put' _ writ' _ ⟨mp, osp, rv, ao, ao', hfo, hpre, hpo, by rw [hrv]; exact fun he => hr (by cases he; rfl),
      hao, hao', rfl⟩ hli'

end Zlib.Proof
