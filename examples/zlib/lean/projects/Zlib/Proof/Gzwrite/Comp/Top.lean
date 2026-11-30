import Zlib.Proof.Gzwrite.Comp.VC3
import Zlib.Proof.Gzwrite.Comp.Iter
import Zlib.Proof.Gzwrite.Comp.Tail

/-! # `gz_comp`: assembly (`Zlib.Proof.GzwriteCompTop`)

Composes the proved segments (declarations, the `gz_init` entry, the direct dispatch, the `reset` handling, the
compressed `do`/`while` loop rule, one iteration's `deflate` step and `Z_STREAM_ERROR` block, and the
`Z_FINISH` tail) into `FrozenCallSpec … gz_comp GzCompPre GzCompPostW`.  What is left is the state-level residual
`GzCompResidual` (the direct-mode block, the pending-output block, and the invariant facts each proved segment
consumes) and the isolated termination hypothesis `GzCompTermHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The annotation config: loop 0 (direct `write` loop), loop 1 (compressed loop), loop 2 (pending output). -/
def gzCompCfg (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (μ : BlockId → BitVec 32 → Mem → OSState → Nat) : AnnConfig :=
  { loops := fun i => if i = 0 then some A0 else if i = 1 then some (gzCompLoopAnn LI μ)
      else if i = 2 then some A2 else none }

/-- Loop-level residual at the loop-entry state `(mm, osm)`. -/
def GzCompLoopRes (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (_userExt : ExtHandler)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (K : ContPost) (gz : BlockId) (flush : BitVec 32) (mm : Mem) (osm : OSState) : Prop :=
  LI gz flush mm osm mm osm ∧
  -- the pending-output block
  (∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kf : ContPost, kf.onReturn = K.onReturn →
    (∀ mp osp put' writ', GzCompFlushOut prog gEnv os0 gz m os mp osp →
      kf.normal { regs := (gzCompRegsV gz flush put' hv writ' (.int .i32 ret)), stack := [], mem := mp, os := osp }) →
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kf
      { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
      (gzCompFlushStmt cfg)) ∧
  -- the facts the `deflate` step consumes and the invariant it must re-establish
  (∀ m os mp osp, LI gz flush mm osm m os → GzCompFlushOut prog gEnv os0 gz m os mp osp →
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
          LI gz flush mm osm m' os')) ∧
  -- loop exit and the `Z_FINISH` tail
  (∀ m' os', LI gz flush mm osm m' os' →
    StructAt prog.tags m' gz 0 gzStateSchema true FieldVals.empty ∧
    (flush = 4 → ∀ m2, MemMutRange m' m2 gz 104 108 →
      readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 1 → K.onReturn (.int .i32 0) m2 os') ∧
    (flush ≠ 4 → K.onReturn (.int .i32 0) m' os'))

/-- The state-level residual of `gz_comp` for one call. -/
def GzCompResidual (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (m : Mem) (os : OSState) (gz : BlockId) (flush : BitVec 32) : Prop :=
  let K := gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostW prog gEnv m0 os0) m os [.ptr gz 0, .int .i32 flush]) 2
  ∃ sz, StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty ∧
    readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz ∧
    (sz = 0 → GzInitPre prog gEnv m0 os0 m os [.ptr gz 0]) ∧
    (sz = 0 → ∀ rv m1 os1, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gz 0] rv m1 os1 →
      rv = .int .i32 (BitVec.ofInt 32 (-1)) → K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) ∧
    ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gz 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
      ∃ (vals : FieldVals) (d rr : BitVec IntKind.i32.bits) (a : Nat),
        StructAt prog.tags m1 gz 0 gzStateSchema true vals ∧ vals "direct" = some (.int .i32 d) ∧
        vals "reset" = some (.int .i32 rr) ∧
        -- the direct-mode block
        (d ≠ 0 → ∀ kk : ContPost,
          kk.normal = (fun s1 => vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K s1
            ((gzCompBodyList cfg).drop 5)) →
          kk.onReturn = K.onReturn →
          vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
            { regs := gzCompRegs gz flush, stack := [], mem := m1, os := os1 } (gzCompDirBlock cfg)) ∧
        (d = 0 →
          StructAt prog.tags m1 gz 136 zStreamSchema true FieldVals.empty ∧
          readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a ∧
          (rr ≠ 0 → a = 0 → flush = 0 → K.onReturn (.int .i32 0) m1 os1) ∧
          (rr ≠ 0 → ¬ (a = 0 ∧ flush = 0) →
            DeflateResetPre prog gEnv m0 os0 m1 os1 [.ptr gz 136] ∧
            ∀ rv m2 os2, FrozenDeflateResetPost prog gEnv m0 os0 m1 os1 [.ptr gz 136] rv m2 os2 →
              StructAt prog.tags m2 gz 0 gzStateSchema true FieldVals.empty ∧
              ∀ m3, MemMutRange m2 m3 gz 104 108 →
                readIntField? prog.tags m3 (.ptr gz 0) "gz_state" "reset" = some 0 →
                GzCompLoopRes prog gEnv m0 os0 userExt cfg contracts LI K gz flush m3 os2) ∧
          (rr = 0 → GzCompLoopRes prog gEnv m0 os0 userExt cfg contracts LI K gz flush m1 os1))

theorem gzComp_body_of_residual {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0))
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
      GzCompResidual prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ) (gzCompSpecs h userExt I D R).toContracts LI
        m os gw.gzBid flush) :
    GzCompBodyVC (gzCompCfg A0 A2 LI μ) (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0)
      (gzCompSpecs h userExt I D R) := by
  intro m os gw flush hpre
  have hj : ∀ i, (gzCompCfg A0 A2 LI μ).joins i = none := fun _ => rfl
  have hg : ∀ i, (gzCompCfg A0 A2 LI μ).gotoLoops i = none := fun _ => rfl
  have hl1 : (gzCompCfg A0 A2 LI μ).loops 1 = some (gzCompLoopAnn LI μ) := rfl
  obtain ⟨sz, hsat, hsz, hpreI, Hret, Hmain⟩ := Res m os gw flush hpre
  unfold GzCompRestVC
  refine gzComp_entry h _ hj I (fun _ _ _ _ _ _ hp => hp) rfl hsat hsz hpreI Hret (fun m1 os1 hcase => ?_)
  obtain ⟨vals, d, rr, a, hsat1, hvd, hvr, HD, HC⟩ := Hmain m1 os1 hcase
  refine gzComp_direct h hj hsat1 hvd HD (fun hd0 => ?_)
  obtain ⟨hst, hav, Hret0, HR, HN⟩ := HC hd0
  have hloop : ∀ mm osm, GzCompLoopRes prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ)
      (gzCompSpecs h userExt I D R).toContracts LI
      (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostW prog gEnv m0 os0) m os
        [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush mm osm →
      vcStmtListGen true prog zlibPointerConfig (gzCompSpecs h userExt I D R).toContracts gEnv (.int .i32)
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostW prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .int .i32 flush]) 2)
        { regs := gzCompRegsRet gw.gzBid flush, stack := [], mem := mm, os := osm }
        ((gzCompBodyList (gzCompCfg A0 A2 LI μ)).drop 7) := by
    intro mm osm ⟨hrefl, HF, HDefl, HX⟩
    refine gzComp_loop hj hg hl1 hrefl
      (gzComp_iter h hj hg hl1 D rfl rfl HF HDefl) (fun m' os' m'' os'' hv hli hif hne => HT _ _ _ _ _ _ _ _ hv hli hif hne)
      (fun m' os' put writ ret hli => ?_)
    obtain ⟨hsat', Hfin, Hnf⟩ := HX m' os' hli
    exact gzComp_tail h hj hsat' Hfin Hnf
  exact gzComp_reset h hj R rfl hsat1 hvr hst hav Hret0
    (fun hr hna => ⟨(HR hr hna).1, fun rv m2 os2 hpo => ⟨((HR hr hna).2 rv m2 os2 hpo).1,
      fun m3 hm3 hr3 => hloop m3 os2 (((HR hr hna).2 rv m2 os2 hpo).2 m3 hm3 hr3)⟩⟩)
    (fun hr0 => hloop m1 os1 (HN hr0))

/-- `gz_comp` against `GzCompPostW`, from the isolated termination hypothesis and the residual. -/
noncomputable def gzCompSpecW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (Res : ∀ m os (gw : GzWitness) (flush : BitVec 32),
      GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
      GzCompResidual prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI (Classical.choose HT))
        (gzCompSpecs h userExt I D R).toContracts LI m os gw.gzBid flush) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostW prog gEnv m0 os0) :=
  gzCompSpecOfBody h userExt (gzCompCfg A0 A2 LI (Classical.choose HT)) rfl (gzCompSpecs h userExt I D R)
    (gzComp_body_of_residual h userExt I D R A0 A2 LI (Classical.choose HT)
      (fun gz flush mm osm m os m' os' hv => Classical.choose_spec HT gz flush mm osm m os m' os' hv) Res)

end Zlib.Proof
