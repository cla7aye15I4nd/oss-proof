import Zlib.Proof.Gzwrite.Comp.LoopX
import Zlib.Proof.Gzwrite.Comp.SpecC

/-! # `gz_comp` assembly against the coherent post `GzCompPostC` (`Zlib.Proof.GzwriteCompTopC`)

Copies of `GzCompBodyVC` / `gz_comp_vcFn` / `GzCompResidual` / `gzComp_body_of_residual` / `gzCompSpecW` with the
post `GzCompPostC` (the proved segments are generic in the continuation). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzCompBodyVCC (cfg : AnnConfig) {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness) (flush : BitVec 32), GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
    GzCompRestVC cfg prog specs.toContracts gEnv
      (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os [.ptr gw.gzBid 0, .int .i32 flush])
      m os gw.gzBid flush

theorem gz_comp_vcFnC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (cfg : AnnConfig) (hstk : cfg.stkVars = [])
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzCompBodyVCC cfg (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_comp
      (annotateCStmt cfg gzwriteTU_fn_gz_comp.body)
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, flush, rfl, _⟩ := hpre
  rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_comp.name = [] from h.prog_fnStatics_gz_comp,
    List.nil_append, h.base.globalEnv_eq]
  exact gzComp_decl h hstk (V m os gw flush hpre0)

noncomputable def gzCompSpecOfBodyC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (cfg : AnnConfig) (hstk : cfg.stkVars = [])
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzCompBodyVCC cfg (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpecOfVCC h userExt specs cfg (gz_comp_vcFnC h cfg hstk specs V)

/-- The state-level residual of `gz_comp` for one call. -/
def GzCompResidualC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (m : Mem) (os : OSState) (gz : BlockId) (flush : BitVec 32) : Prop :=
  let K := gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os [.ptr gz 0, .int .i32 flush]) 2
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
                GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI K gz flush m3 os2) ∧
          (rr = 0 → GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI K gz flush m1 os1))

theorem gzComp_body_of_residualC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (hI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPost prog gEnv m0 os0 m os args rv m1 os1)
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
      GzCompResidualC prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ) (gzCompSpecs h userExt I D R).toContracts LI
        m os gw.gzBid flush) :
    GzCompBodyVCC (gzCompCfg A0 A2 LI μ) (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0)
      (gzCompSpecs h userExt I D R) := by
  intro m os gw flush hpre
  have hj : ∀ i, (gzCompCfg A0 A2 LI μ).joins i = none := fun _ => rfl
  have hg : ∀ i, (gzCompCfg A0 A2 LI μ).gotoLoops i = none := fun _ => rfl
  have hl1 : (gzCompCfg A0 A2 LI μ).loops 1 = some (gzCompLoopAnn LI μ) := rfl
  obtain ⟨sz, hsat, hsz, hpreI, Hret, Hmain⟩ := Res m os gw flush hpre
  unfold GzCompRestVC
  refine gzComp_entry h _ hj I hI rfl hsat hsz hpreI (fun h0 rv m1 os1 hpo => Hret h0 rv m1 os1 (hI _ _ _ _ _ _ hpo))
    (fun m1 os1 hcase => ?_)
  obtain ⟨vals, d, rr, a, hsat1, hvd, hvr, HD, HC⟩ := Hmain m1 os1
    (hcase.imp id (fun ⟨h0, rv, hpo, hne⟩ => ⟨h0, rv, hI _ _ _ _ _ _ hpo, hne⟩))
  refine gzComp_direct h hj hsat1 hvd HD (fun hd0 => ?_)
  obtain ⟨hst, hav, Hret0, HR, HN⟩ := HC hd0
  have hloop : ∀ mm osm, GzCompLoopResX prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI μ)
      (gzCompSpecs h userExt I D R).toContracts LI
      (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
        [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush mm osm →
      vcStmtListGen true prog zlibPointerConfig (gzCompSpecs h userExt I D R).toContracts gEnv (.int .i32)
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .int .i32 flush]) 2)
        { regs := gzCompRegsRet gw.gzBid flush, stack := [], mem := mm, os := osm }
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
    (fun hr0 => hloop m1 os1 (HN hr0))

/-- `gz_comp` against `GzCompPostC`, from the isolated termination hypothesis and the residual. -/
noncomputable def gzCompSpecWC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (hI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPost prog gEnv m0 os0 m os args rv m1 os1)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (Res : ∀ m os (gw : GzWitness) (flush : BitVec 32),
      GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
      GzCompResidualC prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI (Classical.choose HT))
        (gzCompSpecs h userExt I D R).toContracts LI m os gw.gzBid flush) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpecOfBodyC h userExt (gzCompCfg A0 A2 LI (Classical.choose HT)) rfl (gzCompSpecs h userExt I D R)
    (gzComp_body_of_residualC h userExt I hI D R A0 A2 LI (Classical.choose HT)
      (fun gz flush mm osm m os m' os' hv => Classical.choose_spec HT gz flush mm osm m os m' os' hv) Res)

end Zlib.Proof
