import Zlib.Proof.Gzwrite.DirExit2

/-! # `gz_comp`: the direct-mode branch discharged up to its `gz_error` exit (`Zlib.Proof.GzwriteCompMainC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- `GzwCompMainHyp` with the direct-mode block narrowed to its `Z_ERRNO` exit `GzDirErrExit`. -/
def GzwCompMainHyp2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (c2 : CallContract)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) : Prop :=
  ∀ m os (gw : GzWitness) (flush : BitVec 32), GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
  ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
      (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
        rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
  ∀ (d rr : BitVec 32) (a : Nat),
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some (.int .i32 d) →
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "reset" = some (.int .i32 rr) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    (d ≠ 0 → (∃ a1, readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a1 ∧ a1 ≠ 0) →
      GzDirErrExit prog os0 c2
      (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os [.ptr gw.gzBid 0, .int .i32 flush]).onReturn
      gw.gzBid m1 os1) ∧
    (d = 0 →
      (rr ≠ 0 → ¬ (a = 0 ∧ flush = 0) →
        DeflateResetPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136] ∧
        ∀ rv m2 os2, FrozenDeflateResetPost prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136] rv m2 os2 →
          StructAt prog.tags m2 gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
          ∀ m3, MemMutRange m2 m3 gw.gzBid 104 108 →
            readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "reset" = some 0 →
            GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI
              (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
                [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush m3 os2) ∧
      (rr = 0 → GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush m1 os1))

theorem gzwCompMainHyp_of2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (μ : BlockId → BitVec 32 → Mem → OSState → Nat)
    (H2 : GzwCompMainHyp2 prog gEnv m0 os0 userExt (gz_errorCoreSpec h userExt).spec.toCallContract
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI μ) (gzCompSpecs h userExt I D R).toContracts LI) :
    GzwCompMainHyp prog gEnv m0 os0 userExt (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI μ)
      (gzCompSpecs h userExt I D R).toContracts LI := by
  intro m os gw flush hpre sz hsz m1 os1 hc1 d rr a hd hr ha
  obtain ⟨HE, HC⟩ := H2 m os gw flush hpre sz hsz m1 os1 hc1 d rr a hd hr ha
  refine ⟨fun hd0 kk _ hkk => ?_, HC⟩
  exact gzComp_dirBlockE h (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (K := fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os [.ptr gw.gzBid 0, .int .i32 flush])
    (gzw_dirInvE_refl h hpre hsz hc1) (HE hd0) (fun m' os' hI hav => gzw_dir_exit h hpre hsz hc1 hI hav) kk hkk

end Zlib.Proof
