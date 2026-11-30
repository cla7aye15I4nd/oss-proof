import Zlib.Proof.Gzwrite.DirErr
import Zlib.Proof.Gzwrite.Init.DeflOk

/-! # `gz_comp` with the direct-mode branch closed (`Zlib.Proof.GzwriteCompMainC3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- What remains of `gz_comp`: the `deflateReset` path and the compressed loop (`direct = 0`). -/
def GzwCompMainHyp3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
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

theorem gzwCompMainHyp2_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (H3 : GzwCompMainHyp3 prog gEnv m0 os0 userExt cfg contracts LI) :
    GzwCompMainHyp2 prog gEnv m0 os0 userExt (gz_errorCoreSpec h userExt).spec.toCallContract cfg contracts LI :=
  fun m os gw flush hpre sz hsz m1 os1 hc1 d rr a hd hr ha =>
    ⟨fun _ ha1 => gzw_dir_errExit h userExt hpre hsz hc1 ha1, H3 m os gw flush hpre sz hsz m1 os1 hc1 d rr a hd hr ha⟩

/-- **`gz_comp`** against `GzCompPostC`: direct mode, entry, `gz_init` failure and the `reset` early return proved;
the compressed path (`GzwCompMainHyp3`) and its termination (`GzCompTermHyp`) are the remaining hypotheses. -/
noncomputable def gzCompSpec3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (HM : GzwCompMainHyp3 prog gEnv m0 os0 userExt
      (gzCompCfg (gzCompDirAnn (GzDirInvE prog os0) prog.tags) A2 LI (Classical.choose HT))
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts LI) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpecM h userExt (gzInitSpecC h userExt hInit2) (fun _ _ _ _ _ _ hp => hp.1) D R _ A2 LI HT
    (gzwCompMainHyp_of2 h userExt _ D R A2 LI _ (gzwCompMainHyp2_of3 h userExt _ _ LI HM))

end Zlib.Proof
