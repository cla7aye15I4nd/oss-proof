import Zlib.Proof.GzreadRdLoop13

/-! # `gz_read`: the coherent spec with the remaining obligation `GzrdReadAfterRoomObl` (both modes)
(`Zlib.Proof.GzreadRdLoop14`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

noncomputable def gzrdReadSpecR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (AS : GzrdReadAfterRoomObl false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (AT : GzrdReadAfterRoomObl true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0) :=
  gzrdReadSpecL h userExt F L D (gzrdReadInv false prog gEnv m0 os0) (gzrdReadInv true prog gEnv m0 os0)
    (gzrdReadMeas prog) (gzrdReadMeas prog)
    (gzrd_read_loopObl (gzrd_read_iterObl h rfl (gzRoomSpec h userExt).sym_eq (gzRoomSpec h userExt).retTy_eq
      (gzRoomSpec h userExt).paramTys_eq (gzRoomSpec h userExt).variadic_eq
      (fun m1 os1 args _ hp => ⟨by
        show (gzRoomSpec h userExt).spec.pre m1 os1 args
        rw [(gzRoomSpec h userExt).pre_eq]; exact hp, fun rv m2 os2 hpo => by
        have hpo' : (gzRoomSpec h userExt).spec.post m1 os1 args rv m2 os2 := hpo
        rw [(gzRoomSpec h userExt).post_eq] at hpo'; exact hpo'⟩) AS))
    (gzrd_read_loopObl (gzrd_read_iterObl h (c := (gzRoomSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract) rfl
      (gzRoomSpec h userExt).sym_eq (gzRoomSpec h userExt).retTy_eq
      (gzRoomSpec h userExt).paramTys_eq (gzRoomSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, by
        show (gzRoomSpec h userExt).spec.pre m1 os1 args
        rw [(gzRoomSpec h userExt).pre_eq]; exact hp⟩, fun rv m2 os2 hpo => by
        have hpo' : (gzRoomSpec h userExt).spec.post m1 os1 args rv m2 os2 := hpo
        rw [(gzRoomSpec h userExt).post_eq] at hpo'; exact hpo'⟩) AT))

end Zlib.Proof.GzreadRd
