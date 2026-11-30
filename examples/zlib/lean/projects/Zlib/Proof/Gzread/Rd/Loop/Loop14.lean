import Zlib.Proof.Gzread.Rd.Loop.Loop13

/-! # `gz_read`: the coherent spec with the remaining obligation `GzrdReadAfterRoomObl` (both modes)
(`Zlib.Proof.GzreadRdLoop14`)

## Hand-off (end of round 2)
`gzrdReadSpecR h userExt F L D AS AT` is `gz_read` against `FrozenGzReadPostCoh`; `AS`/`AT` are
`GzrdReadAfterRoomObl` (safe / term): one loop iteration from `if (n == 0 && state->x.have) …` on, at a state
satisfying the loop-head facts `GzrdReadHead` (relaxed tight bound, R6) after the slot `n` holds
`r ≤ min len (2^32 - 1)` with `x.pos + r ≤ GZ_OFF_MAX`, the continuation being the loop continuation
`gzrdReadLoopK` wrapped by `gzrdBlk51` (back edge: `GzrdReadLoopCore` and, in `term` mode, `gzrdReadMeas` decrease).
Proved: declarations, `len == 0`, `gz_skip`, `got = err = 0`, the loop rule and the loop-entry invariant
(`gzrd_readCore_init`), `n = (unsigned)-1; if (n > len) …; n = gz_room(state, n);` (`gzrd_read_s1..s3`), the
transport of the head facts through stack-slot writes (`gzrd_head_slotMut`).
Still to do: `gzrdS4` (overflow arm), `gzrdS5` (five arms: `gzrdCopyArm`, `gzrdEofArm`, `gzrdFetchArm`,
`gzrdLoadArm`, `gzrdDecompArm`), `gzrdAcct`, the back edge, and the exits/tail `gzrdReadTail`.  For the exits one
needs (a) `FrozenGzReadStepPost` composition with an extra set (generalize `frozenGzReadStepPost_trans`),
(b) dropping the slot `n` although its bytes changed (the existing `FrozenGzReadStepPostCore.drop` assumes an
unchanged slot; `gzL_osEff_restrictLive` removes it from the touched set), (c) the tight `GzStateInv` at the exit
(holds whenever `x.have = 0` or after an arm other than `gz_fetch` at `x.pos = GZ_OFF_MAX`, R6). -/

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
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecL h userExt F L D (gzrdReadInv false prog gEnv m0 os0) (gzrdReadInv true prog gEnv m0 os0)
    (gzrdReadMeas prog) (gzrdReadMeas prog)
    (gzrd_read_loopObl (gzrd_read_iterObl h rfl (gzrdRoomSpecS h userExt).sym_eq (gzrdRoomSpecS h userExt).retTy_eq
      (gzrdRoomSpecS h userExt).paramTys_eq (gzrdRoomSpecS h userExt).variadic_eq
      (fun m1 os1 args _ hp => ⟨by
        show (gzrdRoomSpecS h userExt).spec.pre m1 os1 args
        rw [(gzrdRoomSpecS h userExt).pre_eq]; exact hp, fun rv m2 os2 hpo => by
        have hpo' : (gzrdRoomSpecS h userExt).spec.post m1 os1 args rv m2 os2 := hpo
        rw [(gzrdRoomSpecS h userExt).post_eq] at hpo'; exact hpo'⟩) AS))
    (gzrd_read_loopObl (gzrd_read_iterObl h (c := (gzrdRoomSpecS h userExt).spec.toSafeSpec.toTermSpec.toCallContract) rfl
      (gzrdRoomSpecS h userExt).sym_eq (gzrdRoomSpecS h userExt).retTy_eq
      (gzrdRoomSpecS h userExt).paramTys_eq (gzrdRoomSpecS h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, by
        show (gzrdRoomSpecS h userExt).spec.pre m1 os1 args
        rw [(gzrdRoomSpecS h userExt).pre_eq]; exact hp⟩, fun rv m2 os2 hpo => by
        have hpo' : (gzrdRoomSpecS h userExt).spec.post m1 os1 args rv m2 os2 := hpo
        rw [(gzrdRoomSpecS h userExt).post_eq] at hpo'; exact hpo'⟩) AT))

end Zlib.Proof.GzreadRd
