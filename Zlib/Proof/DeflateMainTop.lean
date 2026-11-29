import Zlib.Proof.DeflateMainEntry2
import Zlib.Proof.DeflateMainSafe
import Zlib.Proof.DeflateMainFrame
import Zlib.Proof.DeflateMainErrBody
import Zlib.Proof.DeflateMainLastFlush2
import Zlib.Proof.DeflateMainLeadThen
import Zlib.Proof.DeflateMainLeadElse
import Zlib.Proof.DeflateMainRebase

/-!
# `deflate()` — top-level packaging (`Zlib.Proof.DeflateMainTop`)

## Hand-off (newest state, read this first)

Precondition: `DeflatePreW` = frozen `DeflatePre` ∧ `DMExtra` (`DeflateMainSpec`; projections
`DMExtra.zErrmsg/.symSlack/.blockDist/.storedSym/.biValid`, field `lastFlushRange`).

Proved (0 sorry / 0 axiom), newest first:
* segment 2b, leading block (`dm3Tail'_of`, `DeflateMainPending`): `s->pending` (u64) read and split;
  then-branch (`dmLeadThen_of`, `DeflateMainLeadThen`): `flush_pending(strm)` call with
  `FlushPendingPre2` discharged from `DeflateStateInv m3` + `DMExtra.biValid`, `avail_out` re-read,
  fall-through; else-branch (`dmLeadElse_of`, `DeflateMainLeadElse`): `avail_in != 0` fall-through.
* `DeflatePreW` threading (`deflateMainSpecW`, `dm_xmono`).
* `dm_inv_after_lastFlush`, segment 2a (`dm2Tail_of`), `dm_frame`, `dmErr_of_zErrmsg`, segment 1/1b.

Top-level theorems: `deflateSpecW_of_tail4` / `deflate_safe_of_tail4` (older: `…_of_tail3`).

Remaining named hypotheses (exact):
* `DMLeadRet h userExt B` — `{ s->last_flush = -1; return Z_OK; }` after `flush_pending`, `avail_out == 0`;
* `DMLeadRank h userExt B` — `avail_in == 0`: `RANK(flush) <= RANK(old_flush) && flush != Z_FINISH`
  and its `ERR_RETURN(strm, Z_BUF_ERROR)` over the post-`last_flush` memory;
* `DM4Tail h userExt B` — `dmStmts.drop 9` (FINISH/`avail_in` check, INIT_STATE header, dispatch,
  trailer, gzip states) from `DM4St`;
* `DeflateSafeOblW` — `ZlibInv` bridge, including `DMExtra` from `ZlibInv` (the post-side
  re-establishment of the record is carried here, not yet by `FrozenDeflatePost`).

Corrections: 8 (progress clause), 9 (`ZErrmsgReady`), 10 (`bi_valid < 8` at rest),
11 (`last_flush ∈ [-2, 5]` at rest: `RANK(old_flush)` evaluates `old_flush * 2` in `int`;
`DeflateStateInv` does not bound `last_flush`; added as `DMExtra.lastFlushRange`).

Next: `DMLeadRank` (lf range from `hx.lastFlushRange` on `m`, flush ∈ [0,5]; the `ERR_RETURN` post needs
a `frozenDeflatePost_err` variant whose base memory also had the `last_flush` write), then `DMLeadRet`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate` against `DeflatePreW`; remaining: `DM3Tail'`. -/
noncomputable def deflateSpecW_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht3 : DM3Tail' h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0) :=
  deflateMainSpecW h userExt B (dm_frame prog gEnv m0 os0) dm_xmono
    (deflateMainVC_of_tail1 h userExt B
      (dm1Tail_of h userExt B (dmErr_of_zErrmsg h userExt B)
        (dm2Tail_of h userExt B (dm3Tail_of h userExt B ht3))))

/-- Named hypothesis: the `ZlibInv` bridge, with the strengthened precondition. -/
structure DeflateSafeOblW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop extends DeflateSafeObl prog gEnv m0 os0 userWrite where
  extra : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    DMExtra prog gEnv m0 m args

/-- The `deflate_safe` field; remaining: `DM3Tail'`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht3 : DM3Tail' h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  (deflateSpecW_of_tail3 h userExt B ht3).to_contractSafe_inv rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflate rfl
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hi hc hw => ⟨hobl.preImp v owned m os args hi hc hw, hobl.extra v owned m os args hi hc hw⟩)
    (fun v owned m os args ret m' os' hi hc hw hpo => hobl.postImp v owned m os args ret m' os' hi hc hw hpo)

/-- `deflate` against `DeflatePreW`; remaining: `DMLeadRet`, `DMLeadRank`, `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hret : DMLeadRet h userExt B)
    (hrank : DMLeadRank h userExt B) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0) :=
  deflateSpecW_of_tail3 h userExt B
    (dm3Tail'_of_rebase h userExt B
      (dm3Tail'_of h userExt B (dmLeadThen_of h userExt B hret) (dmLeadElse_of h userExt B hrank) ht4))

/-- The `deflate_safe` field; remaining: `DMLeadRet`, `DMLeadRank`, `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hret : DMLeadRet h userExt B) (hrank : DMLeadRank h userExt B) (ht4 : DM4Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail3 h B
    (dm3Tail'_of_rebase h userExt B
      (dm3Tail'_of h userExt B (dmLeadThen_of h userExt B hret) (dmLeadElse_of h userExt B hrank) ht4)) hobl

end Zlib.Proof
