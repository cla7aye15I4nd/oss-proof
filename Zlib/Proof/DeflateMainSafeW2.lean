import Zlib.Proof.DeflateMainSafeW
import Zlib.Proof.DeflateMainDBRet
import Zlib.Proof.DeflateMainTrlDone
import Zlib.Proof.DeflateMainInitBF
import Zlib.Proof.DeflateMainPreImp

/-!
# `deflate()` — top-level theorems, round 9 (`Zlib.Proof.DeflateMainSafeW2`)

`tail28`: `DMTrailer` discharged by the second agent's `dmTrailer_proved`; `DMDBRet` narrowed to `DMDBRetMeas`
(the emit-tuple clause of the post and the consumer clauses `DeflateXCL` at the `need_more` / `finish_started`
return; everything else of that return is proved by `dmDBRet_of`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain Zlib.Proof.DeflateMainTrl

noncomputable def deflateSpecW_of_tail28 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExitsB prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0)
    (hm : DMDBRetMeas B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail27 h userExt B hx hgz g6 g8 (dmDBRet_of h B hm) hd hf (dmTrailer_proved h userExt B)

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail28`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail28 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExitsB prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail27 h B hx hgz g6 g8 (dmDBRet_of h B hm) hd hf (dmTrailer_proved h userExt B) hobl

/-- `tail29`: `DMInitExitsB` proved (`dmInitExitsB_proved`); `DMDBRetMeas` narrowed to `DMDBRetMeas2`. -/
noncomputable def deflateSpecW_of_tail29 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0)
    (hm : DMDBRetMeas2 B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail28 h userExt B (dmInitExitsB_proved h) hgz g6 g8 (dmDBRetMeas_of h B hm) hd hf

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail29`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail29 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas2 B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail28 h B (dmInitExitsB_proved h) hgz g6 g8 (dmDBRetMeas_of h B hm) hd hf hobl

/-- `DeflateSafeOblW2` without `preImp` (proved: `DeflateMain.dm_preImp`): `postImp`, `lfRange`, `m11`. -/
structure DeflateSafeOblW3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop where
  postImp : ∀ v owned m os args ret m' os',
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' →
    ∃ cv,
      (if deflateTU_fn_deflate.retTy.isVoid = true then cv = .void
        else Sem.castVal m' deflateTU_fn_deflate.retTy ret = some cv) ∧
      ∃ mr mb alloced freed owned' v',
        OSLocalEffect m m' os os' mr mb alloced freed ∧
        (∀ b, (m.blocks b).isSome = true →
          (TouchesBlock mr b ∨ mb b ∨ freed b) →
          owned b ∨ owned' b ∨ deflate_contract.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnedFresh m owned owned' ∧
        deflate_contract.post prog.tags owned v m args cv m' v' ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os'
  lfRange : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5
  m11 : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw

theorem DeflateSafeOblW3.toW2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (o : DeflateSafeOblW3 prog gEnv m0 os0 userWrite) :
    DeflateSafeOblW2 prog gEnv m0 os0 userWrite where
  preImp := fun _ _ _ _ _ hi hc _ => dm_preImp h hi hc
  postImp := o.postImp
  lfRange := o.lfRange
  m11 := o.m11

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail29`, plus `DeflateSafeOblW3`. -/
theorem deflate_safe_of_tail30 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hm : DMDBRetMeas2 B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B)
    (hobl : DeflateSafeOblW3 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail29 h B hgz g6 g8 hm hd hf (hobl.toW2 h)

end Zlib.Proof
