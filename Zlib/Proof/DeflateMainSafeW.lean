import Zlib.Proof.DeflateMainTop
import Zlib.Proof.DeflateMainDispBody
import Zlib.Proof.DeflateMainInitRet
import Zlib.Proof.DeflateMainDBPre

/-!
# `deflate()` — `DeflateSafeOblW.extra` from the frozen precondition (`Zlib.Proof.DeflateMainSafeW`)

Newest top-level theorems: `deflateSpecW_of_tail27` / `deflate_safe_of_tail27` (this file). Remaining named
hypotheses: `DMInitExitsB` (`DeflateMainInitRet`: INIT_STATE return and fall-through, only in the case that the
leading block flushed), `DMGzStates`, `DMTrailer` (second agent), `DMDBCall` (block-function call), `DMDBRet` (need_more /
finish_started return), `DMDBDone` (block_done then-block), `DMDBFinDone` (finish_done → `DMTrlPre`)
(`DeflateMainDispBody`), `DeflateSafeOblW2` (`preImp`,
`postImp`, `lfRange`, `m11`).

The slack and `pending_out` parts of `DMExtraRest` follow from `DeflatePre` (its `DeflateRestSlack` conjunct) and
`DeflateStateInv`; only the `last_flush` range and the local M11 clause stay as obligations.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Narrowed `ZlibInv` bridge: `preImp`, `postImp`, the `last_flush` range, and M11. -/
structure DeflateSafeOblW2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop extends DeflateSafeObl prog gEnv m0 os0 userWrite where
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

theorem DeflateSafeOblW2.toW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (o : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) : DeflateSafeOblW prog gEnv m0 os0 userWrite where
  preImp := o.preImp
  postImp := o.postImp
  extra := fun v owned m os args hi hc hw => by
    have hpre := o.preImp v owned m os args hi hc hw
    refine ⟨fun sb soff flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      o.lfRange v owned m os args hi hc hw, fun sb soff flush dw ha hinv hp => ?_,
      o.m11 v owned m os args hi hc hw⟩
    · subst ha
      have := dm_pre_slack hpre hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
      exact ⟨this.1, by have := this.2.1; omega, this.2.2.1, this.2.2.2⟩
    · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
        _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
      have epo : pOut = 0 := k9 epd
      subst epo; simpa using r4

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail18`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail19 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail18 h B hx hgz hdb htrl hobl.toW

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExits`, `DMGzStates`, `DMDBCall`, `DMDBIfs`,
`DMTrailer`. -/
noncomputable def deflateSpecW_of_tail20 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExits prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B) (hi : DMDBIfs h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail18 h userExt B hx hgz (dmDispBody_of h userExt B hc hi) htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail20`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail20 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B)
    (hi : DMDBIfs h userExt B) (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail19 h B hx hgz (dmDispBody_of h userExt B hc hi) htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExits`, `DMGzStates`, `DMDBCall`,
`DMDBIf23`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail21 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExits prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B) (h23 : DMDBIf23 h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail20 h userExt B hx hgz hc (dmDBIfs_of h userExt B h23) htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail21`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail21 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B)
    (h23 : DMDBIf23 h userExt B) (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail20 h B hx hgz hc (dmDBIfs_of h userExt B h23) htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExits`, `DMGzStates`, `DMDBCall`, `DMDBRet`,
`DMDBIf3`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail22 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExits prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B) (hr : DMDBRet B) (h3 : DMDBIf3 h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail21 h userExt B hx hgz hc (dmDBIf23_of h userExt B hr h3) htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail22`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail22 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B)
    (hr : DMDBRet B) (h3 : DMDBIf3 h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail21 h B hx hgz hc (dmDBIf23_of h userExt B hr h3) htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExits`, `DMGzStates`, `DMDBCall`, `DMDBRet`,
`DMDBDone`, `DMDBFinDone`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail23 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExits prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B) (hr : DMDBRet B) (hd : DMDBDone h userExt B)
    (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail22 h userExt B hx hgz hc hr (dmDBIf3_of h userExt B hd hf) htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail23`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail23 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B)
    (hr : DMDBRet B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail22 h B hx hgz hc hr (dmDBIf3_of h userExt B hd hf) htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExits2`, `DMGzStates`, `DMDBCall`,
`DMDBRet`, `DMDBDone`, `DMDBFinDone`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail24 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExits2 prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B) (hr : DMDBRet B) (hd : DMDBDone h userExt B)
    (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail23 h userExt B (dmInitExits_of h hx) hgz hc hr hd hf htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail24`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail24 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits2 prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B)
    (hr : DMDBRet B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail23 h B (dmInitExits_of h hx) hgz hc hr hd hf htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExitsB`, `DMGzStates`, `DMDBCall`,
`DMDBRet`, `DMDBDone`, `DMDBFinDone`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail25 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExitsB prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B) (hr : DMDBRet B) (hd : DMDBDone h userExt B)
    (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail24 h userExt B (dmInitExits2_of h hx) hgz hc hr hd hf htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail25`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail25 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExitsB prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hc : DMDBCall h userExt B)
    (hr : DMDBRet B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail24 h B (dmInitExits2_of h hx) hgz hc hr hd hf htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExitsB`, `DMGzStates`, `DMDBPre`,
`DMDBRet`, `DMDBDone`, `DMDBFinDone`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail26 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExitsB prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hp : DMDBPre B) (hr : DMDBRet B) (hd : DMDBDone h userExt B)
    (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail25 h userExt B hx hgz (dmDBCall_of h userExt B hp) hr hd hf htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail26`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail26 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExitsB prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hp : DMDBPre B)
    (hr : DMDBRet B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail25 h B hx hgz (dmDBCall_of h userExt B hp) hr hd hf htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExitsB`, `DMGzStates`, `DMDBGapC6`,
`DMDBGapC8`, `DMDBRet`, `DMDBDone`, `DMDBFinDone`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail27 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExitsB prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0)
    (hr : DMDBRet B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail26 h userExt B hx hgz (dmDBPre_of h B g6 g8) hr hd hf htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail27`, plus `DeflateSafeOblW2`. -/
theorem deflate_safe_of_tail27 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExitsB prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (g6 : DMDBGapC6 prog gEnv m0 os0)
    (g8 : DMDBGapC8 prog gEnv m0 os0) (hr : DMDBRet B) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B)
    (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW2 prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail26 h B hx hgz (dmDBPre_of h B g6 g8) hr hd hf htrl hobl

end Zlib.Proof
