import Zlib.Proof.Deflate.Main.SafeW
import Zlib.Proof.Deflate.Main.DBRet
import Zlib.Proof.Deflate.Main.Trl.Done
import Zlib.Proof.Deflate.Main.Init.BF
import Zlib.Proof.Deflate.Main.PreImp
import Zlib.Proof.Deflate.Main.DBRetT
import Zlib.Proof.Deflate.Main.DBFin
import Zlib.Proof.Deflate.Main.HdrPre2

/-!
# `deflate()` — top-level theorems, round 9 (`Zlib.Proof.DeflateMainSafeW2`)

`tail28`: `DMTrailer` discharged by the second agent's `dmTrailer_proved`; `DMDBRet` narrowed to `DMDBRetMeas`
(the emit-tuple clause of the post and the consumer clauses `DeflateXCL` at the `need_more` / `finish_started`
return; everything else of that return is proved by `dmDBRet_of`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain Zlib.Proof.DeflateMainTrl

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
          False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnershipStep m m' owned owned' ∧
        deflate_contract.post prog.tags owned v m args cv m' v' ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
        (deflate_contract.fnName ∈ streamMultiOps →
          (∀ r ∈ mr, (∃ sb soff, args[0]? = some (.ptr sb soff) ∧ 0 ≤ soff.toInt ∧
              r.1 = sb ∧ r.2.1 = soff.toInt.toNat ∧ r.2.2 = soff.toInt.toNat + 112) ∨
            owned r.1 ∨ owned' r.1) ∧
          (∀ b, mb b → owned b ∨ owned' b) ∧
          (∀ b, freed b → owned b))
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

end Zlib.Proof
