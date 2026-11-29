import Zlib.Proof.DeflateApiParams28

/-!
# `deflateParams`: top theorem (`Zlib.Proof.DeflateApiParams29`)

`deflateParams_safe_closed`: the bundle field `FrozenDeflateExportSpecs.deflateParams_safe`; remaining hypotheses:
the `deflate` spec parameter `fd`, `DapExtra` (P1), `DapSymHyp` (P2) and the `ensures`/`ZlibInv` half of the bridge
`DapPostImp` (P9: not provable from the current contract, see `DeflateApiParams1`).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- Named hypothesis: the `ensures` + `ZlibInv` half of the bridge (`DapSafeObl.postImp`). -/
def DapPostImp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) : Prop :=
  ∀ v owned m os args ret m' os',
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflateParams_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflateParams_contract.paramTys false args →
    FrozenDeflateParamsPost prog gEnv m0 os0 m os args ret m' os' →
    ∃ cv,
      (if deflateTU_fn_deflateParams.retTy.isVoid = true then cv = .void
        else Sem.castVal m' deflateTU_fn_deflateParams.retTy ret = some cv) ∧
      ∃ mr mb alloced freed owned' v',
        OSLocalEffect m m' os os' mr mb alloced freed ∧
        (∀ b, (m.blocks b).isSome = true →
          (TouchesBlock mr b ∨ mb b ∨ freed b) →
          owned b ∨ owned' b ∨ deflateParams_contract.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnedFresh m owned owned' ∧
        deflateParams_contract.post prog.tags owned v m args cv m' v' ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os'

/-- The `deflateParams_safe` field of `FrozenDeflateExportSpecs`. -/
theorem deflateParams_safe_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (X : DapExtra prog gEnv m0 os0) (hSym : DapSymHyp prog gEnv m0 os0)
    (hpost : DapPostImp prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  deflateParams_safe_of_obl h fd X hSym ⟨dap_preImp, hpost⟩

end Zlib.Proof.DeflateApiParams
