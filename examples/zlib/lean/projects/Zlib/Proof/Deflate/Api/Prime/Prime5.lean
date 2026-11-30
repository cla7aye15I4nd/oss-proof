import Zlib.Proof.Deflate.Api.Prime.Prime4

/-!
# `deflatePrime`: `ContractSafe` from the two remaining body segments (`Zlib.Proof.DeflateApiPrime5`)

`deflatePrime_safe_of_segs` assembles the proved prologue (`DeflateApiPrime1`), the rest split
(`DeflateApiPrime2`), the `need` check (`DeflateApiPrime3`) and the loop (`DeflateApiPrime4`).
Remaining hypotheses:
* `PrimeCopySeg` (segment (b)) for some annotation of the `pending_out` copy block;
* `PrimeBodySeg` (segments (a)/(d) inside the loop body), for which `primeBits_coreTail`
  (`DeflateApiPrimeBits`) and `primeFlush_pre` / `primeFlush_post` (`DeflateApiPrimeFlush`) are the
  invariant and call lemmas.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

def prCopyC : CStmt := match prRestC with | a :: _ => a | _ => .nop

theorem deflatePrime_safe_of_segs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hcopy : ∃ annA : AnnStmt, annA.erase = prCopyC ∧ PrimeCopySeg h userExt annA)
    (hbody : PrimeBodySeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract := by
  obtain ⟨annA, hea, hc⟩ := hcopy
  refine deflatePrime_safe_of' h ⟨annA, prNeedAnn, prIfAnn :: prLoopAnn prog gEnv m0 os0 :: [prRetAnn], ?_, hc,
    primeTailSeg_of h userExt _ _ (primeLoopSeg_of h userExt hbody)⟩
  rw [AnnStmt.eraseList_cons, hea]
  rfl

end Zlib.Proof.DeflateApi
