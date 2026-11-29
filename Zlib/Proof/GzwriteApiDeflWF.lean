import Zlib.Proof.GzwriteApiTop7

/-! # `GzwFinHyp`'s clause from the frozen `deflate` post (`Zlib.Proof.GzwriteApiDeflWF`)

`gzwa_fin_of_postWF`: the conclusion of `GzwFinHyp` for a call whose post is the frozen `DeflatePostWF`
(projection of `DeflateNotFinishState`).  `GzwFinHyp` / `GzwLFOHyp` themselves quantify over every `DeflatePostW`
post, so they become projections only once the lower layer takes `D` against `DeflatePostWF`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Proof

theorem gzwa_fin_of_postWF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hpo : DeflatePostWF prog gEnv m0 os0 m os args rv m' os') :
    ∀ sb soff (flush r : BitVec 32) dw, args = [.ptr sb soff, .int .i32 flush] → rv = .int .i32 r →
      r ≠ BitVec.ofInt 32 (-2) → flush.toInt ≠ 4 → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 := by
  intro sb soff flush r dw ha hr hne hfl hd
  refine hpo.2.1.2.1 sb soff flush r dw ha hr (fun h2 => hne ?_) hfl hd
  exact BitVec.eq_of_toInt_eq (h2.trans (by decide))

end Zlib.Proof.GzwriteApi
