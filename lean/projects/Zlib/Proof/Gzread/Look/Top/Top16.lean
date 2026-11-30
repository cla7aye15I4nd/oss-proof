import Zlib.Proof.Gzread.Look.ResetTail
import Zlib.Proof.Gzread.Look.Top.Top15

/-! # `gz_look`: the junk/avail-in `inflateReset` tail discharged; the main obligation narrows to
`GzrLookMainObl7` (`Zlib.Proof.GzreadLookTop16`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The first two clauses of `GzLookMainObl6` (after a successful `gz_avail`: header-byte branch and
`inflateReset` tail from the post-avail state). -/
def GzrLookMainObl7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  (∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzLookBranchObl prog contracts (gzLoadKBlk k 1) m' os' gz a) ∧
  (∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      GzLookDJTailPost prog contracts k.onReturn m' os' gz)

theorem gzr_lookMainObl6_of7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hc : ∀ c, contracts "inflateReset" = some c → ∀ args rv m1 os1, c.post m os args rv m1 os1 →
      FrozenInflateResetPost prog gEnv m0 os0 m os args rv m1 os1)
    (hk : ∀ rv m4 os4, GzrLookAt prog gEnv m0 os0 m os [.ptr gz 0] rv m4 os4 → k.onReturn rv m4 os4)
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (O : GzrLookMainObl7 prog gEnv m0 os0 contracts k m os gz) :
    GzLookMainObl6 prog gEnv m0 os0 contracts k m os gz := by
  refine ⟨O.1, O.2, fun _ _ _ _ _ => ?_⟩
  obtain ⟨gwL, hargsL, hstepL, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  subst hargsL
  exact gzr_lookDJTail_of_reset hc hk hstepL hsz (Nat.pos_of_ne_zero hs0)

/-- `gz_look` against the pre-tied post, the `inflateReset` tail discharged. -/
noncomputable def gzrLookSpecTop16 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzrLookMainObl7 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzrLookMainObl7 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzrLookSpecTop15 h userExt hi I2 IS
    (fun m os gw hp sz hsz hs0 => gzr_lookMainObl6_of7
      (fun c hc args rv m1 os1 hpo => by
        cases hc; change hi.inflateReset.spec.post m os args rv m1 os1 at hpo
        rw [hi.inflateReset.post_eq] at hpo; exact hpo)
      (fun _ _ _ hx => hx) hp hsz hs0 (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzr_lookMainObl6_of7
      (fun c hc args rv m1 os1 hpo => by
        cases hc; change hi.inflateReset.spec.post m os args rv m1 os1 at hpo
        rw [hi.inflateReset.post_eq] at hpo; exact hpo)
      (fun _ _ _ hx => hx) hp hsz hs0 (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof.Gzread
