import Zlib.Proof.Gzread.Look.Magic
import Zlib.Proof.Gzread.Look.Top.Top17

/-! # `gz_look`: magic branch discharged; the main obligation narrows to the raw-copy branch
`GzrLookMainObl9` (`Zlib.Proof.GzreadLookTop18`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining main obligation: the raw-copy branch (no gzip magic) after a successful `gz_avail`. -/
def GzrLookMainObl9 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
    ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
    ∀ (ib : BlockId) (io : Int64) (blk : Block) (bs : Fin 4 → BitVec 8),
    readField? prog.tags m' (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io) → m'.blocks ib = some blk →
    (3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
      ∀ j : Fin 4, Sem.readVal prog.tags m' ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
        some (.int .u8 (bs j))) →
    ¬ gzLookMagicCond a bs → GzLookCopyObl prog contracts (gzLoadKBlk k 1) m' os' gz

theorem gzr_lookMainObl8_of9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hc : ∀ c, contracts "inflateReset" = some c → ∀ mm oss args rv m1 os1, c.post mm oss args rv m1 os1 →
      FrozenInflateResetPost prog gEnv m0 os0 mm oss args rv m1 os1)
    (hk : ∀ rv m4 os4, GzrLookAt prog gEnv m0 os0 m os [.ptr gz 0] rv m4 os4 → k.onReturn rv m4 os4)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (O : GzrLookMainObl9 prog gEnv m0 os0 contracts k m os gz) :
    GzrLookMainObl8 prog gEnv m0 os0 contracts k m os gz := by
  intro r m' os' hpo hr a' ha' ha0 ib io blk bs hni hb hby
  refine ⟨fun hmag => ?_, O r m' os' hpo hr a' ha' ha0 ib io blk bs hni hb hby⟩
  have hpo0 := hpo
  obtain ⟨gw, r1, gw', hargs, _, _, ⟨_, _, _, _, _, hf1, _, _, _, _, _, _, hstep⟩, _⟩ := hpo.2.2
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  have hsz' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz := by
    have e := hf1 "size" (by simp); rw [hbid'] at e ⊢; exact readNatField?_of_field_eq e hsz
  have H := gzr_lookResetPost_of_reset (K := gzLoadKBlk k 1)
    (fun c hc0 args rv m1 os1 hp => hc c hc0 _ _ args rv m1 os1 hp)
    (fun ret m4 os4 L => hk _ _ _ (gzr_lookAt_avail_then hsz (Nat.pos_of_ne_zero hs0) hpo0 hr ha'
      (by rw [← hbid']; exact L)))
    (gzr_stepPre_of_post hstep) hsz' (Nat.pos_of_ne_zero hs0)
  rw [hbid'] at H
  exact H

/-- `gz_look` against the pre-tied post; remaining: the size-0 init join and the raw-copy branch. -/
noncomputable def gzrLookSpecTop18 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzrLookMainObl9 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzrLookMainObl9 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzrLookSpecTop17 h userExt hi I2 IS
    (fun m os gw hp sz hsz hs0 => gzr_lookMainObl8_of9
      (fun c hc mm oss args rv m1 os1 hpo => by
        cases hc; change hi.inflateReset.spec.post mm oss args rv m1 os1 at hpo
        rw [hi.inflateReset.post_eq] at hpo; exact hpo)
      (fun _ _ _ hx => hx) hsz hs0 (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzr_lookMainObl8_of9
      (fun c hc mm oss args rv m1 os1 hpo => by
        cases hc; change hi.inflateReset.spec.post mm oss args rv m1 os1 at hpo
        rw [hi.inflateReset.post_eq] at hpo; exact hpo)
      (fun _ _ _ hx => hx) hsz hs0 (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof.Gzread
