import Zlib.Proof.GzreadLookTop11

/-! # `gz_look`: `inflateReset` precondition discharged after the main `gz_avail`
(`Zlib.Proof.GzreadLookTop12`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLook_resetPre_afterAvail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {os os' : OSState} {gz : BlockId} {rv : Val} {sz : Nat}
    (hpo : FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] rv m' os')
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0) :
    InflateResetPre prog gEnv m0 os0 m' os' [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] := by
  obtain ⟨gw, r, gw', hargs, _, _, _, _, _, _, hGS, _, _, _, _, _, _, hstep⟩ := hpo.1.1
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  obtain ⟨L, _, hgz, _, inv, mode, fresh, _⟩ := hstep
  have hsz' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz ⊢; rw [hGS "size" (by simp)]; exact hsz
  have H := gzLook_resetPre h L inv fresh hsz' (Nat.pos_of_ne_zero hs0) mode
  rw [hgz] at H
  exact H

/-- Post part of `GzLookResetObl`. -/
def GzLookResetPost (prog : Prog) (contracts : ContractEnv) (K : ContPost) (mm : Mem) (osm : OSState) (gz : BlockId) :
    Prop :=
  ∀ c, contracts "inflateReset" = some c →
    ∀ rv m1 os1, c.post mm osm [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))] rv m1 os1 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
        ∀ m4 vals4, StructAt prog.tags m4 gz 0 gzStateSchema true vals4 →
          vals4 = ((vals1.set "how" (.int .i32 (BitVec.ofInt 32 2))).set "junk" (.int .i32 (BitVec.ofInt 32 0))).set
            "direct" (.int .i32 (BitVec.ofInt 32 0)) →
          MemMutRange m1 m4 gz 64 76 →
          K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m4 os1

def GzLookHNObl2 (prog : Prog) (contracts : ContractEnv) (K : ContPost) (mm : Mem) (osm : OSState) (gz : BlockId) :
    Prop :=
  ∃ (a : Nat) (ib : BlockId) (io : Int64) (blk : Block) (bs : Fin 4 → BitVec 8),
    readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
    readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io) ∧
    mm.blocks ib = some blk ∧
    (3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
      ∀ j : Fin 4, Sem.readVal prog.tags mm ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
        some (.int .u8 (bs j))) ∧
    (gzLookMagicCond a bs → GzLookResetPost prog contracts K mm osm gz) ∧
    (¬ gzLookMagicCond a bs → GzLookCopyObl prog contracts K mm osm gz)

def GzLookMainObl5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  (∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzLookHNObl2 prog contracts (gzLoadKBlk k 1) m' os' gz) ∧
  (∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      GzLookDJTailPost prog contracts k.onReturn m' os' gz) ∧
  (∀ j a, readIntField? prog.tags m (.ptr gz 0) "gz_state" "junk" = some j →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → (j ≠ 0 ∨ a ≠ 0) →
      GzLookDJTailPost prog contracts k.onReturn m os gz)

theorem gzLookMainObl4_of5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hR : ∀ c, contracts "inflateReset" = some c → ∀ m' os' args,
      (os.readBudget.isSome = true → os'.readBudget.isSome = true) →
      InflateResetPre prog gEnv m0 os0 m' os' args → c.pre m' os' args)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (O : GzLookMainObl5 prog gEnv m0 os0 contracts k m os gz) :
    GzLookMainObl4 prog gEnv m0 os0 contracts k m os gz := by
  have hbud : ∀ {rv m' os'}, FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] rv m' os' →
      os.readBudget.isSome = true → os'.readBudget.isSome = true := fun hpo =>
    let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb2, _⟩ := hpo.1.1; hb2
  refine ⟨fun r m' os' hpo hr a0 ha a00 => ?_, fun r m' os' a' hpo hr ha ha0 c hc =>
    ⟨hR c hc _ _ _ (hbud hpo) (gzLook_resetPre_afterAvail h hpo hsz hs0), O.2.1 r m' os' a' hpo hr ha ha0 c hc⟩,
    O.2.2⟩
  obtain ⟨a, ib, io, blk, bs, x1, x2, x3, x4, x5, x6, x7⟩ := O.1 r m' os' hpo hr a0 ha a00
  exact ⟨a, ib, io, blk, bs, x1, x2, x3, x4, x5, fun hm c hc =>
    ⟨hR c hc _ _ _ (hbud hpo) (gzLook_resetPre_afterAvail h hpo hsz hs0), x6 hm c hc⟩, x7⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl8` and
`GzLookMainObl5` (post-`gz_avail` next_in bytes, `inflateReset` posts, raw-copy branch). -/
noncomputable def gzLookSpecTop12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl8 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl8 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl5 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl5 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzLookSpecTop11 h userExt hi I2 IS IT
    (fun m os gw hp sz hsz hs0 => gzLookMainObl4_of5 h
      (fun c hc _ _ args _ hpre => by
        cases hc; show hi.inflateReset.spec.pre _ _ _; rw [hi.inflateReset.pre_eq]; exact hpre)
      hsz hs0 (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzLookMainObl4_of5 h
      (fun c hc _ _ args hbb hpre => by
        cases hc; exact ⟨hbb hb, by show hi.inflateReset.spec.pre _ _ _; rw [hi.inflateReset.pre_eq]; exact hpre⟩)
      hsz hs0 (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof
