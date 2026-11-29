import Zlib.Proof.GzreadLookTop13
import Zlib.Proof.GzreadLookInitFailW

/-! # `gz_look`: the failed-`inflateInit2` branch closed from `GzrInflateInit2PostW`
(`Zlib.Proof.GzreadLookTop14`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- Remaining `size = 0` obligation: after a successful `inflateInit2_`. -/
def GzrLookInitObl9 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) :
    Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64)
        (r : BitVec 32) m' os', GzrInflateInit2PostW prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
          (gzLookInit2Args prog gz vb) (.int .i32 r) m' os' →
        r.toInt = 0 → GzLookInitOkObl prog gEnv m0 os0 m os m' os' gz

theorem gzr_lookInitObl8_of9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {c2 : CallContract} {m : Mem} {os : OSState} {gw : GzWitness}
    (hpre2 : ∀ m' os' args, os' = os → GzErrorCorePre prog gEnv m0 os0 m' os' args → c2.pre m' os' args)
    (hpost2 : ∀ m' os' args rv m'' os'', c2.post m' os' args rv m'' os'' →
      GzErrorCorePost prog gEnv m0 os0 m' os' args rv m'' os'')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (O : GzrLookInitObl9 prog gEnv m0 os0 m os gw.gzBid) :
    GzLookInitObl8 prog gEnv m0 os0 c2
      (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid :=
  fun wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo =>
    ⟨fun hr => gzr_initFailObl_of_W h hpre2 hpost2 rfl hp hs0 hA hS hpo hr,
      O wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzrLookInitObl9`
(successful `inflateInit2_`) and `GzLookMainObl6`. -/
noncomputable def gzrLookSpecTop14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl9 prog gEnv m0 os0 m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl6 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl6 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzLookSpecTop13 h userExt hi I2
    (fun m os gw hp hs0 => gzr_lookInitObl8_of9 h
      (fun _ _ _ _ hp' => by show (gz_errorCoreSpec h userExt).spec.pre _ _ _; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp')
      (fun _ _ _ _ _ _ hpo => (gz_errorCoreSpec h userExt).post_eq ▸ hpo) hp hs0 (IS m os gw hp hs0))
    (fun m os gw hp hb hs0 => gzr_lookInitObl8_of9 h
      (fun _ _ _ he hp' => ⟨by rw [he]; exact hb,
        by show (gz_errorCoreSpec h userExt).spec.pre _ _ _; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp'⟩)
      (fun _ _ _ _ _ _ hpo => (gz_errorCoreSpec h userExt).post_eq ▸ hpo) hp hs0 (IS m os gw hp hs0))
    OS OT

end Zlib.Proof
