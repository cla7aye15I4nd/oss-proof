import Zlib.Proof.GzreadLookOomPost

/-! # `gz_look`: narrowed top-level spec with the allocation-failure path closed (`Zlib.Proof.GzreadLookTop5`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining `size = 0` obligation: the `inflateInit2` call after the buffers and `strm` fields are set. -/
def GzLookInitObl4 (prog : Prog) (gEnv : Env) (strict : Bool) (contracts : ContractEnv)
    (ci : CallContract) (k : ContPost) (J : SymState → Prop) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals FieldVals.empty) →
      GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      GzLookInit2Obl prog gEnv strict contracts ci (gzLookBlkK { gzLoadKBlk k 1 with normal := J }) m5 os4 gz

theorem gzLookInitObl3_of4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {ci : CallContract} {J : SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (O : GzLookInitObl4 prog gEnv strict contracts ci
      (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) J m os gw.gzBid) :
    GzLookInitObl3 prog gEnv m0 os0 strict contracts ci
      (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) J m os gw.gzBid := by
  intro wantN hw
  refine ⟨fun rv1 rv2 m4 os4 hA _ rv1' m1 os1 rv2' m2 os2 hp1 hp2 hsz sb hle base rv m'' os'' hpo => ?_, O wantN hw⟩
  have hp0 := hp
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  have hgz : (m.blocks gw.gzBid).isSome = true := by rw [hargs]; simp [hgzb]
  exact frozenGzLookPost_oom h hp0 hs0 (gzLook_afterFree hgz hA hp1 hp2) hsz sb hle base hpo

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl4`
(the `inflateInit2` call) and `GzLookMainObl`. -/
noncomputable def gzLookSpecTop5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl4 prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
        I2.spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl4 prog gEnv true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        I2.spec.toSafeSpec.toTermSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl prog gEnv m0 os0 false (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl prog gEnv m0 os0 true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzLookSpecTop4 h userExt hi I2
    (fun m os gw hp hs0 => gzLookInitObl3_of4 h hp hs0 (IS m os gw hp hs0))
    (fun m os gw hp hb hs0 => gzLookInitObl3_of4 h hp hs0 (IT m os gw hp hb hs0))
    OS OT

end Zlib.Proof
