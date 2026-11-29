import Zlib.Proof.GzreadLookTop2
import Zlib.Proof.GzreadLookAllocFailC

/-! # `gz_look`: narrowed top-level spec, allocation failure reduced to the `gz_error` call
(`Zlib.Proof.GzreadLookTop3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `size = 0` obligations with the allocation-failure branch reduced to `gz_error`'s pre/post. -/
def GzLookInitObl2 (prog : Prog) (gEnv : Env) (strict : Bool) (contracts : ContractEnv) (ci c2 : CallContract)
    (k : ContPost) (J : SymState → Prop) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    (∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → (rv1 = .null ∨ rv2 = .null) →
      ∀ rv1' m1 os1 rv2' m2 os2, FreePost m4 os4 [rv2] rv1' m1 os1 → FreePost m1 os1 [rv1] rv2' m2 os2 →
        GzLookOomObl c2 k m2 os2 gz) ∧
    (∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals FieldVals.empty) →
      GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      GzLookInit2Obl prog gEnv strict contracts ci (gzLookBlkK { gzLoadKBlk k 1 with normal := J }) m5 os4 gz)

theorem gzLookInitObl_of2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cf ci c2 : CallContract} {k : ContPost} {J : SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false)
    (hpref : ∀ m' os' args, os' = os → C99.Proof.VCGen.FreePre m' os' args → cf.pre m' os' args) (hpostf : cf.post = FreePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (O : GzLookInitObl2 prog gEnv strict contracts ci c2 k J m os gw.gzBid) :
    GzLookInitObl prog gEnv strict contracts ci k J m os gw.gzBid := by
  intro wantN hw
  obtain ⟨O1, O2⟩ := O wantN hw
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  have hgz : (m.blocks gw.gzBid).isSome = true := by rw [hargs]; simp [hgzb]
  exact ⟨fun rv1 rv2 m4 os4 hA hn => gzLook_allocFail_C h hcf hsymf hretf hptf hvaf hpref hpostf hc2 hsym2 hret2
    hpt2 hva2 hgz hA (O1 rv1 rv2 m4 os4 hA hn), O2⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl2`
(`gz_error` pre/post on allocation failure; the `inflateInit2` call) and `GzLookMainObl`. -/
noncomputable def gzLookSpecTop3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl2 prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts I2.spec.toSafeSpec.toCallContract
        (gz_errorCoreSpec h userExt).spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl2 prog gEnv true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        I2.spec.toSafeSpec.toTermSpec.toCallContract
        (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract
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
  gzLookSpecTop2 h userExt hi I2
    (fun m os gw hp hs0 => gzLookInitObl_of2 h rfl rfl rfl rfl rfl (fun _ _ _ _ hf => hf) rfl rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq hp (IS m os gw hp hs0))
    (fun m os gw hp hb hs0 => gzLookInitObl_of2 h rfl rfl rfl rfl rfl
      (fun _ _ _ he hf => ⟨by rw [he]; exact hb, hf⟩) rfl rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq hp (IT m os gw hp hb hs0))
    OS OT

end Zlib.Proof
