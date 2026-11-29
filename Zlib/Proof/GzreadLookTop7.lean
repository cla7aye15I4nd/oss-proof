import Zlib.Proof.GzreadLookTop6
import Zlib.Proof.GzreadLookInitFailC

/-! # `gz_look`: narrowed top-level spec with the `inflateInit2` failure block reduced to its memory
facts and the `gz_error` call (`Zlib.Proof.GzreadLookTop7`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Program point after a failed `inflateInit2_`: the buffers are still in `state->in`/`out`, both
`free`s are allowed, the `gz_state` cell survives them, and after `state->size = 0` the `gz_error`
obligation holds. -/
def GzLookInitFailObl (prog : Prog) (c2 : CallContract) (K : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∃ vals vi vo, StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "out" = some vo ∧
    (vi = .null ∨ ∃ b, vi = .ptr b 0) ∧ (vo = .null ∨ ∃ b, vo = .ptr b 0) ∧
    C99.Proof.VCGen.FreePre m os [vo] ∧
    (∀ rv m1 os1, FreePost m os [vo] rv m1 os1 →
      ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧ vals1 "in" = some vi ∧
        C99.Proof.VCGen.FreePre m1 os1 [vi]) ∧
    (∀ rv1 m1 os1 rv2 m2 os2, FreePost m os [vo] rv1 m1 os1 → FreePost m1 os1 [vi] rv2 m2 os2 →
      ∃ vals2, StructAt prog.tags m2 gz 0 gzStateSchema true vals2 ∧
        ∀ m3, StructAt prog.tags m3 gz 0 gzStateSchema true (vals2.set "size" (.int .u32 (BitVec.ofInt 32 0))) →
          MemMutRange m2 m3 gz 40 44 → GzLookOomObl c2 (gzLookBlkK K) m3 os2 gz)

def GzLookInitObl7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (c2 : CallContract)
    (k : ContPost) (J : SymState → Prop) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64)
        (r : BitVec 32) m' os', GzrInflateInit2PostW prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
          (gzLookInit2Args prog gz vb) (.int .i32 r) m' os' →
        (r.toInt ≠ 0 → GzLookInitFailObl prog c2 (gzLookBlkK { gzLoadKBlk k 1 with normal := J }) m' os' gz) ∧
        (r.toInt = 0 → (gzLookBlkK { gzLoadKBlk k 1 with normal := J }).normal
          { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
              ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' })

theorem gzLookInitObl6_of7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cf c2 : CallContract} {k : ContPost} {J : SymState → Prop}
    {m : Mem} {os : OSState} {gz : BlockId}
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false)
    (hpref : ∀ m' os' args, os' = os → C99.Proof.VCGen.FreePre m' os' args → cf.pre m' os' args) (hpostf : cf.post = FreePost)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (O : GzLookInitObl7 prog gEnv m0 os0 c2 k J m os gz) :
    GzLookInitObl6 prog gEnv m0 os0 strict contracts k J m os gz := by
  intro wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo
  obtain ⟨OF, ON⟩ := O wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo
  have hos' : os' = os := hpo.1.1.1.trans hA.1
  refine ⟨fun hr => ?_, ON⟩
  obtain ⟨vals, vi, vo, hsat, hvo, hsi, hso, hfo, HS1, HS2⟩ := OF hr
  exact gzLook_initFail_C h hcf hsymf hretf hptf hvaf hpostf hc2 hsym2 hret2 hpt2 hva2 hsat hvo hsi hso
    (hpref _ _ _ hos' hfo)
    (fun rv m1 os1 hp1 => let ⟨v1, a, b, c⟩ := HS1 rv m1 os1 hp1; ⟨v1, a, b, hpref _ _ _ (hp1.2.1.trans hos') c⟩) HS2

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl7`
(after `inflateInit2_`: failure memory facts plus `gz_error`; success continuation) and `GzLookMainObl`. -/
noncomputable def gzLookSpecTop7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl7 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl7 prog gEnv m0 os0 (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract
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
  gzLookSpecTop6 h userExt hi I2
    (fun m os gw hp hs0 => gzLookInitObl6_of7 h rfl rfl rfl rfl rfl (fun _ _ _ _ hf => hf) rfl rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq (IS m os gw hp hs0))
    (fun m os gw hp hb hs0 => gzLookInitObl6_of7 h rfl rfl rfl rfl rfl
      (fun _ _ _ he hf => ⟨by rw [he]; exact hb, hf⟩) rfl rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq (IT m os gw hp hb hs0))
    OS OT

end Zlib.Proof
