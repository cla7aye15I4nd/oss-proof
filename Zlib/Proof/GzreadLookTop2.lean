import Zlib.Proof.GzreadLookInitC
import Zlib.Proof.GzreadLookTop

/-! # `gz_look`, `size = 0` assembled and the narrowed top-level spec (`Zlib.Proof.GzreadLookTop2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `size = 0` obligations, given the entry `want`. -/
def GzLookInitObl (prog : Prog) (gEnv : Env) (strict : Bool) (contracts : ContractEnv) (ci : CallContract)
    (k : ContPost) (J : SymState → Prop) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    (∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → (rv1 = .null ∨ rv2 = .null) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { gzLookBlkK { gzLoadKBlk k 1 with normal := J } with
          normal := gzLookJ1 prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
            (BitVec.ofNat 32 wantN) }
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m4, os := os4 } gzLookAllocFail) ∧
    (∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals FieldVals.empty) →
      GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      GzLookInit2Obl prog gEnv strict contracts ci (gzLookBlkK { gzLoadKBlk k 1 with normal := J }) m5 os4 gz)

theorem gzLook_size0_C {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cm ci : CallContract} {k : ContPost} {m : Mem} {os : OSState}
    {gw : GzWitness}
    (hcm : contracts "malloc" = some cm) (hsymm : cm.sym = "malloc") (hretm : cm.retTy = .ptr .void)
    (hptm : cm.paramTys = [.int .u64]) (hvam : cm.variadic = false)
    (hprem : ∀ m os' n, os' = os → cm.pre m os' [.int .u64 n]) (hpostm : cm.post = MallocPost)
    (hci : contracts "inflateInit2_" = some ci) (hsymi : ci.sym = "inflateInit2_") (hreti : ci.retTy = .int .i32)
    (hpti : ci.paramTys = Zlib.Inflate.inflateTU_fn_inflateInit2_.params.map (·.ty)) (hvai : ci.variadic = false)
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (J : SymState → Prop)
    (HI : GzLookInitObl prog gEnv strict contracts ci k J m os gw.gzBid)
    (HM : ∀ s', J s' → vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1) s'
      (gzLookBodyList.drop 2)) :
    GzLookRestVC prog strict contracts gEnv k m os gw.gzBid := by
  refine gzLook_size0 h hp hs0 J ?_ HM
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, wantN, _, _, _, _, _, _, _, _, _,
    _, _, _, f4, _⟩
  rw [← hargs] at hgz_blk hpath_f f4
  have hok_g := gzStateLayoutOK_of_init h
  have hw_rv := (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f4).2
  have hsat := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "want" = some _) hw_rv
  obtain ⟨HT, HI2⟩ := HI wantN f4
  exact gzLook_initBlock_C h hcm hsymm hretm hptm hvam hprem hpostm hci hsymi hreti hpti hvai hsat
    (by simp [FieldVals.set]; rfl) HT HI2

/-- The continuation after the `size == 0` block. -/
abbrev gzLookAfterInit (prog : Prog) (gEnv : Env) (strict : Bool) (contracts : ContractEnv) (k : ContPost) :
    SymState → Prop :=
  fun s' => vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1) s'
    (gzLookBodyList.drop 2)

/-- `gz_look` with the type of the `gz_look` field; remaining: `GzLookInitObl` (allocation failure
branch, `inflateInit2` call) and `GzLookMainObl`, in both modes. -/
noncomputable def gzLookSpecTop2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts I2.spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl prog gEnv true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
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
  gzLookSpecTop h userExt hi I2
    (fun m os gw hp hs0 => gzLook_size0_C h rfl rfl rfl rfl rfl (fun _ _ n _ => ⟨n, rfl⟩) rfl rfl
      I2.sym_eq I2.retTy_eq I2.paramTys_eq I2.variadic_eq
      hp hs0 _ (IS m os gw hp hs0) (fun _ h => h))
    (fun m os gw hp hb hs0 => gzLook_size0_C h rfl rfl rfl rfl rfl
      (fun _ _ n he => ⟨by rw [he]; exact hb, n, rfl⟩) rfl rfl
      I2.sym_eq I2.retTy_eq I2.paramTys_eq I2.variadic_eq
      hp hs0 _ (IT m os gw hp hb hs0) (fun _ h => h))
    OS OT

end Zlib.Proof
