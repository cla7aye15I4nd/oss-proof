import Zlib.Proof.GzreadLookTop3
import Zlib.Proof.GzreadLookOomPre

/-! # `gz_look`: narrowed top-level spec with the `gz_error` precondition on allocation failure
discharged (`Zlib.Proof.GzreadLookTop4`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `size = 0` obligations: the `gz_error` post on allocation failure, and the `inflateInit2` call. -/
def GzLookInitObl3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (ci : CallContract) (k : ContPost) (J : SymState → Prop) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    (∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → (rv1 = .null ∨ rv2 = .null) →
      ∀ rv1' m1 os1 rv2' m2 os2, FreePost m4 os4 [rv2] rv1' m1 os1 → FreePost m1 os1 [rv1] rv2' m2 os2 →
      ∀ (hsz : gzLookOomStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m2.nextBlock ≤ sb) (base : UInt64)
        rv m'' os'', GzErrorCorePost prog gEnv m0 os0 (allocAt m2 sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os2
          [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m'' os'' →
        k.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'') ∧
    (∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, StructAt prog.tags m5 gz 136 zStreamSchema true (gzLookStrmVals FieldVals.empty) →
      GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      GzLookInit2Obl prog gEnv strict contracts ci (gzLookBlkK { gzLoadKBlk k 1 with normal := J }) m5 os4 gz)

theorem gzLookInitObl2_of3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {ci c2 : CallContract} {k : ContPost} {J : SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hpre2 : ∀ m' os' args, os' = os → GzErrorCorePre prog gEnv m0 os0 m' os' args → c2.pre m' os' args)
    (hpost2 : ∀ m' os' args rv m'' os'', c2.post m' os' args rv m'' os'' →
      GzErrorCorePost prog gEnv m0 os0 m' os' args rv m'' os'')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (O : GzLookInitObl3 prog gEnv m0 os0 strict contracts ci k J m os gw.gzBid) :
    GzLookInitObl2 prog gEnv strict contracts ci c2 k J m os gw.gzBid := by
  intro wantN hw
  obtain ⟨O1, O2⟩ := O wantN hw
  refine ⟨fun rv1 rv2 m4 os4 hA hn rv1' m1 os1 rv2' m2 os2 hp1 hp2 hsz sb hle base => ?_, O2⟩
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨gzb, hgzb, _⟩ := hstep.2.1.2.1
  have hgz : (m.blocks gw.gzBid).isSome = true := by rw [hargs]; simp [hgzb]
  have hAF := gzLook_afterFree hgz hA hp1 hp2
  rw [hargs] at hAF hs0
  have hstep2 := gzLook_stepPre_afterFree h hstep hs0 hAF
  refine ⟨hpre2 _ _ _ hAF.1 ?_, fun rv m'' os'' hpo => O1 rv1 rv2 m4 os4 hA hn rv1' m1 os1 rv2' m2 os2 hp1 hp2 hsz sb
    hle base rv m'' os'' (hpost2 _ _ _ _ _ _ hpo)⟩
  rw [hargs]
  exact gzLook_oomPre hstep2 hsz sb hle base

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl3` (the
`gz_error` post on allocation failure; the `inflateInit2` call) and `GzLookMainObl`. -/
noncomputable def gzLookSpecTop4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl3 prog gEnv m0 os0 false (gzLookSpecsC h userExt hi I2).toContracts
        I2.spec.toSafeSpec.toCallContract
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        (gzLookAfterInit prog gEnv false (gzLookSpecsC h userExt hi I2).toContracts
          (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])) m os gw.gzBid)
    (IT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzLookInitObl3 prog gEnv m0 os0 true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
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
  gzLookSpecTop3 h userExt hi I2
    (fun m os gw hp hs0 => gzLookInitObl2_of3 h
      (fun _ _ _ _ hp' => by show (gz_errorCoreSpec h userExt).spec.pre _ _ _; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp')
      (fun _ _ _ _ _ _ hpo => (gz_errorCoreSpec h userExt).post_eq ▸ hpo) hp hs0 (IS m os gw hp hs0))
    (fun m os gw hp hb hs0 => gzLookInitObl2_of3 h
      (fun _ _ _ he hp' => ⟨by rw [he]; exact hb,
        by show (gz_errorCoreSpec h userExt).spec.pre _ _ _; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp'⟩)
      (fun _ _ _ _ _ _ hpo => (gz_errorCoreSpec h userExt).post_eq ▸ hpo) hp hs0 (IT m os gw hp hb hs0))
    OS OT

end Zlib.Proof
