import Zlib.Proof.GzreadLookTop7

/-! # `gz_look`: the successful `inflateInit2` joins the `size ≠ 0` main code
(`Zlib.Proof.GzreadLookTop8`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A `gz_look` post from a later program point is one from the entry point. -/
def GzLookPostTransfer (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (m' : Mem) (os' : OSState) (gz : BlockId) : Prop :=
  ∀ rv m'' os'', FrozenGzLookPost prog gEnv m0 os0 m' os' [.ptr gz 0] rv m'' os'' →
    FrozenGzLookPost prog gEnv m0 os0 m os [.ptr gz 0] rv m'' os''

theorem gzLookKBlk_le_of_transfer {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gz : BlockId}
    (T : GzLookPostTransfer prog gEnv m0 os0 m os m' os' gz) :
    (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m' os' [.ptr gz 0]) 1).Le
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gz 0]) 1) :=
  ⟨fun _ hs => T _ _ _ hs, fun _ h => h, fun _ h => h, fun _ _ _ h => T _ _ _ h, fun _ _ h => h⟩

/-- After a successful `inflateInit2_`: the state satisfies the `gz_look` precondition with
`size ≠ 0`, and its posts transfer to the entry. -/
def GzLookInitOkObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (m' : Mem) (os' : OSState) (gz : BlockId) : Prop :=
  ∃ gw' : GzWitness, gw'.gzBid = gz ∧ GzLookPre prog gEnv m0 os0 m' os' [.ptr gz 0] ∧
    (∃ sz, readNatField? prog.tags m' (.ptr gz 0) "gz_state" "size" = some sz ∧ sz ≠ 0) ∧
    GzLookPostTransfer prog gEnv m0 os0 m os m' os' gz

def GzLookInitObl8 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (c2 : CallContract)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64)
        (r : BitVec 32) m' os', GzrInflateInit2PostW prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
          (gzLookInit2Args prog gz vb) (.int .i32 r) m' os' →
        (r.toInt ≠ 0 → GzLookInitFailObl prog c2 (gzLookBlkK { gzLoadKBlk k 1 with normal := fun _ => True }) m' os' gz) ∧
        (r.toInt = 0 → GzLookInitOkObl prog gEnv m0 os0 m os m' os' gz)

theorem gzLookInitFailObl_congrK {prog : Prog} {c2 : CallContract} {K K' : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (hK : K'.onReturn = K.onReturn) (O : GzLookInitFailObl prog c2 K m os gz) : GzLookInitFailObl prog c2 K' m os gz := by
  obtain ⟨vals, vi, vo, a, b, c, d, e, f, g⟩ := O
  refine ⟨vals, vi, vo, a, b, c, d, e, f, fun rv1 m1 os1 rv2 m2 os2 h1 h2 => ?_⟩
  obtain ⟨v2, h3, h4⟩ := g rv1 m1 os1 rv2 m2 os2 h1 h2
  refine ⟨v2, h3, fun m3 h5 h6 hsz sb hle base => ?_⟩
  obtain ⟨p, q⟩ := h4 m3 h5 h6 hsz sb hle base
  exact ⟨p, fun rv m'' os'' hpo => by show K'.onReturn _ _ _; rw [hK]; exact q rv m'' os'' hpo⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl8`
(failure memory facts plus `gz_error`; on success the precondition at the post-init state and
`GzLookPostTransfer`) and `GzLookMainObl`. -/
noncomputable def gzLookSpecTop8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      GzLookMainObl prog gEnv m0 os0 false (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl prog gEnv m0 os0 true (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  let A := gzAvailSpecClosed h userExt
  gzLookSpecTop7 h userExt hi I2
    (fun m os gw hp hs0 wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo =>
      let O := IS m os gw hp hs0 wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo
      ⟨fun hr => gzLookInitFailObl_congrK rfl (O.1 hr), fun hr0 => by
        obtain ⟨gw', hgz', hp', ⟨sz, hsz', hs'⟩, T⟩ := O.2 hr0
        rw [← hgz'] at hp' hsz' T ⊢
        exact vcStmtListGen_mono (gzLookKBlk_le_of_transfer T)
          (gzLookMain_of h (c := A.spec.toCallContract) rfl A.sym_eq A.retTy_eq
            A.paramTys_eq A.variadic_eq (fun hpa => by show A.spec.pre _ _ _; rw [A.pre_eq]; exact hpa)
            (fun _ _ _ _ _ _ hpo => A.post_eq ▸ hpo) rfl hp' hsz' hs' (OS m' os' gw' hp' sz hsz' hs'))⟩)
    (fun m os gw hp hb hs0 wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo =>
      let O := IT m os gw hp hb hs0 wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo
      ⟨fun hr => gzLookInitFailObl_congrK rfl (O.1 hr), fun hr0 => by
        obtain ⟨gw', hgz', hp', ⟨sz, hsz', hs'⟩, T⟩ := O.2 hr0
        rw [← hgz'] at hp' hsz' T ⊢
        have hb' : os'.readBudget.isSome = true := by
          rw [hpo.1.1.1, hA.1]; exact hb
        exact vcStmtListGen_mono (gzLookKBlk_le_of_transfer T)
          (gzLookMain_of h (c := A.spec.toTermSpec.toCallContract) rfl A.sym_eq
            A.retTy_eq A.paramTys_eq A.variadic_eq
            (fun hpa => ⟨hb', by show A.spec.pre _ _ _; rw [A.pre_eq]; exact hpa⟩)
            (fun _ _ _ _ _ _ hpo => A.post_eq ▸ hpo) rfl hp' hsz' hs' (OT m' os' gw' hp' hb' sz hsz' hs'))⟩)
    OS OT

end Zlib.Proof
