import Zlib.Proof.GzreadLookNextIn

/-! # `gz_look`: the `next_in` byte facts after `gz_avail` discharged (`Zlib.Proof.GzreadLookTop13`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- After the main `gz_avail` with `avail_in = a ≠ 0`, for the looked-at bytes `bs`: the magic branch
(`inflateReset` post) and the raw-copy branch. -/
def GzLookBranchObl (prog : Prog) (contracts : ContractEnv) (K : ContPost) (mm : Mem) (osm : OSState) (gz : BlockId)
    (a : Nat) : Prop :=
  ∀ (ib : BlockId) (io : Int64) (blk : Block) (bs : Fin 4 → BitVec 8),
    readField? prog.tags mm (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "next_in" = some (.ptr ib io) → mm.blocks ib = some blk →
    (3 < a → 0 ≤ io.toInt ∧ io.toInt + 4 ≤ blk.size ∧
      ∀ j : Fin 4, Sem.readVal prog.tags mm ib (Int64.ofInt (io.toInt + (j : Nat))) gzLookNextInEl =
        some (.int .u8 (bs j))) →
    (gzLookMagicCond a bs → GzLookResetPost prog contracts K mm osm gz) ∧
    (¬ gzLookMagicCond a bs → GzLookCopyObl prog contracts K mm osm gz)

def GzLookMainObl6 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (k : ContPost) (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  (∀ r m' os', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∀ a, readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a → a ≠ 0 →
      GzLookBranchObl prog contracts (gzLoadKBlk k 1) m' os' gz a) ∧
  (∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' →
      r.toInt ≠ -1 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      GzLookDJTailPost prog contracts k.onReturn m' os' gz) ∧
  (∀ j a, readIntField? prog.tags m (.ptr gz 0) "gz_state" "junk" = some j →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → (j ≠ 0 ∨ a ≠ 0) →
      GzLookDJTailPost prog contracts k.onReturn m os gz)

theorem gzLookMainObl5_of6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (O : GzLookMainObl6 prog gEnv m0 os0 contracts k m os gz) :
    GzLookMainObl5 prog gEnv m0 os0 contracts k m os gz := by
  refine ⟨fun r m' os' hpo hr a hai ha0 => ?_, O.2.1, O.2.2⟩
  have OB := O.1 r m' os' hpo hr a hai ha0
  obtain ⟨gw, r1, gw', hargs, _, _, _, _, _, _, hGS, _, _, _, _, _, _, hstep⟩ := hpo.1.1
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  subst hargs
  obtain ⟨_, _, hgz, _, inv, mode, _⟩ := hstep
  have hsz' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz ⊢; rw [hGS "size" (by simp)]; exact hsz
  rw [← hgz] at hai OB ⊢
  obtain ⟨ib, io, blk, bs, x1, x2, x3, x4, x5⟩ :=
    gzLook_nextIn_facts h inv hsz' (Nat.pos_of_ne_zero hs0) mode hai ha0
  obtain ⟨y1, y2⟩ := OB ib io blk bs x3 x4 x5
  exact ⟨a, ib, io, blk, bs, x1, x2, x3, x4, x5, y1, y2⟩

/-- `gz_look` with the type of the `gz_look` field. Remaining (both modes): `GzLookInitObl8` and
`GzLookMainObl6`. -/
noncomputable def gzLookSpecTop13 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
      GzLookMainObl6 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl6 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzLookSpecTop12 h userExt hi I2 IS IT
    (fun m os gw hp sz hsz hs0 => gzLookMainObl5_of6 h hsz hs0 (OS m os gw hp sz hsz hs0))
    (fun m os gw hp hb sz hsz hs0 => gzLookMainObl5_of6 h hsz hs0 (OT m os gw hp hb sz hsz hs0))

end Zlib.Proof
