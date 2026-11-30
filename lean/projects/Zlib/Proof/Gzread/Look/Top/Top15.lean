import Zlib.Proof.Gzread.Look.Top.Top14
import Zlib.Proof.Gzread.Look.Coh

/-! # `gz_look`: the success join after `inflateInit2` reduced to the prefix step
(`Zlib.Proof.GzreadLookTop15`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Pre-tied posts from a later program point transfer to the entry through a `GzLookPrefix`. -/
theorem gzr_lookTransfer_of_prefix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os os1 : OSState} {gw gw1 : GzWitness}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) (P : GzLookPrefix prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hgz : gw1.gzBid = gw.gzBid) :
    GzLookPostTransfer prog gEnv m0 os0 m os m1 os1 gw.gzBid := by
  intro rv m2 os2 H
  obtain ⟨gwA, r, gw2, hargs, hrv, hstA, W⟩ := H
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have e : gwA = gw1 := GzStateInvBase.gzr_witness_unique hstA.2.1 P.1.1.2.2.2.2.1 (hargs.symm.trans hgz.symm)
    hstA.2.2.1
  subst e
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hstep.2.1.owned_heap b hb; rw [h1]; rfl
  exact ⟨gw, r, gw2, rfl, hrv, hstep, gzLookPostW_prefix hown P W⟩

/-- Remaining success obligation: the step precondition at the post-init state and the prefix
from the entry. -/
def GzrLookInitOkObl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (m' : Mem) (os' : OSState) (gz : BlockId) : Prop :=
  ∃ gw1 : GzWitness, gw1.gzBid = gz ∧ GzLookPre prog gEnv m0 os0 m' os' [.ptr gz 0] ∧
    (∃ sz, readNatField? prog.tags m' (.ptr gz 0) "gz_state" "size" = some sz ∧ sz ≠ 0) ∧
    ∀ gw, gw.gzBid = gz → GzReadStepPre prog gEnv m0 os0 m os gw → GzLookPrefix prog gEnv m0 os0 m os gw m' os' gw1

def GzrLookInitObl10 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gz : BlockId) :
    Prop :=
  ∀ wantN, readNatField? prog.tags m (.ptr gz 0) "gz_state" "want" = some wantN →
    ∀ rv1 rv2 m4 os4, GzLookAfterAlloc prog.tags m os gz (FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN)))
        (BitVec.ofNat 32 wantN) rv1 rv2 m4 os4 → rv1 ≠ .null → rv2 ≠ .null →
      ∀ m5, GzLookAfterStores prog.tags m4 gz (((FieldVals.empty.set "want" (.int .u32 (BitVec.ofNat 32 wantN))).set "in" rv1).set "out" rv2)
        (BitVec.ofNat 32 wantN) m5 →
      ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m5.nextBlock ≤ vb) (base : UInt64)
        (r : BitVec 32) m' os', GzrInflateInit2PostW prog gEnv m0 os0 (gzLookVerMem m5 hsz vb hle base) os4
          (gzLookInit2Args prog gz vb) (.int .i32 r) m' os' →
        r.toInt = 0 → GzrLookInitOkObl2 prog gEnv m0 os0 m os m' os' gz

theorem gzr_lookInitObl9_of10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (O : GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid) : GzrLookInitObl9 prog gEnv m0 os0 m os gw.gzBid := by
  intro wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo hr
  obtain ⟨gw1, hg1, hp', hsz', HP⟩ := O wantN hw rv1 rv2 m4 os4 hA h1 h2 m5 hS hsz vb hle base r m' os' hpo hr
  obtain ⟨gwP, hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have P := HP gwP hargs.symm hstep
  have T := gzr_lookTransfer_of_prefix hstep P (hg1.trans hargs)
  rw [← hargs] at T
  exact ⟨gw1, hg1, hp', hsz', T⟩

/-- `gz_look` against `GzrLookAt`. Remaining (both modes): `GzrLookInitObl10` and `GzLookMainObl6`. -/
noncomputable def gzrLookSpecTop15 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (IS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzrLookInitObl10 prog gEnv m0 os0 m os gw.gzBid)
    (OS : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl6 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid)
    (OT : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0 →
      GzLookMainObl6 prog gEnv m0 os0 (gzLookSpecsC h userExt hi I2).toTermSpecs.toContracts
        (fnEntryPost gzreadTU_fn_gz_look (GzrLookAt prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid) :
    FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) Zlib.Gzread.gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0) :=
  gzrLookSpecTop14 h userExt hi I2 (fun m os gw hp hs0 => gzr_lookInitObl9_of10 hp (IS m os gw hp hs0)) OS OT

end Zlib.Proof.Gzread
