import Zlib.Proof.DeflateMainTop10
import Zlib.Proof.DeflateMainDoneInv
import Zlib.Proof.DeflateMainGzDone
import Zlib.Proof.DeflateMainXExtra

/-!
# `deflate()` — summary (`Zlib.Proof.DeflateMainAll`)

One structure of named gaps, `DeflateGaps`, and from it
* `deflateSpecW`: the internal spec with `DeflatePreW` (the type `deflateParams` takes as `fd`,
  `DapDeflateSpec`);
* `deflateSpecWD`: the same with the frozen `DeflatePre` (the type `gz_comp` takes as `D`), via `DMExtra`
  from `DeflatePre` (`ZErrmsgReady` from `LibGlobalsOk`, slack from `DeflateRestSlack`, the `last_flush`
  range and M11 from the gaps);
* `deflate_safe`: the `FrozenDeflateExportSpecs.deflate_safe` field.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- The named gaps of `deflate()` (each discharged by the frozen clause listed in `DeflateMainTop`). -/
structure DeflateGaps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop where
  gz7 : DMGzGapZ7 prog gEnv m0 os0
  gz9 : DMGzGapZ9 prog gEnv m0 os0
  c6 : DMDBGapC6 prog gEnv m0 os0
  c8 : DMDBGapC8 prog gEnv m0 os0
  blockPostX : DMBlockPostX prog gEnv m0 os0
  done : DMDBDoneParts6 h userExt B
  gap19 : DMDBGap19 B
  gapM11 : DMDBGapM11 B
  lfRange : ∀ m os args, DeflatePre prog gEnv m0 os0 m os args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5
  m11 : ∀ m os args, DeflatePre prog gEnv m0 os0 m os args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw

/-- `dmGzStates_of2pre` in the annotation-existential form. -/
theorem dmGzStatesE_of2pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g7 : DMGzGapZ7 prog gEnv m0 os0) (g9 : DMGzGapZ9 prog gEnv m0 os0)
    (hs : DeflateMainGz.DMGzStates2E h userExt B) : DeflateMainGz.DMGzStatesE h userExt B :=
  fun m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp =>
    hs m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm
      ⟨hp, g7 _ _ _ _ _ _ _ _ hp, g9 _ _ _ _ _ _ _ _ hp⟩

/-- The gzip header states from the second agent's hypothesis-free `dmGzStates2E_proved0`. -/
theorem DeflateGaps.gz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) : DeflateMainGz.DMGzStatesE h userExt B :=
  dmGzStatesE_of2pre h userExt B g.gz7 g.gz9 (DeflateMainGz.dmGzStates2E_proved0 h userExt B)

theorem DeflateGaps.extraOfPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) {m : Mem} {os : OSState} {args : List Val}
    (hpre : DeflatePre prog gEnv m0 os0 m os args) : DMExtra prog gEnv m0 m args := by
  refine DMExtra.ofRest hpre.1.zErrmsgReady0 ⟨fun sb soff flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
    g.lfRange m os args hpre, fun sb soff flush dw ha hinv hp => ?_, g.m11 m os args hpre⟩
  · subst ha
    have := dm_pre_slack hpre hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
    exact ⟨this.1, by have := this.2.1; omega, this.2.2.1, this.2.2.2⟩
  · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
      _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
    have epo : pOut = 0 := k9 epd
    subst epo; simpa using r4

theorem DeflateGaps.toOblW4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) : DeflateSafeOblW4 prog gEnv m0 os0 where
  lfRange := fun _ _ _ _ _ hi hc _ => g.lfRange _ _ _ (dm_preImp h hi hc)
  m11 := fun _ _ _ _ _ hi hc _ => g.m11 _ _ _ (dm_preImp h hi hc)

/-- The dispatch from the gaps. -/
theorem DeflateGaps.dispatch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) : DMDispatchE h userExt B :=
  dmDispatchE_ofH h userExt B (dmDispatch_ofH h userExt B (dmDispBody_ofH h userExt B
    (dmDBCall_of h userExt B (dmDBPre_of h B g.c6 g.c8))
    (dmDBIfs_ofH h userExt B (dmDBIf23_ofH h userExt B
      (dmDBRet_of h B (dmDBRetMeas_of h B (dmDBRetMeas2_of h B (dmDBRetMeas3_of h B
        (dmDBRetMeas4_ofX h B g.blockPostX)))))
      (dmDBIf3_ofH h userExt B (dmDBDoneH_of h userExt B (dmDBDoneParts_of h userExt B
        (dmDBDoneParts2_of h userExt B (dmDBDoneParts3_of h userExt B (dmDBDoneParts4_of h userExt B (dmDBDoneParts5_of h userExt B g.done)))))) (dmDBFinDone_of h B g.gap19 g.gapM11))))))

/-- The internal spec (`DeflatePreW`): `deflateParams`'s `fd : DapDeflateSpec`. -/
noncomputable def deflateSpecW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecWE h userExt B g.gz g.dispatch

/-- Precondition weakening of a `FrozenCallSpec` along `Pre₂ → Pre₁` with `Pre₁ → Pre₂` (the strengthened
precondition is implied). -/
noncomputable def dmWeakenPre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre1 Pre2 : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (f : FrozenCallSpec prog cfg ext fn Pre1 Post)
    (himp : ∀ m os args, Pre2 m os args → Pre1 m os args)
    (hback : ∀ m os args, Pre1 m os args → Pre2 m os args) :
    FrozenCallSpec prog cfg ext fn Pre2 Post :=
  { spec := {
      sym := f.spec.sym, paramTys := f.spec.paramTys, retTy := f.spec.retTy, variadic := f.spec.variadic,
      pre := Pre2, post := f.spec.post,
      pre_mono := fun bs h1 h2 h3 h4 h5 hpre => hback _ _ _ (by
        have := f.spec.pre_mono bs h1 h2 h3 h4 h5 (by rw [f.pre_eq]; exact himp _ _ _ hpre)
        rw [f.pre_eq] at this; exact this),
      post_stack := fun bs h1 h2 h3 h4 h5 hpre hpo =>
        f.spec.post_stack bs h1 h2 h3 h4 h5 (by rw [f.pre_eq]; exact himp _ _ _ hpre) hpo,
      post_drop := fun bs h1 h2 h3 h4 h5 hpre hpo =>
        f.spec.post_drop bs h1 h2 h3 h4 h5 (by rw [f.pre_eq]; exact himp _ _ _ hpre) hpo,
      sound := fun hd hs hp hco hpre hcont => f.spec.sound hd hs hp hco (by rw [f.pre_eq]; exact himp _ _ _ hpre) hcont,
      sound_safe := fun hd hs hp hco hpre hcont =>
        f.spec.sound_safe hd hs hp hco (by rw [f.pre_eq]; exact himp _ _ _ hpre) hcont },
    sym_eq := f.sym_eq, paramTys_eq := f.paramTys_eq, retTy_eq := f.retTy_eq, variadic_eq := f.variadic_eq,
    pre_eq := rfl, post_eq := f.post_eq }

/-- The internal spec with the frozen `DeflatePre`: `gz_comp`'s `D`. -/
noncomputable def deflateSpecWD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  dmWeakenPre (deflateSpecW h userExt B g) (fun _ _ _ hp => ⟨hp, g.extraOfPre hp⟩) (fun _ _ _ hp => hp.1)

/-- The `FrozenDeflateExportSpecs.deflate_safe` field. -/
theorem deflate_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail43 h B g.gz g.c6 g.c8 g.blockPostX (dmDBDoneParts3_of h userExt B (dmDBDoneParts4_of h userExt B (dmDBDoneParts5_of h userExt B g.done))) g.gap19 g.gapM11 g.toOblW4

end Zlib.Proof.DeflateMain
