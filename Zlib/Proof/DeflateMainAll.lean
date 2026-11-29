import Zlib.Proof.DeflateMainTop10
import Zlib.Proof.DeflateMainDispH2
import Zlib.Proof.DeflateMainDoneInv
import Zlib.Proof.DeflateMainGzDone
import Zlib.Proof.DeflateMainXExtra
import Zlib.Proof.DeflateMainDBXE
import Zlib.Proof.DeflateMainDoneMeas
import Zlib.Proof.DeflateMainGapsP1
import Zlib.Proof.DeflateMainDoneFall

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
  gz9 : DMGzGapZ9 prog gEnv m0 os0
  c6 : DMDBGapC6 prog gEnv m0 os0
  c8 : DMDBGapC8 prog gEnv m0 os0
  blockPostX : DMBlockPostX prog gEnv m0 os0
  dispAcct : DMDispAcct prog gEnv m0 os0
  blkDoneFlush : DMBlkDoneFlush prog gEnv m0 os0
  gap19 : DMDBGap19 B

/-- `dmGzStates_of2pre` in the annotation-existential form. -/
theorem dmGzStatesE_of2pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g9 : DMGzGapZ9 prog gEnv m0 os0)
    (hs : DeflateMainGz.DMGzStates2E h userExt B) : DeflateMainGz.DMGzStatesE h userExt B :=
  fun m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hp =>
    hs m mc m3 os sb soff flush st lf hpre hx f0 f5 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm
      ⟨hp, hp.2.2.2.2.2, g9 _ _ _ _ _ _ _ _ hp⟩

/-- The gzip header states from the second agent's hypothesis-free `dmGzStates2E_proved0`. -/
theorem DeflateGaps.gz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) : DeflateMainGz.DMGzStatesE h userExt B :=
  dmGzStatesE_of2pre h userExt B g.gz9 (DeflateMainGz.dmGzStates2E_proved0 h userExt B)

theorem DeflateGaps.extraOfPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (_g : DeflateGaps h userExt B) {m : Mem} {os : OSState} {args : List Val}
    (hpre : DeflatePre prog gEnv m0 os0 m os args) : DMExtra prog gEnv m0 m args := by
  refine DMExtra.ofRest hpre.1.zErrmsgReady0 ⟨fun sb soff flush dw ha hinv sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
    dm_lfRange_proved m os args hpre, fun sb soff flush dw ha hinv hp => ?_, dm_m11_proved m os args hpre⟩
  · subst ha
    exact dm_slack_st6 hinv (dm_pre_slack hpre hinv) sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
  · obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
      _, _, _, _, k9, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
    have epo : pOut = 0 := k9 epd
    subst epo; simpa using r4

theorem DeflateGaps.toOblW4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (_g : DeflateGaps h userExt B) : DeflateSafeOblW4 prog gEnv m0 os0 where
  lfRange := fun _ _ _ _ _ hi hc _ => dm_lfRange_proved _ _ _ (dm_preImp h hi hc)
  m11 := fun _ _ _ _ _ hi hc _ => dm_m11_proved _ _ _ (dm_preImp h hi hc)

/-- The dispatch from the gaps. -/
theorem DeflateGaps.dispatch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) : DMDispatchE h userExt B :=
  have hRet : DMDBRet B := dmDBRet_of h B
    (dmDBRetMeas_of h B (dmDBRetMeas2_of h B (dmDBRetMeas3_of h B (dmDBRetMeas4_ofX h B g.blockPostX))))
    (dmDBRetXE_of h B dm_symRestBlk_proved)
  have hDone := dmDBDoneH_of h userExt B (dmDBDoneParts_of h userExt B (dmDBDoneParts2_of h userExt B
    (dmDBDoneParts3_of h userExt B (dmDBDoneParts4_of h userExt B (dmDBDoneParts5_of h userExt B (dmDBDoneRest_of h B g.blkDoneFlush (dmDBDoneRet_of h B g.blkDoneFlush g.blockPostX g.dispAcct)))))))
  dmDispatchE_ofH h userExt B (dmDispatch_ofH h userExt B (dmDispBody_ofH h userExt B
    (dmDBCall_of h userExt B (dmDBPre_of h B g.c6 g.c8))
    (dmDBIfs_ofH h userExt B (dmDBIf23_ofH h userExt B hRet
      (dmDBIf3_ofH h userExt B hDone (dmDBFinDone_of h B g.gap19 (dm_gapM11_proved h B) dm_symRestBlk_proved))))))

/-- Post weakening of the body obligation. -/
theorem dmBodyObl_weaken {prog : Prog} {ext : ExtHandler} {fn : FnDef} {pre : Mem → OSState → List Val → Prop}
    {post1 post2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (himp : ∀ m os args rv m' os', pre m os args → post1 m os args rv m' os' → post2 m os args rv m' os')
    (hb : DMBodyObl prog ext fn pre post1) : DMBodyObl prog ext fn pre post2 := by
  intro m os c hp W hW Q cur env blks m' k hr hk
  refine hb m os c hp hW Q cur env blks m' k hr (ContOKGen.dm_mono hk ⟨fun s hs => ?_, fun _ h => h, fun _ h => h,
    fun _ _ _ h => himp _ _ _ _ _ _ hp h, fun _ _ h => h⟩)
  dsimp only [fnEntryPost] at hs ⊢
  by_cases hv : fn.retTy.isVoid = true
  · simp only [hv, ↓reduceIte] at hs ⊢; exact himp _ _ _ _ _ _ hp hs
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact himp _ _ _ _ _ _ hp hs

/-- `deflate`'s `FrozenCallSpec` from a body obligation and the frame obligations of a post. -/
noncomputable def dmSpecOfBodyP {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (heff : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → DeflatePreW prog gEnv m0 os0 m_clean os args → post m os args rv m' os' →
      ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x))
    (hext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0' os0' args rv m1 os' → post m0' os0' args rv m2 os')
    (hdrop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m →
      (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
      DeflatePreW prog gEnv m0 os0 m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hb : DMBodyObl prog (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0) post) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0) post :=
  dmFrozenSpecOfBody deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0) post h.prog_fns_deflate
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> rfl)
    rfl heff hext (fun hs hp => ⟨dm_mono hs hp.1, dm_xmono hs hp.1 hp.2⟩) hdrop hb

theorem dmXE_ext {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {args : List Val} {ret : Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hx : DeflateXExtra prog gEnv m args ret m1) :
    DeflateXExtra prog gEnv m args ret m2 :=
  have h' := dmXET_ext hblks (⟨hx.1, hx.2.1, fun _ => hx.2.2⟩ : DeflateXExtraT prog gEnv m args ret m1)
  ⟨h'.1, h'.2.1, fun r hr hr2 => dm_symRest_stEq (fun _ _ _ _ _ _ => hblks _) (hx.2.2 r hr hr2)⟩

/-- The body obligation from the gaps. -/
theorem DeflateGaps.body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} {B : DeflateBlockFns prog gEnv m0 os0 userExt}
    (g : DeflateGaps h userExt B) :
    DMBodyObl prog (zlibExt userExt) deflateTU_fn_deflate (DeflatePreW prog gEnv m0 os0)
      (DeflatePostWFT prog gEnv m0 os0) :=
  dmBodyWFTE h userExt B g.gz g.dispatch

/-- The internal spec (`DeflatePreW` / `DeflatePostW`): `deflateParams`'s `fd : DapDeflateSpec`. -/
noncomputable def deflateSpecW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  dmSpecOfBodyP h userExt (DeflatePostW prog gEnv m0 os0) (fun hs hp hpo => dm_heffC hs hp.1 hpo.1)
    (fun hle hb hpo => ⟨frozenDeflatePostC_ext hle hb hpo.1, dmX_ext hb hpo.2⟩)
    (fun hs hk hp hpo => ⟨dm_dropC hs hk hp.1 hpo.1, dmX_drop hs hp.1 hpo.2⟩)
    (dmBodyObl_weaken (fun _ _ _ _ _ _ _ hpo => hpo.1) g.body)

/-- The internal spec with the extra consumer clauses (`DeflatePostWF`, the post the spec pass freezes). -/
noncomputable def deflateSpecWF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWF prog gEnv m0 os0) :=
  dmSpecOfBodyP h userExt (DeflatePostWF prog gEnv m0 os0) (fun hs hp hpo => dm_heffC hs hp.1 hpo.1.1)
    (fun hle hb hpo => ⟨⟨frozenDeflatePostC_ext hle hb hpo.1.1, dmX_ext hb hpo.1.2⟩, dmXE_ext hb hpo.2⟩)
    (fun {m_clean} {_} {_} {_} {_} {args} {_} {_} hs hk hp hpo =>
      ⟨⟨dm_dropC hs hk hp.1 hpo.1.1, dmX_drop hs hp.1 hpo.1.2⟩,
       (dmXET_drop hs hp.1 (⟨hpo.2.1, hpo.2.2.1, fun _ => hpo.2.2.2⟩ :
          DeflateXExtraT prog gEnv _ args _ _)).toX (dm_symRestPre_proved m_clean _ args hp.1)⟩)
    (dmBodyObl_weaken (fun m os args _ _ _ hp hpo => ⟨hpo.1, hpo.2.toX (dm_symRestPre_proved m os args hp.1)⟩) g.body)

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

/-- `deflateSpecWF` with the frozen `DeflatePre`. -/
noncomputable def deflateSpecWFD {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostWF prog gEnv m0 os0) :=
  dmWeakenPre (deflateSpecWF h userExt B g) (fun _ _ _ hp => ⟨hp, g.extraOfPre hp⟩) (fun _ _ _ hp => hp.1)

/-- The `FrozenDeflateExportSpecs.deflate_safe` field. -/
theorem deflate_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g : DeflateGaps h userExt B) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail38 h B g.gz g.dispatch g.toOblW4

end Zlib.Proof.DeflateMain
