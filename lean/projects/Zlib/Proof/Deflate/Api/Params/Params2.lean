import Zlib.Proof.Deflate.Api.Params.Params1
import Zlib.Proof.Deflate.Api.Tune
import Zlib.Proof.Deflate.Main.Frame
import Zlib.Proof.Deflate.WinSlide

/-!
# `deflateParams`: callee environment, named segments, and `ContractSafe` assembly
(`Zlib.Proof.DeflateApiParams2`)

* `dapSpecs h userExt fd`: `deflateStateCheck`, `deflate` (the spec parameter `fd`, in the type concluded
  by `deflateSpecW_of_tail27`), `slide_hash` (`slideHashSpec`), `memset` (`zmemzero` in `CLEAR_HASH`).
* `DapVC`: the body VC against the frozen `DeflateParamsPre` and `DapPostE` (`FrozenDeflateParamsPost` plus the
  errno clause `ErrnoReadable m os → ErrnoReadable m' os'`, needed by the `ZlibInv` bridge).
* `DapFrame`: the framing obligations of `FrozenCallSpec.of_vcFn_localEffect`; `mono` is proved here
  (`dap_mono`, from `dm_mono` through `dap_pre_iff`).
* `DapSafeObl`: the `ZlibInv` bridge (contract `requires` ⇒ `DeflateParamsPre`; post ⇒ `ensures` +
  `ZlibInv`), the same named bridge as `DeflateSafeObl` for `deflate` (the contracts are textually equal).
* `deflateParams_safe_of`: the bundle field `FrozenDeflateExportSpecs.deflateParams_safe`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- The `deflate` callee spec: exactly the type of the deflate owner's `DeflateMain.deflateSpecWD`
(frozen `DeflatePre`, `FrozenDeflatePost` = `DeflatePostWF`); equals `FrozenDeflateExportSpecs.deflate`'s type. -/
abbrev DapDeflateSpec (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) : Type :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
    (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0)

/-- `FrozenDeflateParamsPost` plus the errno clause. The `ZlibInv` bridge needs it: the internal
`deflate(strm, Z_BLOCK)` may write `next_out`, which may be the errno block; the clause comes from the last
conjunct of `FrozenDeflatePost` (`fd`). -/
def DapPostE (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflateParamsPost prog gEnv m0 os0 m os args ret m' os' ∧ (ErrnoReadable m os → ErrnoReadable m' os')

/-- Callee environment of `deflateParams`. -/
noncomputable def dapSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert (DeflateApi.chkSpecs h userExt) fd.spec)
      (slideHashSpec h userExt).spec)
    (memsetSpec h.prog_fns_memset (zlibExt_memset_iff_dw userExt))

/-- Loop annotations: loop 0 is `CLEAR_HASH`'s `do { … } while (0)` (as `sdCfg` for `deflateSetDictionary`). -/
def dapCfg : AnnConfig where
  loops := fun i => match i with
    | 0 => some ⟨fun s0 n s1 => s1 = s0 ∧ n = 0, fun _ => 0⟩
    | _ => none

def dapAnn : AnnStmt := annotateCStmt dapCfg deflateTU_fn_deflateParams.body

theorem dapAnn_erase : dapAnn.erase = deflateTU_fn_deflateParams.body :=
  erase_annotateCStmt dapCfg deflateTU_fn_deflateParams.body

/-- Named hypothesis: the body VC of `deflateParams` (segments 2–5). -/
def DapVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt) : Prop :=
  vcFn prog zlibPointerConfig (dapSpecs h userExt fd) deflateTU_fn_deflateParams dapAnn
    (DeflateParamsPre prog gEnv m0 os0) (DapPostE prog gEnv m0 os0)

/-- `DeflateParamsPre` is `DeflatePre` with the `flush` slot replaced by `[level, strategy]`. -/
theorem dap_pre_iff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sp : Val} {lv st fl : BitVec 32} :
    DeflateParamsPre prog gEnv m0 os0 m os [sp, .int .i32 lv, .int .i32 st] ↔
      DeflatePre prog gEnv m0 os0 m os [sp, .int .i32 fl] := by
  constructor
  · rintro ⟨hlib, sp', lv', st', hargs, hst⟩
    injection hargs with e1 _; subst e1
    exact ⟨hlib, sp, fl, rfl, hst⟩
  · rintro ⟨hlib, sp', fl', hargs, hst⟩
    injection hargs with e1 _; subst e1
    exact ⟨hlib, sp, lv, st, rfl, hst⟩

theorem dap_pre_args {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (hp : DeflateParamsPre prog gEnv m0 os0 m os args) :
    ∃ sp lv st, args = [sp, .int .i32 lv, .int .i32 st] := by
  obtain ⟨_, sp, lv, st, rfl, _⟩ := hp; exact ⟨sp, lv, st, rfl⟩

/-- `mono` framing obligation, from `dm_mono`. -/
theorem dap_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hpre : DeflateParamsPre prog gEnv m0 os0 m_clean os args) :
    DeflateParamsPre prog gEnv m0 os0 m os args := by
  obtain ⟨sp, lv, st, rfl⟩ := dap_pre_args hpre
  exact (dap_pre_iff (fl := lv)).2 (dm_mono hslot ((dap_pre_iff (fl := lv)).1 hpre))

/-- Named hypothesis: the remaining framing obligations for `DapPostE`
(the analogues of `dm_heff`, `frozenDeflatePost_ext`, `dm_drop`). -/
structure DapFrame (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  heff : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
    StackSlotExt bs m_clean m → DeflateParamsPre prog gEnv m0 os0 m_clean os args →
    DapPostE prog gEnv m0 os0 m os args rv m' os' →
    ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x)
  ext : ∀ {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val},
    m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
    DapPostE prog gEnv m0 os0 m0' os0' args rv m1 os' →
    DapPostE prog gEnv m0 os0 m0' os0' args rv m2 os'
  drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
    StackSlotExt bs m_clean m →
    (∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0) →
    DeflateParamsPre prog gEnv m0 os0 m_clean os args →
    DapPostE prog gEnv m0 os0 m os args rv m_after os' →
    DapPostE prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os'

/-- Named hypothesis: the `ZlibInv` pre/post bridge for `deflateParams` (cf. `DeflateSafeObl`). -/
structure DapSafeObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop where
  preImp : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflateParams_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflateParams_contract.paramTys false args →
    DeflateParamsPre prog gEnv m0 os0 m os args
  postImp : ∀ v owned m os args ret m' os',
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflateParams_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflateParams_contract.paramTys false args →
    DapPostE prog gEnv m0 os0 m os args ret m' os' →
    ∃ cv,
      (if deflateTU_fn_deflateParams.retTy.isVoid = true then cv = .void
        else Sem.castVal m' deflateTU_fn_deflateParams.retTy ret = some cv) ∧
      ∃ mr mb alloced freed owned' v',
        OSLocalEffect m m' os os' mr mb alloced freed ∧
        (∀ b, (m.blocks b).isSome = true →
          (TouchesBlock mr b ∨ mb b ∨ freed b) →
          owned b ∨ owned' b ∨ deflateParams_contract.modSet prog.tags owned v m args b ∨
          userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnershipStep m m' owned owned' ∧
        deflateParams_contract.post prog.tags owned v m args cv m' v' ∧
        (∀ key k, (key, k) ∈ v.streams →
          (args[0]? ≠ some (.ptr key.1 key.2) ∨
            (match deflateParams_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os'

/-- `deflateParams` against the frozen pre/post, from the body VC and the frame obligations. -/
noncomputable def deflateParamsSpec_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (hfr : DapFrame prog gEnv m0 os0) (hvc : DapVC h userExt fd) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (DapPostE prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (dapSpecs h userExt fd)
    deflateTU_fn_deflateParams dapAnn
    (DeflateParamsPre prog gEnv m0 os0) (DapPostE prog gEnv m0 os0)
    h.prog_fns_deflateParams dapAnn_erase
    (fun p hp => by
      simp [deflateTU_fn_deflateParams] at hp
      rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl) hfr.heff hfr.ext dap_mono hfr.drop hvc

private theorem dap2_args_map_void_rev (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
        args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr; have := congrArg List.reverse hr; simpa using this
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by have := congrArg List.reverse hr; simpa using this
    rw [hrev, List.map_append, List.map_singleton]

private theorem dap2_callState_bridge
    {prog : Prog} {gEnv : Env} {m : Mem} {os : OSState} {fnName : String}
    {args : List Val} {s0 : Sem.RunState}
    {protoRetTy : CTy} {protoParamTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos fnName = some (protoRetTy, protoParamTys, variadic))
    (hcs : Zlib.Spec.callState prog gEnv m os fnName args = some s0) :
    Sem.stepDet prog Zlib.Spec.zlibPointerConfig s0 =
      some (.callFn fnName (CTy.fnPtr protoRetTy protoParamTys variadic)
        (args.map (fun v => (v, CTy.void))) [] .returnVal gEnv [] m os (.stop protoRetTy)) := by
  unfold Zlib.Spec.callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := dap2_args_map_void_rev args
  cases hr : args.reverse with
  | nil => simp only [hr] at hcs hm; cases hcs; rw [hm]; rfl
  | cons last revInit => simp only [hr] at hcs hm; cases hcs; rw [← hm]; unfold Sem.stepDet; simp only []

private theorem dap2_simple_cast_ok {ty : CTy} (h : IsSimpleParamTy ty) :
    match ty.unqual with
    | .void | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ | .vaList => True
    | _ => False := by
  unfold IsSimpleParamTy at h
  cases hu : ty.unqual <;> simp [hu] at h <;> trivial

/-- Lift any terminating `FrozenCallSpec` directly to `Zlib.Spec.ContractSafe` with explicit `hnt`. -/
theorem dap2_to_contractSafe_inv
    {prog : Prog} {gEnv : Env} {ext : ExtHandler} {userWrite : BlockSet}
    {Inv : ClientView → BlockSet → Mem → OSState → Prop}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fspec : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig ext fn Pre Post)
    {c : FnContract Zlib.Spec.ClientView}
    (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (hempty_inv : ∀ v' owned' m' os', Inv v' owned' m' os' → v'.isEmpty → ∀ b, ¬ owned' b)
    (hpreImp : ∀ v owned m os args,
      Inv v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      Pre m os args)
    (hpostImp : ∀ v owned m os args ret m' os',
      Inv v owned m os →
      c.pre prog.tags owned v m args →
      Zlib.Spec.ArgsWellTyped prog c.paramTys false args →
      StreamCallGuard prog.tags owned v m c args →
      Post m os args ret m' os' →
      ∃ cv,
        (if fn.retTy.isVoid = true then cv = .void else Sem.castVal m' fn.retTy ret = some cv) ∧
        ∃ mr mb alloced freed owned' v',
          OSLocalEffect m m' os os' mr mb alloced freed ∧
          (∀ b, (m.blocks b).isSome = true →
            (TouchesBlock mr b ∨ mb b ∨ freed b) →
            owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
            userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          (∀ b, alloced b → owned' b) ∧
          OwnershipStep m m' owned owned' ∧
          c.post prog.tags owned v m args cv m' v' ∧
          (∀ key k, (key, k) ∈ v.streams →
            (args[0]? ≠ some (.ptr key.1 key.2) ∨
              (match c.paramTys[0]?.map CTy.unqual with
               | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
            m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
            m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
          Inv v' owned' m' os') :
    Zlib.Spec.ContractSafe prog gEnv ext Inv userWrite c := by
  intro v owned m os args s0 hInv hcp hawt _ hmodS hcs
  have hawt' : Zlib.Spec.ArgsWellTyped prog c.paramTys false args := by simpa [hnonvar.1] using hawt
  have hd := dap2_callState_bridge hproto hcs
  rw [← hname, ← fspec.sym_eq] at hd
  have hmapTy : (fn.params.map (·.ty)).map CTy.unqual = c.paramTys.map CTy.unqual := by
    simpa [List.map_map, Function.comp_def] using hptys
  have hco : Sem.coerceCallArgs m fspec.spec.paramTys fspec.spec.variadic (args.map (·, .void)) = some args := by
    rw [fspec.paramTys_eq, fspec.variadic_eq, hnonvar.2]
    exact coerceCallArgs_of_argsWellTyped hmapTy (argsWellTyped_to_haveCTy hawt') (fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact dap2_simple_cast_ok (hsimple q hq))
  let Q : Val → Mem → OSState → Prop := fun cv m' os' =>
    ∃ owned' v',
      c.post prog.tags owned v m args cv m' v' ∧
      (∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with
           | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
      Inv v' owned' m' os' ∧
      OwnershipStep m m' owned owned' ∧
      OSStepPreserved m os os' ∧
      FramePreserved m m' (fun b =>
        owned b ∨ owned' b ∨ c.modSet prog.tags owned v m args b ∨
        userWrite b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
      NoHeapLeak m m' owned' ∧
      (v'.isEmpty → ∀ b, ¬ owned' b)
  have hwp : C99.Proof.WPTerm prog Zlib.Spec.zlibPointerConfig ext Q s0 := by
    refine fspec.spec.sound hd
      (by rw [fspec.retTy_eq, fspec.variadic_eq, hnonvar.2]; rfl)
      (by rw [fspec.paramTys_eq])
      hco
      (by rw [fspec.pre_eq]; exact hpreImp v owned m os args hInv hcp hawt')
      (fun ret m' os' hpo => ?_)
    rw [fspec.post_eq] at hpo
    obtain ⟨cv, hcv, mr, mb, alloced, freed, owned', v', heff, hmut_ok, hown_alloc, hownf, hpost, hnt, hInv'⟩ :=
      hpostImp v owned m os args ret m' os' hInv hcp hawt' hmodS hpo
    have hq : Q cv m' os' := by
      refine ⟨owned', v', hpost, hnt, hInv', hownf, OSLocalEffect.to_osStepPreserved heff,
        ?_, OSLocalEffect.to_noHeapLeak heff hown_alloc, hempty_inv v' owned' m' os' hInv'⟩
      refine OSLocalEffect.to_framePreserved heff (fun b hsome hna => ⟨?_, ?_, ?_, ?_, ?_⟩)
        (fun b _ hna ha => hna (Or.inr (Or.inl (hown_alloc b ha))))
      · exact fun htr => hna (hmut_ok b hsome (Or.inl htr))
      · exact fun hmb => hna (hmut_ok b hsome (Or.inr (Or.inl hmb)))
      · exact fun hfr => hna (hmut_ok b hsome (Or.inr (Or.inr hfr)))
      · exact fun herr => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl herr)))))
      · exact fun hstr => False.elim (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hstr)))))))
    have hdet_ret : Sem.stepDet prog Zlib.Spec.zlibPointerConfig
        (.running (.expr (.ret (.rval ret fspec.spec.retTy) []) .returnVal []) gEnv [] m' os' (.stop fn.retTy)) =
        some (.next (.returned cv m' os')) := by
      unfold Sem.stepDet; dsimp only [bind, Option.bind]
      by_cases hv : fn.retTy.isVoid = true
      · simp only [hv, ↓reduceIte] at hcv; subst hcv
        simp only [Sem.Cont.topRetTy, hv, ↓reduceIte, Sem.unwindReturn, freeStack_nil]
      · have hnv : fn.retTy.isVoid = false := Bool.eq_false_iff.mpr hv
        simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hcv
        simp only [Sem.Cont.topRetTy, hnv, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
          hcv, Option.map_some, freeStack_nil]
    exact C99.Proof.WPTerm.of_det hdet_ret (.returned hq)
  exact ⟨hwp.safe, fun _ => hwp.terminatesSafely, fun _ _ _ hstar => hwp.post hstar⟩

/-- The `deflateParams_safe` field of `FrozenDeflateExportSpecs`; remaining: `DapVC`, `DapFrame`,
`DapSafeObl` (and the `deflate` spec parameter `fd`). -/
theorem deflateParams_safe_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (fd : DapDeflateSpec prog gEnv m0 os0 userExt)
    (hfr : DapFrame prog gEnv m0 os0) (hvc : DapVC h userExt fd)
    (hobl : DapSafeObl prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateParams_contract :=
  dap2_to_contractSafe_inv (deflateParamsSpec_of h userExt fd hfr hvc) rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_deflateParams rfl
    (fun p hp => by
      simp [deflateTU_fn_deflateParams] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    hobl.preImp (fun v owned m os args ret m' os' hInv hcp hawt _ hpo =>
      hobl.postImp v owned m os args ret m' os' hInv hcp hawt hpo)

end Zlib.Proof.DeflateApiParams
