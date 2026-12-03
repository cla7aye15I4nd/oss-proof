import Zlib.Proof.Infback.Main.Main6

/-!
# `Zlib.Proof.InfbackMain7` — function-entry plumbing: `IbPrologueW` from the body-level `IbBodyW`

`IbBodyW` is the prologue obligation stated over a `Refines` entry state (parameters in registers,
empty stack, symbolic memory = caller memory) and the `ContOKGen.callFrame` continuation with the
upward-closed return postcondition `IbPostC`.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ModeW.returned {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW prog cfg ext strict W) {Q : Val → Mem → OSState → Prop} {v : Val} {m : Mem}
    {os : OSState} (hq : Q v m os) : W Q (.returned v m os) := by
  cases hm with
  | term => exact .returned hq
  | safe R => exact SafeUntil.returned hq

theorem ib_stepDet_ret_stop (prog : Prog) (cfg : PointerConfig)
    (env : Env) (rty rt : CTy) (v cv : Val) (m : Mem) (os : OSState)
    (hnot : rt.isVoid = false) (hcast : Sem.castVal m rt v = some cv) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval v rty) []) .returnVal []) env [] m os (.stop rt)) =
      some (.next (.returned cv m os)) := by
  unfold Sem.stepDet
  dsimp only [bind, Option.bind]
  simp only [Sem.Cont.topRetTy, hnot, Bool.false_eq_true, ↓reduceIte, Sem.unwindReturn,
    hcast, Option.map_some, freeStack_nil]

/-- Upward-closed return postcondition (stable under `nextBlock` growth with equal blocks). -/
def IbPostC (Q : Val → Mem → OSState → Prop) :
    Mem → OSState → List Val → Val → Mem → OSState → Prop :=
  fun _ _ _ rv m' os' => ∀ m'' : Mem, (∀ b, m''.blocks b = m'.blocks b) → m'.nextBlock ≤ m''.nextBlock →
    ∃ cv, Sem.castVal m'' (.int .i32) rv = some cv ∧ Q cv m'' os'

theorem ib_params_scalar {prog : Prog} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false args) :
    ∀ pv ∈ infbackTU_fn_inflateBack.params.zip args, ValScalarTyped pv.1.ty pv.2 := by
  obtain ⟨a0, a1, a2, a3, a4, rfl, h0, h1, h2, h3, h4⟩ := argsWellTyped_5 hawt
  intro pv hpv
  simp only [infbackTU_fn_inflateBack, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hpv
  rcases hpv with rfl | rfl | rfl | rfl | rfl
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h0
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h1
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h2
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h3
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h4

/-- Body-level prologue obligation (statements 0..24 and the `IbCtx` / `IbLoopInv` construction). -/
def IbBodyW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite userIn : BlockSet) (userExt : ExtHandler) : Prop :=
  (∀ ctx : IbCtx, IbTailOK ctx) →
  ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    IbCbPre prog m0 userWrite userIn userExt v owned m args →
    inflateBack_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog inflateBack_contract.paramTys false args →
    (∀ a ∈ args, Zlib.Spec.DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) →
    StreamCallGuard prog.tags owned v m inflateBack_contract args →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig (zlibExt userExt) strict W →
      (strict = true → os.readBudget.isSome = true) →
    ∀ (Q : Val → Mem → OSState → Prop) (cur : FrameScope) (env : Env) (blks : List BlockId) (m1 : Mem)
      (k : Cont),
    Refines prog.tags (prog.fnStatics "inflateBack" ++ prog.globalEnv) cur []
      { regs := (infbackTU_fn_inflateBack.params.zip args).reverse.map
          (fun pv => (pv.1.name, pv.2, pv.1.ty)) ++ [], stack := [], mem := m, os := os }
      env blks m1 →
    ContOKGen prog zlibPointerConfig W (prog.fnStatics "inflateBack" ++ prog.globalEnv) Q
      infbackTU_fn_inflateBack.retTy []
      (fnEntryPost infbackTU_fn_inflateBack (IbPostC (fun ret m' os' => ∃ owned' v',
          inflateBack_contract.post prog.tags owned v m args ret m' v' ∧
          (∀ key k, (key, k) ∈ v.streams →
            (args[0]? ≠ some (.ptr key.1 key.2) ∨
              (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
               | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
            m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
            m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
          ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
          Zlib.Spec.OwnershipStep m m' owned owned' ∧
          Zlib.Spec.OSStepPreserved m os os' ∧
          FramePreserved m m' (fun b =>
            owned b ∨ owned' b ∨ inflateBack_contract.modSet prog.tags owned v m args b ∨
            (userWrite b ∨ userIn b) ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
          NoHeapLeak m m' owned' ∧
          (v'.isEmpty → ∀ b, ¬ owned' b))) m os args) k →
    W Q (.running (.stmt infbackTU_fn_inflateBack.body) env blks m1 os k)

theorem ibPrologueW_of_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (hbody : IbBodyW prog gEnv m0 os0 userWrite userIn userExt) :
    IbPrologueW prog gEnv m0 os0 userWrite userIn userExt := by
  intro htl v owned m os args base callEnv callBlks m1 hInv hcbp hpre hawt hdisj hmodStream hpush strict W hm hb
  let env0 := prog.fnStatics "inflateBack" ++ prog.globalEnv
  have hr0 : Refines prog.tags env0 [] [] ⟨[], [], m, os⟩ env0 [] m :=
    { env_eq := rfl, blks_eq := rfl, nodup_blks := List.nodup_nil
      disjoint_names := fun _ => Or.inl rfl, nextBlock_le := Nat.le_refl _
      slots_absent := fun _ h => (List.not_mem_nil h).elim
      blocks_agree := fun _ _ => rfl, regs_match := SlotsMatch.nil, stk_match := StkMatch.nil }
  obtain ⟨cur', hr'⟩ := Refines.of_pushCallParams hr0 rfl (ib_params_scalar hawt) hpush
  refine hbody htl v owned m os args hInv hcbp hpre hawt hdisj hmodStream hm hb _ cur' callEnv callBlks m1 _ hr' ?_
  refine ContOKGen.callFrame (hrules := hm.rules) ?_ (Or.inl rfl) gEnv [] [] .returnVal _ ?_
  · intro rv ma mb os' hle heq hp m'' hb'' hle''
    exact hp m'' (fun b => (hb'' b).trans (heq b)) (Nat.le_trans hle hle'')
  · intro rv m' os' hp
    obtain ⟨cv, hcv, hq⟩ := hp m' (fun _ => rfl) (Nat.le_refl _)
    exact hm.rules.of_det_state (ib_stepDet_ret_stop prog zlibPointerConfig gEnv _ _ rv cv m' os'
      rfl hcv) (hm.returned hq)

/-- `inflateBack_safe` from `LenTailW` and the body-level prologue. -/
theorem inflateBack_safe_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (htail : ∀ (ctx : IbCtx) strict, LenTailW ctx strict)
    (hbody : IbBodyW prog gEnv m0 os0 userWrite userIn userExt) :
    ContractSafeCbLocal (IbCbPre prog m0 userWrite userIn userExt) prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b)
      Zlib.Infback.inflateBack_contract :=
  inflateBack_safe' h htail (ibPrologueW_of_body hbody)

end Zlib.Proof.Infback
