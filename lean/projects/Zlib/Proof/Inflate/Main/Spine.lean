import Zlib.Proof.Inflate.Main.MidVC

/-!
# `Zlib.Proof.InflateMainSpine` — a `CallSafeSpec` from a `ModeW`-level body obligation

`IfBodyObl prog ext fn pre post`: for every call state satisfying `pre`, the function body is safe
(`ModeW`, both modes) from the parameter-entry state under the `fnEntryPost` continuation.
`ifSafeSpecOfBody` turns it (with the contract's framing fields `pre_mono` / `post_stack` and the
upward closure `hpost_ext` of the post) into a `CallSafeSpec`, and `ifFrozenSafeSpecOfBody` into a
`FrozenCallSafeSpec`.  This is the `vcFn_call_sound` route of `VCGen` with the body
proved at the `ModeW` level instead of by a whole-function VC.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (ModeW)

/-- The body obligation. -/
def IfBodyObl (prog : Prog) (ext : ExtHandler) (fn : FnDef)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Prop :=
  ∀ m os coerced, pre m os coerced →
    ∀ {strict : Bool} {W : (Val → Mem → OSState → Prop) → RunState → Prop},
      ModeW prog zlibPointerConfig ext strict W → (strict = true → os.readBudget.isSome = true) →
    ∀ (Q : Val → Mem → OSState → Prop) (cur' : FrameScope) (callEnv : Env) (callBlks : List BlockId)
      (m' : Mem) (k : Cont),
    Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
      (fnEntryState fn m os coerced) callEnv callBlks m' →
    ContOKGen prog zlibPointerConfig W ((prog.fnStatics fn.name) ++ prog.globalEnv) Q fn.retTy []
      (fnEntryPost fn post m os coerced) k →
    W Q (.running (.stmt fn.body) callEnv callBlks m' os k)

theorem ifs_call_aux {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hrules : WPRules prog cfg ext W)
    (hof_call : ∀ {s sym fnTy fn argVals coerced fs ctx env blks m os k Q},
      Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
      prog.fns sym = some fn →
      Sem.internalCallCompatible fnTy fn = true →
      Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced →
      (∃ callEnv0 callBlks0 m0',
        Sem.pushCallParams prog.tags m (fun _ => 0) 0
          (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
            some (callEnv0, callBlks0, m0')) →
      (∀ base callEnv callBlks m',
        Sem.pushCallParams prog.tags m base 0
          (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
            some (callEnv, callBlks, m') →
        W Q (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k))) →
      W Q s)
    {fn : FnDef} {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hd : Sem.stepDet prog cfg s = some (.callFn fn.name fnTy argVals fs ctx env blks m os k))
    (hsig : Sem.internalCallCompatible fnTy fn = true)
    (hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced)
    (hcont : ∀ rv m' os', post m os coerced rv m' os' →
      W Q (.running (.expr (.ret (.rval rv fn.retTy) fs) ctx []) env blks m' os' k))
    (hbody : ∀ {cur' : FrameScope} {callEnv : Env} {callBlks : List BlockId} {m' : Mem},
      Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
        (fnEntryState fn m os coerced) callEnv callBlks m' →
      ContOKGen prog cfg W ((prog.fnStatics fn.name) ++ prog.globalEnv) Q fn.retTy []
        (fnEntryPost fn post m os coerced) (.callFrame env blks fn.retTy fn.body fs ctx k) →
      W Q (.running (.stmt fn.body) callEnv callBlks m' os
        (.callFrame env blks fn.retTy fn.body fs ctx k))) :
    W Q s := by
  obtain ⟨_, hvt⟩ := coerceCallArgs_scalar hsc hco
  have hr_init := Refines.init prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) m os
  obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
    ((prog.fnStatics fn.name) ++ prog.globalEnv) []
    { regs := [], stack := [], mem := m, os := os }
    ((prog.fnStatics fn.name) ++ prog.globalEnv) [] m 0 hr_init rfl
    (fn.params.zip (coerced.take fn.params.length)) hvt
  refine hof_call hd hfn hsig hco ⟨cEnv0, cBlks0, cm0', hpush0⟩ fun _ callEnv callBlks m' hpush => ?_
  obtain ⟨cur', hr'⟩ := hr_init.of_pushCallParams rfl hvt hpush
  have hr'' : Refines prog.tags ((prog.fnStatics fn.name) ++ prog.globalEnv) cur' []
      (fnEntryState fn m os coerced) callEnv callBlks m' := by
    simpa only [fnEntryState, List.append_nil] using hr'
  exact hbody hr'' (ContOKGen.callFrame (hrules := hrules) (hpost_ext m os coerced) hret_ty env blks fs ctx k hcont)

/-- `CallSafeSpec` from the body obligation. -/
noncomputable def ifSafeSpecOfBody {prog : Prog} {ext : ExtHandler} (fn : FnDef)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false)
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      pre m_clean os args →
      post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val}
      (bs : List BlockId),
      m_clean.nextBlock ≤ m.nextBlock →
      (∀ b ∈ bs, m_clean.blocks b = none) →
      (∀ b, b ∉ bs → m.blocks b = m_clean.blocks b) →
      (∀ b ∈ bs, b < m.nextBlock) →
      (∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack) →
      pre m_clean os args →
      post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hbody : IfBodyObl prog ext fn pre post)
    (cert : Sem.internalContractOK fn = true := by first | assumption | rfl) :
    VCGen.CallSafeSpec prog zlibPointerConfig ext where
  sym := fn.name
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  variadic := fn.variadic
  pre := pre
  post := post
  pre_mono := hpre_mono
  post_stack := hpost_stack
  post_drop := hpost_drop
  sound_safe := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd shape params hco hpre hcont
    exact ifs_call_aux (WPRules.safeUntil prog zlibPointerConfig ext R)
      SafeUntil.of_call_internal
      hfn hsc (Or.inl hret_ty) hpost_ext hd (Sem.internalContractOK.compatible cert shape params) hco hcont
      (fun hr hk => hbody m os args hpre (ModeW.safe R) (fun h => absurd h Bool.false_ne_true) Q _ _ _ _ _ hr hk)
  sound_term := by
    intro s fnTy ptys argVals args fs ctx env blks m os k Q hb hd shape params hco hpre hcont
    exact ifs_call_aux (WPRules.wpTerm prog zlibPointerConfig ext)
      WPTerm.of_call_internal
      hfn hsc (Or.inl hret_ty) hpost_ext hd (Sem.internalContractOK.compatible cert shape params) hco hcont
      (fun hr hk => hbody m os args hpre ModeW.term (fun _ => hb) Q _ _ _ _ _ hr hk)

end Zlib.Proof.InflateMain
