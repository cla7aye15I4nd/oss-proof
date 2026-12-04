import SepLogic.SafeN
import SepLogic.Spec
import Libpsl.Proof.Psl.Sep.BlockSim

/-!
# Lifting Top-Level Function Safety to Arbitrary Caller Continuations (`CallFrameLift`)

Given a function `fn` whose top-level call-frame execution
`s_top = .running (.stmt fn.body) callEnv callBlks m os (.callFrame [] [] fn.retTy fn.body [] .returnVal (.stop fn.retTy))`
is `Safe prog cfg ext s_top` and satisfies postcondition `Q rv m' os'` on every returning trace,
`safeN_callFrame_of_top_safe` lifts that safety to `SafeN prog cfg ext n` inside ANY caller
continuation `.callFrame re rb fn.retTy fn.body fs ctx kCaller`.

Used by `LoaderErrno.lean` to lift `psl_load_fp` (whose top-level `ErrnoSlot` preservation comes
from `BlockSimStep.star_sim_id`) directly into `FnValid` for `pslLoadFpErrnoSpec`.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Proof C99.Logic

/-- Replace the unique bottom call frame `.callFrame _ _ _ _ _ _ (.stop _)` with `rep`. -/
def contSwapBase (rep : Cont) : Cont → Cont
  | .callFrame _ _ _ _ _ _ (.stop _) => rep
  | .stmts ss k => .stmts ss (contSwapBase rep k)
  | .blockEnd e b k => .blockEnd e b (contSwapBase rep k)
  | .loop c s b d k => .loop c s b d (contSwapBase rep k)
  | .switchCont k => .switchCont (contSwapBase rep k)
  | .callFrame e b rt fb fs ctx k => .callFrame e b rt fb fs ctx (contSwapBase rep k)
  | .stop rt => .stop rt

/-- Continuation `k` terminates in the canonical top-level frame for `(rt, fnBody)`. -/
def HasBaseFrame (rt : CTy) (fnBody : CStmt) : Cont → Prop
  | .callFrame re rb rt' fb' fs' ctx' (.stop rt'') =>
      re = [] ∧ rb = [] ∧ rt' = rt ∧ fb' = fnBody ∧ fs' = [] ∧ ctx' = .returnVal ∧ rt'' = rt
  | .stmts _ k | .blockEnd _ _ k | .loop _ _ _ _ k | .switchCont k => HasBaseFrame rt fnBody k
  | .callFrame _ _ _ _ _ _ k => HasBaseFrame rt fnBody k
  | .stop _ => False

private theorem hasBaseFrame_ne_stop {rt : CTy} {fnBody : CStmt} {k : Cont}
    (h : HasBaseFrame rt fnBody k) : ∀ rt0, k ≠ .stop rt0 := by
  intro rt0 hEq; subst hEq; exact h

private theorem contSwapBase_callFrame_nested {rep : Cont} {e : Env} {b : List BlockId}
    {rt : CTy} {fb : CStmt} {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont}
    (hns : ∀ rt0, k ≠ .stop rt0) :
    contSwapBase rep (.callFrame e b rt fb fs ctx k) =
      .callFrame e b rt fb fs ctx (contSwapBase rep k) := by
  cases k with
  | stop rt0 => exact absurd rfl (hns rt0)
  | stmts _ _ | blockEnd _ _ _ | loop _ _ _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ => rfl

theorem HasBaseFrame.topRetTy_swap {rt : CTy} {fnBody : CStmt} {re : Env} {rb : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont} {k : Cont}
    (h : HasBaseFrame rt fnBody k) :
    (contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k).topRetTy = k.topRetTy := by
  induction k with
  | stop _ => exact h.elim
  | stmts _ _ ih | blockEnd _ _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih h
  | callFrame _ _ _ _ _ _ rest _ =>
    cases rest with
    | stop _ => obtain ⟨_, _, rfl, _, _, _, _⟩ := h; rfl
    | stmts _ _ | blockEnd _ _ _ | loop _ _ _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ => rfl

private theorem unwindBreak_swapBase_eq {rt : CTy} {fnBody : CStmt}
    {re : Env} {rb : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    {m : Mem} {env : Env} {blks : List BlockId} {k : Cont} :
    let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
    Sem.unwindBreak m env blks (contSwapBase rep k) =
      (Sem.unwindBreak m env blks k).map fun (e', b', m', k') => (e', b', m', contSwapBase rep k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts _ _ ih => exact ih
  | blockEnd _ _ _ ih => exact ih
  | loop _ _ _ _ _ => rfl
  | switchCont _ => rfl
  | callFrame _ _ _ _ _ _ rest _ => cases rest <;> rfl

private theorem unwindBreak_hasBaseFrame {rt : CTy} {fnBody : CStmt}
    {m m' : Mem} {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    (hk : HasBaseFrame rt fnBody k)
    (hu : Sem.unwindBreak m env blks k = some (env', blks', m', k')) :
    HasBaseFrame rt fnBody k' := by
  induction k generalizing m env blks with
  | stop _ => exact hk.elim
  | stmts _ _ ih | blockEnd _ _ _ ih => exact ih hk hu
  | loop _ _ _ _ _ | switchCont _ => cases hu; exact hk
  | callFrame _ _ _ _ _ _ _ _ => cases hu

private theorem unwindContinue_swapBase_eq {rt : CTy} {fnBody : CStmt}
    {re : Env} {rb : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    {m : Mem} {env : Env} {blks : List BlockId} {k : Cont} :
    let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
    Sem.unwindContinue m env blks (contSwapBase rep k) =
      (Sem.unwindContinue m env blks k).map fun (c?, stp?, b, d, e', b', m', k') =>
        (c?, stp?, b, d, e', b', m', contSwapBase rep k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts _ _ ih | blockEnd _ _ _ ih | switchCont _ ih => exact ih
  | loop _ _ _ _ _ => rfl
  | callFrame _ _ _ _ _ _ rest _ => cases rest <;> rfl

private theorem unwindContinue_hasBaseFrame {rt : CTy} {fnBody : CStmt}
    {m m' : Mem} {env env' : Env} {blks blks' : List BlockId} {k k' : Cont}
    {c? stp? : Option CExpr} {body : CStmt} {isDo : Bool}
    (hk : HasBaseFrame rt fnBody k)
    (hu : Sem.unwindContinue m env blks k = some (c?, stp?, body, isDo, env', blks', m', k')) :
    HasBaseFrame rt fnBody k' := by
  induction k generalizing m env blks with
  | stop _ => exact hk.elim
  | stmts _ _ ih | blockEnd _ _ _ ih | switchCont _ ih => exact ih hk hu
  | loop _ _ _ _ _ => cases hu; exact hk
  | callFrame _ _ _ _ _ _ _ _ => cases hu

mutual
private theorem findInStmts_swapBase_eq (rep : Cont) (lbl : String) (env : Env)
    (blks : List BlockId) (kBlk : Cont) : ∀ ss : List CStmt,
    Sem.findInStmts lbl env blks (contSwapBase rep kBlk) ss =
      (Sem.findInStmts lbl env blks kBlk ss).map fun (s', e', b', k') => (s', e', b', contSwapBase rep k')
  | [] => rfl
  | hd :: tl => by
    have hk' : (if tl.isEmpty then contSwapBase rep kBlk else Cont.stmts tl (contSwapBase rep kBlk)) =
        contSwapBase rep (if tl.isEmpty then kBlk else Cont.stmts tl kBlk) := by
      cases tl <;> rfl
    change (match Sem.findInStmt lbl env blks hd (if tl.isEmpty then contSwapBase rep kBlk else Cont.stmts tl (contSwapBase rep kBlk)) with
      | some res => some res
      | none => Sem.findInStmts lbl env blks (contSwapBase rep kBlk) tl) =
      (match Sem.findInStmt lbl env blks hd (if tl.isEmpty then kBlk else Cont.stmts tl kBlk) with
      | some res => some res
      | none => Sem.findInStmts lbl env blks kBlk tl).map _
    rw [hk', findInStmt_swapBase_eq rep lbl env blks _ hd]
    cases Sem.findInStmt lbl env blks hd (if tl.isEmpty then kBlk else Cont.stmts tl kBlk) with
    | some _ => rfl
    | none => exact findInStmts_swapBase_eq rep lbl env blks kBlk tl
termination_by ss => sizeOf ss

private theorem findInStmt_swapBase_eq (rep : Cont) (lbl : String) (env : Env)
    (blks : List BlockId) (k : Cont) : ∀ s : CStmt,
    Sem.findInStmt lbl env blks s (contSwapBase rep k) =
      (Sem.findInStmt lbl env blks s k).map fun (s', e', b', k') => (s', e', b', contSwapBase rep k')
  | .labelStmt l body => by
    change (if l == lbl then some (body, env, blks, contSwapBase rep k)
            else Sem.findInStmt lbl env blks body (contSwapBase rep k)) =
           (if l == lbl then some (body, env, blks, k)
            else Sem.findInStmt lbl env blks body k).map _
    by_cases h : (l == lbl) = true
    · simp [h]
    · simp [h, findInStmt_swapBase_eq rep lbl env blks k body]
  | .block ss => findInStmts_swapBase_eq rep lbl env [] (.blockEnd env blks k) ss
  | .ifStmt c t f? => by
    rw [findInStmt_ifStmt, findInStmt_ifStmt, findInStmt_swapBase_eq rep lbl env blks k t]
    cases Sem.findInStmt lbl env blks t k with
    | some _ => rfl
    | none =>
      cases f? with
      | none => rfl
      | some f => exact findInStmt_swapBase_eq rep lbl env blks k f
  | .whileStmt c body => findInStmt_swapBase_eq rep lbl env blks (.loop (some c) none body false k) body
  | .doWhileStmt body c => findInStmt_swapBase_eq rep lbl env blks (.loop (some c) none body true k) body
  | .forStmt _ c? stp? body => findInStmt_swapBase_eq rep lbl env blks (.loop c? stp? body false k) body
  | .switchStmt _ body => findInStmt_swapBase_eq rep lbl env blks (.switchCont k) body
  | .caseStmt _ body => findInStmt_swapBase_eq rep lbl env blks k body
  | .defaultStmt body => findInStmt_swapBase_eq rep lbl env blks k body
  | .nop | .fallthrough | .expr _ | .decl _ | .decls _ | .breakStmt | .continueStmt
  | .returnStmt _ | .gotoStmt _ | .asmStmt _ _ _ _ => rfl
termination_by s => sizeOf s
end

mutual
private theorem findInStmts_hasBaseFrame {rt : CTy} {fnBody : CStmt} (lbl : String) (env : Env)
    (blks : List BlockId) (kBlk : Cont) (hk : HasBaseFrame rt fnBody kBlk) :
    ∀ (ss : List CStmt) {s' e' b' k'},
      Sem.findInStmts lbl env blks kBlk ss = some (s', e', b', k') → HasBaseFrame rt fnBody k'
  | [], _, _, _, _, h => by cases h
  | hd :: tl, s', e', b', k', h => by
    have hk' : HasBaseFrame rt fnBody (if tl.isEmpty then kBlk else .stmts tl kBlk) := by
      cases tl <;> exact hk
    change (match Sem.findInStmt lbl env blks hd (if tl.isEmpty then kBlk else Cont.stmts tl kBlk) with
      | some res => some res
      | none => Sem.findInStmts lbl env blks kBlk tl) = some (s', e', b', k') at h
    cases hf : Sem.findInStmt lbl env blks hd (if tl.isEmpty then kBlk else Cont.stmts tl kBlk) with
    | some res =>
      rw [hf] at h; cases h
      exact findInStmt_hasBaseFrame lbl env blks _ hk' hd hf
    | none =>
      rw [hf] at h
      exact findInStmts_hasBaseFrame lbl env blks kBlk hk tl h
termination_by ss => sizeOf ss

private theorem findInStmt_hasBaseFrame {rt : CTy} {fnBody : CStmt} (lbl : String) (env : Env)
    (blks : List BlockId) (k : Cont) (hk : HasBaseFrame rt fnBody k) :
    ∀ (s : CStmt) {s' e' b' k'},
      Sem.findInStmt lbl env blks s k = some (s', e', b', k') → HasBaseFrame rt fnBody k'
  | .labelStmt l body, s', e', b', k', h => by
    change (if l == lbl then some (body, env, blks, k) else Sem.findInStmt lbl env blks body k) = some _ at h
    by_cases he : (l == lbl) = true
    · simp [he] at h; rcases h with ⟨_, _, _, rfl⟩; exact hk
    · simp [he] at h; exact findInStmt_hasBaseFrame lbl env blks k hk body h
  | .block ss, _, _, _, _, h => findInStmts_hasBaseFrame lbl env [] (.blockEnd env blks k) hk ss h
  | .ifStmt c t f?, _, _, _, _, h => by
    rw [findInStmt_ifStmt] at h
    cases ht : Sem.findInStmt lbl env blks t k with
    | some res => rw [ht] at h; cases h; exact findInStmt_hasBaseFrame lbl env blks k hk t ht
    | none =>
      rw [ht] at h
      cases f? with
      | none => cases h
      | some f => exact findInStmt_hasBaseFrame lbl env blks k hk f h
  | .whileStmt c body, _, _, _, _, h => findInStmt_hasBaseFrame lbl env blks (.loop (some c) none body false k) hk body h
  | .doWhileStmt body c, _, _, _, _, h => findInStmt_hasBaseFrame lbl env blks (.loop (some c) none body true k) hk body h
  | .forStmt _ c? stp? body, _, _, _, _, h => findInStmt_hasBaseFrame lbl env blks (.loop c? stp? body false k) hk body h
  | .switchStmt _ body, _, _, _, _, h => findInStmt_hasBaseFrame lbl env blks (.switchCont k) hk body h
  | .caseStmt _ body, _, _, _, _, h => findInStmt_hasBaseFrame lbl env blks k hk body h
  | .defaultStmt body, _, _, _, _, h => findInStmt_hasBaseFrame lbl env blks k hk body h
  | .nop, _, _, _, _, h | .fallthrough, _, _, _, _, h | .expr _, _, _, _, _, h
  | .decl _, _, _, _, _, h | .decls _, _, _, _, _, h | .breakStmt, _, _, _, _, h
  | .continueStmt, _, _, _, _, h | .returnStmt _, _, _, _, _, h | .gotoStmt _, _, _, _, _, h
  | .asmStmt _ _ _ _, _, _, _, _, h => by cases h
termination_by s => sizeOf s
end

private theorem gotoInCont_swapBase_eq {rt : CTy} {fnBody : CStmt}
    {re : Env} {rb : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    (lbl : String) {m : Mem} {env : Env} {blks : List BlockId} {k : Cont}
    (hk : HasBaseFrame rt fnBody k) :
    let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
    Sem.gotoInCont lbl m env blks (contSwapBase rep k) =
      (Sem.gotoInCont lbl m env blks k).map fun (s', e', b', m', k') => (s', e', b', m', contSwapBase rep k') := by
  let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
  induction k generalizing m env blks with
  | stop _ => exact hk.elim
  | stmts ss rest ih =>
    dsimp only [Sem.gotoInCont, contSwapBase]
    rw [findInStmts_swapBase_eq rep lbl env blks rest ss]
    cases Sem.findInStmts lbl env blks rest ss with
    | some _ => rfl
    | none => exact ih hk
  | blockEnd _ _ _ ih | switchCont _ ih => exact ih hk
  | loop c? stp? body isDo rest ih =>
    dsimp only [Sem.gotoInCont, contSwapBase]
    rw [show Cont.loop c? stp? body isDo (contSwapBase rep rest) = contSwapBase rep (.loop c? stp? body isDo rest) from rfl]
    rw [findInStmt_swapBase_eq rep lbl env blks (.loop c? stp? body isDo rest) body]
    cases Sem.findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some _ => rfl
    | none => exact ih hk
  | callFrame re0 rb0 rt0 fb0 fs0 ctx0 rest _ =>
    cases rest with
    | stop rt1 =>
      rcases hk with ⟨rfl, rfl, hrt, hfb, rfl, rfl, hrt1⟩
      cases hrt; cases hfb; cases hrt1
      dsimp only [Sem.gotoInCont, contSwapBase]
      have hcf : Cont.callFrame re rb rt fnBody fs ctx kCaller =
          contSwapBase rep (.callFrame [] [] rt fnBody [] .returnVal (.stop rt)) := rfl
      rw [hcf, findInStmt_swapBase_eq rep lbl env blks (.callFrame [] [] rt fnBody [] .returnVal (.stop rt)) fnBody]
      cases Sem.findInStmt lbl env blks fnBody (.callFrame [] [] rt fnBody [] .returnVal (.stop rt)) <;> rfl
    | stmts ss0 r0 =>
      dsimp only [Sem.gotoInCont, contSwapBase]
      have hcf : Cont.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.stmts ss0 (contSwapBase rep r0)) =
          contSwapBase rep (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.stmts ss0 r0)) := rfl
      rw [hcf, findInStmt_swapBase_eq rep lbl env blks (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.stmts ss0 r0)) fb0]
      cases Sem.findInStmt lbl env blks fb0 (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.stmts ss0 r0)) <;> rfl
    | blockEnd e0 b0 r0 =>
      dsimp only [Sem.gotoInCont, contSwapBase]
      have hcf : Cont.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.blockEnd e0 b0 (contSwapBase rep r0)) =
          contSwapBase rep (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.blockEnd e0 b0 r0)) := rfl
      rw [hcf, findInStmt_swapBase_eq rep lbl env blks (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.blockEnd e0 b0 r0)) fb0]
      cases Sem.findInStmt lbl env blks fb0 (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.blockEnd e0 b0 r0)) <;> rfl
    | loop c0 s0 b0 d0 r0 =>
      dsimp only [Sem.gotoInCont, contSwapBase]
      have hcf : Cont.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.loop c0 s0 b0 d0 (contSwapBase rep r0)) =
          contSwapBase rep (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.loop c0 s0 b0 d0 r0)) := rfl
      rw [hcf, findInStmt_swapBase_eq rep lbl env blks (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.loop c0 s0 b0 d0 r0)) fb0]
      cases Sem.findInStmt lbl env blks fb0 (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.loop c0 s0 b0 d0 r0)) <;> rfl
    | switchCont r0 =>
      dsimp only [Sem.gotoInCont, contSwapBase]
      have hcf : Cont.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.switchCont (contSwapBase rep r0)) =
          contSwapBase rep (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.switchCont r0)) := rfl
      rw [hcf, findInStmt_swapBase_eq rep lbl env blks (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.switchCont r0)) fb0]
      cases Sem.findInStmt lbl env blks fb0 (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.switchCont r0)) <;> rfl
    | callFrame e1 b1 rt1 fb1 fs1 ctx1 r0 =>
      dsimp only [Sem.gotoInCont, contSwapBase]
      have hcf : Cont.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (contSwapBase rep (.callFrame e1 b1 rt1 fb1 fs1 ctx1 r0)) =
          contSwapBase rep (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.callFrame e1 b1 rt1 fb1 fs1 ctx1 r0)) := rfl
      rw [hcf, findInStmt_swapBase_eq rep lbl env blks (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.callFrame e1 b1 rt1 fb1 fs1 ctx1 r0)) fb0]
      cases Sem.findInStmt lbl env blks fb0 (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 (.callFrame e1 b1 rt1 fb1 fs1 ctx1 r0)) <;> rfl

private theorem gotoInCont_hasBaseFrame {rt : CTy} {fnBody : CStmt}
    {lbl : String} {m m' : Mem} {env env' : Env} {blks blks' : List BlockId}
    {k k' : Cont} {s' : CStmt}
    (hk : HasBaseFrame rt fnBody k)
    (hg : Sem.gotoInCont lbl m env blks k = some (s', env', blks', m', k')) :
    HasBaseFrame rt fnBody k' := by
  induction k generalizing m env blks with
  | stop _ => exact hk.elim
  | stmts ss rest ih =>
    dsimp only [Sem.gotoInCont] at hg
    cases hf : Sem.findInStmts lbl env blks rest ss with
    | some res => rw [hf] at hg; cases hg; exact findInStmts_hasBaseFrame lbl env blks rest hk ss hf
    | none => rw [hf] at hg; exact ih hk hg
  | blockEnd _ _ _ ih | switchCont _ ih => exact ih hk hg
  | loop c? stp? body isDo rest ih =>
    dsimp only [Sem.gotoInCont] at hg
    cases hf : Sem.findInStmt lbl env blks body (.loop c? stp? body isDo rest) with
    | some res => rw [hf] at hg; cases hg; exact findInStmt_hasBaseFrame lbl env blks (.loop c? stp? body isDo rest) hk body hf
    | none => rw [hf] at hg; exact ih hk hg
  | callFrame re0 rb0 rt0 fb0 fs0 ctx0 rest _ =>
    dsimp only [Sem.gotoInCont] at hg
    cases hf : Sem.findInStmt lbl env blks fb0 (.callFrame re0 rb0 rt0 fb0 fs0 ctx0 rest) with
    | some res => rw [hf] at hg; cases hg; exact findInStmt_hasBaseFrame lbl env blks _ hk fb0 hf
    | none => rw [hf] at hg; cases hg

private theorem unwindReturn_swapBase_cf {rt : CTy} {fnBody : CStmt}
    {re : Env} {rb : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    {m : Mem} {blks : List BlockId} {k : Cont}
    (hk : HasBaseFrame rt fnBody k) :
    let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
    (∃ re' rb' rt' m' fs' ctx' rk',
      HasBaseFrame rt fnBody rk' ∧
      Sem.unwindReturn m blks k = some (re', rb', rt', m', fs', ctx', rk') ∧
      Sem.unwindReturn m blks (contSwapBase rep k) = some (re', rb', rt', m', fs', ctx', contSwapBase rep rk')) ∨
    (∃ m',
      k.topRetTy = rt ∧
      Sem.unwindReturn m blks k = some ([], [], rt, m', [], .returnVal, .stop rt) ∧
      Sem.unwindReturn m blks (contSwapBase rep k) = some (re, rb, rt, m', fs, ctx, kCaller)) := by
  induction k generalizing m blks with
  | stop _ => exact hk.elim
  | stmts _ _ ih | blockEnd _ _ _ ih | loop _ _ _ _ _ ih | switchCont _ ih => exact ih hk
  | callFrame re0 rb0 rt0 fb0 fs0 ctx0 rest _ =>
    cases rest with
    | stop rt1 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hk
      exact .inr ⟨m.freeStack blks, rfl, rfl, rfl⟩
    | stmts ss0 r0 => exact .inl ⟨re0, rb0, rt0, m.freeStack blks, fs0, ctx0, .stmts ss0 r0, hk, rfl, rfl⟩
    | blockEnd e0 b0 r0 => exact .inl ⟨re0, rb0, rt0, m.freeStack blks, fs0, ctx0, .blockEnd e0 b0 r0, hk, rfl, rfl⟩
    | loop c0 s0 b0 d0 r0 => exact .inl ⟨re0, rb0, rt0, m.freeStack blks, fs0, ctx0, .loop c0 s0 b0 d0 r0, hk, rfl, rfl⟩
    | switchCont r0 => exact .inl ⟨re0, rb0, rt0, m.freeStack blks, fs0, ctx0, .switchCont r0, hk, rfl, rfl⟩
    | callFrame e1 b1 rt1 fb1 fs1 ctx1 r0 =>
      exact .inl ⟨re0, rb0, rt0, m.freeStack blks, fs0, ctx0, .callFrame e1 b1 rt1 fb1 fs1 ctx1 r0, hk, rfl, rfl⟩

/-- Outcome classification for `stepDet` on a swapped-base state relative to the top-level state. -/
private def SwapStepPost (prog : Prog) (cfg : PointerConfig)
    (rt : CTy) (fnBody : CStmt) (re : Env) (rb : List BlockId)
    (fs : List ExprFrame) (ctx : ExprCtx) (kCaller : Cont)
    (ctrl : Control) (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    Option DetStep → Prop
  | none => stepDet prog cfg (.running ctrl env blks m os k) = none
  | some (.next (.running ctrl' env' blks' m' os' k')) =>
      (∃ k1', HasBaseFrame rt fnBody k1' ∧
        k' = contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k1' ∧
        stepDet prog cfg (.running ctrl env blks m os k) =
          some (.next (.running ctrl' env' blks' m' os' k1'))) ∨
      (∃ rv rty, ctrl' = .expr (.ret (.rval rv rty) fs) ctx [] ∧
        env' = re ∧ blks' = rb ∧ k' = kCaller ∧
        (rty = rt ∨ (rt.isVoid = true ∧ rv = .void ∧ rty = .void)) ∧
        (rt.isVoid = false → rv = .undef ∨ ∃ m0 v, Sem.castVal m0 rt v = some rv) ∧
        stepDet prog cfg (.running ctrl env blks m os k) =
          some (.next (.running (.expr (.ret (.rval rv rty) []) .returnVal []) [] [] m' os' (.stop rt))))
  | some (.next (.returned _ _ _)) => False
  | some (.next .ub) => False
  | some (.allocStr str fs' ctx' mods' env' blks' m' os' k') =>
      k' = contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k ∧
      stepDet prog cfg (.running ctrl env blks m os k) =
        some (.allocStr str fs' ctx' mods' env' blks' m' os' k)
  | some (.allocLocal d init? rest env' blks' m' os' k') =>
      k' = contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k ∧
      stepDet prog cfg (.running ctrl env blks m os k) =
        some (.allocLocal d init? rest env' blks' m' os' k)
  | some (.callFn sym fnTy argVals fs' ctx' env' blks' m' os' k') =>
      k' = contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k ∧
      stepDet prog cfg (.running ctrl env blks m os k) =
        some (.callFn sym fnTy argVals fs' ctx' env' blks' m' os' k)
  | some (.readUndefInt ik rty fs' ctx' mods' env' blks' m' os' k') =>
      k' = contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k ∧
      stepDet prog cfg (.running ctrl env blks m os k) =
        some (.readUndefInt ik rty fs' ctx' mods' env' blks' m' os' k)

private theorem stepDet_ret_nil (prog : Prog) (cfg : PointerConfig) (v : Val) (ty : CTy)
    (ctx : ExprCtx) (mods : ModSet) (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) ctx mods) env blks m os k) =
      match ctx with
      | .discard => some (.next (.running (.stmt .nop) env blks m os k))
      | .returnVal =>
        if k.topRetTy.isVoid then some (.next (match Sem.unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
          | none => .returned .void (m.freeStack blks) os))
        else (Sem.castVal m k.topRetTy v).map fun cv => .next (match Sem.unwindReturn m blks k with
          | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval cv k.topRetTy) fs) rctx []) re rb m' os rk
          | none => .returned cv (m.freeStack blks) os)
      | .varInit d rest => some (.allocLocal d (some (.rval v ty)) rest env blks m os k)
      | .branch t f => (isTruthy v).map fun b => .next (.running (.stmt (if b then t else f)) env blks m os k)
      | .whileCond c body => (isTruthy v).map fun b =>
        .next (if b then .running (.stmt body) env blks m os (.loop (some c) none body false k)
               else .running (.stmt .nop) env blks m os k)
      | .doWhileCond body c => (isTruthy v).map fun b =>
        .next (if b then .running (.stmt body) env blks m os (.loop (some c) none body true k)
               else .running (.stmt .nop) env blks m os k)
      | .forCond c stp? body => (isTruthy v).map fun b =>
        .next (if b then .running (.stmt body) env blks m os (.loop (some c) stp? body false k)
               else .running (.stmt .nop) env blks m os k)
      | .forStep c? stp? body => some (.next (match c? with
        | some c => .running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k
        | none => .running (.stmt body) env blks m os (.loop none stp? body false k)))
      | .switchScrut body => (valAsInt? v).map fun (_, iv) =>
        .next (match findSwitchTarget iv body with
          | some tgt => .running (.stmt tgt) env blks m os (.switchCont k)
          | none => .running (.stmt .nop) env blks m os k) := by
  cases v <;> rfl

private theorem stepDet_swapBase_cf {prog : Prog} {cfg : PointerConfig}
    {rt : CTy} {fnBody : CStmt} {re : Env} {rb : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    {ctrl : Control} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hnotStruct : match rt.unqual with | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hk : HasBaseFrame rt fnBody k) :
    SwapStepPost prog cfg rt fnBody re rb fs ctx kCaller ctrl env blks m os k
      (stepDet prog cfg (.running ctrl env blks m os (contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k))) := by
  let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
  have hloop_eq : ∀ c? stp? body isDo e b m1 o1 k1, HasBaseFrame rt fnBody k1 →
      ∃ ctrl' env' blks' m' os' k1',
        HasBaseFrame rt fnBody k1' ∧
        loopNext c? stp? body isDo e b m1 o1 k1 = .running ctrl' env' blks' m' os' k1' ∧
        loopNext c? stp? body isDo e b m1 o1 (contSwapBase rep k1) =
          .running ctrl' env' blks' m' os' (contSwapBase rep k1') := by
    intro c? stp? body isDo e b m1 o1 k1 hk1
    cases isDo <;> cases stp? <;> cases c? <;> dsimp only [loopNext]
    all_goals first
      | exact ⟨_, _, _, _, _, k1, hk1, rfl, rfl⟩
      | exact ⟨_, _, _, _, _, .loop none none body false k1, hk1, rfl, rfl⟩
      | exact ⟨_, _, _, _, _, .loop none none body true k1, hk1, rfl, rfl⟩
      | exact ⟨_, _, _, _, _, .loop none _ body true k1, hk1, rfl, rfl⟩
  have hpure_ok : ∀ (es : ExprState) (ectx : ExprCtx) (mods : ModSet),
      (stepDet prog cfg (.running (.expr es ectx mods) env blks m os k) =
        (Sem.stepExprPure prog cfg env m mods es).map fun (es', m', mods') =>
          .next (.running (.expr es' ectx mods') env blks m' os k)) →
      SwapStepPost prog cfg rt fnBody re rb fs ctx kCaller (.expr es ectx mods) env blks m os k
        ((Sem.stepExprPure prog cfg env m mods es).map fun (es', m', mods') =>
          .next (.running (.expr es' ectx mods') env blks m' os (contSwapBase rep k))) := by
    intro es ectx mods hEq
    cases hp : Sem.stepExprPure prog cfg env m mods es with
    | none => dsimp only [Option.map, SwapStepPost]; rw [hEq, hp]; rfl
    | some pr =>
      rcases pr with ⟨es', m', mods'⟩
      exact .inl ⟨k, hk, rfl, by rw [hEq, hp]; rfl⟩
  cases ctrl with
  | expr es ectx mods =>
    cases es with
    | eval w e efs =>
      cases w with
      | lval => exact hpure_ok _ _ _ rfl
      | rval =>
        cases e with
        | strLit str => exact ⟨rfl, rfl⟩
        | _ => exact hpure_ok _ _ _ rfl
    | ret rv efs =>
      cases efs with
      | nil =>
        cases ectx with
        | discard => cases rv with | rval v _ => cases v <;> exact .inl ⟨k, hk, rfl, rfl⟩ | _ => exact .inl ⟨k, hk, rfl, rfl⟩
        | varInit d rest => cases rv with | rval v _ => cases v <;> exact ⟨rfl, rfl⟩ | _ => exact ⟨rfl, rfl⟩
        | branch t f =>
          cases rv <;> try rfl
          rename_i v ty
          rw [stepDet_ret_nil]; dsimp only
          cases ht : isTruthy v with
          | none => dsimp only [Option.map, SwapStepPost]; rw [stepDet_ret_nil]; simp only [ht, Option.map_none]
          | some b => exact .inl ⟨k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]⟩
        | whileCond c body =>
          cases rv <;> try rfl
          rename_i v ty
          rw [stepDet_ret_nil]; dsimp only
          cases ht : isTruthy v with
          | none => dsimp only [Option.map, SwapStepPost]; rw [stepDet_ret_nil]; simp only [ht, Option.map_none]
          | some b =>
            cases b with
            | false => exact .inl ⟨k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]; rfl⟩
            | true => exact .inl ⟨.loop (some c) none body false k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]; rfl⟩
        | doWhileCond body c =>
          cases rv <;> try rfl
          rename_i v ty
          rw [stepDet_ret_nil]; dsimp only
          cases ht : isTruthy v with
          | none => dsimp only [Option.map, SwapStepPost]; rw [stepDet_ret_nil]; simp only [ht, Option.map_none]
          | some b =>
            cases b with
            | false => exact .inl ⟨k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]; rfl⟩
            | true => exact .inl ⟨.loop (some c) none body true k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]; rfl⟩
        | forCond c stp? body =>
          cases rv <;> try rfl
          rename_i v ty
          rw [stepDet_ret_nil]; dsimp only
          cases ht : isTruthy v with
          | none => dsimp only [Option.map, SwapStepPost]; rw [stepDet_ret_nil]; simp only [ht, Option.map_none]
          | some b =>
            cases b with
            | false => exact .inl ⟨k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]; rfl⟩
            | true => exact .inl ⟨.loop (some c) stp? body false k, hk, rfl, by rw [stepDet_ret_nil]; simp only [ht, Option.map_some]; rfl⟩
        | forStep c? stp? body =>
          cases c? with
          | none => cases rv with | rval v _ => cases v <;> exact .inl ⟨.loop none stp? body false k, hk, rfl, rfl⟩ | _ => exact .inl ⟨.loop none stp? body false k, hk, rfl, rfl⟩
          | some c => cases rv with | rval v _ => cases v <;> exact .inl ⟨k, hk, rfl, rfl⟩ | _ => exact .inl ⟨k, hk, rfl, rfl⟩
        | switchScrut body =>
          cases rv <;> try rfl
          rename_i v ty
          rw [stepDet_ret_nil]; dsimp only
          cases hv : valAsInt? v with
          | none => dsimp only [Option.map, SwapStepPost]; rw [stepDet_ret_nil]; simp only [hv, Option.map_none]
          | some pr =>
            cases hsw : findSwitchTarget pr.2 body with
            | none =>
              dsimp only [Option.map]; rw [hsw]
              exact .inl ⟨k, hk, rfl, by rw [stepDet_ret_nil]; simp only [hv, Option.map_some, hsw]⟩
            | some tgt =>
              dsimp only [Option.map]; rw [hsw]
              exact .inl ⟨.switchCont k, hk, rfl, by rw [stepDet_ret_nil]; simp only [hv, Option.map_some, hsw]⟩
        | returnVal =>
          cases rv with
          | lval _ _ _ => rfl
          | structVal bs sty =>
            have hrtEq : (contSwapBase rep k).topRetTy = k.topRetTy := hk.topRetTy_swap
            have hu := unwindReturn_swapBase_cf (re := re) (rb := rb) (fs := fs) (ctx := ctx) (kCaller := kCaller) (m := m) (blks := blks) hk
            unfold stepDet; dsimp only; rw [hrtEq]
            cases hsu : k.topRetTy.unqual with
            | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
              simp only
              by_cases hlen : (bs.length == sizeofTy prog.tags k.topRetTy) = true
              · simp only [hlen, ↓reduceIte]
                rcases hu with ⟨re', rb', rt', m', fs', ctx', rk', hbf', hu1, hu2⟩ | ⟨m', hkRt, _, _⟩
                · rw [hu2]
                  exact .inl ⟨rk', hbf', rfl, by unfold stepDet; simp only [hsu, hlen, ↓reduceIte, hu1]⟩
                · rw [hkRt] at hsu; rw [hsu] at hnotStruct; exact False.elim hnotStruct
              · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
                dsimp only [SwapStepPost]; unfold stepDet; simp only [hsu, hlen, Bool.false_eq_true, ↓reduceIte]
            | _ =>
              dsimp only [SwapStepPost]; unfold stepDet; simp only [hsu]
          | rval v ty =>
            have hrtEq : (contSwapBase rep k).topRetTy = k.topRetTy := hk.topRetTy_swap
            have hu := unwindReturn_swapBase_cf (re := re) (rb := rb) (fs := fs) (ctx := ctx) (kCaller := kCaller) (m := m) (blks := blks) hk
            rw [stepDet_ret_nil]; dsimp only
            rw [hrtEq]
            by_cases hvd : k.topRetTy.isVoid = true
            · simp only [hvd, ↓reduceIte]
              rcases hu with ⟨re', rb', rt', m', fs', ctx', rk', hbf', hu1, hu2⟩ | ⟨m', hkRt, hu1, hu2⟩
              · rw [hu2]
                exact .inl ⟨rk', hbf', rfl, by rw [stepDet_ret_nil]; simp only [hvd, ↓reduceIte, hu1]⟩
              · have hrtVoid : rt.isVoid = true := hkRt ▸ hvd
                rw [hu2]
                exact .inr ⟨.void, .void, rfl, rfl, rfl, rfl, .inr ⟨hrtVoid, rfl, rfl⟩,
                  fun h => absurd hrtVoid (by simp [h]),
                  by rw [stepDet_ret_nil]; simp only [hvd, ↓reduceIte, hu1]⟩
            · simp only [hvd, Bool.false_eq_true, ↓reduceIte]
              cases hc : Sem.castVal m k.topRetTy v with
              | none => dsimp only [Option.map, SwapStepPost]; rw [stepDet_ret_nil]; simp only [hvd, Bool.false_eq_true, ↓reduceIte, hc, Option.map_none]
              | some cv =>
                simp only [Option.map_some]
                rcases hu with ⟨re', rb', rt', m', fs', ctx', rk', hbf', hu1, hu2⟩ | ⟨m', hkRt, hu1, hu2⟩
                · rw [hu2]
                  exact .inl ⟨rk', hbf', rfl, by rw [stepDet_ret_nil]; simp only [hvd, Bool.false_eq_true, ↓reduceIte, hc, Option.map_some, hu1]⟩
                · rw [hu2, hkRt]
                  exact .inr ⟨cv, rt, rfl, rfl, rfl, rfl, .inl rfl,
                    fun _ => .inr ⟨m, v, hkRt ▸ hc⟩,
                    by
                      rw [stepDet_ret_nil]
                      simp only [hvd, Bool.false_eq_true, ↓reduceIte, hc, Option.map_some, hu1]
                      rw [hkRt]⟩
      | cons f rest =>
        cases f with
        | callFnF args =>
          cases args with
          | nil =>
            cases rv with
            | rval v _ => cases v with
              | fnPtr _ => exact ⟨rfl, rfl⟩
              | _ => exact hpure_ok _ _ _ rfl
            | _ => exact hpure_ok _ _ _ rfl
          | cons _ _ =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact hpure_ok _ _ _ (stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp))
        | callArgF _ _ _ todo =>
          cases todo with
          | nil =>
            cases rv with
            | rval v _ => cases v <;> exact ⟨rfl, rfl⟩
            | _ => exact hpure_ok _ _ _ rfl
          | cons _ _ =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact hpure_ok _ _ _ (stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp))
        | derefF w =>
          cases w with
          | lval =>
            rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
            exact hpure_ok _ _ _ (stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp))
          | rval =>
            cases rv with
            | rval v pty =>
              cases v with
              | ptr pb poff =>
                dsimp only [stepDet]
                cases hp : Sem.stepExprPure prog cfg env m mods (.ret (.rval (.ptr pb poff) pty) (.derefF .rval :: rest)) with
                | some pr =>
                  rcases pr with ⟨_, _, _⟩
                  exact .inl ⟨k, hk, rfl, by unfold stepDet; simp only [hp]⟩
                | none =>
                  cases hu : undefUIntDeref? cfg prog.tags m mods pb poff pty with
                  | none => dsimp only [Option.map, SwapStepPost]; unfold stepDet; simp only [hp, hu, Option.map_none]
                  | some pr =>
                    rcases pr with ⟨ik, rty⟩
                    exact ⟨rfl, by unfold stepDet; simp only [hp, hu, Option.map_some]⟩
              | _ => exact hpure_ok _ _ _ rfl
            | _ => exact hpure_ok _ _ _ rfl
        | _ =>
          rw [stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
          exact hpure_ok _ _ _ (stepDet_ret_cons_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp))
  | stmt st =>
    cases st with
    | nop =>
      cases k with
      | stop _ => exact hk.elim
      | stmts ss rest =>
        cases ss with
        | nil => exact .inl ⟨rest, hk, rfl, rfl⟩
        | cons _ tl => exact .inl ⟨.stmts tl rest, hk, rfl, rfl⟩
      | switchCont rest => exact .inl ⟨rest, hk, rfl, rfl⟩
      | blockEnd se sb rest => exact .inl ⟨rest, hk, rfl, rfl⟩
      | loop c? stp? body isDo rest =>
        obtain ⟨ctrl', env', blks', m', os', k1', hk1', hl1, hl2⟩ := hloop_eq c? stp? body isDo env blks m os rest hk
        dsimp only [stepDet, contSwapBase]; rw [hl2]
        exact .inl ⟨k1', hk1', rfl, by dsimp only [stepDet]; rw [hl1]⟩
      | callFrame re0 rb0 rt0 fb0 fs0 ctx0 rest =>
        cases rest with
        | stop rt1 =>
          rcases hk with ⟨rfl, rfl, hrt, hfb, rfl, rfl, hrt1⟩
          cases hrt; cases hfb; cases hrt1
          dsimp only [stepDet, contSwapBase]
          exact .inr ⟨if rt.isVoid then .void else .undef, rt, rfl, rfl, rfl, rfl, .inl rfl,
            fun hnv => .inl (by simp [hnv]), rfl⟩
        | stmts ss0 r0 => exact .inl ⟨.stmts ss0 r0, hk, rfl, rfl⟩
        | blockEnd e0 b0 r0 => exact .inl ⟨.blockEnd e0 b0 r0, hk, rfl, rfl⟩
        | loop c0 s0 b0 d0 r0 => exact .inl ⟨.loop c0 s0 b0 d0 r0, hk, rfl, rfl⟩
        | switchCont r0 => exact .inl ⟨.switchCont r0, hk, rfl, rfl⟩
        | callFrame e1 b1 rt1 fb1 fs1 ctx1 r0 => exact .inl ⟨.callFrame e1 b1 rt1 fb1 fs1 ctx1 r0, hk, rfl, rfl⟩
    | fallthrough | expr _ | decl _ | ifStmt _ _ _ | whileStmt _ _
    | switchStmt _ _ | caseStmt _ _ | defaultStmt _ | labelStmt _ _ =>
      exact .inl ⟨k, hk, rfl, rfl⟩
    | doWhileStmt body c =>
      exact .inl ⟨.loop (some c) none body true k, hk, rfl, rfl⟩
    | asmStmt _ _ _ _ => rfl
    | decls ds =>
      cases ds with
      | nil => exact .inl ⟨k, hk, rfl, rfl⟩
      | cons d rest =>
        unfold stepDet; dsimp only
        by_cases hst : d.isStatic = true
        · simp only [hst, ↓reduceIte]; exact .inl ⟨k, hk, rfl, by unfold stepDet; simp only [hst, ↓reduceIte]⟩
        · simp only [hst, Bool.false_eq_true, ↓reduceIte]
          cases hi : d.init? with
          | none => exact ⟨rfl, by unfold stepDet; simp only [hst, Bool.false_eq_true, ↓reduceIte, hi]⟩
          | some iv =>
            cases iv with
            | expr e => exact .inl ⟨k, hk, rfl, by unfold stepDet; simp only [hst, Bool.false_eq_true, ↓reduceIte, hi]⟩
            | list _ | field _ _ | intSeq _ _ => exact .inl ⟨k, hk, rfl, by unfold stepDet; simp only [hst, Bool.false_eq_true, ↓reduceIte, hi]⟩
    | block ss =>
      cases ss with
      | nil => exact .inl ⟨k, hk, rfl, rfl⟩
      | cons hdS tl =>
        cases tl with
        | nil => exact .inl ⟨.blockEnd env blks k, hk, rfl, rfl⟩
        | cons _ _ => exact .inl ⟨.stmts _ (.blockEnd env blks k), hk, rfl, rfl⟩
    | forStmt init? c? stp? body =>
      cases init? with
      | some _ => exact .inl ⟨k, hk, rfl, rfl⟩
      | none =>
        cases c? with
        | some _ => exact .inl ⟨k, hk, rfl, rfl⟩
        | none => exact .inl ⟨.loop none stp? body false k, hk, rfl, rfl⟩
    | breakStmt =>
      have hu := unwindBreak_swapBase_eq (rt := rt) (fnBody := fnBody) (re := re) (rb := rb)
        (fs := fs) (ctx := ctx) (kCaller := kCaller) (m := m) (env := env) (blks := blks) (k := k)
      unfold stepDet; dsimp only
      rw [hu]
      cases hb : Sem.unwindBreak m env blks k with
      | none => dsimp only [Option.map, SwapStepPost]; unfold stepDet; simp only [hb, Option.map_none]
      | some res =>
        rcases res with ⟨e', b', m', k'⟩
        exact .inl ⟨k', unwindBreak_hasBaseFrame hk hb, rfl, by unfold stepDet; simp only [hb, Option.map_some]⟩
    | continueStmt =>
      have hu := unwindContinue_swapBase_eq (rt := rt) (fnBody := fnBody) (re := re) (rb := rb)
        (fs := fs) (ctx := ctx) (kCaller := kCaller) (m := m) (env := env) (blks := blks) (k := k)
      unfold stepDet; dsimp only
      rw [hu]
      cases hc : Sem.unwindContinue m env blks k with
      | none => dsimp only [Option.map, SwapStepPost]; unfold stepDet; simp only [hc, Option.map_none]
      | some res =>
        rcases res with ⟨c?, stp?, body, isDo, e', b', m', k'⟩
        have hbf' := unwindContinue_hasBaseFrame hk hc
        obtain ⟨ctrl', env', blks', m'', os'', k1', hk1', hl1, hl2⟩ := hloop_eq c? stp? body isDo e' b' m' os k' hbf'
        dsimp only [Option.map]
        rw [hl2]
        exact .inl ⟨k1', hk1', rfl, by unfold stepDet; simp only [hc, Option.map_some, hl1]⟩
    | gotoStmt lbl =>
      have hu := gotoInCont_swapBase_eq (rt := rt) (fnBody := fnBody) (re := re) (rb := rb)
        (fs := fs) (ctx := ctx) (kCaller := kCaller) lbl (m := m) (env := env) (blks := blks) hk
      unfold stepDet; dsimp only
      rw [hu]
      cases hg : Sem.gotoInCont lbl m env blks k with
      | none => dsimp only [Option.map, SwapStepPost]; unfold stepDet; simp only [hg, Option.map_none]
      | some res =>
        rcases res with ⟨s', e', b', m', k'⟩
        exact .inl ⟨k', gotoInCont_hasBaseFrame hk hg, rfl, by unfold stepDet; simp only [hg, Option.map_some]⟩
    | returnStmt e? =>
      cases e? with
      | some _ => exact .inl ⟨k, hk, rfl, rfl⟩
      | none =>
        have hrtEq : (contSwapBase rep k).topRetTy = k.topRetTy := hk.topRetTy_swap
        have hu := unwindReturn_swapBase_cf (re := re) (rb := rb) (fs := fs) (ctx := ctx) (kCaller := kCaller) (m := m) (blks := blks) hk
        unfold stepDet; dsimp only
        rw [hrtEq]
        by_cases hvd : k.topRetTy.isVoid = true
        · simp only [hvd, ↓reduceIte]
          rcases hu with ⟨re', rb', rt', m', fs', ctx', rk', hbf', hu1, hu2⟩ | ⟨m', hkRt, hu1, hu2⟩
          · rw [hu2]
            exact .inl ⟨rk', hbf', rfl, by unfold stepDet; simp only [hvd, ↓reduceIte, hu1]⟩
          · have hrtVoid : rt.isVoid = true := hkRt ▸ hvd
            rw [hu2]
            exact .inr ⟨.void, .void, rfl, rfl, rfl, rfl, .inr ⟨hrtVoid, rfl, rfl⟩,
              fun h => absurd hrtVoid (by simp [h]),
              by unfold stepDet; simp only [hvd, ↓reduceIte, hu1]⟩
        · dsimp only [hvd, Bool.false_eq_true, ↓reduceIte, SwapStepPost]; unfold stepDet; simp only [hvd, Bool.false_eq_true, ↓reduceIte]

private theorem freeStack_nil (m : Mem) : m.freeStack [] = m := by
  simp [Mem.freeStack]

/-- Inductive core: any state with `HasBaseFrame rt fnBody k` whose top-level execution is `Safe`
and satisfies `Q` on return is `SafeN prog cfg ext n` after replacing the base call frame with
any caller frame whose continuation is `SafeN prog cfg ext n` on every `Q`-poststate. -/
theorem safeN_swapBase_of_top_safe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {rt : CTy} {fnBody : CStmt} {re : Env} {rb : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    {Q : Val → Mem → OSState → Prop}
    (hnonvoid : rt.isVoid = false)
    (hnonvoidU : rt.unqual.isVoid = false)
    (hcastIdem : ∀ m0 m1 v rv cv, Sem.castVal m0 rt v = some rv → Sem.castVal m1 rt rv = some cv → cv = rv)
    (hnotStruct : match rt.unqual with | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True := by trivial) :
    ∀ (n : Nat) (ctrl : Control) (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont),
      (∀ rv m' os', Q rv m' os' →
        SafeN prog cfg ext n (.running (.expr (.ret (.rval rv rt) fs) ctx []) re rb m' os' kCaller)) →
      HasBaseFrame rt fnBody k →
      Safe prog cfg ext (.running ctrl env blks m os k) →
      (∀ rv m' os', Star (Step prog cfg ext) (.running ctrl env blks m os k) (.returned rv m' os') → Q rv m' os') →
      SafeN prog cfg ext n
        (.running ctrl env blks m os (contSwapBase (.callFrame re rb rt fnBody fs ctx kCaller) k)) := by
  let rep := Cont.callFrame re rb rt fnBody fs ctx kCaller
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _
    exact Bool.false_ne_true
  | succ n ih =>
    intro ctrl env blks m os k hretCont hk hsafe hpost
    have hretPred : ∀ rv m' os', Q rv m' os' →
        SafeN prog cfg ext n (.running (.expr (.ret (.rval rv rt) fs) ctx []) re rb m' os' kCaller) :=
      fun rv m' os' hq => (hretCont rv m' os' hq).pred
    refine ⟨Bool.false_ne_true, fun s' hstep => ?_⟩
    have hsp := stepDet_swapBase_cf (prog := prog) (cfg := cfg) (re := re) (rb := rb)
      (fs := fs) (ctx := ctx) (kCaller := kCaller) (ctrl := ctrl) (env := env) (blks := blks)
      (m := m) (os := os) hnotStruct hk
    cases hstep with
    | det hd =>
      rw [hd] at hsp
      cases s' with
      | ub => exact False.elim hsp
      | returned _ _ _ => exact False.elim hsp
      | running ctrl' env' blks' m' os' k' =>
        rcases hsp with ⟨k1', hk1', rfl, hd1⟩ | ⟨rv, rty, rfl, rfl, rfl, rfl, hrty, hrvSrc, hd1⟩
        · have hstep1 : Step prog cfg ext (.running ctrl env blks m os k)
              (.running ctrl' env' blks' m' os' k1') := Step.det hd1
          exact ih ctrl' env' blks' m' os' k1' hretPred hk1'
            (fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst))
            (fun rv m2 o2 hst => hpost rv m2 o2 (C99.Proof.star_head hstep1 hst))
        · have hrtyEq : rty = rt := hrty.resolve_right (fun h => by simp [hnonvoid] at h)
          cases hrtyEq
          have hstep1 : Step prog cfg ext (.running ctrl env blks m os k)
              (.running (.expr (.ret (.rval rv rt) []) .returnVal []) [] [] m' os' (.stop rt)) :=
            Step.det hd1
          have hsafe1 : Safe prog cfg ext
              (.running (.expr (.ret (.rval rv rt) []) .returnVal []) [] [] m' os' (.stop rt)) :=
            fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst)
          cases hc : Sem.castVal m' rt rv with
          | none =>
            have hd_none : stepDet prog cfg
                (.running (.expr (.ret (.rval rv rt) []) .returnVal []) [] [] m' os' (.stop rt)) = none := by
              unfold stepDet; simp only [Cont.topRetTy, hnonvoid, Bool.false_eq_true, ↓reduceIte, hc, Option.map_none]
            exact absurd (by rfl) (hsafe1 .ub (Star.tail (Star.refl _) (Step.det_ub hd_none)))
          | some cv =>
            have hcvEq : cv = rv := by
              rcases hrvSrc hnonvoid with rfl | ⟨m0, v0, hc0⟩
              · have hnone : Sem.castVal m' rt .undef = none := by
                  unfold Sem.castVal
                  simp only [hnonvoidU, Bool.false_eq_true, ↓reduceIte]
                  cases rt.unqual.intKind? with
                  | some k => rfl
                  | none => cases rt.unqual with | flt fk => cases fk <;> rfl | _ => rfl
                rw [hnone] at hc
                cases hc
              · exact hcastIdem m0 m' v0 rv cv hc0 hc
            subst hcvEq
            have hd_ret : stepDet prog cfg
                (.running (.expr (.ret (.rval cv rt) []) .returnVal []) [] [] m' os' (.stop rt)) =
                some (.next (.returned cv m' os')) := by
              unfold stepDet; simp only [Cont.topRetTy, hnonvoid, Bool.false_eq_true, ↓reduceIte, hc, Option.map_some, Sem.unwindReturn, freeStack_nil]
            have hstar_ret : Star (Step prog cfg ext) (.running ctrl env blks m os k) (.returned cv m' os') :=
              Star.tail (Star.tail (Star.refl _) hstep1) (Step.det hd_ret)
            exact hretPred cv m' os' (hpost cv m' os' hstar_ret)
    | det_ub hd =>
      rw [hd] at hsp
      exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.det_ub hsp)))
    | readUndefInt hd v =>
      rw [hd] at hsp; obtain ⟨rfl, hd1⟩ := hsp
      have hstep1 : Step prog cfg ext _ _ := Step.readUndefInt hd1 v
      exact ih _ _ _ _ _ k hretPred hk
        (fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst))
        (fun rv m2 o2 hst => hpost rv m2 o2 (C99.Proof.star_head hstep1 hst))
    | strLit hd hsz ha =>
      rw [hd] at hsp; obtain ⟨rfl, hd1⟩ := hsp
      have hstep1 : Step prog cfg ext _ _ := Step.strLit hd1 hsz ha
      exact ih _ _ _ _ _ k hretPred hk
        (fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst))
        (fun rv m2 o2 hst => hpost rv m2 o2 (C99.Proof.star_head hstep1 hst))
    | localDecl hd hsz hal hba ha hwr =>
      rw [hd] at hsp; obtain ⟨rfl, hd1⟩ := hsp
      have hstep1 : Step prog cfg ext _ _ := Step.localDecl hd1 hsz hal hba ha hwr
      exact ih _ _ _ _ _ k hretPred hk
        (fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst))
        (fun rv m2 o2 hst => hpost rv m2 o2 (C99.Proof.star_head hstep1 hst))
    | localDecl_ub hd hbad =>
      rw [hd] at hsp; obtain ⟨_, hd1⟩ := hsp
      exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.localDecl_ub hd1 hbad)))
    | @call_internal _ _ _ fn _ _ fs' ctx' env' _ blks' _ _ _ _ _ _ hd hfn hco hpush =>
      rw [hd] at hsp; obtain ⟨rfl, hd1⟩ := hsp
      have hstep1 : Step prog cfg ext _ _ := Step.call_internal hd1 hfn hco hpush
      have hk1 : HasBaseFrame rt fnBody (.callFrame env' blks' fn.retTy fn.body fs' ctx' k) := by
        cases k with
        | stop _ => exact hk.elim
        | stmts _ _ | blockEnd _ _ _ | loop _ _ _ _ _ | switchCont _ | callFrame _ _ _ _ _ _ _ => exact hk
      have hsw : contSwapBase rep (.callFrame env' blks' fn.retTy fn.body fs' ctx' k) =
          .callFrame env' blks' fn.retTy fn.body fs' ctx' (contSwapBase rep k) :=
        contSwapBase_callFrame_nested (hasBaseFrame_ne_stop hk)
      rw [← hsw]
      exact ih _ _ _ _ _ _ hretPred hk1
        (fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst))
        (fun rv m2 o2 hst => hpost rv m2 o2 (C99.Proof.star_head hstep1 hst))
    | call_internal_ub hd hfn hbad =>
      rw [hd] at hsp; obtain ⟨_, hd1⟩ := hsp
      exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_internal_ub hd1 hfn hbad)))
    | @call_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ out' _ hd hnfn hsig hco hext =>
      rw [hd] at hsp; obtain ⟨rfl, hd1⟩ := hsp
      cases out' with
      | ub =>
        exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_ext hd1 hnfn hsig hco hext)))
      | ok rv m' os' =>
        have hstep1 := Step.call_ext hd1 hnfn hsig hco hext
        dsimp only at hstep1
        exact ih _ _ _ m' os' k hretPred hk
          (fun s2 hst => hsafe s2 (C99.Proof.star_head hstep1 hst))
          (fun rv2 m2 o2 hst => hpost rv2 m2 o2 (C99.Proof.star_head hstep1 hst))
    | call_ext_ub hd hnfn hbad =>
      rw [hd] at hsp; obtain ⟨_, hd1⟩ := hsp
      exact absurd (by rfl) (hsafe .ub (Star.tail (Star.refl _) (Step.call_ext_ub hd1 hnfn hbad)))

/-- Top-level specialization: lifts a safe top-level function-body execution to any caller
`callFrame` continuation. -/
theorem safeN_callFrame_of_top_safe {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {rt : CTy} {fnBody : CStmt} {re : Env} {rb : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {kCaller : Cont}
    {callEnv : Env} {callBlks : List BlockId} {m : Mem} {os : OSState}
    {Q : Val → Mem → OSState → Prop}
    (hnonvoid : rt.isVoid = false)
    (hnonvoidU : rt.unqual.isVoid = false)
    (hcastIdem : ∀ m0 m1 v rv cv, Sem.castVal m0 rt v = some rv → Sem.castVal m1 rt rv = some cv → cv = rv)
    (hsafe : Safe prog cfg ext
      (.running (.stmt fnBody) callEnv callBlks m os (.callFrame [] [] rt fnBody [] .returnVal (.stop rt))))
    (hpost : ∀ rv m' os',
      Star (Step prog cfg ext)
        (.running (.stmt fnBody) callEnv callBlks m os (.callFrame [] [] rt fnBody [] .returnVal (.stop rt)))
        (.returned rv m' os') → Q rv m' os')
    {n : Nat}
    (hretCont : ∀ rv m' os', Q rv m' os' →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv rt) fs) ctx []) re rb m' os' kCaller))
    (hnotStruct : match rt.unqual with | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True := by trivial) :
    SafeN prog cfg ext n
      (.running (.stmt fnBody) callEnv callBlks m os (.callFrame re rb rt fnBody fs ctx kCaller)) :=
  safeN_swapBase_of_top_safe hnonvoid hnonvoidU hcastIdem hnotStruct
    n (.stmt fnBody) callEnv callBlks m os
    (.callFrame [] [] rt fnBody [] .returnVal (.stop rt))
    hretCont ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsafe hpost

end Libpsl.Proof.Psl
