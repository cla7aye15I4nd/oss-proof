import Logic.WP.Call

/-!
# Calls of external functions (`Logic.WP.Ext`)

One rule, `wpA_call_ext`, for every external function: it takes the description of the function
as a `c99ExtValid (extRel ext) name S` fact — the form in which `Logic.Soundness.LibcSound`
proves the model of each libc function — and turns it into a step of the weakest precondition.
No per-function rule is proved in this layer; `Logic.Libc` lists the facts for `Libc.call`.

`S.pre` and `S.post` are assertions over heaplets, used through `lift`. That the result fits the
destination local is a side condition on `S.post` (`hdst`), because the step needs it before the
postcondition is handed to the proof.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal FnSummary)

local stepindex Nat

theorem stepStmt_call_ext_ok {prog : Program} {ext : ExtFn} {o : Oracle} {fr : Frame}
    {rest : List Frame} {g : GlobalAddrEnv} {m : Mem} {os : OSState} {dst? : Option String}
    {callee : Expr} {args : List Expr} {sym : SymRef} {rty : CTy} {ptys : List CTy} {va : Bool}
    {argVals coerced : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hcal : Eval.evalExpr prog fr.locals fr.addrLocals g m callee =
      some (.fnPtr sym (.fnPtr rty ptys va)))
    (hargs : Eval.evalExprList prog fr.locals fr.addrLocals g m args = some argVals)
    (hnfn : prog.findFn? sym = none)
    (hco : Eval.coerceArgs ptys va argVals = some coerced)
    (hnva : isVaBuiltin sym.name = false)
    (hout : ext o sym.name coerced m os = .ok rv m' os') :
    stepStmt prog ext o (.call dst? callee args) fr rest g m os =
      match dst? with
      | none => .running .skip (fr :: rest) g m' (os.sealSig (isSigExt sym.name) os')
      | some d =>
        match Eval.setLocalTyped fr.localTys fr.locals d rv with
        | some loc' =>
          .running .skip ({ fr with locals := loc' } :: rest) g m'
            (os.sealSig (isSigExt sym.name) os')
        | none => .ub := by
  simp only [stepStmt, hcal, hargs, hnfn, CTy.unqual, hco, hnva, hout, ExtOutcome.sealSig,
    applyExtOutcome, Bool.false_eq_true, ↓reduceIte]
  cases dst? <;> rfl

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- **Call of an external function** described by `S`. -/
theorem wpA_call_ext {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {argVals : List AbsVal} (S : FnSummary Heaplet)
    (hnfn : prog.findFn? sym = none)
    (hext : c99ExtValid (extRel ext) sym.name S)
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) →
      Interface.PureEval.evalCast t v = some v)
    (hdst : ∀ rv h', S.post argVals rv h' → ∃ env', bindRet tysL env dst? rv = some env') :
    iprop((evalA prog env callee (.fnPtr sym (.fnPtr rty ptys va)) ∧
        evalListA prog env args argVals) ∧
      (lift (S.pre argVals) ∗ ▷ (∀ rv env', ⌜bindRet tysL env dst? rv = some env'⌝ -∗
        lift (S.post argVals rv) -∗ wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  unfold wpA wpC evalA evalListA
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_step_frag
    (fun σ =>
      (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ sv, Eval.evalExpr prog loc addr σ.g σ.m callee = some sv ∧
          toAbsVal sv = some (.fnPtr sym (.fnPtr rty ptys va))) ∧
      (∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
        ∃ svs, Eval.evalExprList prog loc addr σ.g σ.m args = some svs ∧
          svs.mapM toAbsVal = some argVals))
    (S.pre argVals)
    (fun e' h' => ∃ (av : AbsVal) (env' : AbsEnv) (loc' : LocalEnv),
      bindRet tysL env dst? av = some env' ∧ S.post argVals av h' ∧
      e' = .run .skip ({ mkFrame c loc' addr tys sblks with rest := k ++ K } :: rest) ∧
      LocalsAre tysL env' blks loc' addr tys sblks)
    (by
      intro o σ h F ⟨hcal, hargsE⟩ hP hop
      obtain ⟨svC, hevC, htoC⟩ := hcal loc addr hl.vals hl.addrs
      obtain ⟨sargs, hevA, hmapA⟩ := hargsE loc addr hl.vals hl.addrs
      cases toAbsVal_fnPtr htoC
      have hlenSA : sargs.length = argVals.length := mapM_length hmapA
      obtain ⟨coerced, hco, hmapC⟩ := coerceArgs_gen_sound (ptys := ptys) (va := va)
        (by rw [hlenSA]; exact hlen) hmapA hcast
      obtain ⟨hnva, hsigTbl, hbody⟩ := hext
      obtain ⟨_, hall⟩ := hbody σ.g coerced argVals h F σ.m σ.os hmapC hP hop.1 hop.2.1
      obtain ⟨rv, av, h', m', os', hout, hto, hpost, hc', hh', hsd, _, hroPres⟩ :=
        hall (ext o sym.name coerced σ.m σ.os) ⟨o, rfl⟩
      obtain ⟨env', hb⟩ := hdst av h' hpost
      obtain ⟨loc', hl', hbindEq⟩ := bindRet_sound hl hto hb
      refine ⟨_, ⟨σ.g, m', σ.os.sealSig (isSigExt sym.name) os'⟩, h', ?_,
        ⟨hc', hh',
          noSig_sealSig hop.2.2.1 fun hs =>
            hsigTbl hs coerced argVals h σ.m σ.os rv m' os' hmapC hP ⟨o, hout⟩ hop.2.2.1.1,
          fun bs hbs => let ⟨b', hro⟩ := hop.2.2.2 bs hbs; ⟨b', hroPres b' bs hro⟩⟩,
        Nat.le_of_eq hsd.symm, av, env', loc', hb, hpost, rfl, hl'⟩
      rw [(stepStmt_call_ext_ok hevC hevA hnfn hco hnva hout).trans
        (hbindEq c (k ++ K) rest σ.g m' _)]
      rfl)
  isplit
  · icases H with ⟨H, -⟩
    iapply reads_and $$ H
  · icases H with ⟨-, ⟨Hpre, H⟩⟩
    isplitl [Hpre]
    · iexact Hpre
    iintro !> %e' %h' %hp Hf
    obtain ⟨av, env', loc', hb, hpost, rfl, hl'⟩ := hp
    iapply H $$ %av %env' %hb [Hf] %loc' %addr %tys %sblks %hl' %rest %Φ Hk
    unfold lift
    iexists h'; iframe; ipureintro; exact hpost

end

end Logic
