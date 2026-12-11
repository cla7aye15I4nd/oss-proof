import Semantics.Step
import Spec.ContractSafety

/-!
# Relational View of `Semantics.step` (`Logic.Soundness.StepRel`)

Proof scaffolding, not trusted. The trusted semantics is the executable function
`Semantics.step`. This file states the same transitions as inductive relations, because rule
inversion is the convenient form for the soundness proofs: `StmtRel` has one rule per transition of
`stepStmt`, and `StepRel` adds what `step` does before it (signal delivery and the handler-context
restrictions). Every transition of `step` is a transition of `StepRel` (`stepRel_of_step`).

The program logic has no rule for signal handlers. It covers the executions in which no handler is
installed and none runs (`NoSig`, `RunState.quiet`): there `StepRel` and `StmtRel` coincide
(`stmtRel_of_stepRel`), so safety proved against `StmtRel`, which includes that every reachable
state is quiet, transfers to the function (`contractSafety_of_rel`).
-/

namespace Logic.Soundness

open Core Semantics

/-- Relational external-call handler: the outcomes a call may have. -/
abbrev ExtHandler := String → List Val → Mem → OSState → ExtOutcome → Prop

/-- The outcomes an executable handler produces under some oracle. -/
def extRel (ext : ExtFn) : ExtHandler := fun fn args m os out => ∃ o, ext o fn args m os = out

def vaBuiltinNext (dst? : Option String) (fr : Frame) (rest : List Frame)
    (globals : GlobalAddrEnv) (m : Mem) (os? : Option OSState) : RunState :=
  match dst?, os? with
  | none, some os' => .running .skip (fr :: rest) globals m os'
  | _, _ => .ub

/-- No signal handler is installed and none is running. -/
def NoSig (os : OSState) : Prop := os.sigHandlers = [] ∧ os.sigActive = []

/-- A state without installed or running signal handlers: all the program logic covers. -/
def _root_.Semantics.RunState.quiet : RunState → Prop
  | .running _ _ _ _ os => NoSig os
  | _ => True

theorem noSig_sealSig {os os' : OSState} {tbl : Bool} (h : NoSig os)
    (htbl : tbl = true → os'.sigHandlers = []) : NoSig (os.sealSig tbl os') := by
  cases tbl
  · exact h
  · exact ⟨htbl rfl, h.2⟩

/-- Relational presentation of `Semantics.stepStmt`, one rule per defined transition and one `_ub`
rule per violated side condition. -/
inductive StmtRel (prog : Program) (ext : ExtHandler) :
    RunState → RunState → Prop where
  | exited_self {c m os} : StmtRel prog ext (.exited c m os) (.exited c m os)
  | empty_frames_ub {s globals m os} : StmtRel prog ext (.running s [] globals m os) .ub
  | skip_stmt {sNext restItems fr rest globals m os} (hrest : fr.rest = .stmt sNext :: restItems) :
      StmtRel prog ext (.running .skip (fr :: rest) globals m os) (.running sNext ({ fr with rest := restItems } :: rest) globals m os)
  | skip_loop {c b restItems fr rest globals m os} (hrest : fr.rest = .loop c b :: restItems) :
      StmtRel prog ext (.running .skip (fr :: rest) globals m os) (.running (.whileLoop c b) ({ fr with rest := restItems } :: rest) globals m os)
  | skip_switchBreak {restItems fr rest globals m os} (hrest : fr.rest = .switchBreak :: restItems) :
      StmtRel prog ext (.running .skip (fr :: rest) globals m os) (.running .skip ({ fr with rest := restItems } :: rest) globals m os)
  | skip_exitScope {blks names prevLoc prevAddr prevTys body restItems fr rest globals m os}
      (hrest : fr.rest = .exitScope blks names prevLoc prevAddr prevTys body :: restItems) :
      StmtRel prog ext (.running .skip (fr :: rest) globals m os)
        (.running .skip ({ fr with locals := Eval.restoreScopeLocals names prevLoc fr.locals, addrLocals := prevAddr, localTys := prevTys, stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := restItems } :: rest) globals (m.freeStack blks) os)
  | skip_return_top {fr rv globals m os} (hrest : fr.rest = [])
      (hret : (fr.retTy.isVoid = true ∧ rv = .void) ∨ (fr.fnSym = ⟨none, "main"⟩ ∧ fr.retTy = .int .i32 ∧ rv = .int .i32 0)) :
      StmtRel prog ext (.running .skip [fr] globals m os) (.returned rv (m.freeStack fr.stackBlks).popFrame os)
  | skip_return_nested {fr caller rest globals m os} (hrest : fr.rest = []) (hvoid : fr.retTy.isVoid = true) (hndst : fr.retDst? = none) (hncb : fr.retCb? = none) :
      StmtRel prog ext (.running .skip (fr :: caller :: rest) globals m os) (.running .skip (caller :: rest) globals (m.freeStack fr.stackBlks).popFrame os)
  | skip_cb {fr caller rest origDst? resume globals m os o} (hrest : fr.rest = [])
      (hcb : fr.retCb? = some (origDst?, resume)) :
      StmtRel prog ext (.running .skip (fr :: caller :: rest) globals m os)
        (if fr.retTy.isVoid then applyExtOutcome prog o origDst? caller rest globals (resume .void (m.freeStack fr.stackBlks).popFrame os) else .ub)
  | skip_ub {fr rest globals m os} (hrest : fr.rest = [])
      (hncb : rest = [] ∨ fr.retCb? = none)
      (hbad : (fr.retTy.isVoid = false ∧ !(rest.isEmpty && fr.fnSym == ⟨none, "main"⟩ && fr.retTy == .int .i32)) ∨ (rest ≠ [] ∧ fr.retDst?.isSome = true)) :
      StmtRel prog ext (.running .skip (fr :: rest) globals m os) .ub
  | seq {s1 s2 fr rest globals m os} :
      StmtRel prog ext (.running (.seq s1 s2) (fr :: rest) globals m os) (.running s1 ({ fr with rest := .stmt s2 :: fr.rest } :: rest) globals m os)
  | scope_enter {decls body base addr' newBlks m' fr rest globals m os}
      (hloc : allocStackLocals prog.tags m base 0 decls fr.addrLocals [] = some (addr', newBlks, m')) :
      StmtRel prog ext (.running (.scope decls body) (fr :: rest) globals m os)
        (.running body ({ fr with locals := Eval.clearScopeLocals (decls.map (·.name)) fr.locals, localTys := Eval.pushLocalTys decls fr.localTys, addrLocals := addr', stackBlks := newBlks ++ fr.stackBlks, rest := .exitScope newBlks (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys body :: fr.rest } :: rest) globals m' os)
  | scope_ub {decls body fr rest globals m os}
      (hbad : ¬ ∃ base addr' newBlks m', allocStackLocals prog.tags m base 0 decls fr.addrLocals [] = some (addr', newBlks, m')) :
      StmtRel prog ext (.running (.scope decls body) (fr :: rest) globals m os) .ub
  | setLocal_ok {name rhs v locals' fr rest globals m os}
      (hnotva : ∀ a t, rhs ≠ .vaArg a t)
      (he : Eval.evalExpr prog fr.locals fr.addrLocals globals m rhs = some v)
      (hset : Eval.setLocalTyped fr.localTys fr.locals name v = some locals') :
      StmtRel prog ext (.running (.setLocal name rhs) (fr :: rest) globals m os) (.running .skip ({ fr with locals := locals' } :: rest) globals m os)
  | setLocal_ub {name rhs fr rest globals m os}
      (hnotva : ∀ a t, rhs ≠ .vaArg a t)
      (hbad : (Eval.evalExpr prog fr.locals fr.addrLocals globals m rhs).bind (Eval.setLocalTyped fr.localTys fr.locals name) = none) :
      StmtRel prog ext (.running (.setLocal name rhs) (fr :: rest) globals m os) .ub
  | setLocal_vaArg {name ap ty fr rest globals m os o} :
      StmtRel prog ext (.running (.setLocal name (.vaArg ap ty)) (fr :: rest) globals m os)
        (stepStmt prog (fun _ _ _ _ _ => .ub) o (.setLocal name (.vaArg ap ty)) fr rest globals m os)
  | load_ok {dst addr ty b off sub v locals' fr rest globals m os}
      (ha : Eval.evalExpr prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub))
      (hrd : m.readTyped prog.tags b off sub ty = some v) (hset : Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      StmtRel prog ext (.running (.load dst addr ty) (fr :: rest) globals m os) (.running .skip ({ fr with locals := locals' } :: rest) globals m os)
  | load_ub {dst addr ty fr rest globals m os}
      (hbad : ¬ ∃ b off sub v locals', Eval.evalExpr prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub) ∧
        m.readTyped prog.tags b off sub ty = some v ∧ Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      StmtRel prog ext (.running (.load dst addr ty) (fr :: rest) globals m os) .ub
  | store_ok {addr ty val b off sub v v' m' fr rest globals m os}
      (ha : Eval.evalExpr prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub))
      (hv : Eval.evalExpr prog fr.locals fr.addrLocals globals m val = some v)
      (hc : Eval.evalCast ty v = some v') (hwr : m.writeTyped prog.tags b off sub ty v' = some m') :
      StmtRel prog ext (.running (.store addr ty val) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m' os)
  | store_ub {addr ty val fr rest globals m os}
      (hbad : ¬ ∃ b off sub v v' m', Eval.evalExpr prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub) ∧
        Eval.evalExpr prog fr.locals fr.addrLocals globals m val = some v ∧ Eval.evalCast ty v = some v' ∧ m.writeTyped prog.tags b off sub ty v' = some m') :
      StmtRel prog ext (.running (.store addr ty val) (fr :: rest) globals m os) .ub
  | loadBitfield_ok {dst base tag fld b off sub fl v locals' fr rest globals m os}
      (ha : Eval.evalExpr prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub))
      (hfl : fieldLayout? prog.tags tag fld = some fl) (hrd : m.readBitfield b off sub fl = some v)
      (hset : Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      StmtRel prog ext (.running (.loadBitfield dst base tag fld) (fr :: rest) globals m os) (.running .skip ({ fr with locals := locals' } :: rest) globals m os)
  | loadBitfield_ub {dst base tag fld fr rest globals m os}
      (hbad : ¬ ∃ b off sub fl v locals', Eval.evalExpr prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub) ∧
        fieldLayout? prog.tags tag fld = some fl ∧ m.readBitfield b off sub fl = some v ∧ Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      StmtRel prog ext (.running (.loadBitfield dst base tag fld) (fr :: rest) globals m os) .ub
  | storeBitfield_ok {base tag fld val b off sub fl v v' m' fr rest globals m os}
      (ha : Eval.evalExpr prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub))
      (hfl : fieldLayout? prog.tags tag fld = some fl) (hv : Eval.evalExpr prog fr.locals fr.addrLocals globals m val = some v)
      (hc : Eval.evalCast fl.ty v = some v') (hwr : m.writeBitfield b off sub fl v' = some m') :
      StmtRel prog ext (.running (.storeBitfield base tag fld val) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m' os)
  | storeBitfield_ub {base tag fld val fr rest globals m os}
      (hbad : ¬ ∃ b off sub fl v v' m', Eval.evalExpr prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub) ∧
        fieldLayout? prog.tags tag fld = some fl ∧ Eval.evalExpr prog fr.locals fr.addrLocals globals m val = some v ∧
        Eval.evalCast fl.ty v = some v' ∧ m.writeBitfield b off sub fl v' = some m') :
      StmtRel prog ext (.running (.storeBitfield base tag fld val) (fr :: rest) globals m os) .ub
  | sealLocal_ok {name b ty m' fr rest globals m os}
      (ha : fr.addrLocals[name]? = some (b, ty)) (hs : m.sealConst prog.tags b ty = some m') :
      StmtRel prog ext (.running (.sealLocal name) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m' os)
  | sealLocal_ub {name fr rest globals m os}
      (hbad : ¬ ∃ b ty m', fr.addrLocals[name]? = some (b, ty) ∧ m.sealConst prog.tags b ty = some m') :
      StmtRel prog ext (.running (.sealLocal name) (fr :: rest) globals m os) .ub
  | switch_ok {cond cases v k iv fr rest globals m os}
      (hc : Eval.evalExpr prog fr.locals fr.addrLocals globals m cond = some v) (hi : Eval.valAsInt? v = some (k, iv)) :
      StmtRel prog ext (.running (.switchStmt cond cases) (fr :: rest) globals m os)
        (.running (Eval.selectSwitchCase iv cases) ({ fr with rest := .switchBreak :: fr.rest } :: rest) globals m os)
  | switch_ub {cond cases fr rest globals m os}
      (hbad : (Eval.evalExpr prog fr.locals fr.addrLocals globals m cond).bind Eval.valAsInt? = none) :
      StmtRel prog ext (.running (.switchStmt cond cases) (fr :: rest) globals m os) .ub
  | switchCase_ub {k? b next fr rest globals m os} : StmtRel prog ext (.running (.switchCase k? b next) (fr :: rest) globals m os) .ub
  | if_true {cond t e v fr rest globals m os}
      (hc : Eval.evalExpr prog fr.locals fr.addrLocals globals m cond = some v) (ht : Eval.isTruthy v = some true) :
      StmtRel prog ext (.running (.ifElse cond t e) (fr :: rest) globals m os) (.running t (fr :: rest) globals m os)
  | if_false {cond t e v fr rest globals m os}
      (hc : Eval.evalExpr prog fr.locals fr.addrLocals globals m cond = some v) (hf : Eval.isTruthy v = some false) :
      StmtRel prog ext (.running (.ifElse cond t e) (fr :: rest) globals m os) (.running e (fr :: rest) globals m os)
  | if_ub {cond t e fr rest globals m os}
      (hbad : (Eval.evalExpr prog fr.locals fr.addrLocals globals m cond).bind Eval.isTruthy = none) :
      StmtRel prog ext (.running (.ifElse cond t e) (fr :: rest) globals m os) .ub
  | while_true {cond b v fr rest globals m os}
      (hc : Eval.evalExpr prog fr.locals fr.addrLocals globals m cond = some v) (ht : Eval.isTruthy v = some true) :
      StmtRel prog ext (.running (.whileLoop cond b) (fr :: rest) globals m os) (.running b ({ fr with rest := .loop cond b :: fr.rest } :: rest) globals m os)
  | while_false {cond b v fr rest globals m os}
      (hc : Eval.evalExpr prog fr.locals fr.addrLocals globals m cond = some v) (hf : Eval.isTruthy v = some false) :
      StmtRel prog ext (.running (.whileLoop cond b) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m os)
  | while_ub {cond b fr rest globals m os}
      (hbad : (Eval.evalExpr prog fr.locals fr.addrLocals globals m cond).bind Eval.isTruthy = none) :
      StmtRel prog ext (.running (.whileLoop cond b) (fr :: rest) globals m os) .ub
  | break_ok {rest' blks loc' addr' tys' fr rest globals m os}
      (hu : Eval.unwindBreak fr.rest fr.locals fr.addrLocals fr.localTys = some (rest', blks, loc', addr', tys')) :
      StmtRel prog ext (.running .breakStmt (fr :: rest) globals m os)
        (.running .skip ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := rest' } :: rest) globals (m.freeStack blks) os)
  | break_ub {fr rest globals m os} (hu : Eval.unwindBreak fr.rest fr.locals fr.addrLocals fr.localTys = none) :
      StmtRel prog ext (.running .breakStmt (fr :: rest) globals m os) .ub
  | continue_ok {c b rest' blks loc' addr' tys' fr rest globals m os}
      (hu : Eval.unwindContinue fr.rest fr.locals fr.addrLocals fr.localTys = some (c, b, rest', blks, loc', addr', tys')) :
      StmtRel prog ext (.running .continueStmt (fr :: rest) globals m os)
        (.running (.whileLoop c b) ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := rest' } :: rest) globals (m.freeStack blks) os)
  | continue_ub {fr rest globals m os} (hu : Eval.unwindContinue fr.rest fr.locals fr.addrLocals fr.localTys = none) :
      StmtRel prog ext (.running .continueStmt (fr :: rest) globals m os) .ub
  | label {lbl b fr rest globals m os} : StmtRel prog ext (.running (.labelStmt lbl b) (fr :: rest) globals m os) (.running b (fr :: rest) globals m os)
  | goto_ok {lbl base target k' loc' addr' tys' sBlks' m' fr rest globals m os}
      (hg : resolveGoto prog base lbl fr m = some (target, k', loc', addr', tys', sBlks', m')) :
      StmtRel prog ext (.running (.gotoStmt lbl) (fr :: rest) globals m os)
        (.running target ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := sBlks', rest := k' } :: rest) globals m' os)
  | goto_ub {lbl fr rest globals m os}
      (hbad : ∃ base, resolveGoto prog base lbl fr m = none) :
      StmtRel prog ext (.running (.gotoStmt lbl) (fr :: rest) globals m os) .ub
  | call_internal {dst? callee argExprs sym sig fn argVals coerced base m1 addrLocs sBlks m2 fr rest globals m os}
      (hcal : Eval.evalExpr prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig))
      (hargs : Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs = some argVals)
      (hfn : prog.findFn? sym = some fn)
      (hsig : sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
      (hco : Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals = some coerced)
      (hpush : m.pushFrame = some m1)
      (hloc : allocStackLocals prog.tags m1 base 0 fn.locals {} [] = some (addrLocs, sBlks, m2)) :
      StmtRel prog ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os)
        (.running fn.body (Frame.mk fn.sym fn.retTy (Eval.localTyEnvOfList (fn.params ++ fn.locals.map (fun d => (d.name, d.ty))))
            (Eval.localEnvOfList ((fn.params.map (·.1)).zip (coerced.take fn.params.length))) addrLocs sBlks dst? []
            (if fn.variadic then some (coerced.drop fn.params.length) else none) none :: fr :: rest) globals m2 os)
  | call_ext {dst? callee argExprs sym sig rty ptys va argVals coerced out fr rest globals m os}
      (hcal : Eval.evalExpr prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig))
      (hargs : Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs = some argVals)
      (hnfn : prog.findFn? sym = none) (hsig : sig.unqual = .fnPtr rty ptys va)
      (hco : Eval.coerceArgs ptys va argVals = some coerced)
      (hnva : isVaBuiltin sym.name = false)
      (hncf : ∀ f a m1 os1 r, out ≠ .callFn f a m1 os1 r)
      (hext : ext sym.name coerced m os out) :
      StmtRel prog ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os)
        (match out with
         | .ub => .ub
         | .exit c m' os' => .exited c m' os'
         | .ok rv m' os' => match dst? with
           | none => .running .skip (fr :: rest) globals m' (os.sealSig (isSigExt sym.name) os')
           | some d => match Eval.setLocalTyped fr.localTys fr.locals d rv with
             | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m' (os.sealSig (isSigExt sym.name) os')
             | none => .ub
         | .callFn .. => .ub)
  | call_ext_cb {dst? callee argExprs sym sig rty ptys va argVals coerced f a m1 os1 r fr rest globals m os o}
      (hcal : Eval.evalExpr prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig))
      (hargs : Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs = some argVals)
      (hnfn : prog.findFn? sym = none) (hsig : sig.unqual = .fnPtr rty ptys va)
      (hco : Eval.coerceArgs ptys va argVals = some coerced)
      (hnva : isVaBuiltin sym.name = false)
      (hext : ext sym.name coerced m os (.callFn f a m1 os1 r)) :
      StmtRel prog ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os)
        (applyExtOutcome prog o dst? fr rest globals ((ExtOutcome.callFn f a m1 os1 r).sealSig (isSigExt sym.name) os))
  | call_va {dst? callee argExprs sym sig rty ptys va argVals coerced fr rest globals m os}
      (hcal : Eval.evalExpr prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig))
      (hargs : Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs = some argVals)
      (hnfn : prog.findFn? sym = none) (hsig : sig.unqual = .fnPtr rty ptys va)
      (hco : Eval.coerceArgs ptys va argVals = some coerced)
      (hva : isVaBuiltin sym.name = true) :
      StmtRel prog ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os)
        (vaBuiltinNext dst? fr rest globals m (stepVaBuiltin sym.name coerced fr.vaArgs m os))
  | call_ub {dst? callee argExprs fr rest globals m os}
      (hbad : ¬ ∃ sym sig argVals,
        Eval.evalExpr prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig) ∧
        Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs = some argVals ∧
        ((∃ fn coerced m1 base addrLocs sBlks m2, prog.findFn? sym = some fn ∧
          sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic ∧
          Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals = some coerced ∧
          m.pushFrame = some m1 ∧
          allocStackLocals prog.tags m1 base 0 fn.locals {} [] = some (addrLocs, sBlks, m2)) ∨
         (∃ rty ptys va coerced, prog.findFn? sym = none ∧
          sig.unqual = .fnPtr rty ptys va ∧
          Eval.coerceArgs ptys va argVals = some coerced))) :
      StmtRel prog ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os) .ub
  | return_top_ok {val? rv fr globals m os}
      (hret : match val? with
        | none => fr.retTy.isVoid = true ∧ rv = .void
        | some e => ∃ v, Eval.evalExpr prog fr.locals fr.addrLocals globals m e = some v ∧
          Eval.evalCast fr.retTy v = some rv) :
      StmtRel prog ext (.running (.returnStmt val?) [fr] globals m os)
        (.returned rv (m.freeStack fr.stackBlks).popFrame os)
  | return_nested_ok {val? rv locals' fr caller rest globals m os}
      (hncb : fr.retCb? = none)
      (hret : match val? with
        | none => fr.retTy.isVoid = true ∧ rv = .void
        | some e => ∃ v, Eval.evalExpr prog fr.locals fr.addrLocals globals m e = some v ∧
          Eval.evalCast fr.retTy v = some rv)
      (hbind : match fr.retDst? with
        | none => locals' = caller.locals
        | some d => Eval.setLocalTyped caller.localTys caller.locals d rv = some locals') :
      StmtRel prog ext (.running (.returnStmt val?) (fr :: caller :: rest) globals m os)
        (.running .skip ({ caller with locals := locals' } :: rest) globals
          (m.freeStack fr.stackBlks).popFrame os)
  | return_cb {val? rv origDst? resume fr caller rest globals m os o}
      (hcb : fr.retCb? = some (origDst?, resume))
      (hret : match val? with
        | none => fr.retTy.isVoid = true ∧ rv = .void
        | some e => ∃ v, Eval.evalExpr prog fr.locals fr.addrLocals globals m e = some v ∧
          Eval.evalCast fr.retTy v = some rv) :
      StmtRel prog ext (.running (.returnStmt val?) (fr :: caller :: rest) globals m os)
        (applyExtOutcome prog o origDst? caller rest globals (resume rv (m.freeStack fr.stackBlks).popFrame os))
  | return_ub {val? fr rest globals m os}
      (hbad : ¬ ∃ rv,
        (match val? with
         | none => fr.retTy.isVoid = true ∧ rv = .void
         | some e => ∃ v, Eval.evalExpr prog fr.locals fr.addrLocals globals m e = some v ∧
           Eval.evalCast fr.retTy v = some rv) ∧
        (match rest, fr.retCb?, fr.retDst? with
         | caller :: _, none, some d => (Eval.setLocalTyped caller.localTys caller.locals d rv).isSome = true
         | _, _, _ => True)) :
      StmtRel prog ext (.running (.returnStmt val?) (fr :: rest) globals m os) .ub

/-- Relational presentation of `Semantics.step`: the environment may deliver a signal to an installed
handler that is not running (`deliverSignal` gives the handler call, or UB for a bad handler), a
statement that breaks the handler-context restrictions (`sigCtxOk`) is UB, and otherwise the
statement takes its `StmtRel` step. -/
inductive StepRel (prog : Program) (ext : ExtHandler) : RunState → RunState → Prop where
  | sig_deliver {n stmt fr rest globals m os o s'}
      (hdel : deliverSignal prog o n stmt fr rest globals m os = some s') :
      StepRel prog ext (.running stmt (fr :: rest) globals m os) s'
  | sig_ctx_ub {stmt fr rest globals m os} (hctx : sigCtxOk prog stmt fr globals m os = false) :
      StepRel prog ext (.running stmt (fr :: rest) globals m os) .ub
  | stmt {s s'}
      (hctx : ∀ stmt fr rest globals m os, s = .running stmt (fr :: rest) globals m os →
        sigCtxOk prog stmt fr globals m os = true)
      (h : StmtRel prog ext s s') : StepRel prog ext s s'

theorem deliverSignal_noSig {prog : Program} {o : Oracle} {n : Int} {stmt : Stmt} {fr : Frame}
    {rest : List Frame} {globals : GlobalAddrEnv} {m : Mem} {os : OSState} (h : NoSig os) :
    deliverSignal prog o n stmt fr rest globals m os = none := by
  simp [deliverSignal, h.1, h.2]

theorem sigCtxOk_noSig {prog : Program} {stmt : Stmt} {fr : Frame} {globals : GlobalAddrEnv} {m : Mem}
    {os : OSState} (h : NoSig os) : sigCtxOk prog stmt fr globals m os = true := by
  simp [sigCtxOk, h.2]

/-- In a quiet state no signal is delivered and no handler-context restriction applies: every
`StepRel` step is a `StmtRel` step. -/
theorem stmtRel_of_stepRel {prog : Program} {ext : ExtHandler} {s s' : RunState} (hq : s.quiet)
    (h : StepRel prog ext s s') : StmtRel prog ext s s' := by
  cases h with
  | sig_deliver hdel => rw [deliverSignal_noSig hq] at hdel; cases hdel
  | sig_ctx_ub hctx => rw [sigCtxOk_noSig hq] at hctx; cases hctx
  | stmt _ h => exact h

/-- Relational safety: every reachable state is quiet and not `.ub`, and every non-returned
reachable state can step. -/
def SafeRel (prog : Program) (ext : ExtHandler) (s0 : RunState) : Prop :=
  ∀ s', Star (StmtRel prog ext) s0 s' →
    s'.quiet ∧ ¬ s'.isUB ∧ (s'.isReturned = true ∨ ∃ s'', StmtRel prog ext s' s'')

/-- `Spec.ContractCallSafe` stated over `StmtRel`. -/
def ContractCallSafeRel (prog : Program) (ext : ExtHandler)
    (globals : GlobalAddrEnv) (c : FnContract) (stackBudget : Nat := 64) : Prop :=
  ∃ fn, prog.findFn? c.fnSym = some fn ∧
    ∀ (m : Mem) (os : OSState) (args : List Val),
      NoSig os →
      m.stackDepth + stackBudget ≤ m.maxStackDepth →
      Eval.StaticInitOk prog m →
      Eval.GlobalInitOk prog globals m →
      Eval.ErrnoInitOk globals m os →
      args.length = c.paramTys.length →
      (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy prog.tags ty v) →
      interpSpecProp m args none c.pre →
      ∃ s0, entryState prog fn globals m os args = some s0 ∧
        SafeRel prog ext s0 ∧
        ∀ rv m' os', Star (StmtRel prog ext) s0 (.returned rv m' os') →
          interpSpecProp m' args (some rv) c.post

/-- `Spec.ContractSafety` stated over `StmtRel`. -/
def ContractSafetyRel (tus : List TranslationUnit) (contracts : List FnContract)
    (ext : ExtHandler) (stackBudget : Nat := 64) : Prop :=
  let prog := linkTUs tus
  ∀ (globals : GlobalAddrEnv),
    ∀ c ∈ contracts, ContractCallSafeRel prog ext globals c stackBudget

/-! ## Every transition of `step` is a transition of `StepRel` -/

private theorem symRef_beq_iff (a b : SymRef) : (a == b) = true ↔ a = b := by
  cases a with | mk t n => cases b with | mk t' n' =>
  show (t == t' && n == n') = true ↔ _
  simp

private theorem allocStackLocals_none_any {tags : TypeEnv} {base1 base2 : Nat → UInt64} :
    ∀ (ds : List LocalDecl) {m1 m2 : Mem} {i1 i2 : Nat} {env1 env2 : LocalAddrEnv} {blks1 blks2 : List BlockId},
      allocStackLocals tags m1 base1 i1 ds env1 blks1 = none →
      allocStackLocals tags m2 base2 i2 ds env2 blks2 = none
  | [], _, _, _, _, _, _, _, _, h => by simp [allocStackLocals] at h
  | d :: ds, m1, m2, i1, i2, env1, env2, blks1, blks2, h => by
    unfold allocStackLocals at h ⊢
    by_cases hd : d.isAddressTaken = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hsz : max 1 (sizeofTy tags d.ty) < ptrDiffLimit
      · have hal : 0 < max 1 (alignofTy tags d.ty) := by omega
        simp only [hsz, hal, ↓reduceDIte] at h ⊢
        exact allocStackLocals_none_any ds h
      · simp only [hsz, ↓reduceDIte]
    · simp only [hd, Bool.not_false, ↓reduceIte] at h ⊢
      exact allocStackLocals_none_any ds h

private theorem allocStack_some {tags : TypeEnv} {m : Mem} {o : Oracle} {ds : List LocalDecl}
    {env : LocalAddrEnv} {r : LocalAddrEnv × List BlockId × Mem} (h : allocStack tags m o ds env = some r) :
    ∃ base, allocStackLocals tags m base 0 ds env [] = some r :=
  ⟨o.base, h⟩

private theorem allocStack_none {tags : TypeEnv} {m : Mem} {o : Oracle} {ds : List LocalDecl}
    {env : LocalAddrEnv} (h : allocStack tags m o ds env = none) (base : Nat → UInt64) :
    allocStackLocals tags m base 0 ds env [] = none :=
  allocStackLocals_none_any ds h

private theorem returnVal?_iff {ev : Expr → Option Val} {retTy : CTy} {val? : Option Expr} {rv : Val} :
    returnVal? ev retTy val? = some rv ↔
      (match val?, rv with
       | none, rv => retTy.isVoid = true ∧ rv = .void
       | some e, rv => ∃ v, ev e = some v ∧ Eval.evalCast retTy v = some rv) := by
  cases val? with
  | none =>
    simp only [returnVal?]
    by_cases hv : retTy.isVoid = true <;> simp [hv, eq_comm]
  | some e => simp only [returnVal?, Option.bind_eq_some_iff]

private theorem stepStmt_rel (prog : Program) (ext : ExtFn) (o : Oracle) (stmt : Stmt)
    (fr : Frame) (rest : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState) :
    StmtRel prog (extRel ext) (.running stmt (fr :: rest) globals m os)
      (stepStmt prog ext o stmt fr rest globals m os) := by
  cases stmt with
  | skip =>
    simp only [stepStmt]
    split
    next h => exact .skip_stmt h
    next h => exact .skip_loop h
    next h => exact .skip_switchBreak h
    next h => exact .skip_exitScope h
    next h =>
      split
      next =>
        split
        next hv => exact .skip_return_top h (Or.inl ⟨hv, rfl⟩)
        next hv =>
          split
          next hm => exact .skip_return_top h (Or.inr ⟨hm.1, hm.2, rfl⟩)
          next hm =>
            refine .skip_ub h (Or.inl rfl) (Or.inl ⟨by simpa using hv, ?_⟩)
            by_cases hs : fr.fnSym = ⟨none, "main"⟩
            · have ht : fr.retTy ≠ .int .i32 := fun ht => hm ⟨hs, ht⟩
              simp [ht]
            · have hb : (fr.fnSym == ⟨none, "main"⟩) = false := by
                cases hb : fr.fnSym == ⟨none, "main"⟩
                · rfl
                · exact absurd ((symRef_beq_iff _ _).mp hb) hs
              simp [hb]
      next caller rs origDst? resume hcb =>
        exact .skip_cb h hcb
      next caller rs hncb =>
        split
        next hv => exact .skip_return_nested h hv.1 hv.2 hncb
        next hv =>
          refine .skip_ub h (Or.inr hncb) ?_
          by_cases hvoid : fr.retTy.isVoid = true
          · refine Or.inr ⟨by simp, ?_⟩
            cases hd : fr.retDst? with
            | none => exact absurd ⟨hvoid, hd⟩ hv
            | some d => rfl
          · exact Or.inl ⟨by simpa using hvoid, by simp⟩
  | seq s1 s2 => exact .seq
  | scope decls body =>
    simp only [stepStmt]
    split
    next addr' newBlks m' h =>
      obtain ⟨base, hloc⟩ := allocStack_some h
      exact .scope_enter hloc
    next h => exact .scope_ub (by rintro ⟨base, a, n, m', hloc⟩; rw [allocStack_none h base] at hloc; cases hloc)
  | setLocal name rhs =>
    by_cases hva : ∃ a t, rhs = .vaArg a t
    · rcases hva with ⟨ap, ty, rfl⟩
      exact .setLocal_vaArg (o := o)
    · have hnotva : ∀ a t, rhs ≠ .vaArg a t := fun a t h => hva ⟨a, t, h⟩
      cases rhs with
      | vaArg _ _ => exact False.elim (hnotva _ _ rfl)
      | _ =>
        simp only [stepStmt]
        split
        next loc' h =>
          obtain ⟨v, he, hset⟩ := Option.bind_eq_some_iff.mp h
          exact .setLocal_ok hnotva he hset
        next h => exact .setLocal_ub hnotva h
  | load dst addr ty =>
    simp only [stepStmt]
    split
    next b off sub ha =>
      split
      next loc' h =>
        obtain ⟨v, hrd, hset⟩ := Option.bind_eq_some_iff.mp h
        exact .load_ok ha hrd hset
      next h =>
        exact .load_ub (by
          rintro ⟨b', off', sub', v, loc', ha', hrd, hset⟩
          rw [ha] at ha'; cases ha'
          simp [hrd, hset] at h)
    next hne => exact .load_ub (by rintro ⟨b, off, sub, v, loc', ha, _⟩; exact hne b off sub ha)
  | store addr ty val =>
    simp only [stepStmt]
    split
    next b off sub v' ha hv =>
      obtain ⟨v, hv1, hc⟩ := Option.bind_eq_some_iff.mp hv
      split
      next m' hw => exact .store_ok ha hv1 hc hw
      next hw =>
        exact .store_ub (by
          rintro ⟨b', off', sub', v2, v2', m', ha', hv', hc', hw'⟩
          rw [ha] at ha'; cases ha'
          rw [hv1] at hv'; cases hv'
          rw [hc] at hc'; cases hc'
          rw [hw] at hw'; cases hw')
    next hne =>
      exact .store_ub (by
        rintro ⟨b, off, sub, v, v', m', ha, hv, hc, _⟩
        exact hne b off sub v' ha (by simp [hv, hc]))
  | loadBitfield dst base tag fld =>
    simp only [stepStmt]
    split
    next b off sub fl ha hfl =>
      split
      next loc' h =>
        obtain ⟨v, hrd, hset⟩ := Option.bind_eq_some_iff.mp h
        exact .loadBitfield_ok ha hfl hrd hset
      next h =>
        exact .loadBitfield_ub (by
          rintro ⟨b', off', sub', fl', v, loc', ha', hfl', hrd, hset⟩
          rw [ha] at ha'; cases ha'
          rw [hfl] at hfl'; cases hfl'
          simp [hrd, hset] at h)
    next hne =>
      exact .loadBitfield_ub (by rintro ⟨b, off, sub, fl, v, loc', ha, hfl, _⟩; exact hne b off sub fl ha hfl)
  | storeBitfield base tag fld val =>
    simp only [stepStmt]
    split
    next b off sub fl ha hfl =>
      split
      next m' h =>
        obtain ⟨v', hv', hw⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v, hv, hc⟩ := Option.bind_eq_some_iff.mp hv'
        exact .storeBitfield_ok ha hfl hv hc hw
      next h =>
        exact .storeBitfield_ub (by
          rintro ⟨b', off', sub', fl', v, v', m', ha', hfl', hv, hc, hw⟩
          rw [ha] at ha'; cases ha'
          rw [hfl] at hfl'; cases hfl'
          simp [hv, hc, hw] at h)
    next hne =>
      exact .storeBitfield_ub (by
        rintro ⟨b, off, sub, fl, v, v', m', ha, hfl, _⟩
        exact hne b off sub fl ha hfl)
  | sealLocal name =>
    simp only [stepStmt]
    split
    next b ty ha =>
      split
      next m' hs => exact .sealLocal_ok ha hs
      next hs =>
        exact .sealLocal_ub (by
          rintro ⟨b', ty', m', ha', hs'⟩
          rw [ha] at ha'; cases ha'
          rw [hs] at hs'; cases hs')
    next ha => exact .sealLocal_ub (by rintro ⟨b, ty, m', ha', _⟩; rw [ha] at ha'; cases ha')
  | switchStmt cond cases =>
    simp only [stepStmt]
    split
    next k iv h =>
      obtain ⟨v, hc, hi⟩ := Option.bind_eq_some_iff.mp h
      exact .switch_ok hc hi
    next h => exact .switch_ub h
  | switchCase k? b next => exact .switchCase_ub
  | ifElse cond t e =>
    simp only [stepStmt]
    split
    next c h =>
      obtain ⟨v, hc, ht⟩ := Option.bind_eq_some_iff.mp h
      cases c
      · exact .if_false hc ht
      · exact .if_true hc ht
    next h => exact .if_ub h
  | whileLoop cond b =>
    simp only [stepStmt]
    split
    next h =>
      obtain ⟨v, hc, ht⟩ := Option.bind_eq_some_iff.mp h
      exact .while_true hc ht
    next h =>
      obtain ⟨v, hc, hf⟩ := Option.bind_eq_some_iff.mp h
      exact .while_false hc hf
    next h => exact .while_ub h
  | breakStmt =>
    simp only [stepStmt]
    split
    next items blks loc' addr' tys' h => exact .break_ok h
    next h => exact .break_ub h
  | continueStmt =>
    simp only [stepStmt]
    split
    next c b items blks loc' addr' tys' h => exact .continue_ok h
    next h => exact .continue_ub h
  | labelStmt lbl b => exact .label
  | gotoStmt lbl =>
    simp only [stepStmt]
    split
    next target k' loc' addr' tys' sBlks' m' h => exact .goto_ok h
    next h => exact .goto_ub ⟨o.base, h⟩
  | call dst? callee argExprs =>
    simp only [stepStmt]
    split
    next sym sig argVals hcal hargs =>
      split
      next fn hfn =>
        split
        next hsig =>
          split
          next coerced m1 hco hpush =>
            split
            next addrLocs sBlks m2 h =>
              obtain ⟨base, hloc⟩ := allocStack_some h
              exact .call_internal hcal hargs hfn hsig hco hpush hloc
            next h =>
              exact .call_ub (by
                rintro ⟨sym', sig', argVals', hcal', hargs', hcase⟩
                rw [hcal] at hcal'; cases hcal'
                rw [hargs] at hargs'; cases hargs'
                rcases hcase with ⟨fn', coerced', m1', base, a, s, m2, hfn', _, hco', hpush', hloc⟩ | ⟨_, _, _, _, hnfn, _⟩
                · rw [hfn] at hfn'; cases hfn'
                  rw [hco] at hco'; cases hco'
                  rw [hpush] at hpush'; cases hpush'
                  rw [allocStack_none h base] at hloc; cases hloc
                · rw [hfn] at hnfn; cases hnfn)
          next hne =>
            exact .call_ub (by
              rintro ⟨sym', sig', argVals', hcal', hargs', hcase⟩
              rw [hcal] at hcal'; cases hcal'
              rw [hargs] at hargs'; cases hargs'
              rcases hcase with ⟨fn', coerced', m1', _, _, _, _, hfn', _, hco', hpush', _⟩ | ⟨_, _, _, _, hnfn, _⟩
              · rw [hfn] at hfn'; cases hfn'
                exact hne coerced' m1' hco' hpush'
              · rw [hfn] at hnfn; cases hnfn)
        next hsig =>
          exact .call_ub (by
            rintro ⟨sym', sig', argVals', hcal', hargs', hcase⟩
            rw [hcal] at hcal'; cases hcal'
            rw [hargs] at hargs'; cases hargs'
            rcases hcase with ⟨fn', _, _, _, _, _, _, hfn', hsig', _⟩ | ⟨_, _, _, _, hnfn, _⟩
            · rw [hfn] at hfn'; cases hfn'
              exact hsig hsig'
            · rw [hfn] at hnfn; cases hnfn)
      next hnfn =>
        split
        next rty ptys va hsig =>
          split
          next coerced hco =>
            by_cases hva : isVaBuiltin sym.name = true
            · simp only [hva, ↓reduceIte]
              exact .call_va hcal hargs hnfn hsig hco hva
            · have hnva : isVaBuiltin sym.name = false := by
                cases hv : isVaBuiltin sym.name <;> simp_all
              simp only [hnva, Bool.false_eq_true, ↓reduceIte]
              cases hout : ext o sym.name coerced m os with
              | ub =>
                exact .call_ext (out := .ub) hcal hargs hnfn hsig hco hnva
                  (fun _ _ _ _ _ h => by cases h)
                  (show extRel ext sym.name coerced m os .ub from ⟨o, hout⟩)
              | exit c m' os' =>
                exact .call_ext (out := .exit c m' os') hcal hargs hnfn hsig hco hnva
                  (fun _ _ _ _ _ h => by cases h)
                  (show extRel ext sym.name coerced m os (.exit c m' os') from ⟨o, hout⟩)
              | ok rv m' os' =>
                have hrel : extRel ext sym.name coerced m os (.ok rv m' os') := ⟨o, hout⟩
                have hncf : ∀ f a m1 os1 r, ExtOutcome.ok rv m' os' ≠ .callFn f a m1 os1 r :=
                  fun _ _ _ _ _ h => by cases h
                cases dst? with
                | none => exact .call_ext (out := .ok rv m' os') (dst? := none) hcal hargs hnfn hsig hco hnva hncf hrel
                | some d => exact .call_ext (out := .ok rv m' os') (dst? := some d) hcal hargs hnfn hsig hco hnva hncf hrel
              | callFn f a m1 os1 r =>
                exact .call_ext_cb hcal hargs hnfn hsig hco hnva
                  (show extRel ext sym.name coerced m os (.callFn f a m1 os1 r) from ⟨o, hout⟩)
          next hco =>
            exact .call_ub (by
              rintro ⟨sym', sig', argVals', hcal', hargs', hcase⟩
              rw [hcal] at hcal'; cases hcal'
              rw [hargs] at hargs'; cases hargs'
              rcases hcase with ⟨fn', _, _, _, _, _, _, hfn', _⟩ | ⟨_, ptys', va', coerced', _, hsig', hco'⟩
              · rw [hnfn] at hfn'; cases hfn'
              · rw [hsig] at hsig'; cases hsig'
                rw [hco] at hco'; cases hco')
        next hne =>
          exact .call_ub (by
            rintro ⟨sym', sig', argVals', hcal', hargs', hcase⟩
            rw [hcal] at hcal'; cases hcal'
            rw [hargs] at hargs'; cases hargs'
            rcases hcase with ⟨fn', _, _, _, _, _, _, hfn', _⟩ | ⟨rty, ptys, va, _, _, hsig', _⟩
            · rw [hnfn] at hfn'; cases hfn'
            · exact hne rty ptys va hsig')
    next hne =>
      exact .call_ub (by
        rintro ⟨sym, sig, argVals, hcal, hargs, _⟩
        exact hne sym sig argVals hcal hargs)
  | returnStmt val? =>
    simp only [stepStmt]
    split
    next hrv =>
      exact .return_ub (by
        rintro ⟨rv, hret, _⟩
        rw [returnVal?_iff.mpr hret] at hrv; cases hrv)
    next rv hrv =>
      refine .return_top_ok ?_
      have h := returnVal?_iff.mp hrv
      cases val? <;> exact h
    next rv caller rs origDst? resume hrv hcb =>
      exact .return_cb hcb (returnVal?_iff.mp hrv)
    next rv caller rs hrv hncb =>
      split
      next hd => exact .return_nested_ok (locals' := caller.locals) hncb (returnVal?_iff.mp hrv) (by simp [hd])
      next d hd =>
        split
        next loc' hs => exact .return_nested_ok hncb (returnVal?_iff.mp hrv) (by simpa [hd] using hs)
        next hs =>
          exact .return_ub (by
            rintro ⟨rv', hret, hb⟩
            have hrv' := returnVal?_iff.mpr hret
            rw [hrv] at hrv'; cases hrv'
            simp [hncb, hd, hs] at hb)

/-- A step of the trusted function either leaves a finished state in place or is a `StepRel` step. -/
theorem stepRel_of_step (prog : Program) (ext : ExtFn) (o : Oracle) (s : RunState) :
    step prog ext o s = s ∨ StepRel prog (extRel ext) s (step prog ext o s) := by
  cases s with
  | ub => exact Or.inl rfl
  | returned v m os => exact Or.inl rfl
  | exited _ _ _ => exact Or.inl rfl
  | running stmt frs globals m os =>
    cases frs with
    | nil => exact Or.inr (.stmt (fun _ _ _ _ _ _ h => by cases h) .empty_frames_ub)
    | cons fr rest =>
      refine Or.inr ?_
      simp only [step]
      split
      next s' hdel =>
        obtain ⟨n, _, hn⟩ := Option.bind_eq_some_iff.mp hdel
        exact .sig_deliver hn
      next =>
        split
        next hctx =>
          exact .stmt (fun _ _ _ _ _ _ h => by cases h; exact hctx) (stepStmt_rel prog ext o stmt fr rest globals m os)
        next hctx => exact .sig_ctx_ub (by simpa using hctx)

/-- Every state the trusted function reaches from a relationally safe state is reachable, through
quiet states only, in `StmtRel`. -/
theorem star_rel_of_step {prog : Program} {ext : ExtFn} {s0 s' : RunState}
    (hsafe : SafeRel prog (extRel ext) s0)
    (h : Star (Step prog ext) s0 s') : Star (StmtRel prog (extRel ext)) s0 s' := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    obtain ⟨o, rfl⟩ := hstep
    rcases stepRel_of_step prog ext o _ with he | hr
    · rw [he]; exact ih
    · exact .tail ih (stmtRel_of_stepRel (hsafe _ ih).1 hr)

/-- Safety proved against the relational view is safety of the trusted executable semantics. -/
theorem contractSafety_of_rel {tus : List TranslationUnit} {contracts : List FnContract}
    {ext : ExtFn} {stackBudget : Nat}
    (h : ContractSafetyRel tus contracts (extRel ext) stackBudget) :
    Spec.ContractSafety tus contracts ext stackBudget := by
  intro globals c hc
  obtain ⟨fn, hfn, hall⟩ := h globals c hc
  refine ⟨fn, hfn, fun m os args h0 h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  obtain ⟨s0, hs0, hsafe, hpost⟩ := hall m os args h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨s0, hs0, fun s' hs => (hsafe s' (star_rel_of_step hsafe hs)).2.1,
    fun rv m' os' hst => hpost rv m' os' (star_rel_of_step hsafe hst)⟩

end Logic.Soundness
