import SepLogic.PCM.WP
import C99.Proof.InitNames

/-!
# Compositional Termination for Loop-Free Functions (`SepLogic.PCM.LoopFreeTerm`)

Given `C99.Sem.Safe prog cfg ext s0` (proved via `SepLogic.PCM` / `AutoPCM`), any loop-free,
goto-free function whose direct callees satisfy `CalleeTerminates` (including all external
symbols under a total `ExtHandler`) automatically satisfies `C99.Sem.TerminatesSafely`.

Composes bottom-up across arbitrary acyclic call DAGs directly on the real `(prog, cfg, ext)`
in 2–4 lines per function.
-/

namespace SepLogic.PCM.LoopFreeTerm

open Machine C99 C99.Sem

/-! ## 1. Loop-Free & Direct-Call-Restricted Syntactic Predicate + AST Weights -/

mutual
def exprOk (ok : String → Bool) : CExpr → Bool
  | .lit _ _ _ _ _ | .var _ | .sizeOfTy _ | .sizeOfExpr _
  | .offsetOf _ _ | .vaStart _ _ | .vaEnd _ => true
  | .strLit s => decide (s.utf8ByteSize + 1 < ptrDiffLimit)
  | .paren e | .unary _ e | .cast _ e | .deref e | .addrOf e
  | .member e _ | .arrow e _ | .incDec _ e => exprOk ok e
  | .binary _ l r | .logAnd l r | .logOr l r | .comma l r
  | .index l r | .assign _ l r => exprOk ok l && exprOk ok r
  | .cond c t f => exprOk ok c && exprOk ok t && exprOk ok f
  | .call (.var sym) args => ok sym && exprsOk ok args
  | .call _ _ | .vaArg _ _ | .compoundLit _ _ | .stmtExpr _ | .blockE _ _ | .ifE _ _ _
  | .typesCompat _ _ | .asmE _ _ _ _ | .fltLit _ | .bytesLit _ => false

def exprsOk (ok : String → Bool) : List CExpr → Bool
  | [] => true
  | a :: as => exprOk ok a && exprsOk ok as
end

def declOk (ok : String → Bool) (d : VarDecl) : Bool :=
  !ok d.name && match d.init? with
  | none => true
  | some (.expr e) => exprOk ok e
  | some _ => false

def declsOk (ok : String → Bool) : List VarDecl → Bool
  | [] => true
  | d :: ds => declOk ok d && declsOk ok ds

mutual
def stmtOk (ok : String → Bool) : CStmt → Bool
  | .nop | .breakStmt | .fallthrough | .returnStmt none => true
  | .returnStmt (some e) | .expr e => exprOk ok e
  | .decl d => declOk ok d
  | .decls ds => declsOk ok ds
  | .doWhileStmt body (.lit 0 _ _ _ _) => stmtOk ok body
  | .whileStmt _ _ | .doWhileStmt _ _ | .forStmt _ _ _ _ | .continueStmt | .gotoStmt _
  | .asmStmt _ _ _ _ => false
  | .block ss => stmtsOk ok ss
  | .ifStmt c t f? => exprOk ok c && stmtOk ok t && match f? with | some f => stmtOk ok f | none => true
  | .switchStmt scrut b => exprOk ok scrut && stmtOk ok b
  | .caseStmt _ b | .defaultStmt b | .labelStmt _ b => stmtOk ok b

def stmtsOk (ok : String → Bool) : List CStmt → Bool
  | [] => true
  | s :: ss => stmtOk ok s && stmtsOk ok ss
end

def frameOk (ok : String → Bool) : ExprFrame → Bool
  | .binLhsF _ r | .logAndF r | .logOrF r | .commaF r
  | .indexBaseF _ r | .assignLhsF _ r => exprOk ok r
  | .condF t f => exprOk ok t && exprOk ok f
  | .callFnF _ | .compInitF _ _ _ _ _ => false
  | .callArgF sym _ _ rest => ok sym && exprsOk ok rest
  | _ => true

def framesOk (ok : String → Bool) : List ExprFrame → Bool
  | [] => true
  | f :: fs => frameOk ok f && framesOk ok fs

def esOk (ok : String → Bool) : ExprState → Prop
  | .eval w e (.callFnF args :: rest) =>
      w = .rval ∧ (∃ sym, e = .var sym ∧ ok sym = true) ∧
      exprsOk ok args = true ∧ framesOk ok rest = true
  | .eval _ e fs => exprOk ok e = true ∧ framesOk ok fs = true
  | .ret rv (.callFnF args :: rest) =>
      (∃ sym fnTy, rv = .rval (.fnPtr sym) fnTy ∧ ok sym = true) ∧
      exprsOk ok args = true ∧ framesOk ok rest = true
  | .ret _ fs => framesOk ok fs = true

def ctxOk (ok : String → Bool) : ExprCtx → Bool
  | .discard | .returnVal => true
  | .varInit d rest => !ok d.name && declsOk ok rest
  | .branch t f => stmtOk ok t && stmtOk ok f
  | .switchScrut body => stmtOk ok body
  | .whileCond _ _ | .doWhileCond _ _ | .forCond _ _ _ | .forStep _ _ _ => false

def ctrlOk (ok : String → Bool) : Control → Prop
  | .expr es ctx _ => esOk ok es ∧ ctxOk ok ctx = true
  | .stmt s => stmtOk ok s = true

def envOk (ok : String → Bool) (env : Env) : Prop :=
  ∀ sym, ok sym = true → env.lookup sym = none

/-- A direct callee is either global or bound to a TU-local function with an allowed name. -/
def callBindingsOK (ok : String → Bool) (env : Env) : Prop :=
  ∀ sym, ok sym = true → env.lookup sym = none ∨
    ∃ b target, env.lookup sym = some (b, .typedef target .void) ∧
      target.startsWith "#" = true ∧ ok target = true

private theorem envOk.bindings {ok env} (h : envOk ok env) : callBindingsOK ok env :=
  fun g hg => Or.inl (h g hg)

/-- `FrameCont ok bottom k` holds when `k` is a loop-free intra-procedural continuation stack
resting directly on `bottom` (`.stop rt` or `.callFrame ...`), with all deferred statements
and saved environments satisfying `ok`. -/
inductive FrameCont (ok : String → Bool) (bottom : Cont) : Cont → Prop where
  | base : FrameCont ok bottom bottom
  | stmts {ss : List CStmt} {rest : Cont} :
      stmtsOk ok ss = true → FrameCont ok bottom rest → FrameCont ok bottom (.stmts ss rest)
  | blockEnd {env : Env} {blks : List BlockId} {rest : Cont} :
      callBindingsOK ok env → FrameCont ok bottom rest → FrameCont ok bottom (.blockEnd env blks rest)
  | switchCont {rest : Cont} :
      FrameCont ok bottom rest → FrameCont ok bottom (.switchCont rest)
  | doZero {body : CStmt} {k0 : IntKind} {s : LitSuffix} {r : LitRadix} {u : Option String} {rest : Cont} :
      FrameCont ok bottom rest → FrameCont ok bottom (.loop (some (.lit 0 k0 s r u)) none body true rest)

def IsFrameBottom : Cont → Prop
  | .stop _ => True
  | .callFrame _ _ _ _ _ _ _ => True
  | _ => False

mutual
def exprWt : CExpr → Nat
  | .lit _ _ _ _ _ | .strLit _ | .var _ | .sizeOfTy _ | .sizeOfExpr _
  | .vaStart _ _ | .vaEnd _ => 1
  | .paren e | .unary _ e | .cast _ e | .deref e | .addrOf e
  | .member e _ | .arrow e _ | .incDec _ e => exprWt e + 2
  | .binary _ l r | .logAnd l r | .logOr l r
  | .index l r | .assign _ l r => exprWt l + exprWt r + 4
  | .comma l r => exprWt l + exprWt r + 3
  | .cond c t f => exprWt c + max (exprWt t) (exprWt f) + 3
  | .call fn args => exprWt fn + exprsWt args + 4
  | .vaArg _ _ | .compoundLit _ _ | .stmtExpr _ | .blockE _ _ | .ifE _ _ _
  | .typesCompat _ _ | .asmE _ _ _ _ | .fltLit _ | .bytesLit _ | .offsetOf _ _ => 1

def exprsWt : List CExpr → Nat
  | [] => 0
  | a :: as => exprWt a + exprsWt as + 3
end

def frameWt : ExprFrame → Nat
  | .binLhsF _ r | .logAndF r | .logOrF r
  | .indexBaseF _ r | .assignLhsF _ r => exprWt r + 3
  | .condF t f => max (exprWt t) (exprWt f) + 2
  | .commaF r => exprWt r + 2
  | .callFnF args => exprsWt args + 3
  | .callArgF _ _ _ rest => exprsWt rest + 3
  | _ => 1

def framesWt : List ExprFrame → Nat
  | [] => 0
  | f :: fs => frameWt f + framesWt fs

def esWt : ExprState → Nat
  | .eval _ e fs => exprWt e + framesWt fs + 1
  | .ret _ fs => framesWt fs

def declWt (d : VarDecl) : Nat :=
  match d.init? with
  | some (.expr e) => exprWt e + 5
  | _ => 2

def declsWt : List VarDecl → Nat
  | [] => 1
  | d :: ds => declWt d + declsWt ds + 2

mutual
def stmtWt : CStmt → Nat
  | .nop => 1
  | .expr e => exprWt e + 5
  | .decl d => declWt d + 7
  | .decls ds => declsWt ds + 2
  | .block ss => stmtsWt ss + 4
  | .ifStmt c t f? => exprWt c + max (stmtWt t) (match f? with | some f => stmtWt f | none => 1) + 6
  | .switchStmt scrut b => exprWt scrut + stmtWt b + 6
  | .caseStmt _ b | .defaultStmt b | .labelStmt _ b => stmtWt b + 2
  | .breakStmt | .fallthrough => 2
  | .returnStmt none => 2
  | .returnStmt (some e) => exprWt e + 5
  | .doWhileStmt body _ => stmtWt body + 10
  | .whileStmt _ _ | .forStmt _ _ _ _ | .continueStmt | .gotoStmt _
  | .asmStmt _ _ _ _ => 1

def stmtsWt : List CStmt → Nat
  | [] => 0
  | s :: ss => stmtWt s + stmtsWt ss + 3
end

def ctxWt : ExprCtx → Nat
  | .discard | .returnVal => 1
  | .varInit _ rest => declsWt rest + 3
  | .branch t f => max (stmtWt t) (stmtWt f) + 2
  | .switchScrut body => stmtWt body + 2
  | .whileCond _ _ | .doWhileCond _ _ | .forCond _ _ _ | .forStep _ _ _ => 0

def contWt : Cont → Nat
  | .stop _ | .callFrame _ _ _ _ _ _ _ => 0
  | .loop (some (.lit 0 _ _ _ _)) none _ true rest => contWt rest + 1
  | .loop _ _ _ _ _ => 0
  | .stmts ss rest => stmtsWt ss + contWt rest + 2
  | .blockEnd _ _ rest | .switchCont rest => contWt rest + 1

def ctrlWt : Control → Nat
  | .expr es ctx _ => esWt es + ctxWt ctx + 1
  | .stmt .nop => 0
  | .stmt s => stmtWt s + 1

private theorem ctrlWt_stmt_le (s : CStmt) : ctrlWt (.stmt s) ≤ stmtWt s + 1 := by
  cases s <;> simp [ctrlWt, stmtWt]

/-! ## 2. Auxiliary Preservation & Weight Lemmas -/

private theorem esOk_eval_cons {ok : String → Bool} {w : Want} {e : CExpr} {f : ExprFrame} {fs : List ExprFrame}
    (hn : ∀ args, f ≠ .callFnF args) (he : exprOk ok e = true) (hf : frameOk ok f = true)
    (hfs : framesOk ok fs = true) :
    esOk ok (.eval w e (f :: fs)) := by
  cases f with
  | callFnF args => exact False.elim (hn args rfl)
  | _ => exact ⟨he, by simp [framesOk, hf, hfs]⟩

private theorem esOk_ret_cons {ok : String → Bool} {rv : ExprRes} {fs : List ExprFrame}
    (hfs : framesOk ok fs = true) :
    esOk ok (.ret rv fs) := by
  cases fs with
  | nil => exact hfs
  | cons f rest =>
    cases f with
    | callFnF _ => simp [framesOk, frameOk] at hfs
    | _ => exact hfs

private theorem esOk_eval_of_framesOk {ok : String → Bool} {w : Want} {e : CExpr} {fs : List ExprFrame}
    (he : exprOk ok e = true) (hfs : framesOk ok fs = true) :
    esOk ok (.eval w e fs) := by
  cases fs with
  | nil => exact ⟨he, hfs⟩
  | cons f rest =>
    cases f with
    | callFnF _ => simp [framesOk, frameOk] at hfs
    | _ => exact ⟨he, hfs⟩

private theorem envOk_cons {ok : String → Bool} {name : String} {bid : BlockId} {ty : CTy} {env : Env}
    (hne : ok name = false) (henv : callBindingsOK ok env) :
    callBindingsOK ok ((name, bid, ty) :: env) := by
  intro sym hsym
  have hneq : (sym == name) = false := beq_false_of_ne (fun h => by subst h; rw [hne] at hsym; cases hsym)
  simpa only [List.lookup, hneq] using henv sym hsym

private theorem envOk_pushCallParams {ok : String → Bool} {tags : TypeEnv} {base : Nat → UInt64} :
    ∀ {idx : Nat} {pvs : List (Param × Val)} {m m' : Mem} {env env' : Env} {blks blks' : List BlockId},
      (∀ pv ∈ pvs, ok pv.1.name = false) →
      callBindingsOK ok env →
      pushCallParams tags m base idx pvs env blks = some (env', blks', m') →
      callBindingsOK ok env'
  | _, [], _, _, _, _, _, _, _, henv, hp => by
    simp only [pushCallParams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, _, _⟩ := hp; exact henv
  | idx, (p, v) :: rest, m, m', env, env', blks, blks', hall, henv, hp => by
    simp only [pushCallParams] at hp
    split at hp
    · split at hp
      · split at hp
        · simp only [Option.bind] at hp
          split at hp
          · cases hp
          · exact envOk_pushCallParams (fun pv h => hall pv (List.Mem.tail _ h))
              (envOk_cons (hall (p, v) (List.Mem.head _)) henv) hp
        · cases hp
      · cases hp
    · cases hp

set_option smartUnfolding false in
private theorem findSwitchStmt_ifStmt_none (scrut : Int) (wd : Bool) (c : CExpr) (t : CStmt) :
    findSwitchStmt scrut wd (.ifStmt c t none) =
      match findSwitchStmt scrut wd t with | some s => some s | none => none := rfl

set_option smartUnfolding false in
private theorem findSwitchStmt_ifStmt_some (scrut : Int) (wd : Bool) (c : CExpr) (t f : CStmt) :
    findSwitchStmt scrut wd (.ifStmt c t (some f)) =
      match findSwitchStmt scrut wd t with | some s => some s | none => findSwitchStmt scrut wd f := rfl

mutual
private theorem findSwitchList_props (ok : String → Bool) (scrut : Int) (wd : Bool) :
    ∀ ss ss', findSwitchList scrut wd ss = some ss' →
      stmtsWt ss' ≤ stmtsWt ss ∧ (stmtsOk ok ss = true → stmtsOk ok ss' = true)
  | [], _, h => by unfold findSwitchList at h; cases h
  | hd :: tl, ss', h => by
    unfold findSwitchList at h
    cases hf : findSwitchStmt scrut wd hd with
    | some found =>
      rw [hf] at h; injection h with heq; subst heq
      have h1 := findSwitchStmt_props ok scrut wd hd found hf
      refine ⟨by simp only [stmtsWt]; omega, fun hok => ?_⟩
      simp only [stmtsOk, Bool.and_eq_true] at hok ⊢
      exact ⟨h1.2 hok.1, hok.2⟩
    | none =>
      rw [hf] at h
      have h2 := findSwitchList_props ok scrut wd tl ss' h
      refine ⟨by simp only [stmtsWt]; omega, fun hok => ?_⟩
      simp only [stmtsOk, Bool.and_eq_true] at hok
      exact h2.2 hok.2

private theorem findSwitchStmt_props (ok : String → Bool) (scrut : Int) (wd : Bool) :
    ∀ s tgt, findSwitchStmt scrut wd s = some tgt →
      stmtWt tgt ≤ stmtWt s ∧ (stmtOk ok s = true → stmtOk ok tgt = true)
  | .caseStmt v body, tgt, h => by
    change (if !wd && v == scrut then some body else findSwitchStmt scrut wd body) = some tgt at h
    by_cases hc : (!wd && v == scrut) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨by simp [stmtWt], fun hok => hok⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hb := findSwitchStmt_props ok scrut wd body tgt h
      exact ⟨by simp [stmtWt]; omega, fun hok => hb.2 hok⟩
  | .defaultStmt body, tgt, h => by
    cases wd with
    | true =>
      change some body = some tgt at h
      injection h with heq; subst heq
      exact ⟨by simp [stmtWt], fun hok => hok⟩
    | false =>
      change findSwitchStmt scrut false body = some tgt at h
      have hb := findSwitchStmt_props ok scrut false body tgt h
      exact ⟨by simp [stmtWt]; omega, fun hok => hb.2 hok⟩
  | .labelStmt _ body, tgt, h => by
    change findSwitchStmt scrut wd body = some tgt at h
    have hb := findSwitchStmt_props ok scrut wd body tgt h
    exact ⟨by simp [stmtWt]; omega, fun hok => hb.2 hok⟩
  | .block ss, tgt, h => by
    change (findSwitchList scrut wd ss).map .block = some tgt at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ss', hss, rfl⟩ := h
    have hb := findSwitchList_props ok scrut wd ss ss' hss
    exact ⟨by simp [stmtWt]; omega, fun hok => hb.2 hok⟩
  | .ifStmt c t f?, tgt, h => by
    cases f? with
    | none =>
      rw [findSwitchStmt_ifStmt_none] at h
      cases ht : findSwitchStmt scrut wd t with
      | some s =>
        rw [ht] at h; injection h with heq; subst heq
        have h1 := findSwitchStmt_props ok scrut wd t s ht
        refine ⟨by simp only [stmtWt]; omega, fun hok => ?_⟩
        simp only [stmtOk, Bool.and_eq_true] at hok; exact h1.2 hok.1.2
      | none => rw [ht] at h; cases h
    | some f =>
      rw [findSwitchStmt_ifStmt_some] at h
      cases ht : findSwitchStmt scrut wd t with
      | some s =>
        rw [ht] at h; injection h with heq; subst heq
        have h1 := findSwitchStmt_props ok scrut wd t s ht
        refine ⟨by simp only [stmtWt]; omega, fun hok => ?_⟩
        simp only [stmtOk, Bool.and_eq_true] at hok; exact h1.2 hok.1.2
      | none =>
        rw [ht] at h
        have h2 := findSwitchStmt_props ok scrut wd f tgt h
        refine ⟨by simp only [stmtWt]; omega, fun hok => ?_⟩
        simp only [stmtOk, Bool.and_eq_true] at hok; exact h2.2 hok.2
  | .nop, _, h | .expr _, _, h | .decl _, _, h | .decls _, _, h
  | .whileStmt _ _, _, h | .doWhileStmt _ _, _, h | .forStmt _ _ _ _, _, h
  | .switchStmt _ _, _, h | .breakStmt, _, h | .continueStmt, _, h
  | .gotoStmt _, _, h | .returnStmt _, _, h
  | .fallthrough, _, h | .asmStmt _ _ _ _, _, h => by change none = some _ at h; cases h
end

private theorem findSwitchTarget_props {ok : String → Bool} {scrut : Int} {body tgt : CStmt}
    (h : findSwitchTarget scrut body = some tgt) :
    stmtWt tgt ≤ stmtWt body ∧ (stmtOk ok body = true → stmtOk ok tgt = true) := by
  unfold findSwitchTarget Option.orElse at h
  cases h1 : findSwitchStmt scrut false body with
  | some s =>
    rw [h1] at h; injection h with heq; subst heq
    exact findSwitchStmt_props ok scrut false body s h1
  | none =>
    rw [h1] at h
    exact findSwitchStmt_props ok scrut true body tgt h

private theorem unwindBreak_frameCont {ok : String → Bool} {bottom : Cont} (hbot : IsFrameBottom bottom)
    {k : Cont} (hk : FrameCont ok bottom k)
    {m m' : Mem} {env env' : Env} {blks blks' : List BlockId} {k' : Cont}
    (henv : callBindingsOK ok env)
    (h : unwindBreak m env blks k = some (env', blks', m', k')) :
    FrameCont ok bottom k' ∧ callBindingsOK ok env' ∧ contWt k' < contWt k := by
  induction hk generalizing m env blks with
  | base =>
    cases bottom <;> simp [IsFrameBottom, unwindBreak] at hbot h
  | stmts _ hrest ih =>
    simp only [unwindBreak] at h
    obtain ⟨hf, he, hlt⟩ := ih henv h
    exact ⟨hf, he, by simp only [contWt]; omega⟩
  | blockEnd heSaved _ ih =>
    simp only [unwindBreak] at h
    obtain ⟨hf, he, hlt⟩ := ih heSaved h
    exact ⟨hf, he, by simp only [contWt]; omega⟩
  | switchCont hrest =>
    simp only [unwindBreak, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _, rfl⟩ := h
    exact ⟨hrest, henv, by simp [contWt]⟩
  | doZero hrest =>
    simp only [unwindBreak, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _, rfl⟩ := h
    exact ⟨hrest, henv, by simp [contWt]⟩

def FrameExit (bottom : Cont) (s : RunState) : Prop :=
  match bottom with
  | .stop _ => ∃ v m os, s = .returned v m os
  | .callFrame re rb _ _ fs ctx rk =>
      ∃ rv m os, s = .running (.expr (.ret rv fs) ctx []) re rb m os rk
  | _ => False

private theorem unwindReturn_frameCont {ok : String → Bool} {bottom : Cont} (hbot : IsFrameBottom bottom)
    {k : Cont} (hk : FrameCont ok bottom k) (m : Mem) (blks : List BlockId) :
    match bottom with
    | .stop _ => unwindReturn m blks k = none
    | .callFrame re rb rt _fnBody fs ctx rk =>
        ∃ m', unwindReturn m blks k = some (re, rb, rt, m', fs, ctx, rk)
    | _ => True := by
  cases bottom with
  | stop rt =>
    induction hk generalizing m blks with
    | base => rfl
    | stmts _ _ ih => exact ih m blks
    | blockEnd _ _ ih => exact ih (m.freeStack blks) _
    | switchCont _ ih => exact ih m blks
    | doZero _ ih => exact ih m blks
  | callFrame re rb rt fnBody fs ctx rk =>
    induction hk generalizing m blks with
    | base => exact ⟨_, rfl⟩
    | stmts _ _ ih => exact ih m blks
    | blockEnd _ _ ih => exact ih (m.freeStack blks) _
    | switchCont _ ih => exact ih m blks
    | doZero _ ih => exact ih m blks
  | _ => trivial

/-! ## 3. Strictly Decreasing Expression Weight + `esOk` Preservation -/

private theorem stepExprPure_eval_nonCallFn {prog : Prog} {cfg : PointerConfig} {ok : String → Bool}
    {env : Env} {m m' : Mem} {mods mods' : ModSet} {w : Want} {e : CExpr} {fs : List ExprFrame}
    {es' : ExprState}
    (he : exprOk ok e = true) (hfs : framesOk ok fs = true)
    (h : stepExprPure prog cfg env m mods (.eval w e fs) = some (es', m', mods')) :
    esWt es' < esWt (.eval w e fs) ∧ esOk ok es' := by
  cases e with
  | paren e1 =>
    simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact ⟨by simp only [esWt, exprWt]; omega, esOk_eval_of_framesOk he hfs⟩
  | lit _ _ _ _ _ =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
  | strLit _ => cases w <;> simp [stepExprPure] at h
  | var x =>
    cases w with
    | lval =>
      simp only [stepExprPure] at h
      split at h
      · cases h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨_, _, _⟩, _, heq⟩ := h; cases heq
        exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega, esOk_ret_cons (by simpa [framesOk, frameOk] using hfs)⟩
      · cases h
    | rval =>
      simp only [stepExprPure] at h
      cases hl : env.lookup x with
      | some p =>
        rw [hl] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
      | none =>
        rw [hl] at h
        cases hen : enumConst? prog.tags x with
        | some _ =>
          rw [hen] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
        | none =>
          rw [hen] at h; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
  | sizeOfTy _ =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
  | sizeOfExpr _ =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
  | unary _ e1 =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | binary _ l r =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he.1 he.2 hfs⟩
  | logAnd l r =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he.1 he.2 hfs⟩
  | logOr l r =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he.1 he.2 hfs⟩
  | cond c t f =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he.1.1 (by simp [frameOk, he.1.2, he.2]) hfs⟩
  | comma l r =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he.1 he.2 hfs⟩
  | cast _ e1 =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | deref e1 =>
    simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
      esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | addrOf e1 =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | index b idx =>
    simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
    exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
      esOk_eval_cons (fun _ hc => by cases hc) he.1 he.2 hfs⟩
  | member b _ =>
    simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
      esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | arrow b _ =>
    simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
      esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | assign _ l r =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he.1 he.2 hfs⟩
  | incDec _ l =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h
      exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
        esOk_eval_cons (fun _ hc => by cases hc) he rfl hfs⟩
  | call fn args =>
    cases fn with
    | var sym =>
      cases w with
      | lval => simp [stepExprPure] at h
      | rval =>
        simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h; simp only [exprOk, Bool.and_eq_true] at he
        exact ⟨by simp only [esWt, exprWt, framesWt, frameWt]; omega,
          ⟨rfl, ⟨sym, rfl, he.1⟩, he.2, hfs⟩⟩
    | _ => simp [exprOk] at he
  | vaStart ap _ =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, bind, Option.bind, guard, pure, Pure.pure] at h
      cases hl : env.lookup ap with
      | none => rw [hl] at h; cases h
      | some p =>
        rw [hl] at h; by_cases ht : p.2.isVaList = true
        · simp only [ht, ↓reduceIte] at h
          cases hw : m.writeBytes p.1 0 (List.replicate (sizeofTy prog.tags .vaList) (.byte 1)) with
          | none => rw [hw] at h; cases h
          | some m1 => rw [hw] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
        · simp [ht] at h
  | vaEnd ap =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, bind, Option.bind, guard, pure, Pure.pure] at h
      cases hl : env.lookup ap with
      | none => rw [hl] at h; cases h
      | some p =>
        rw [hl] at h; by_cases ht : p.2.isVaList = true
        · simp only [ht, ↓reduceIte] at h
          cases hw : m.writeBytes p.1 0 (List.replicate (sizeofTy prog.tags .vaList) .undef) with
          | none => rw [hw] at h; cases h
          | some m1 => rw [hw] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
        · simp [ht] at h
  | offsetOf ty path =>
    cases w with
    | lval => simp [stepExprPure] at h
    | rval =>
      simp only [stepExprPure, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨_, _⟩, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, exprWt]; omega, esOk_ret_cons hfs⟩
  | vaArg _ _ | compoundLit _ _ | stmtExpr _ | blockE _ _ | ifE _ _ _
  | typesCompat _ _ | asmE _ _ _ _ | fltLit _ | bytesLit _ =>
    simp [exprOk] at he

private theorem stepExprPure_wt_ok {prog : Prog} {cfg : PointerConfig} {ok : String → Bool}
    {env : Env} {m m' : Mem} {mods mods' : ModSet} {es es' : ExprState}
    (henum : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (henv : callBindingsOK ok env) (hes : esOk ok es)
    (h : stepExprPure prog cfg env m mods es = some (es', m', mods')) :
    esWt es' < esWt es ∧ esOk ok es' := by
  cases es with
  | eval w e fs =>
    cases fs with
    | nil => exact stepExprPure_eval_nonCallFn hes.1 hes.2 h
    | cons f0 rest0 =>
      cases f0 with
      | callFnF args =>
        obtain ⟨rfl, ⟨sym, rfl, hsym⟩, hargs, hrest⟩ := hes
        rcases henv sym hsym with hglobal | ⟨b, target, hlocal, hmarker, htarget⟩
        · simp only [stepExprPure, hglobal, henum sym hsym, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨rt, ps, va⟩, _, rfl, _, _⟩ := h
          exact ⟨by simp only [esWt, exprWt]; omega, ⟨⟨sym, .fnPtr rt ps va, rfl, hsym⟩, hargs, hrest⟩⟩
        · have unreadable : readPlace prog.tags m mods .rval b 0 (.typedef target .void) = none := by
            dsimp [readPlace, readVal, CTy.unqual]
            cases mods.conflicts b 0 (sizeofTy prog.tags _) <;> rfl
          simp only [stepExprPure, hlocal, unreadable, Option.orElse, bindingFn?, hmarker,
            ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, ⟨_, ⟨⟨rt, ps, va⟩, _, rfl⟩, rfl⟩, rfl, _, _⟩ := h
          exact ⟨by simp only [esWt, exprWt]; omega, ⟨⟨target, .fnPtr rt ps va, rfl, htarget⟩, hargs, hrest⟩⟩
      | _ => exact stepExprPure_eval_nonCallFn hes.1 hes.2 h
  | ret rv fs =>
    cases fs with
    | nil => cases rv <;> simp [stepExprPure] at h
    | cons f rest =>
      cases f with
      | callFnF args =>
        obtain ⟨⟨sym, fnTy, rfl, hsym⟩, hargs, hrest⟩ := hes
        cases args with
        | nil => simp [stepExprPure] at h
        | cons arg rest' =>
          simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h
          simp only [exprsOk, Bool.and_eq_true] at hargs
          exact ⟨by simp only [esWt, framesWt, frameWt, exprsWt]; omega,
            esOk_eval_cons (fun _ hc => by cases hc) hargs.1 (by simp [frameOk, hsym, hargs.2]) hrest⟩
      | callArgF sym fnTy done rest' =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v ty =>
          cases rest' with
          | nil => simp [stepExprPure] at h
          | cons arg rest'' =>
            simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _, _⟩ := h
            have hargs := hes.1.2; simp only [exprsOk, Bool.and_eq_true] at hargs
            exact ⟨by simp only [esWt, framesWt, frameWt, exprsWt]; omega,
              esOk_eval_cons (fun _ hc => by cases hc) hargs.1 (by simp [frameOk, hes.1.1, hargs.2]) hes.2⟩
        | _ => simp [stepExprPure] at h
      | unaryF op =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v _ =>
          simp only [stepExprPure, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | binLhsF op r =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v _ =>
          simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h
          exact ⟨by simp only [esWt, framesWt, frameWt]; omega,
            esOk_eval_cons (fun _ hc => by cases hc) hes.1 rfl hes.2⟩
        | _ => simp [stepExprPure] at h
      | binRhsF op v1 t1 =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v2 t2 =>
          simp only [stepExprPure, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | logAndF r =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v1 _ =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases ht : isTruthy v1 with
          | none => rw [ht] at h; cases h
          | some b =>
            rw [ht] at h; cases b
            · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h
              exact ⟨by simp only [esWt, framesWt, frameWt]; omega,
                esOk_eval_cons (fun _ hc => by cases hc) hes.1 rfl hes.2⟩
        | _ => simp [stepExprPure] at h
      | logAndEndF =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v2 _ =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases ht : isTruthy v2 with
          | none => rw [ht] at h; cases h
          | some b => rw [ht] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | logOrF r =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v1 _ =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases ht : isTruthy v1 with
          | none => rw [ht] at h; cases h
          | some b =>
            rw [ht] at h; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h
              exact ⟨by simp only [esWt, framesWt, frameWt]; omega,
                esOk_eval_cons (fun _ hc => by cases hc) hes.1 rfl hes.2⟩
            · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | logOrEndF =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v2 _ =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases ht : isTruthy v2 with
          | none => rw [ht] at h; cases h
          | some b => rw [ht] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | condF t f =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval vc _ =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases ht : isTruthy vc with
          | none => rw [ht] at h; cases h
          | some b =>
            rw [ht] at h; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_eval_of_framesOk hes.1.2 hes.2⟩
            · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_eval_of_framesOk hes.1.1 hes.2⟩
        | _ => simp [stepExprPure] at h
      | commaF r =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_eval_of_framesOk hes.1 hes.2⟩
      | castF ty =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval v _ =>
          simp only [stepExprPure, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | derefF w =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval p pty =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases hty : pty.unqual with
          | ptr el =>
            simp only [hty] at h; cases p with
            | ptr b off =>
              simp only at h
              cases hr : readPlace prog.tags m mods w b off el with
              | none => simp [hr] at h
              | some r => simp only [hr, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
            | _ => simp at h
          | fnPtr rt ps va =>
            simp only [hty] at h; by_cases hw : (w == .rval) = true
            · simp only [hw, guard, ↓reduceIte] at h
              cases p with
              | fnPtr sym => injection h with h1; injection h1 with h2 _; subst h2; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
              | _ => simp at h
            · simp [hw, guard] at h
          | _ => simp [hty] at h
        | _ => simp [stepExprPure] at h
      | addrOfF =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | lval _ _ _ =>
          simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | indexBaseF w idx =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval _ _ =>
          simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h
          exact ⟨by simp only [esWt, framesWt, frameWt]; omega,
            esOk_eval_cons (fun _ hc => by cases hc) hes.1 rfl hes.2⟩
        | _ => simp [stepExprPure] at h
      | indexIdxF w p pty =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval iv _ =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases hty : pty.unqual with
          | ptr el =>
            simp only [hty] at h
            cases hi : valAsInt? iv with
            | none => simp [hi] at h
            | some pk =>
              simp only [hi] at h
              cases ha : evalPtrAdd cfg prog.tags m p el pk.2 with
              | none => simp [ha] at h
              | some q =>
                simp only [ha] at h
                cases q with
                | ptr b off =>
                  simp only at h
                  cases hr : readPlace prog.tags m mods w b off el with
                  | none => simp [hr] at h
                  | some r => simp only [hr, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
                | _ => simp at h
          | _ => simp [hty] at h
        | _ => simp [stepExprPure] at h
      | memberF w fld =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | lval b off ty =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases hf : fieldLayout? prog.tags ty fld with
          | none => simp [hf] at h
          | some fl =>
            simp only [hf] at h
            cases hr : readPlace prog.tags m mods w b (off + Int64.ofInt fl.1) fl.2 with
            | none => simp [hr] at h
            | some r => simp [hr] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
        | _ => simp [stepExprPure] at h
      | arrowF w fld =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | rval p pty =>
          simp only [stepExprPure, bind, Option.bind, pure, Pure.pure] at h
          cases hty : pty.unqual with
          | ptr sty =>
            simp only [hty] at h
            cases p with
            | ptr b off =>
              simp only at h
              cases hf : fieldLayout? prog.tags sty fld with
              | none => simp [hf] at h
              | some fl =>
                simp only [hf] at h
                cases hr : readPlace prog.tags m mods w b (off + Int64.ofInt fl.1) fl.2 with
                | none => simp [hr] at h
                | some r => simp [hr] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
            | _ => simp at h
          | _ => simp [hty] at h
        | _ => simp [stepExprPure] at h
      | assignLhsF op rhs =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | lval _ _ _ =>
          simp only [stepExprPure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, _⟩ := h
          exact ⟨by simp only [esWt, framesWt, frameWt]; omega,
            esOk_eval_cons (fun _ hc => by cases hc) hes.1 rfl hes.2⟩
        | _ => simp [stepExprPure] at h
      | assignRhsF op b off lty =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        simp only [stepExprPure, bind, Option.bind, guard, pure, Pure.pure] at h
        by_cases hc : (!mods.conflicts b off (sizeofTy prog.tags lty)) = true
        · simp only [hc, ↓reduceIte] at h
          cases ha : assignOpToBin? op with
          | none =>
            simp only [ha] at h
            cases hw : writePlace prog.tags m b off lty rv with
            | none => simp [hw] at h
            | some wm => simp only [hw, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
          | some bop =>
            simp only [ha] at h
            cases hr : readVal prog.tags m b off lty with
            | some oldV =>
              simp only [hr] at h
              cases rv with
              | rval rval rty =>
                simp only at h
                cases hb : applyBinary cfg prog.tags m bop oldV lty rval rty with
                | none => simp [hb] at h
                | some nv =>
                  simp only [hb] at h
                  cases hw : writePlace prog.tags m b off lty (.rval nv.1 lty) with
                  | none => simp [hw] at h
                  | some wm => simp only [hw, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
              | _ => simp at h
            | none =>
              simp only [hr] at h
              by_cases hg1 : (cfg.allowAddZeroAny && (bop == .add || bop == .sub) && lty.isPtr && !lty.isConst) = true
              · simp only [hg1, ↓reduceIte] at h
                cases rv with
                | rval rval _ =>
                  simp only at h
                  cases hv : valAsInt? rval with
                  | none => simp [hv] at h
                  | some pv =>
                    simp only [hv] at h
                    rcases pv with ⟨_, pv2⟩
                    cases pv2 with
                    | negSucc _ => cases h
                    | ofNat k =>
                      cases k with
                      | succ _ => cases h
                      | zero =>
                        cases hmb : m.blocks b with
                        | none => simp [hmb] at h
                        | some blk =>
                          simp only [hmb] at h
                          by_cases hg2 : (blk.perm = .rw ∧ Mem.inBounds blk off (sizeofTy prog.tags lty) = true) ∧
                              Mem.isAligned blk off (alignofTy prog.tags lty) = true
                          · simp [hg2] at h
                            obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
                          · simp [hg2] at h
                | _ => simp at h
              · simp [hg1] at h
        · simp [hc] at h
      | incDecF op =>
        simp only [esOk, framesOk, frameOk, Bool.and_eq_true] at hes
        cases rv with
        | lval b off lty =>
          simp only [stepExprPure, bind, Option.bind, guard, pure, Pure.pure] at h
          by_cases hc : (!mods.conflicts b off (sizeofTy prog.tags lty)) = true
          · simp only [hc, ↓reduceIte] at h
            cases hr : readVal prog.tags m b off lty with
            | none => simp [hr] at h
            | some oldV =>
              simp only [hr] at h
              cases op with
              | preInc | postInc =>
                dsimp only at h
                cases hb : applyBinary cfg prog.tags m .add oldV lty (.int .i32 1#32) (.int .i32) with
                | none => simp [hb] at h
                | some nv =>
                  simp [hb] at h
                  cases hw : writeVal m b off lty nv.1 with
                  | none => simp [hw] at h
                  | some m1 => simp [hw] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
              | preDec | postDec =>
                dsimp only at h
                cases hb : applyBinary cfg prog.tags m .add oldV lty (.int .i32 4294967295#32) (.int .i32) with
                | none => simp [hb] at h
                | some nv =>
                  simp [hb] at h
                  cases hw : writeVal m b off lty nv.1 with
                  | none => simp [hw] at h
                  | some m1 => simp [hw] at h; obtain ⟨rfl, _, _⟩ := h; exact ⟨by simp only [esWt, framesWt, frameWt]; omega, esOk_ret_cons hes.2⟩
          · simp [hc] at h
        | _ => simp [stepExprPure] at h
      | compInitF _ _ _ _ _ =>
        simp [esOk, framesOk, frameOk] at hes

/-! ## 4. Compositional `Safe → TerminatesSafely` on the Real `(prog, cfg, ext)` -/

def CalleeTerminates (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (sym : String) : Prop :=
  ∀ {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont},
    stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k) →
    Safe prog cfg ext s →
    ∃ rv m' os',
      Star (Step prog cfg ext) s
        (.running (.expr (.ret rv fs) ctx []) env blks m' os' k)

theorem calleeTerminates_ext {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {sym : String}
    (hnfn : prog.fns sym = none)
    (htot : ∀ args m os, ∃ out, ext sym args m os out) :
    CalleeTerminates prog cfg ext sym := by
  intro s fnTy argVals fs ctx env blks m os k hd hsafe
  have hok : ∃ retTy paramTys variadic coerced,
      fnTy.unqual = .fnPtr retTy paramTys variadic ∧
      coerceCallArgs m paramTys variadic argVals = some coerced :=
    Classical.byContradiction fun hbad =>
      hsafe .ub (.tail (.refl _) (Step.call_ext_ub hd hnfn hbad)) rfl
  obtain ⟨retTy, paramTys, variadic, coerced, hsig, hco⟩ := hok
  obtain ⟨out, hext⟩ := htot coerced m os
  cases out with
  | ub => exact False.elim (hsafe .ub (.tail (.refl _) (Step.call_ext hd hnfn hsig hco hext)) rfl)
  | ok ret m' os' =>
    exact ⟨.rval ret retTy, m', os', .tail (.refl _) (Step.call_ext hd hnfn hsig hco hext)⟩

private theorem star_trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : Star R a b) (h2 : Star R b c) : Star R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact .tail ih hstep

private theorem safe_after_star {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s1 s2 : RunState} (hs : Safe prog cfg ext s1) (hstar : Star (Step prog cfg ext) s1 s2) :
    Safe prog cfg ext s2 :=
  fun s3 h23 => hs s3 (star_trans hstar h23)

/-- Core frame termination theorem: any safe state in a loop-free, goto-free frame whose
direct callees `ok sym = true` satisfy `CalleeTerminates` reaches `FrameExit bottom`. -/
theorem frame_reaches_exit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {ok : String → Bool}
    (henum : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog cfg ext sym)
    {bottom : Cont} (hbot : IsFrameBottom bottom) :
    ∀ (N : Nat) (ctrl : Control) (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont),
      ctrlWt ctrl + contWt k ≤ N →
      ctrlOk ok ctrl →
      callBindingsOK ok env →
      FrameCont ok bottom k →
      Safe prog cfg ext (.running ctrl env blks m os k) →
      ∃ sEnd, FrameExit bottom sEnd ∧
        Star (Step prog cfg ext) (.running ctrl env blks m os k) sEnd := by
  intro N
  induction N with
  | zero =>
    intro ctrl env blks m os k hle hok henv hfc hsafe
    cases ctrl with
    | expr _ _ _ => simp [ctrlWt] at hle
    | stmt s =>
      cases s with
      | nop =>
        cases hfc with
        | base =>
          cases bottom with
          | stop rt => exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) (.det (by rfl))⟩
          | callFrame re rb rt _ fs ctx rk => exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) (.det (by rfl))⟩
          | _ => simp [IsFrameBottom] at hbot
        | stmts _ _ | blockEnd _ _ | switchCont _ | doZero _ => simp [ctrlWt, contWt] at hle
      | _ => simp [ctrlWt] at hle
  | succ N ih =>
    intro ctrl env blks m os k hle hok henv hfc hsafe
    -- Case directly on `ctrl` so `stepDet` reduces without equation-lemma generation!
    cases ctrl with
    | expr es ctx mods =>
      -- Helper for pure `stepExprPure` step
      let stepPure (hspEq : stepDet prog cfg (.running (.expr es ctx mods) env blks m os k) =
          (stepExprPure prog cfg env m mods es).map fun (es', m', mods') =>
            .next (.running (.expr es' ctx mods') env blks m' os k)) :
          ∃ sEnd, FrameExit bottom sEnd ∧
            Star (Step prog cfg ext) (.running (.expr es ctx mods) env blks m os k) sEnd := by
        cases hsp : stepExprPure prog cfg env m mods es with
        | none =>
          rw [hsp] at hspEq
          exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hspEq)) rfl)
        | some r =>
          rcases r with ⟨es', m', mods'⟩
          rw [hsp] at hspEq
          have hstep : Step prog cfg ext (.running (.expr es ctx mods) env blks m os k)
              (.running (.expr es' ctx mods') env blks m' os k) := .det hspEq
          have ⟨hlt, hes'⟩ := stepExprPure_wt_ok henum henv hok.1 hsp
          have hwt' : ctrlWt (.expr es' ctx mods') + contWt k ≤ N := by simp only [ctrlWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨hes', hok.2⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      cases es with
      | eval w e fs =>
        cases w with
        | lval => exact stepPure rfl
        | rval =>
          cases e with
          | strLit str =>
            have ⟨hszStr, hfs⟩ : str.utf8ByteSize + 1 < ptrDiffLimit ∧ framesOk ok fs = true := by
              cases fs with
              | nil => exact ⟨of_decide_eq_true hok.1.1, rfl⟩
              | cons f1 _ =>
                cases f1 with
                | callFnF _ => obtain ⟨_, ⟨_, hbad, _⟩, _, _⟩ := hok.1; cases hbad
                | _ => exact ⟨of_decide_eq_true hok.1.1, hok.1.2⟩
            let res := m.alloc (str.utf8ByteSize + 1) 1 .ro .global 0
              (fun i => .byte ((str.toUTF8[i]?).getD 0)) hszStr (by decide) (Nat.mod_one _)
            have hstep : Step prog cfg ext (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k)
                (.running (.expr (.ret (.rval (.ptr res.1 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods) env blks res.2 os k) :=
              Step.strLit rfl hszStr rfl
            have hwt' : ctrlWt (.expr (.ret (.rval (.ptr res.1 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods) + contWt k ≤ N := by
              simp only [ctrlWt, esWt, exprWt] at hle ⊢; omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨esOk_ret_cons hfs, hok.2⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | _ => exact stepPure rfl
      | ret rv fs =>
        cases fs with
        | nil =>
          cases ctx with
          | discard =>
            have hd : stepDet prog cfg (.running (.expr (.ret rv []) .discard mods) env blks m os k) =
                some (.next (.running (.stmt .nop) env blks m os k)) := by
              cases rv with | rval v _ => cases v <;> rfl | _ => rfl
            have hstep : Step prog cfg ext (.running (.expr (.ret rv []) .discard mods) env blks m os k)
                (.running (.stmt .nop) env blks m os k) := .det hd
            have hwt' : ctrlWt (.stmt .nop) + contWt k ≤ N := by simp only [ctrlWt] at hle ⊢; omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | returnVal =>
            cases rv with
            | lval _ _ _ =>
              exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub rfl)) rfl)
            | structVal bs sty =>
              have hu := unwindReturn_frameCont hbot hfc m blks
              cases hsu : k.topRetTy.unqual with
              | structTy _ | unionTy _ | anonStruct _ | anonUnion _ =>
                by_cases hlen : (bs.length == sizeofTy prog.tags k.topRetTy) = true
                · have hd : stepDet prog cfg (.running (.expr (.ret (.structVal bs sty) []) .returnVal mods) env blks m os k) =
                      some (.next (match unwindReturn m blks k with
                        | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.structVal bs k.topRetTy) fs) rctx []) re rb m' os rk
                        | none => .returned .undef (m.freeStack blks) os)) := by
                    unfold stepDet; simp [hsu, hlen]; rfl
                  have hstep := Step.det (ext := ext) hd
                  cases bottom with
                  | stop _ => rw [hu] at hstep; exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
                  | callFrame re rb rt fnBody rfs rctx rk =>
                    obtain ⟨m', hm'⟩ := hu; rw [hm'] at hstep
                    exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
                  | _ => simp [IsFrameBottom] at hbot
                · have hd : stepDet prog cfg (.running (.expr (.ret (.structVal bs sty) []) .returnVal mods) env blks m os k) = none := by
                    unfold stepDet; simp [hsu, hlen]
                  exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
              | _ =>
                have hd : stepDet prog cfg (.running (.expr (.ret (.structVal bs sty) []) .returnVal mods) env blks m os k) = none := by
                  unfold stepDet; simp [hsu]
                exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
            | rval v vty =>
              have hu := unwindReturn_frameCont hbot hfc m blks
              cases hv : k.topRetTy.isVoid with
              | true =>
                have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) .returnVal mods) env blks m os k) =
                    some (.next (match unwindReturn m blks k with
                      | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
                      | none => .returned .void (m.freeStack blks) os)) := by
                  cases v <;> (unfold stepDet; simp [hv]; rfl)
                have hstep := Step.det (ext := ext) hd
                cases bottom with
                | stop _ => rw [hu] at hstep; exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
                | callFrame re rb rt fnBody rfs rctx rk =>
                  obtain ⟨m', hm'⟩ := hu; rw [hm'] at hstep
                  exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
                | _ => simp [IsFrameBottom] at hbot
              | false =>
                cases hc : castVal m k.topRetTy v with
                | none =>
                  have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) .returnVal mods) env blks m os k) = none := by
                    cases v <;> (unfold stepDet; simp [hv, hc])
                  exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
                | some cv =>
                  have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) .returnVal mods) env blks m os k) =
                      some (.next (match unwindReturn m blks k with
                        | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval cv k.topRetTy) fs) rctx []) re rb m' os rk
                        | none => .returned cv (m.freeStack blks) os)) := by
                    cases v <;> (unfold stepDet; simp [hv, hc]; rfl)
                  have hstep := Step.det (ext := ext) hd
                  cases bottom with
                  | stop _ => rw [hu] at hstep; exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
                  | callFrame re rb rt fnBody rfs rctx rk =>
                    obtain ⟨m', hm'⟩ := hu; rw [hm'] at hstep
                    exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
                  | _ => simp [IsFrameBottom] at hbot
          | varInit d rest =>
            have hd : stepDet prog cfg (.running (.expr (.ret rv []) (.varInit d rest) mods) env blks m os k) =
                some (.allocLocal d (some rv) rest env blks m os k) := by
              cases rv with | rval v _ => cases v <;> rfl | _ => rfl
            have hok_alloc : ∃ base m1 bid m2 hsz hal hba,
                m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base
                  (fun _ => .undef) hsz hal hba = (bid, m1) ∧
                ∃ r, writePlace prog.tags m1 bid 0 d.ty.stripConst rv = some (r, m2) :=
              Classical.byContradiction fun hno =>
                hsafe .ub (.tail (.refl _) (Step.localDecl_ub hd fun base m1 bid m2 hsz hal hba ha hwr =>
                  hno ⟨base, m1, bid, m2, hsz, hal, hba, ha, hwr⟩)) rfl
            obtain ⟨base, m1, bid, m2, hsz, hal, hba, ha, hwr⟩ := hok_alloc
            have hstep : Step prog cfg ext (.running (.expr (.ret rv []) (.varInit d rest) mods) env blks m os k)
                (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k) :=
              Step.localDecl hd hsz hal hba ha hwr
            have hc := hok.2; simp only [ctxOk, Bool.and_eq_true, Bool.not_eq_true'] at hc
            have hwt' : ctrlWt (.stmt (.decls rest)) + contWt k ≤ N := by
              simp only [ctrlWt, stmtWt, ctxWt, esWt, framesWt] at hle ⊢; omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hc.2 (envOk_cons hc.1 henv) hfc (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | branch t f =>
            cases rv with
            | lval _ _ _ | structVal _ _ =>
              exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub rfl)) rfl)
            | rval v vty =>
              cases ht : isTruthy v with
              | none =>
                have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) (.branch t f) mods) env blks m os k) = none := by
                  cases v <;> (unfold stepDet; simp [ht])
                exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
              | some b =>
                have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) (.branch t f) mods) env blks m os k) =
                    some (.next (.running (.stmt (if b then t else f)) env blks m os k)) := by
                  cases v <;> (unfold stepDet; simp [ht])
                have hstep := Step.det (ext := ext) hd
                have hc := hok.2; simp only [ctxOk, Bool.and_eq_true] at hc
                cases b with
                | true =>
                  simp only [↓reduceIte] at hstep
                  have hwt' : ctrlWt (.stmt t) + contWt k ≤ N := by
                    have := ctrlWt_stmt_le t; simp only [ctrlWt, ctxWt] at hle; omega
                  obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hc.1 henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
                  exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                  have hwt' : ctrlWt (.stmt f) + contWt k ≤ N := by
                    have := ctrlWt_stmt_le f; simp only [ctrlWt, ctxWt] at hle; omega
                  obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hc.2 henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
                  exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | switchScrut body =>
            cases rv with
            | lval _ _ _ | structVal _ _ =>
              exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub rfl)) rfl)
            | rval v vty =>
              cases hv : valAsInt? v with
              | none =>
                have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) (.switchScrut body) mods) env blks m os k) = none := by
                  cases v <;> (unfold stepDet; simp [hv])
                exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
              | some piv =>
                rcases piv with ⟨_, iv⟩
                cases hsw : findSwitchTarget iv body with
                | none =>
                  have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) (.switchScrut body) mods) env blks m os k) =
                      some (.next (.running (.stmt .nop) env blks m os k)) := by
                    cases v <;> (unfold stepDet; simp [hv, hsw])
                  have hstep := Step.det (ext := ext) hd
                  have hwt' : ctrlWt (.stmt .nop) + contWt k ≤ N := by simp only [ctrlWt] at hle ⊢; omega
                  obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
                  exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
                | some tgt =>
                  have hd : stepDet prog cfg (.running (.expr (.ret (.rval v vty) []) (.switchScrut body) mods) env blks m os k) =
                      some (.next (.running (.stmt tgt) env blks m os (.switchCont k))) := by
                    cases v <;> (unfold stepDet; simp [hv, hsw])
                  have hstep := Step.det (ext := ext) hd
                  have ⟨hsw_wt, hsw_ok⟩ := findSwitchTarget_props (ok := ok) hsw
                  have hwt' : ctrlWt (.stmt tgt) + contWt (.switchCont k) ≤ N := by
                    have := ctrlWt_stmt_le tgt
                    simp only [ctrlWt, ctxWt] at hle
                    simp only [contWt]
                    omega
                  obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' (hsw_ok hok.2) henv (.switchCont hfc) (safe_after_star hsafe (.tail (.refl _) hstep))
                  exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | whileCond _ _ | doWhileCond _ _ | forCond _ _ _ | forStep _ _ _ =>
            have hc := hok.2; simp [ctxOk] at hc
        | cons f rest =>
          cases f with
          | callFnF args =>
            cases args with
            | cons _ _ => exact stepPure (by cases rv with | rval v _ => cases v <;> rfl | _ => rfl)
            | nil =>
              obtain ⟨⟨sym, fnTy, rfl, hsym⟩, _, hrest⟩ := hok.1
              have hd : stepDet prog cfg (.running (.expr (.ret (.rval (.fnPtr sym) fnTy) (.callFnF [] :: rest)) ctx mods) env blks m os k) =
                  some (.callFn sym fnTy [] rest ctx env blks m os k) := rfl
              obtain ⟨rv', mRet, osRet, hcall⟩ := hcallees sym hsym hd hsafe
              have hwt' : ctrlWt (.expr (.ret rv' rest) ctx []) + contWt k ≤ N := by
                simp only [ctrlWt, esWt, framesWt, frameWt] at hle ⊢; omega
              obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨esOk_ret_cons hrest, hok.2⟩ henv hfc (safe_after_star hsafe hcall)
              exact ⟨sEnd, hex, star_trans hcall hst⟩
          | callArgF sym fnTy done restA =>
            cases restA with
            | cons _ _ => exact stepPure (by cases rv with | rval v _ => cases v <;> rfl | _ => rfl)
            | nil =>
              cases rv with
              | lval _ _ _ | structVal _ _ =>
                exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub rfl)) rfl)
              | rval v ty =>
                have h1 : framesOk ok (.callArgF sym fnTy done [] :: rest) = true := hok.1
                simp only [framesOk, frameOk, Bool.and_eq_true] at h1
                have hd : stepDet prog cfg (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: rest)) ctx mods) env blks m os k) =
                    some (.callFn sym fnTy (done ++ [(v, ty)]) rest ctx env blks m os k) := by
                  cases v <;> rfl
                obtain ⟨rv', mRet, osRet, hcall⟩ := hcallees sym h1.1.1 hd hsafe
                have hwt' : ctrlWt (.expr (.ret rv' rest) ctx []) + contWt k ≤ N := by
                  simp only [ctrlWt, esWt, framesWt, frameWt] at hle ⊢; omega
                obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨esOk_ret_cons h1.2, hok.2⟩ henv hfc (safe_after_star hsafe hcall)
                exact ⟨sEnd, hex, star_trans hcall hst⟩
          | derefF w =>
            cases w with
            | lval => exact stepPure (by cases rv with | rval v _ => cases v <;> rfl | _ => rfl)
            | rval =>
              cases rv with
              | lval _ _ _ | structVal _ _ => exact stepPure rfl
              | rval v pty =>
                cases v with
                | ptr b off =>
                  cases hsp : stepExprPure prog cfg env m mods (.ret (.rval (.ptr b off) pty) (.derefF .rval :: rest)) with
                  | some r =>
                    rcases r with ⟨es', m', mods'⟩
                    have hd : stepDet prog cfg (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: rest)) ctx mods) env blks m os k) =
                        some (.next (.running (.expr es' ctx mods') env blks m' os k)) := by
                      unfold stepDet; simp [hsp]
                    have hstep := Step.det (ext := ext) hd
                    have ⟨hlt, hes'⟩ := stepExprPure_wt_ok henum henv hok.1 hsp
                    have hwt' : ctrlWt (.expr es' ctx mods') + contWt k ≤ N := by simp only [ctrlWt] at hle ⊢; omega
                    obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨hes', hok.2⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
                    exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
                  | none =>
                    cases hu : undefUIntDeref? cfg prog.tags m mods b off pty with
                    | none =>
                      have hd : stepDet prog cfg (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: rest)) ctx mods) env blks m os k) = none := by
                        unfold stepDet; simp [hsp, hu]
                      exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
                    | some pair =>
                      have hd : stepDet prog cfg (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: rest)) ctx mods) env blks m os k) =
                          some (.readUndefInt pair.1 pair.2 rest ctx mods env blks m os k) := by
                        unfold stepDet; simp [hsp, hu]
                      have hrest : framesOk ok rest = true := by
                        have h1 : framesOk ok (.derefF .rval :: rest) = true := hok.1
                        simp only [framesOk, frameOk, Bool.true_and] at h1; exact h1
                      have hstep : Step prog cfg ext
                          (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .rval :: rest)) ctx mods) env blks m os k)
                          (.running (.expr (.ret (.rval (.int pair.1 0) pair.2) rest) ctx mods) env blks m os k) :=
                        Step.readUndefInt hd 0
                      have hwt' : ctrlWt (.expr (.ret (.rval (.int pair.1 0) pair.2) rest) ctx mods) + contWt k ≤ N := by
                        simp only [ctrlWt, esWt, framesWt, frameWt] at hle ⊢; omega
                      obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨esOk_ret_cons hrest, hok.2⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
                      exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
                | _ => exact stepPure rfl
          | _ => exact stepPure (by cases rv with | rval v _ => cases v <;> rfl | _ => rfl)
    | stmt s =>
      cases s with
      | nop =>
        cases hfc with
        | base =>
          cases bottom with
          | stop rt => exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) (.det rfl)⟩
          | callFrame re rb rt _ fs ctx rk => exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) (.det rfl)⟩
          | _ => simp [IsFrameBottom] at hbot
        | stmts hss hrest =>
          rename_i ss rest
          cases ss with
          | nil =>
            have hstep : Step prog cfg ext (.running (.stmt .nop) env blks m os (.stmts [] rest))
                (.running (.stmt .nop) env blks m os rest) := .det rfl
            have hwt' : ctrlWt (.stmt .nop) + contWt rest ≤ N := by simp only [ctrlWt, contWt] at hle ⊢; omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hrest (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | cons s0 ss' =>
            have hstep : Step prog cfg ext (.running (.stmt .nop) env blks m os (.stmts (s0 :: ss') rest))
                (.running (.stmt s0) env blks m os (.stmts ss' rest)) := .det rfl
            simp only [stmtsOk, Bool.and_eq_true] at hss
            have hwt' : ctrlWt (.stmt s0) + contWt (.stmts ss' rest) ≤ N := by
              have := ctrlWt_stmt_le s0
              simp only [ctrlWt, contWt, stmtsWt] at hle
              simp only [contWt]
              omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hss.1 henv (.stmts hss.2 hrest) (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
        | blockEnd heSaved hrest =>
          rename_i savedEnv savedBlks rest
          have hstep : Step prog cfg ext (.running (.stmt .nop) env blks m os (.blockEnd savedEnv savedBlks rest))
              (.running (.stmt .nop) savedEnv savedBlks (m.freeStack blks) os rest) := .det rfl
          have hwt' : ctrlWt (.stmt .nop) + contWt rest ≤ N := by simp only [ctrlWt, contWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl heSaved hrest (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
        | switchCont hrest =>
          rename_i rest
          have hstep : Step prog cfg ext (.running (.stmt .nop) env blks m os (.switchCont rest))
              (.running (.stmt .nop) env blks m os rest) := .det rfl
          have hwt' : ctrlWt (.stmt .nop) + contWt rest ≤ N := by simp only [ctrlWt, contWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hrest (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
        | doZero hrest =>
          rename_i body k0 s0 r0 u0 rest
          have h1 : Step prog cfg ext
              (.running (.stmt .nop) env blks m os (.loop (some (.lit 0 k0 s0 r0 u0)) none body true rest))
              (.running (.expr (.eval .rval (.lit 0 k0 s0 r0 u0) []) (.doWhileCond body (.lit 0 k0 s0 r0 u0)) []) env blks m os rest) :=
            .det rfl
          have h2 : Step prog cfg ext
              (.running (.expr (.eval .rval (.lit 0 k0 s0 r0 u0) []) (.doWhileCond body (.lit 0 k0 s0 r0 u0)) []) env blks m os rest)
              (.running (.expr (.ret (.rval (.int k0 (BitVec.ofInt k0.bits 0)) (.int k0)) []) (.doWhileCond body (.lit 0 k0 s0 r0 u0)) []) env blks m os rest) :=
            .det rfl
          have h3 : Step prog cfg ext
              (.running (.expr (.ret (.rval (.int k0 (BitVec.ofInt k0.bits 0)) (.int k0)) []) (.doWhileCond body (.lit 0 k0 s0 r0 u0)) []) env blks m os rest)
              (.running (.stmt .nop) env blks m os rest) := by
            refine .det ?_
            cases k0 <;> rfl
          have h123 : Star (Step prog cfg ext)
              (.running (.stmt .nop) env blks m os (.loop (some (.lit 0 k0 s0 r0 u0)) none body true rest))
              (.running (.stmt .nop) env blks m os rest) :=
            .tail (.tail (.tail (.refl _) h1) h2) h3
          have hwt' : ctrlWt (.stmt .nop) + contWt rest ≤ N := by simp only [ctrlWt, contWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hrest (safe_after_star hsafe h123)
          exact ⟨sEnd, hex, star_trans h123 hst⟩
      | expr e =>
        have hstep : Step prog cfg ext (.running (.stmt (.expr e)) env blks m os k)
            (.running (.expr (.eval .rval e []) .discard []) env blks m os k) := .det rfl
        have hwt' : ctrlWt (.expr (.eval .rval e []) .discard []) + contWt k ≤ N := by
          simp only [ctrlWt, stmtWt, esWt, ctxWt, framesWt] at hle ⊢; omega
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨⟨hok, rfl⟩, rfl⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | decl d =>
        have hstep : Step prog cfg ext (.running (.stmt (.decl d)) env blks m os k)
            (.running (.stmt (.decls [d])) env blks m os k) := .det rfl
        have hwt' : ctrlWt (.stmt (.decls [d])) + contWt k ≤ N := by
          simp only [ctrlWt, stmtWt, declsWt] at hle ⊢; omega
        have hok' : ctrlOk ok (.stmt (.decls [d])) := by simp [ctrlOk, stmtOk, declsOk]; exact hok
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok' henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | decls ds =>
        cases ds with
        | nil =>
          have hstep : Step prog cfg ext (.running (.stmt (.decls [])) env blks m os k)
              (.running (.stmt .nop) env blks m os k) := .det rfl
          have hwt' : ctrlWt (.stmt .nop) + contWt k ≤ N := by simp only [ctrlWt, stmtWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
        | cons d rest =>
          simp only [ctrlOk, stmtOk, declsOk, declOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
          by_cases hst : d.isStatic = true
          · have hd : stepDet prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k) =
                some (.next (.running (.stmt (.decls rest)) env blks m os k)) := by
              unfold stepDet; simp [hst]
            have hstep := Step.det (ext := ext) hd
            have hwt' : ctrlWt (.stmt (.decls rest)) + contWt k ≤ N := by
              simp only [ctrlWt, stmtWt, declsWt] at hle ⊢; omega
            obtain ⟨sEnd, hex, hst'⟩ := ih _ _ _ _ _ _ hwt' hok.2 henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst'⟩
          · cases hi : d.init? with
            | none =>
              have hd : stepDet prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k) =
                  some (.allocLocal d none rest env blks m os k) := by
                unfold stepDet; simp [hst, hi]
              have hok_alloc : ∃ base m1 bid m2 hsz hal hba,
                  m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty)) .rw .stack base
                    (fun _ => .undef) hsz hal hba = (bid, m1) ∧ m2 = m1 :=
                Classical.byContradiction fun hno =>
                  hsafe .ub (.tail (.refl _) (Step.localDecl_ub hd fun base m1 bid m2 hsz hal hba ha hwr =>
                    hno ⟨base, m1, bid, m2, hsz, hal, hba, ha, hwr⟩)) rfl
              obtain ⟨base, m1, bid, m2, hsz, hal, hba, ha, hwr⟩ := hok_alloc
              have hstep : Step prog cfg ext (.running (.stmt (.decls (d :: rest))) env blks m os k)
                  (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k) :=
                Step.localDecl hd hsz hal hba ha hwr
              have hwt' : ctrlWt (.stmt (.decls rest)) + contWt k ≤ N := by
                simp only [ctrlWt, stmtWt, declsWt] at hle ⊢; omega
              obtain ⟨sEnd, hex, hst'⟩ := ih _ _ _ _ _ _ hwt' hok.2 (envOk_cons hok.1.1 henv) hfc (safe_after_star hsafe (.tail (.refl _) hstep))
              exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst'⟩
            | some iv =>
              cases iv with
              | expr e =>
                have hd : stepDet prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k) =
                    some (.next (.running (.expr (.eval .rval e []) (.varInit d rest) []) env blks m os k)) := by
                  unfold stepDet; simp [hst, hi]
                have hstep := Step.det (ext := ext) hd
                rw [hi] at hok
                have hwt' : ctrlWt (.expr (.eval .rval e []) (.varInit d rest) []) + contWt k ≤ N := by
                  simp only [ctrlWt, stmtWt, declsWt, declWt, hi, esWt, ctxWt, framesWt] at hle ⊢; omega
                obtain ⟨sEnd, hex, hst'⟩ := ih _ _ _ _ _ _ hwt' ⟨⟨hok.1.2, rfl⟩, by simp [ctxOk, hok.1.1, hok.2]⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
                exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst'⟩
              | _ => rw [hi] at hok; simp at hok
      | block ss =>
        cases ss with
        | nil =>
          have hstep : Step prog cfg ext (.running (.stmt (.block [])) env blks m os k)
              (.running (.stmt .nop) env blks m os k) := .det rfl
          have hwt' : ctrlWt (.stmt .nop) + contWt k ≤ N := by simp only [ctrlWt, stmtWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
        | cons hdS tl =>
          simp only [ctrlOk, stmtOk, stmtsOk, Bool.and_eq_true] at hok
          cases tl with
          | nil =>
            have hstep : Step prog cfg ext (.running (.stmt (.block [hdS])) env blks m os k)
                (.running (.stmt hdS) env [] m os (.blockEnd env blks k)) := .det rfl
            have hwt' : ctrlWt (.stmt hdS) + contWt (.blockEnd env blks k) ≤ N := by
              have := ctrlWt_stmt_le hdS
              simp only [ctrlWt, stmtWt, stmtsWt] at hle
              simp only [contWt]
              omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok.1 henv (.blockEnd henv hfc) (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
          | cons t0 ts =>
            have hstep : Step prog cfg ext (.running (.stmt (.block (hdS :: t0 :: ts))) env blks m os k)
                (.running (.stmt hdS) env [] m os (.stmts (t0 :: ts) (.blockEnd env blks k))) := .det rfl
            have hwt' : ctrlWt (.stmt hdS) + contWt (.stmts (t0 :: ts) (.blockEnd env blks k)) ≤ N := by
              have := ctrlWt_stmt_le hdS
              simp only [ctrlWt, stmtWt, stmtsWt] at hle
              simp only [contWt, stmtsWt]
              omega
            obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok.1 henv (.stmts hok.2 (.blockEnd henv hfc)) (safe_after_star hsafe (.tail (.refl _) hstep))
            exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | ifStmt c t f? =>
        have hstep : Step prog cfg ext (.running (.stmt (.ifStmt c t f?)) env blks m os k)
            (.running (.expr (.eval .rval c []) (.branch t (f?.getD .nop)) []) env blks m os k) := .det rfl
        have hok' : ctrlOk ok (.expr (.eval .rval c []) (.branch t (f?.getD .nop)) []) := by
          cases f? <;> simp_all [ctrlOk, stmtOk, ctxOk, esOk, framesOk]
        have hwt' : ctrlWt (.expr (.eval .rval c []) (.branch t (f?.getD .nop)) []) + contWt k ≤ N := by
          cases f? <;> (simp only [ctrlWt, stmtWt, esWt, ctxWt, framesWt, Option.getD] at hle ⊢; omega)
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok' henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | switchStmt scrut body =>
        have hstep : Step prog cfg ext (.running (.stmt (.switchStmt scrut body)) env blks m os k)
            (.running (.expr (.eval .rval scrut []) (.switchScrut body) []) env blks m os k) := .det rfl
        simp only [ctrlOk, stmtOk, Bool.and_eq_true] at hok
        have hwt' : ctrlWt (.expr (.eval .rval scrut []) (.switchScrut body) []) + contWt k ≤ N := by
          simp only [ctrlWt, stmtWt, esWt, ctxWt, framesWt] at hle ⊢; omega
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨⟨hok.1, rfl⟩, hok.2⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | caseStmt cv body =>
        have hstep : Step prog cfg ext (.running (.stmt (.caseStmt cv body)) env blks m os k)
            (.running (.stmt body) env blks m os k) := .det rfl
        have hwt' : ctrlWt (.stmt body) + contWt k ≤ N := by
          have := ctrlWt_stmt_le body; simp only [ctrlWt, stmtWt] at hle; omega
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | defaultStmt body =>
        have hstep : Step prog cfg ext (.running (.stmt (.defaultStmt body)) env blks m os k)
            (.running (.stmt body) env blks m os k) := .det rfl
        have hwt' : ctrlWt (.stmt body) + contWt k ≤ N := by
          have := ctrlWt_stmt_le body; simp only [ctrlWt, stmtWt] at hle; omega
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | labelStmt lbl body =>
        have hstep : Step prog cfg ext (.running (.stmt (.labelStmt lbl body)) env blks m os k)
            (.running (.stmt body) env blks m os k) := .det rfl
        have hwt' : ctrlWt (.stmt body) + contWt k ≤ N := by
          have := ctrlWt_stmt_le body; simp only [ctrlWt, stmtWt] at hle; omega
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | breakStmt =>
        cases hub : unwindBreak m env blks k with
        | none =>
          have hd : stepDet prog cfg (.running (.stmt .breakStmt) env blks m os k) = none := by
            unfold stepDet; simp [hub]
          exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
        | some r =>
          rcases r with ⟨e', b', m', k'⟩
          have hd : stepDet prog cfg (.running (.stmt .breakStmt) env blks m os k) =
              some (.next (.running (.stmt .nop) e' b' m' os k')) := by
            unfold stepDet; simp [hub]
          have hstep := Step.det (ext := ext) hd
          obtain ⟨hfc', henv', hlt⟩ := unwindBreak_frameCont hbot hfc henv hub
          have hwt' : ctrlWt (.stmt .nop) + contWt k' ≤ N := by simp only [ctrlWt, stmtWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv' hfc' (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | returnStmt oe =>
        cases oe with
        | none =>
          have hu := unwindReturn_frameCont hbot hfc m blks
          cases hv : k.topRetTy.isVoid with
          | false =>
            have hd : stepDet prog cfg (.running (.stmt (.returnStmt none)) env blks m os k) = none := by
              unfold stepDet; simp [hv]
            exact False.elim (hsafe .ub (.tail (.refl _) (.det_ub hd)) rfl)
          | true =>
            have hd : stepDet prog cfg (.running (.stmt (.returnStmt none)) env blks m os k) =
                some (.next (match unwindReturn m blks k with
                  | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
                  | none => .returned .void (m.freeStack blks) os)) := by
              unfold stepDet; simp [hv]; rfl
            have hstep := Step.det (ext := ext) hd
            cases bottom with
            | stop _ => rw [hu] at hstep; exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
            | callFrame re rb rt fnBody rfs rctx rk =>
              obtain ⟨m', hm'⟩ := hu; rw [hm'] at hstep
              exact ⟨_, ⟨_, _, _, rfl⟩, .tail (.refl _) hstep⟩
            | _ => simp [IsFrameBottom] at hbot
        | some e =>
          have hstep : Step prog cfg ext (.running (.stmt (.returnStmt (some e))) env blks m os k)
              (.running (.expr (.eval .rval e []) .returnVal []) env blks m os k) := .det rfl
          have hwt' : ctrlWt (.expr (.eval .rval e []) .returnVal []) + contWt k ≤ N := by
            simp only [ctrlWt, stmtWt, esWt, ctxWt, framesWt] at hle ⊢; omega
          obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' ⟨⟨hok, rfl⟩, rfl⟩ henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
          exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | doWhileStmt body c =>
        cases c with
        | lit v k0 s0 r0 u0 =>
          cases v with
          | ofNat n =>
            cases n with
            | zero =>
              have hstep : Step prog cfg ext (.running (.stmt (.doWhileStmt body (.lit 0 k0 s0 r0 u0))) env blks m os k)
                  (.running (.stmt body) env blks m os (.loop (some (.lit 0 k0 s0 r0 u0)) none body true k)) := .det rfl
              have hwt' : ctrlWt (.stmt body) + contWt (.loop (some (.lit 0 k0 s0 r0 u0)) none body true k) ≤ N := by
                have := ctrlWt_stmt_le body
                have hcw : contWt (.loop (some (.lit 0 k0 s0 r0 u0)) none body true k) = contWt k + 1 := rfl
                simp only [ctrlWt, stmtWt] at hle
                rw [hcw]
                omega
              obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' hok henv (.doZero hfc) (safe_after_star hsafe (.tail (.refl _) hstep))
              exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
            | succ _ => change false = true at hok; cases hok
          | negSucc _ => change false = true at hok; cases hok
        | _ => change false = true at hok; cases hok
      | fallthrough =>
        have hstep : Step prog cfg ext (.running (.stmt .fallthrough) env blks m os k)
            (.running (.stmt .nop) env blks m os k) := .det rfl
        have hwt' : ctrlWt (.stmt .nop) + contWt k ≤ N := by simp only [ctrlWt, stmtWt] at hle ⊢; omega
        obtain ⟨sEnd, hex, hst⟩ := ih _ _ _ _ _ _ hwt' rfl henv hfc (safe_after_star hsafe (.tail (.refl _) hstep))
        exact ⟨sEnd, hex, star_trans (.tail (.refl _) hstep) hst⟩
      | whileStmt _ _ | forStmt _ _ _ _ | continueStmt | gotoStmt _ | asmStmt _ _ _ _ =>
        simp [ctrlOk, stmtOk] at hok

/-- Prove `CalleeTerminates` for an internal loop-free function `sym` whose direct callees
`ok g = true` already satisfy `CalleeTerminates` on the real `(prog, cfg, ext)`. -/
theorem calleeTerminates_internal_bindings {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {sym : String} {fn : FnDef} (ok : String → Bool)
    (hfn : prog.fns sym = some fn)
    (hok : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : callBindingsOK ok (prog.fnStatics sym ++ prog.globalEnv))
    (henum : ∀ g, ok g = true → enumConst? prog.tags g = none)
    (hcallees : ∀ g, ok g = true → CalleeTerminates prog cfg ext g) :
    CalleeTerminates prog cfg ext sym := by
  intro s fnTy argVals fs ctx env blks m os k hd hsafe
  have hok_call : ∃ coerced base callEnv callBlks m',
      coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some coerced ∧
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m') :=
    Classical.byContradiction fun hno =>
      hsafe .ub (.tail (.refl _) (Step.call_internal_ub hd hfn fun coerced base callEnv callBlks m' hco hp =>
        hno ⟨coerced, base, callEnv, callBlks, m', hco, hp⟩)) rfl
  obtain ⟨coerced, base, callEnv, callBlks, m', hco, hpush⟩ := hok_call
  have hstep : Step prog cfg ext s
      (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
    Step.call_internal hd hfn hco hpush
  have henvCall : callBindingsOK ok callEnv :=
    envOk_pushCallParams (fun pv hpv => hparams pv.1 (List.of_mem_zip hpv).1) hgenv hpush
  obtain ⟨sEnd, hex, hstar⟩ := frame_reaches_exit henum hcallees
    (bottom := .callFrame env blks fn.retTy fn.body fs ctx k)
    trivial (ctrlWt (.stmt fn.body) + contWt (.callFrame env blks fn.retTy fn.body fs ctx k))
    (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k)
    (Nat.le_refl _) hok henvCall .base (safe_after_star hsafe (.tail (.refl _) hstep))
  obtain ⟨rv, mRet, osRet, rfl⟩ := hex
  exact ⟨rv, mRet, osRet, star_trans (.tail (.refl _) hstep) hstar⟩

/-- Top-level `Safe → TerminatesSafely` for any `callState` calling a loop-free function `sym`
on the real `(prog, cfg, ext)`! -/
theorem terminatesSafely_of_safe_call_bindings {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} {sym : String} {fn : FnDef} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    (ok : String → Bool)
    (hd : stepDet prog cfg s0 = some (.callFn sym fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hfn : prog.fns sym = some fn)
    (hok : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : callBindingsOK ok (prog.fnStatics sym ++ prog.globalEnv))
    (henum : ∀ g, ok g = true → enumConst? prog.tags g = none)
    (hcallees : ∀ g, ok g = true → CalleeTerminates prog cfg ext g)
    (hsafe : Safe prog cfg ext s0) :
    TerminatesSafely prog cfg ext s0 := by
  refine ⟨hsafe, ?_⟩
  have hct : CalleeTerminates prog cfg ext sym :=
    calleeTerminates_internal_bindings ok hfn hok hparams hgenv henum hcallees
  obtain ⟨rv, mRet, osRet, hstar1⟩ := hct hd hsafe
  have hsafe1 := safe_after_star hsafe hstar1
  have hnone : ∀ g, (fun _ => false) g = true → CalleeTerminates prog cfg ext g := fun _ h => by cases h
  have henum0 : ∀ g, (fun _ => false) g = true → enumConst? prog.tags g = none := fun _ h => by cases h
  obtain ⟨sRet, hex2, hstar2⟩ := frame_reaches_exit henum0 hnone (bottom := .stop rt)
    trivial (ctrlWt (.expr (.ret rv []) .returnVal []) + contWt (.stop rt))
    (.expr (.ret rv []) .returnVal []) env [] mRet osRet (.stop rt)
    (Nat.le_refl _) ⟨rfl, rfl⟩ (fun _ h => by cases h) .base hsafe1
  obtain ⟨vFin, mFin, osFin, rfl⟩ := hex2
  exact ⟨vFin, mFin, osFin, star_trans hstar1 hstar2⟩

theorem calleeTerminates_internal {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {sym : String} {fn : FnDef} (ok : String → Bool)
    (hfn : prog.fns sym = some fn)
    (hok : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : envOk ok (prog.fnStatics sym ++ prog.globalEnv))
    (henum : ∀ g, ok g = true → enumConst? prog.tags g = none)
    (hcallees : ∀ g, ok g = true → CalleeTerminates prog cfg ext g) :
    CalleeTerminates prog cfg ext sym :=
  calleeTerminates_internal_bindings ok hfn hok hparams hgenv.bindings henum hcallees

theorem terminatesSafely_of_safe_call {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s0 : RunState} {sym : String} {fn : FnDef} {fnTy : CTy}
    {argVals : List (Val × CTy)} {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    (ok : String → Bool)
    (hd : stepDet prog cfg s0 = some (.callFn sym fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hfn : prog.fns sym = some fn)
    (hok : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : envOk ok (prog.fnStatics sym ++ prog.globalEnv))
    (henum : ∀ g, ok g = true → enumConst? prog.tags g = none)
    (hcallees : ∀ g, ok g = true → CalleeTerminates prog cfg ext g)
    (hsafe : Safe prog cfg ext s0) :
    TerminatesSafely prog cfg ext s0 :=
  terminatesSafely_of_safe_call_bindings ok hd hfn hok hparams hgenv.bindings henum hcallees hsafe

end SepLogic.PCM.LoopFreeTerm
