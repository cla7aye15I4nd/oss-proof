import Logic.WP.Stmt
import Logic.Soundness.Adequacy
import Logic.Heap.Stack

/-!
# The weakest precondition over abstract local state (`Logic.WP.Abs`)

`wpC` speaks about one concrete frame. A proof wants the local state in mathematical terms:
`wpA … s k tys env blks Q` is `wpC` for every frame of the function context `c` whose locals agree
with the abstract environment `env` (`Logic.Interface.AbsEnv`, values as integers and block /
offset pairs), whose declared local types are `tys`, and whose live stack blocks are `blks`.

The state a proof manipulates is therefore `(tys, env, blks)` together with the separation-logic
context; side conditions are computations in `Logic.Interface.PureEval`, and their soundness is
the existing `Logic.Soundness.ExprSound` / `MemSound`.

Premises that inspect the state are `Reads` facts on the left of a `∧`:

* `evalA prog env e v` — `e` evaluates to (a value abstracting to) `v`;
* `Reads (LiveAt b hi)` — block `b` is allocated with at least `hi` bytes;
* `Reads (ReadsTyped tags b off ty v)` — a typed read of the slot yields `v`.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal)

local stepindex Nat

/-! ## One step of each statement form -/

section steps

variable {prog : Program} {ext : ExtFn} {o : Oracle} {fr : Frame} {rest : List Frame}
  {g : GlobalAddrEnv} {m : Mem} {os : OSState}

theorem stepStmt_setLocal_ok {x : String} {rhs : Expr} {sv : Val} {loc' : LocalEnv}
    (hnv : ∀ a t, rhs ≠ .vaArg a t)
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m rhs = some sv)
    (hset : Eval.setLocalTyped fr.localTys fr.locals x sv = some loc') :
    stepStmt prog ext o (.setLocal x rhs) fr rest g m os =
      .running .skip ({ fr with locals := loc' } :: rest) g m os := by
  cases rhs <;> first
    | exact absurd rfl (hnv _ _)
    | simp [stepStmt, hev, hset]

theorem stepStmt_if_ok {cond : Expr} {t e : Stmt} {sv : Val} {b : Bool}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m cond = some sv)
    (ht : Eval.isTruthy sv = some b) :
    stepStmt prog ext o (.ifElse cond t e) fr rest g m os =
      .running (if b then t else e) (fr :: rest) g m os := by
  simp [stepStmt, hev, ht]

theorem stepStmt_while_ok {cond : Expr} {body : Stmt} {sv : Val} {b : Bool}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m cond = some sv)
    (ht : Eval.isTruthy sv = some b) :
    stepStmt prog ext o (.whileLoop cond body) fr rest g m os =
      .running (if b then body else .skip)
        ({ fr with rest := if b then .loop cond body :: fr.rest else fr.rest } :: rest) g m os := by
  cases b <;> simp [stepStmt, hev, ht]

theorem stepStmt_switch_ok {cond : Expr} {cases : Stmt} {sv : Val} {kd : IntKind} {iv : Int}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m cond = some sv)
    (hi : Eval.valAsInt? sv = some (kd, iv)) :
    stepStmt prog ext o (.switchStmt cond cases) fr rest g m os =
      .running (Eval.selectSwitchCase iv cases)
        ({ fr with rest := .switchBreak :: fr.rest } :: rest) g m os := by
  simp [stepStmt, hev, hi]

theorem stepStmt_load_ok {dst : String} {addr : Expr} {ty : CTy} {b : BlockId} {so : Int64}
    {sub : SubObj} {sv : Val} {loc' : LocalEnv}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m addr = some (.ptr b so sub))
    (hrd : m.readTyped prog.tags b so sub ty = some sv)
    (hset : Eval.setLocalTyped fr.localTys fr.locals dst sv = some loc') :
    stepStmt prog ext o (.load dst addr ty) fr rest g m os =
      .running .skip ({ fr with locals := loc' } :: rest) g m os := by
  simp [stepStmt, hev, hrd, hset]

theorem stepStmt_store_ok {addr val : Expr} {ty : CTy} {b : BlockId} {so : Int64}
    {sub : SubObj} {sv sv' : Val} {m' : Mem}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m addr = some (.ptr b so sub))
    (hval : Eval.evalExpr prog fr.locals fr.addrLocals g m val = some sv)
    (hcast : Eval.evalCast ty sv = some sv')
    (hwr : m.writeTyped prog.tags b so sub ty sv' = some m') :
    stepStmt prog ext o (.store addr ty val) fr rest g m os =
      .running .skip (fr :: rest) g m' os := by
  simp [stepStmt, hev, hval, hcast, hwr]

theorem stepStmt_loadBitfield_ok {dst : String} {base : Expr} {tag fld : String}
    {b : BlockId} {so : Int64} {sub : SubObj} {fl : FieldLayout} {sv : Val} {loc' : LocalEnv}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m base = some (.ptr b so sub))
    (hfl : fieldLayout? prog.tags tag fld = some fl)
    (hrd : m.readBitfield b so sub fl = some sv)
    (hset : Eval.setLocalTyped fr.localTys fr.locals dst sv = some loc') :
    stepStmt prog ext o (.loadBitfield dst base tag fld) fr rest g m os =
      .running .skip ({ fr with locals := loc' } :: rest) g m os := by
  simp [stepStmt, hev, hfl, hrd, hset]

theorem stepStmt_storeBitfield_ok {base val : Expr} {tag fld : String}
    {b : BlockId} {so : Int64} {sub : SubObj} {fl : FieldLayout} {sv sv' : Val} {m' : Mem}
    (hev : Eval.evalExpr prog fr.locals fr.addrLocals g m base = some (.ptr b so sub))
    (hfl : fieldLayout? prog.tags tag fld = some fl)
    (hval : Eval.evalExpr prog fr.locals fr.addrLocals g m val = some sv)
    (hcast : Eval.evalCast fl.ty sv = some sv')
    (hwr : m.writeBitfield b so sub fl sv' = some m') :
    stepStmt prog ext o (.storeBitfield base tag fld val) fr rest g m os =
      .running .skip (fr :: rest) g m' os := by
  simp [stepStmt, hev, hfl, hval, hcast, hwr]

/-- A value that abstracts to a pointer is that pointer. -/
theorem toAbsVal_ptr {sv : Val} {b : Nat} {off : Int} {lo hi : Nat}
    (h : toAbsVal sv = some (.ptr b off lo hi)) :
    ∃ (so : Int64) (sub : SubObj), sv = .ptr b so sub ∧ so.toInt = off ∧ sub.lo = lo ∧ sub.hi = hi := by
  cases sv with
  | ptr b' so sub =>
    simp only [toAbsVal, Option.some.injEq, AbsVal.ptr.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨so, sub, rfl, rfl, rfl, rfl⟩
  | void | bool _ | int _ _ | flt _ | fnPtr _ _ | null | undef | agg _ => simp [toAbsVal] at h

end steps

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

/-! ## Frames and their abstract description -/

/-- The frame of function context `c` with the given local state. Only the function symbol,
return type, return destination and variadic arguments of `c` matter. -/
def mkFrame (c : Frame) (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv)
    (blks : List BlockId) : Frame :=
  { c with locals := loc, addrLocals := addr, localTys := tys, stackBlks := blks }

/-- The local state `(loc, addr, tys, sblks)` of a frame is described by the declared types
`tysL`, the abstract environment `env` and the stack blocks `blks`.

The frame's own list of stack blocks is only bounded by `blks`: leaving a scope filters the list
(`Semantics.stepStmt`), and whether that removes exactly the blocks of the scope depends on their
freshness, which the logic does not track. Returning frees a sublist of the blocks the proof
owns (`Logic.holds_freeStack`), which is all that is needed. -/
structure LocalsAre (tysL : List (String × CTy)) (env : AbsEnv) (blks : List BlockId)
    (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv) (sblks : List BlockId) : Prop where
  /-- The declared type of every local. -/
  tys : ∀ x, tys[x]? = tysL.lookup x
  /-- Register locals agree with `env.vals`. -/
  vals : EnvAgree env loc
  /-- Address-taken locals agree with `env.addrs`. -/
  addrs : AddrEnvAgree env addr
  /-- Every stack block of the frame is one of `blks`. -/
  stk : ∀ b ∈ sblks, b ∈ blks

/-- Weakest precondition of the program point `(s, k)` of a function with context `c`, in every
local state described by `(tysL, env)` whose stack blocks are among `blks`. -/
def wpA (prog : Program) (ext : ExtFn) (K : List ContItem) (c : Frame) (s : Stmt)
    (k : List ContItem) (tysL : List (String × CTy)) (env : AbsEnv) (blks : List BlockId)
    (Q : Stmt → Frame → IProp GF) : IProp GF :=
  iprop(∀ (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv) (sblks : List BlockId),
    ⌜LocalsAre tysL env blks loc addr tys sblks⌝ -∗ wpC prog ext K s k (mkFrame c loc addr tys sblks) Q)

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- A `wpC` rule that takes no step holds for `wpA`. -/
theorem wpA_mono {s s' : Stmt} {k' : List ContItem}
    (h : ∀ fr, wpC prog ext K s' k' fr Q ⊢ wpC prog ext K s k fr Q) :
    wpA prog ext K c s' k' tysL env blks Q ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA
  iintro H %loc %addr %tys %sblks %hl
  iapply h
  iapply H $$ %loc %addr %tys %sblks %hl

/-- A `wpC` rule that takes one step holds for `wpA`. -/
theorem wpA_mono_later {s s' : Stmt} {k' : List ContItem}
    (h : ∀ fr, iprop(▷ wpC prog ext K s' k' fr Q) ⊢ wpC prog ext K s k fr Q) :
    iprop(▷ wpA prog ext K c s' k' tysL env blks Q) ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA
  iintro H %loc %addr %tys %sblks %hl
  iapply h
  iintro !>
  iapply H $$ %loc %addr %tys %sblks %hl

/-- Control leaves the known continuation: the exit postcondition for every described frame. -/
theorem wpA_exit (t : Stmt) :
    iprop(∀ (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv) (sblks : List BlockId),
      ⌜LocalsAre tysL env blks loc addr tys sblks⌝ -∗ Q t (mkFrame c loc addr tys sblks))
    ⊢ wpA prog ext K c t [] tysL env blks Q := by
  unfold wpA
  iintro H %loc %addr %tys %sblks %hl
  iapply wpC_exit
  iapply H $$ %loc %addr %tys %sblks %hl

/-- `return` anywhere in the known continuation. -/
theorem wpA_return {e : Option Expr} :
    iprop(∀ (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv) (sblks : List BlockId),
      ⌜LocalsAre tysL env blks loc addr tys sblks⌝ -∗ Q (.returnStmt e) (mkFrame c loc addr tys sblks))
    ⊢ wpA prog ext K c (.returnStmt e) k tysL env blks Q := by
  unfold wpA
  iintro H %loc %addr %tys %sblks %hl
  iapply wpC_return
  iapply H $$ %loc %addr %tys %sblks %hl

/-! ## Control rules, read off `Logic.WP.Stmt` -/

theorem wpA_seq {s1 s2 : Stmt} :
    iprop(▷ wpA prog ext K c s1 (.stmt s2 :: k) tysL env blks Q)
    ⊢ wpA prog ext K c (.seq s1 s2) k tysL env blks Q :=
  wpA_mono_later fun _ => wpC_seq

theorem wpA_skip_stmt {s : Stmt} :
    iprop(▷ wpA prog ext K c s k tysL env blks Q)
    ⊢ wpA prog ext K c .skip (.stmt s :: k) tysL env blks Q :=
  wpA_mono_later fun _ => wpC_skip_stmt

theorem wpA_skip_loop {cond : Expr} {b : Stmt} :
    iprop(▷ wpA prog ext K c (.whileLoop cond b) k tysL env blks Q)
    ⊢ wpA prog ext K c .skip (.loop cond b :: k) tysL env blks Q :=
  wpA_mono_later fun _ => wpC_skip_loop

theorem wpA_skip_switch :
    iprop(▷ wpA prog ext K c .skip k tysL env blks Q)
    ⊢ wpA prog ext K c .skip (.switchBreak :: k) tysL env blks Q :=
  wpA_mono_later fun _ => wpC_skip_switch

theorem wpA_label {l : String} {b : Stmt} :
    iprop(▷ wpA prog ext K c b k tysL env blks Q)
    ⊢ wpA prog ext K c (.labelStmt l b) k tysL env blks Q :=
  wpA_mono_later fun _ => wpC_label

theorem wpA_break_stmt {s : Stmt} :
    wpA prog ext K c .breakStmt k tysL env blks Q
    ⊢ wpA prog ext K c .breakStmt (.stmt s :: k) tysL env blks Q :=
  wpA_mono fun _ => wpC_break_stmt

theorem wpA_break_loop {cond : Expr} {b : Stmt} :
    iprop(▷ wpA prog ext K c .skip k tysL env blks Q)
    ⊢ wpA prog ext K c .breakStmt (.loop cond b :: k) tysL env blks Q :=
  wpA_mono_later fun _ => wpC_break_loop

theorem wpA_break_switch :
    iprop(▷ wpA prog ext K c .skip k tysL env blks Q)
    ⊢ wpA prog ext K c .breakStmt (.switchBreak :: k) tysL env blks Q :=
  wpA_mono_later fun _ => wpC_break_switch

theorem wpA_continue_stmt {s : Stmt} :
    wpA prog ext K c .continueStmt k tysL env blks Q
    ⊢ wpA prog ext K c .continueStmt (.stmt s :: k) tysL env blks Q :=
  wpA_mono fun _ => wpC_continue_stmt

theorem wpA_continue_switch :
    wpA prog ext K c .continueStmt k tysL env blks Q
    ⊢ wpA prog ext K c .continueStmt (.switchBreak :: k) tysL env blks Q :=
  wpA_mono fun _ => wpC_continue_switch

theorem wpA_continue_loop {cond : Expr} {b : Stmt} :
    iprop(▷ wpA prog ext K c (.whileLoop cond b) k tysL env blks Q)
    ⊢ wpA prog ext K c .continueStmt (.loop cond b :: k) tysL env blks Q :=
  wpA_mono_later fun _ => wpC_continue_loop

theorem wpA_goto_stmt {lbl : String} {s : Stmt} :
    wpA prog ext K c (.gotoStmt lbl) k tysL env blks Q
    ⊢ wpA prog ext K c (.gotoStmt lbl) (.stmt s :: k) tysL env blks Q :=
  wpA_mono fun _ => wpC_goto_stmt

theorem wpA_goto_loop {lbl : String} {cond : Expr} {b : Stmt} :
    wpA prog ext K c (.gotoStmt lbl) k tysL env blks Q
    ⊢ wpA prog ext K c (.gotoStmt lbl) (.loop cond b :: k) tysL env blks Q :=
  wpA_mono fun _ => wpC_goto_loop

theorem wpA_goto_switch {lbl : String} :
    wpA prog ext K c (.gotoStmt lbl) k tysL env blks Q
    ⊢ wpA prog ext K c (.gotoStmt lbl) (.switchBreak :: k) tysL env blks Q :=
  wpA_mono fun _ => wpC_goto_switch

/-- Resolve `goto lbl` at function top level (`K = []`, `k = []`) via pure label search. -/
theorem wpA_goto_fn {lbl : String} {fn : FnDef} {target : Stmt} {k' : List ContItem}
    (hfn : prog.findFn? c.fnSym = some fn)
    (hfl : findLabelPure lbl fn.body [] = some (target, k')) :
    iprop(▷ wpA prog ext [] c target k' tysL env blks Q)
    ⊢ wpA prog ext [] c (.gotoStmt lbl) [] tysL env blks Q := by
  unfold wpA
  iintro H %loc %addr %tys %sblks %hl
  iapply wpC_goto_fn (fr := mkFrame c loc addr tys sblks) hfn hfl
  iintro !>
  iapply H $$ %loc %addr %tys %sblks %hl

/-- **Löb induction at a program point**, with an invariant on the abstract environment. -/
theorem wpA_loeb {s : Stmt} (I : AbsEnv → IProp GF) :
    iprop(□ (∀ env, I env -∗
      (▷ (∀ env' : AbsEnv, I env' -∗ wpA prog ext K c s k tysL env' blks Q)) -∗
      wpA prog ext K c s k tysL env blks Q))
    ⊢ iprop(∀ env, I env -∗ wpA prog ext K c s k tysL env blks Q) := by
  iintro #Hbody
  iloeb as IH
  iintro %env HI
  iapply Hbody $$ HI IH

/-- **A step that reads the state**: under the fact `φ`, in every described frame, the step leads
to a program point and an environment satisfying `Post`. -/
theorem wpA_read {s : Stmt} (φ : CState prog → Prop) (Post : Stmt → List ContItem → AbsEnv → Prop)
    (hstep : ∀ (o : Oracle) (σ : CState prog), φ σ → ∀ loc addr tys sblks, LocalsAre tysL env blks loc addr tys sblks →
      ∀ (K : List ContItem) (rest : List Frame), ∃ s' k' loc' env',
        stepStmt prog ext o s { mkFrame c loc addr tys sblks with rest := k ++ K } rest σ.g σ.m σ.os =
          .running s' ({ mkFrame c loc' addr tys sblks with rest := k' ++ K } :: rest) σ.g σ.m σ.os ∧
        LocalsAre tysL env' blks loc' addr tys sblks ∧ Post s' k' env') :
    iprop(Reads φ ∧ ▷ (∀ s' k' env', ⌜Post s' k' env'⌝ -∗
      wpA prog ext K c s' k' tysL env' blks Q))
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_step_read φ (fun e' => ∃ s' k' loc' env',
      e' = .run s' ({ mkFrame c loc' addr tys sblks with rest := k' ++ K } :: rest) ∧
      LocalsAre tysL env' blks loc' addr tys sblks ∧ Post s' k' env')
    (by
      intro o σ hφ
      obtain ⟨s', k', loc', env', heq, hl', hp⟩ := hstep o σ hφ loc addr tys sblks hl K rest
      exact ⟨_, by rw [heq]; rfl, s', k', loc', env', rfl, hl', hp⟩)
  isplit
  · icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, H⟩
    iintro !> %e' %hp
    obtain ⟨s', k', loc', env', rfl, hl', hp⟩ := hp
    iapply H $$ %s' %k' %env' %hp %loc' %addr %tys %sblks %hl' %rest %Φ Hk

/-- **A step that changes memory**: the owned assertion `P` is replaced by `P'`; the local state
is unchanged. -/
theorem wpA_frag {s s' : Stmt} {k' : List ContItem} (φ : CState prog → Prop) (P P' : Heaplet → Prop)
    (hstep : ∀ (o : Oracle) (σ : CState prog) (h F : Heaplet), φ σ → P h →
      Opened (CGS.errnoBlk (GF := GF)) σ h F →
      ∀ loc addr tys sblks, LocalsAre tysL env blks loc addr tys sblks →
      ∀ (K : List ContItem) (rest : List Frame), ∃ m' h',
        stepStmt prog ext o s { mkFrame c loc addr tys sblks with rest := k ++ K } rest σ.g σ.m σ.os =
          .running s' ({ mkFrame c loc addr tys sblks with rest := k' ++ K } :: rest) σ.g m' σ.os ∧
        P' h' ∧ Opened (CGS.errnoBlk (GF := GF)) (prog := prog) ⟨σ.g, m', σ.os⟩ h' F ∧
        σ.m.stackDepth ≤ m'.stackDepth) :
    iprop(Reads φ ∧ (lift P ∗ ▷ (lift P' -∗ wpA prog ext K c s' k' tysL env blks Q)))
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  unfold wpA wpC
  iintro H %loc %addr %tys %sblks %hl %rest %Φ Hk
  iapply wp_step_frag φ P (fun e' h' =>
      e' = .run s' ({ mkFrame c loc addr tys sblks with rest := k' ++ K } :: rest) ∧ P' h')
    (by
      intro o σ h F hφ hP hop
      obtain ⟨m', h', heq, hP', hop', hsd⟩ := hstep o σ h F hφ hP hop loc addr tys sblks hl K rest
      exact ⟨_, ⟨σ.g, m', σ.os⟩, h', by rw [heq]; rfl, hop', hsd, rfl, hP'⟩)
  isplit
  · icases H with ⟨H, -⟩
    iexact H
  · icases H with ⟨-, ⟨HP, H⟩⟩
    isplitl [HP]
    · iexact HP
    iintro !> %e' %h' %hp Hf
    obtain ⟨rfl, hP'⟩ := hp
    iapply H $$ [Hf] %loc %addr %tys %sblks %hl %rest %Φ Hk
    unfold lift
    iexists h'; iframe; ipureintro; exact hP'

/-! ## Evaluation -/

/-- `e` evaluates, in every frame described by `env`, to a value that abstracts to `av`. -/
def evalA (prog : Program) (env : AbsEnv) (e : Expr) (av : AbsVal) : IProp GF :=
  Reads (prog := prog) (fun σ => ∀ loc addr, EnvAgree env loc → AddrEnvAgree env addr →
    ∃ sv, Eval.evalExpr prog loc addr σ.g σ.m e = some sv ∧ toAbsVal sv = some av)

/-- An expression that does not depend on memory. -/
theorem evalA_pure {e : Expr} {av : AbsVal} (h : Interface.PureEval.evalExpr env e = some av) :
    ⊢ evalA (GF := GF) prog env e av :=
  reads_pure fun _ _ _ hag _ => pureEval_sound hag h

/-- An expression whose evaluation needs live pointers or block sizes (`&local`, pointer
arithmetic, casts of those): the owned assertion `P` provides them. -/
theorem evalA_rich {e : Expr} {av : AbsVal} {live : List AbsVal} {exact : List (Nat × Nat)}
    {P : Heaplet → Prop}
    (h : Interface.PureEval.evalRichExpr prog.tags env [] e = some (av, live, exact))
    (hP : ∀ hh, P hh → (∀ p ∈ live, c99LivePtr p hh) ∧
      (∀ b sz, (b, sz) ∈ exact → c99ReadableBlock b sz hh)) :
    lift (GF := GF) P ⊢ evalA prog env e av :=
  reads_lift fun _ hh _ hPh hop _ _ hag haddr =>
    evalRichExpr_sound hag haddr hop.2.1 (fun _ _ hmem => by cases hmem) h (hP hh hPh).1 (hP hh hPh).2

/-- Block `b` is allocated and has at least `hi` bytes. -/
def LiveAt {prog : Program} (b hi : Nat) (σ : CState prog) : Prop :=
  ∃ blk, σ.m.blocks b = some blk ∧ hi ≤ blk.size

theorem reads_live {b : Nat} {off : Int} {lo hi : Nat} :
    lift (GF := GF) (c99LivePtr (.ptr b off lo hi)) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_lift fun _ _ _ hl hop => holds_of_c99LivePtr hop.2.1 hl

/-- A typed points-to directly establishes `LiveAt b hi` whenever `hi ≤ off.toNat + sizeofTy`. -/
theorem reads_live_of_pointsTo {tags : TypeEnv} {b : Nat} {off : Int} {hi : Nat}
    {ty : CTy} {v? : Option AbsVal} (hhi : hi ≤ off.toNat + sizeofTy tags ty.unqual) :
    lift (GF := GF) (c99PointsTo tags b off ty v?) ⊢ Reads (prog := prog) (LiveAt b hi) :=
  reads_lift fun _ _ _ hp hop => holds_liveAt_of_c99PointsTo hop.2.1 hp hhi

/-- A typed points-to paired with a duplicable `c99BlkSizeGe b hi` establishes `LiveAt b hi`. -/
theorem reads_live_of_pointsTo_blkSizeGe {tags : TypeEnv} {b : Nat} {off : Int} {hi : Nat}
    {ty : CTy} {v? : Option AbsVal} :
    iprop(lift (GF := GF) (c99PointsTo tags b off ty v?) ∗ lift (c99BlkSizeGe b hi)) ⊢
      Reads (prog := prog) (LiveAt b hi) := by
  refine (lift_sep _ _).mpr.trans (reads_lift fun _ _ _ hsep hop => ?_)
  obtain ⟨h1, h2, hc, rfl, hp, hge⟩ := hsep
  exact holds_liveAt_of_c99PointsTo_blkSizeGe hop.2.1 hc hop.1 hp hge

/-- `addr` evaluates to a pointer into block `b` at offset `off` whose subobject covers `sz` bytes
from there and lies inside the allocated block. (The subobject of a field address is not a
function of the abstract pointer, so an access rule asks for this fact, not for a value.) -/
def AddrA (prog : Program) (env : AbsEnv) (addr : Expr) (b : Nat) (off : Int) (sz : Nat)
    (σ : CState prog) : Prop :=
  ∀ loc addr', EnvAgree env loc → AddrEnvAgree env addr' →
    ∃ (so : Int64) (sub : SubObj),
      Eval.evalExpr prog loc addr' σ.g σ.m addr = some (.ptr b so sub) ∧
      so.toInt = off ∧ sub.lo ≤ off.toNat ∧ off.toNat + sz ≤ sub.hi ∧ LiveAt b sub.hi σ

/-- An address that evaluates to a live pointer with known bounds. -/
theorem addrA_ptr {addr : Expr} {b : Nat} {off : Int} {lo hi sz : Nat}
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + sz ≤ hi) :
    iprop(evalA (GF := GF) prog env addr (.ptr b off lo hi) ∧ Reads (LiveAt (prog := prog) b hi))
    ⊢ Reads (AddrA prog env addr b off sz) := by
  refine reads_and.trans (reads_mono fun σ ⟨hφ, hlive⟩ loc addr' hag haddr => ?_)
  obtain ⟨svA, hev, hto⟩ := hφ loc addr' hag haddr
  obtain ⟨so, sub, rfl, rfl, rfl, rfl⟩ := toAbsVal_ptr hto
  exact ⟨so, sub, hev, rfl, hlo, hhi, hlive⟩

/-- The address of a field of a struct whose base pointer is a pure expression. -/
theorem addrA_field {base : Expr} {tag fld : String} {b : Nat} {off : Int} {lo hi sz : Nat}
    {fl : FieldLayout}
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hfl : fieldLayout? prog.tags tag fld = some fl) (hbit : fl.bitOffset? = none)
    (hpos : 0 < sizeofTy prog.tags fl.ty) (hoff : 0 ≤ off)
    (hlo : lo ≤ off.toNat + fl.offset)
    (hhi : off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi)
    (hsz : sz ≤ sizeofTy prog.tags fl.ty) :
    Reads (GF := GF) (LiveAt (prog := prog) b hi) ⊢
      Reads (AddrA prog env (.fieldAddr base tag fld) b ((off.toNat + fl.offset : Nat) : Int) sz) := by
  refine reads_mono fun σ ⟨blk, hblk, hbsz⟩ loc addr' hag _ => ?_
  obtain ⟨fSub, hev, hfl1, hfl2, hfl3⟩ := evalFieldAddr_sound (prog := prog) (addrLocals := addr')
    (globals := σ.g) hag hbase hfl hbit hpos hblk hoff hlo hhi hbsz
  have hlt : off.toNat + fl.offset < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  refine ⟨_, fSub, hev, Heaplet.int64_ofInt_nat hlt, ?_, ?_, blk, hblk, by omega⟩
  · simp only [Int.toNat_natCast]; omega
  · simp only [Int.toNat_natCast]; omega

/-- A typed read of the slot `(b, off)` through any subobject covering it yields `v`. -/
def ReadsTyped {prog : Program} (tags : TypeEnv) (b : Nat) (off : Int) (ty : CTy) (v : AbsVal)
    (σ : CState prog) : Prop :=
  ∀ (so : Int64) (sub : SubObj), so.toInt = off → sub.lo ≤ off.toNat →
    off.toNat + sizeofTy tags ty.unqual ≤ sub.hi → LiveAt b sub.hi σ →
    ∃ sv, σ.m.readTyped tags b so sub ty = some sv ∧ toAbsVal sv = some v

theorem reads_pointsTo {tags : TypeEnv} {b : Nat} {off : Int} {ty : CTy} {v : AbsVal} :
    lift (GF := GF) (c99PointsTo tags b off ty (some v)) ⊢
      Reads (prog := prog) (ReadsTyped tags b off ty v) := by
  refine reads_lift fun σ hh F hPT hop so sub hso hlo hhi ⟨blkL, hblkL, hhiSz⟩ => ?_
  subst hso
  rcases hPT with ⟨hoff, hszPos, bm, bs, hlenBs, hhiBm, halMod, _, ⟨sv, hdec, htoSv⟩, rfl⟩
  have hholds := hop.2.1
  have hposBs : 0 < bs.length := by omega
  have hhiBmSub : sub.hi ≤ bm.size := by
    obtain ⟨blkP, hblkP, hbSzP, _⟩ := Heaplet.ofBytes_blk hholds hposBs
    rw [hblkL] at hblkP; cases hblkP; omega
  obtain ⟨blk, hblk, hbSz, _, _, hbBase, hrdBytes⟩ :=
    Heaplet.readBytes_ofBytes hholds hposBs (sub := sub) hlo (by rw [hlenBs]; exact hhi) hhiBmSub
  have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
  have hoffLt : so.toInt.toNat < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hal : Mem.isAligned blk so (alignofTy tags ty.unqual) = true := by
    rw [hsoEq]; exact isAligned_of_nat hoffLt (alignofTy_pos tags ty.unqual) (by rwa [hbBase])
  exact ⟨sv, readTyped_of_decode hblk hszPos hal (by rw [hsoEq, ← hlenBs]; exact hrdBytes) hdec,
    htoSv⟩

/-! ## Statement rules -/

theorem wpA_setLocal {x : String} {rhs : Expr} {av av' : AbsVal}
    (hnv : ∀ a t, rhs ≠ .vaArg a t) (hc : castLocal tysL x av = some av') :
    iprop(evalA prog env rhs av ∧ ▷ wpA prog ext K c .skip k tysL (env.update x av') blks Q)
    ⊢ wpA prog ext K c (.setLocal x rhs) k tysL env blks Q := by
  refine .trans (and_mono_right ?_) (wpA_read _
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update x av') ?_)
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H
  · intro o σ hφ loc addr tys sblks hl K rest
    obtain ⟨sv, hev, hto⟩ := hφ loc addr hl.vals hl.addrs
    obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys hto hc
    exact ⟨.skip, k, loc.insert x sv', env.update x av', stepStmt_setLocal_ok hnv hev hset,
      ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩

theorem wpA_if {cond : Expr} {t e : Stmt} {av : AbsVal} {b : Bool}
    (ht : Interface.PureEval.isTruthy av = some b) :
    iprop(evalA prog env cond av ∧ ▷ wpA prog ext K c (if b then t else e) k tysL env blks Q)
    ⊢ wpA prog ext K c (.ifElse cond t e) k tysL env blks Q := by
  refine .trans (and_mono_right ?_) (wpA_read _
    (fun s' k' env' => s' = (if b then t else e) ∧ k' = k ∧ env' = env) ?_)
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H
  · intro o σ hφ loc addr tys sblks hl K rest
    obtain ⟨sv, hev, hto⟩ := hφ loc addr hl.vals hl.addrs
    exact ⟨_, k, loc, env, stepStmt_if_ok hev (isTruthy_sound hto ht), hl, rfl, rfl, rfl⟩

/-- One unfolding of a loop: into the body with the loop as continuation, or past the loop. -/
theorem wpA_while {cond : Expr} {body : Stmt} {av : AbsVal} {b : Bool}
    (ht : Interface.PureEval.isTruthy av = some b) :
    iprop(evalA prog env cond av ∧
      ▷ wpA prog ext K c (if b then body else .skip)
        (if b then .loop cond body :: k else k) tysL env blks Q)
    ⊢ wpA prog ext K c (.whileLoop cond body) k tysL env blks Q := by
  refine .trans (and_mono_right ?_) (wpA_read _
    (fun s' k' env' => s' = (if b then body else .skip) ∧
      k' = (if b then .loop cond body :: k else k) ∧ env' = env) ?_)
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H
  · intro o σ hφ loc addr tys sblks hl K rest
    obtain ⟨sv, hev, hto⟩ := hφ loc addr hl.vals hl.addrs
    refine ⟨_, _, loc, env, ?_, hl, rfl, rfl, rfl⟩
    rw [stepStmt_while_ok hev (isTruthy_sound hto ht)]
    cases b <;> rfl

theorem wpA_switch {cond : Expr} {cases : Stmt} {av : AbsVal} {kd : IntKind} {iv : Int}
    (hi : Interface.PureEval.asInt? av = some (kd, iv)) :
    iprop(evalA prog env cond av ∧
      ▷ wpA prog ext K c (Eval.selectSwitchCase iv cases) (.switchBreak :: k) tysL env blks Q)
    ⊢ wpA prog ext K c (.switchStmt cond cases) k tysL env blks Q := by
  refine .trans (and_mono_right ?_) (wpA_read _
    (fun s' k' env' => s' = Eval.selectSwitchCase iv cases ∧ k' = .switchBreak :: k ∧ env' = env) ?_)
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H
  · intro o σ hφ loc addr tys sblks hl K rest
    obtain ⟨sv, hev, hto⟩ := hφ loc addr hl.vals hl.addrs
    exact ⟨_, _, loc, env, stepStmt_switch_ok hev (asInt_sound hto hi), hl, rfl, rfl, rfl⟩

/-- Typed load through a pointer. -/
theorem wpA_load {dst : String} {addr : Expr} {ty : CTy} {b : Nat} {off : Int}
    {v v' : AbsVal} (hc : castLocal tysL dst v = some v') :
    iprop((Reads (AddrA prog env addr b off (sizeofTy prog.tags ty.unqual)) ∧
        Reads (ReadsTyped (prog := prog) prog.tags b off ty v)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  refine .trans (and_mono reads_and ?_) (wpA_read _
    (fun s' k' env' => s' = .skip ∧ k' = k ∧ env' = env.update dst v') ?_)
  · iintro H !> %s' %k' %env' %hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    iexact H
  · intro o σ ⟨hφ, hrd⟩ loc addr' tys sblks hl K rest
    obtain ⟨so, sub, hev, hso, hlo, hhi, hlive⟩ := hφ loc addr' hl.vals hl.addrs
    obtain ⟨sv, hrdT, htoSv⟩ := hrd so sub hso hlo hhi hlive
    obtain ⟨sv', hset, hto'⟩ := castLocal_sound (locals := loc) hl.tys htoSv hc
    exact ⟨.skip, k, loc.insert dst sv', env.update dst v', stepStmt_load_ok hev hrdT hset,
      ⟨hl.tys, envAgree_update hl.vals hto', addrEnvAgree_update hl.addrs, hl.stk⟩, rfl, rfl, rfl⟩

/-- Typed store through a pointer. -/
theorem wpA_store {addr val : Expr} {ty : CTy} {b : Nat} {off : Int}
    {old? : Option AbsVal} {v v' : AbsVal}
    (hcast : Interface.PureEval.evalCast ty v = some v')
    (hnf : ∀ bits, v' ≠ .flt .f32 bits) (hna : ∀ bs, v' ≠ .agg bs)
    (hnc : !ty.isConst = true) :
    iprop((Reads (AddrA prog env addr b off (sizeofTy prog.tags ty.unqual)) ∧
        evalA prog env val v) ∧
      (lift (c99PointsTo prog.tags b off ty old?) ∗
        ▷ (lift (c99PointsTo prog.tags b off ty (some v')) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr ty val) k tysL env blks Q := by
  refine .trans (and_mono_left reads_and) (wpA_frag _ _ _ ?_)
  intro o σ h F ⟨hφ, hφv⟩ hPT hop loc addr' tys sblks hl K rest
  obtain ⟨so, sub, hev, hso, hlo, hhi, blkL, hblkL, hhiSz⟩ := hφ loc addr' hl.vals hl.addrs
  subst hso
  obtain ⟨sv, hevV, htoV⟩ := hφv loc addr' hl.vals hl.addrs
  rcases hPT with ⟨hoff, hszPos, bm, oldBs, hlenOld, hhiBm, halMod, hpermRw, _, rfl⟩
  obtain ⟨hcF, hholds, hns, hstat, herrno⟩ := hop
  obtain ⟨sv', hcastSv, htoSv'⟩ := pureCast_sound htoV hcast
  obtain ⟨newBs, henc⟩ := evalCast_encodeVal prog.tags hszPos htoSv' hna hcastSv
  have hposOld : 0 < oldBs.length := by omega
  have hlenNew : newBs.length = oldBs.length :=
    (encodeVal_length prog.tags henc).trans hlenOld.symm
  have hdecNew : decodeVal ty newBs = some sv' :=
    decodeVal_encodeVal henc (val_not_f32_of_abs htoSv' hnf)
  obtain ⟨blk, hblk, hbSz, _, _, hbBase, _⟩ := Heaplet.ofBytes_blk hholds hposOld
  have hhiBmSub : sub.hi ≤ bm.size := by rw [hblkL] at hblk; cases hblk; omega
  obtain ⟨m', hwrBytes, hcNew, hholdsNew, hsdEq, hroPres⟩ :=
    Heaplet.writeBytes_ofBytes hcF hholds hposOld (hpermRw hnc).1 (hpermRw hnc).2 hlenNew (sub := sub)
      hlo (by rw [hlenNew, hlenOld]; exact hhi) hhiBmSub
  have hsoEq : so = Int64.ofInt so.toInt.toNat := int64_eq_ofInt_toNat hoff
  have hoffLt : so.toInt.toNat < 2 ^ 63 := by
    have := blk.sizeLt; simp only [ptrDiffLimit] at this; omega
  have hal : Mem.isAligned blk so (alignofTy prog.tags ty.unqual) = true := by
    rw [hsoEq]; exact isAligned_of_nat hoffLt (alignofTy_pos prog.tags ty.unqual) (by rwa [hbBase])
  have hwrTyped : σ.m.writeTyped prog.tags b so sub ty sv' = some m' :=
    writeTyped_of_encode hnc hblk hal henc (by rw [hsoEq]; exact hwrBytes)
  exact ⟨m', _, stepStmt_store_ok hev hevV hcastSv hwrTyped,
    ⟨hoff, hszPos, bm, newBs, encodeVal_length prog.tags henc, hhiBm, halMod, hpermRw,
      ⟨sv', hdecNew, htoSv'⟩, rfl⟩,
    ⟨hcNew, hholdsNew, hns, (fun bs hbs =>
      let ⟨b', hro⟩ := hstat bs hbs; ⟨b', hroPres b' bs hro⟩), herrno⟩, Nat.le_of_eq hsdEq.symm⟩

end

end Logic
