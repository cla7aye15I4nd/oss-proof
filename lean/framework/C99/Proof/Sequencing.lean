import C99.Proof.WP
import C99.Spec
import C99.Sequencing

namespace C99.Sem.BinarySequencing

open Machine

/-- This certificate ranges over every checked-reachable prefix and every
enabled core transition. A successful core evaluation alone does not prove it. -/
def NoConflict (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) : Prop :=
  ∀ t, Star (Step p cfg ext) (s, fun _ => []) t →
    ∀ out, Sem.Step p cfg ext t.1 out → (advance p cfg t.2 t.1).isSome

private theorem projectTrace {p cfg ext s t}
    (cert : NoConflict p cfg ext s) (h : Star (Step p cfg ext) (s, fun _ => []) t) :
    Star (Sem.Step p cfg ext) s t.1 := by
  induction h with
  | refl => exact .refl _
  | tail pre tick ih =>
    obtain ⟨out, raw, rfl⟩ := tick
    obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.mp (cert _ pre _ raw)
    simpa [hh', Option.elim] using Star.tail ih raw

theorem safe_of_noConflict {p cfg ext s} (base : Sem.Safe p cfg ext s)
    (cert : NoConflict p cfg ext s) : Safe p cfg ext s := by
  intro t h bad
  have hraw := projectTrace cert h
  rw [bad] at hraw
  exact base .ub hraw rfl

private theorem liftTrace {p cfg ext s out} (cert : NoConflict p cfg ext s)
    (h : Star (Sem.Step p cfg ext) s out) :
    ∃ hist, Star (Step p cfg ext) (s, fun _ => []) (out, hist) := by
  induction h with
  | refl => exact ⟨_, .refl _⟩
  | tail _ raw ih =>
    obtain ⟨hist, pre⟩ := ih
    obtain ⟨hist', hh'⟩ := Option.isSome_iff_exists.mp (cert _ pre _ raw)
    exact ⟨hist', .tail pre ⟨_, raw, by simp [hh', Option.elim]⟩⟩

/-- Adding the checked-history guarantee to a safety theorem requires exactly
the dynamic conflict obligations on its reachable prefixes. -/
theorem safe_iff {p cfg ext s} :
    Safe p cfg ext s ↔ Sem.Safe p cfg ext s ∧ NoConflict p cfg ext s := by
  constructor
  · intro checked
    have cert : NoConflict p cfg ext s := by
      intro t ht out raw
      cases h : advance p cfg t.2 t.1 with
      | none =>
        have tick : Step p cfg ext t (.ub, t.2) := ⟨_, raw, by simp [h, Option.elim]⟩
        exact (checked _ (.tail ht tick) rfl).elim
      | some _ => rfl
    refine ⟨?_, cert⟩
    intro out trace bad
    obtain ⟨hist, lifted⟩ := liftTrace cert trace
    cases out with
    | ub => exact checked _ lifted rfl
    | _ => cases bad
  · rintro ⟨base, cert⟩
    exact safe_of_noConflict base cert

/-- A computable sufficient test for a reachable redex. Parameter allocation,
reads and return do not record a user scalar write in an operand group. -/
def redexReadOnly (p : Prog) (cfg : PointerConfig) : RunState → Bool
  | .running (.expr es _ _) env _ m _ _ =>
    !(foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true)
      p cfg env m es).any Access.writes
  | _ => true

theorem variableRead {p cfg env m name fs ctx mods bs os k} :
    redexReadOnly p cfg (.running (.expr (.eval .rval (.var name) fs) ctx mods) env bs m os k) := by
  simp only [redexReadOnly, foldExprAccess]
  cases h : env.lookup name with
  | none => rfl
  | some v =>
    rcases v with ⟨b, ty⟩
    simp only [Access.ofPlace]
    split <;> try rfl
    split <;> split <;> rfl

def ReadGroups (gs : List Operand) : Prop :=
  ∀ g ∈ gs, (∀ a ∈ g.previous, a.writes = false) ∧ (∀ a ∈ g.current, a.writes = false)

theorem record_read {gs : List Operand} (hgs : ReadGroups gs) {a : Access}
    (ha : a.writes = false) :
    ∃ gs', gs.mapM (Operand.record a) = some gs' ∧ ReadGroups gs' := by
  induction gs with
  | nil => exact ⟨[], rfl, hgs⟩
  | cons g gs ih =>
    have ⟨hp, hc⟩ := hgs g (by simp)
    obtain ⟨gs', hmap, hgs'⟩ := ih (fun o ho => hgs o (by simp [ho]))
    have htest : g.previous.any (a.conflicts ·) = false := List.any_eq_false.mpr
      (fun b hb => by simp [Access.conflicts, ha, hp b hb])
    refine ⟨{g with current := a :: g.current} :: gs', ?_, ?_⟩
    · simp [List.mapM_cons, Operand.record, htest, hmap]
    · rw [ReadGroups, List.forall_mem_cons]
      exact ⟨⟨hp, List.forall_mem_cons.mpr ⟨ha, hc⟩⟩, hgs'⟩

theorem ofPlace_read {tags b off ty} {a : Access} (ha : a ∈ Access.ofPlace false tags b off ty) :
    a.writes = false := by
  unfold Access.ofPlace at ha
  repeat' split at ha
  all_goals simp_all <;> rw [← ha.2]

theorem regroup_read (tags : TypeEnv) (es : ExprState) {gs} (hgs : ReadGroups gs) :
    ReadGroups (regroup tags es gs) := by
  have push : ReadGroups (⟨[], []⟩ :: gs) := List.forall_mem_cons.mpr ⟨⟨by simp, by simp⟩, hgs⟩
  have move (loads : List Access) (reads : ∀ a ∈ loads, a.writes = false) :
      ReadGroups (gs.modifyHead fun g => ⟨loads ++ g.current ++ g.previous, []⟩) := by
    cases gs with
    | nil => exact hgs
    | cons g gs =>
      have ⟨hp, hc⟩ := hgs g (by simp)
      rw [ReadGroups, List.modifyHead_cons, List.forall_mem_cons]
      refine ⟨⟨?_, by simp⟩, fun o ho => hgs o (by simp [ho])⟩
      intro a ha
      rcases List.mem_append.mp ha with prior | prev
      · exact (List.mem_append.mp prior).elim (reads a) (hc a)
      · exact hp a prev
  have shift := move [] (by simp)
  have compound (op : AssignOp) (b off ty) : ReadGroups (gs.modifyHead fun g =>
      ⟨(if op == .eq then none else Access.ofPlace false tags b off ty).toList ++ g.current ++ g.previous, []⟩) := by
    apply move
    intro a ha
    split at ha
    · cases ha
    · exact ofPlace_read (by simpa using ha)
  have pop : ReadGroups gs.tail := fun g hg => hgs g (List.mem_of_mem_tail hg)
  unfold regroup
  split <;> first | assumption | apply compound

private theorem advance_read {p cfg s h} (hs : redexReadOnly p cfg s)
    (hh : ∀ d, ReadGroups (h d)) :
    ∃ h', advance p cfg h s = some h' ∧ ∀ d, ReadGroups (h' d) := by
  cases s with
  | ub | returned => exact ⟨_, rfl, hh⟩
  | running ctrl env bs m os k =>
    cases ctrl with
    | stmt => exact ⟨_, rfl, hh⟩
    | expr es ctx mods =>
      simp only [redexReadOnly] at hs
      unfold advance
      generalize hd : C99.Sem.BinarySequencing.callDepth k = d
      have hn : ∃ gs, nextHistory p cfg env m es (h d) = some gs ∧ ReadGroups gs := by
        unfold nextHistory
        cases he : foldExprAccess none (Access.ofPlace false) (Access.ofPlace true)
            (Access.ofPlace true) p cfg env m es with
        | none => exact ⟨_, rfl, regroup_read p.tags es (hh d)⟩
        | some a =>
          have ha : a.writes = false := by rw [he] at hs; simpa using hs
          exact record_read (regroup_read p.tags es (hh d)) ha
      obtain ⟨gs, hnext, hgs⟩ := hn
      simp only [hd, hnext, bind, Option.bind, pure, Pure.pure, Option.some.injEq, exists_eq_left']
      intro d'
      split
      · exact hgs
      · split
        · exact hh d'
        · exact fun _ g => by cases g

/-- If every core-reachable expression step is read-only, no operand history
can contain a conflicting write. This criterion requires no bound on loop iterations. -/
theorem noConflict_of_readOnly {p cfg ext s}
    (hread : ∀ t, Star (Sem.Step p cfg ext) s t → redexReadOnly p cfg t) :
    NoConflict p cfg ext s := by
  intro t trace
  have inv : Star (Sem.Step p cfg ext) s t.1 ∧ ∀ d, ReadGroups (t.2 d) := by
    induction trace with
    | refl => exact ⟨.refl _, fun _ _ h => by cases h⟩
    | tail _ tick ih =>
      obtain ⟨out, raw, rfl⟩ := tick
      obtain ⟨hist, ha, hh⟩ := advance_read (hread _ ih.1) ih.2
      simpa [ha, Option.elim] using And.intro (.tail ih.1 raw) hh
  obtain ⟨_, hnext, _⟩ := advance_read (hread _ inv.1) inv.2
  exact fun _ _ => Option.isSome_iff_exists.mpr ⟨_, hnext⟩

/-- A backward proof that every reachable core redex advances the operand history. -/
inductive Certified (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) : RunState → Prop where
  | step {s} (ok : ∀ h, (advance p cfg h s).isSome)
      (rest : ∀ out, Sem.Step p cfg ext s out → Certified p cfg ext out) : Certified p cfg ext s

theorem Certified.noConflict {p cfg ext s} (start : Certified p cfg ext s) : NoConflict p cfg ext s := by
  intro t trace
  have current : Certified p cfg ext t.1 := by
    induction trace with
    | refl => exact start
    | @tail prev curr _ tick ih =>
      obtain ⟨out, raw, rfl⟩ := tick
      obtain ⟨ok, rest⟩ := ih
      obtain ⟨h', hh⟩ := Option.isSome_iff_exists.mp (ok prev.2)
      simpa [hh, Option.elim] using rest out raw
  obtain ⟨ok, _⟩ := current
  exact fun _ _ => ok _

private theorem Certified.ub {p cfg ext} : Certified p cfg ext .ub :=
  .step (fun _ => rfl) fun _ tick => (C99.Proof.step_not_ub tick).elim

private theorem Certified.returned {p cfg ext v m os} : Certified p cfg ext (.returned v m os) :=
  .step (fun _ => rfl) fun _ tick => (C99.Proof.step_not_returned tick).elim

private theorem Certified.det {p cfg ext s out} (hd : stepDet p cfg s = some (.next out))
    (ok : ∀ h, (advance p cfg h s).isSome) (rest : Certified p cfg ext out) : Certified p cfg ext s := by
  refine .step ok fun _ tick => ?_
  cases tick <;> rename_i hd' <;> rw [hd] at hd' <;> cases hd'
  exact rest

private theorem Certified.string {p cfg ext s str fs ctx mods env blks m os k}
    (hd : stepDet p cfg s = some (.allocStr str fs ctx mods env blks m os k))
    (ok : ∀ h, (advance p cfg h s).isSome)
    (rest : ∀ bid m', Certified p cfg ext
      (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods) env blks m' os k)) :
    Certified p cfg ext s := by
  refine .step ok fun _ tick => ?_
  cases tick with
  | strLit hd' _ _ => rw [hd] at hd'; cases hd'; exact rest _ _
  | det hd' | det_ub hd' | readUndefInt hd' | localDecl hd' | localDecl_ub hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' => rw [hd] at hd'; cases hd'

private theorem Certified.call {p cfg ext s sym fnTy args fs ctx env blks m os k fn}
    (hd : stepDet p cfg s = some (.callFn sym fnTy args fs ctx env blks m os k))
    (hfn : p.fns sym = some fn) (ok : ∀ h, (advance p cfg h s).isSome)
    (rest : ∀ e bs m', Certified p cfg ext
      (.running (.stmt fn.body) e bs m' os (.callFrame env blks fn.retTy fn.body fs ctx k))) :
    Certified p cfg ext s := by
  refine .step ok fun _ tick => ?_
  cases tick with
  | call_internal hd' hf _ _ => rw [hd] at hd'; cases hd'; rw [hfn] at hf; cases hf; exact rest _ _ _
  | call_internal_ub => exact .ub
  | call_ext hd' hf | call_ext_ub hd' hf => rw [hd] at hd'; cases hd'; rw [hfn] at hf; cases hf
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
    rw [hd] at hd'; cases hd'

/-- All public calls of a no-argument string getter admit the checked history,
including every allocation base that the core semantics permits. -/
theorem noConflict_stringGetter {p : Prog} {cfg ext sym str gEnv args m os s}
    (hfn : p.fns sym = some {
      name := sym, retTy := .ptr (.const_ (.int .i8)), params := [], body := .block [.returnStmt (some (.strLit str))] })
    (hproto : p.fnProtos sym = some (.ptr (.const_ (.int .i8)), [], false))
    (hcall : C99.Spec.callState p gEnv m os sym args = some s) : NoConflict p cfg ext s := by
  apply Certified.noConflict
  have body : ∀ e bs m', Certified p cfg ext
      (.running (.stmt (.block [.returnStmt (some (.strLit str))])) e bs m' os
        (.callFrame gEnv [] (.ptr (.const_ (.int .i8))) (.block [.returnStmt (some (.strLit str))]) []
          .returnVal (.stop (.ptr (.const_ (.int .i8)))))) := by
    intro e bs m'
    apply Certified.det (hd := rfl) (fun _ => rfl)
    apply Certified.det (hd := rfl) (fun _ => rfl)
    apply Certified.string (hd := rfl) (fun _ => rfl)
    intro b m''
    let cleaned := (m''.freeStack []).freeStack bs
    let retTy := CTy.ptr (.const_ (.int .i8))
    apply Certified.det (out := .running (.expr (.ret (.rval (.ptr b 0) retTy) []) .returnVal [])
      gEnv [] cleaned os (.stop retTy)) (ok := fun _ => rfl)
    · unfold stepDet
      simp [cleaned, retTy, Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn, C99.Proof.castVal_ptr_ptr]
    apply Certified.det (out := .returned (.ptr b 0) (cleaned.freeStack []) os) (ok := fun _ => rfl)
    · unfold stepDet
      simp [retTy, Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn, C99.Proof.castVal_ptr_ptr]
    exact .returned
  simp only [C99.Spec.callState, hproto, bind, Option.bind] at hcall
  cases hr : args.reverse with
  | nil => rw [hr] at hcall; cases hcall; exact .call rfl hfn (fun _ => rfl) body
  | cons v rest => rw [hr] at hcall; cases hcall; cases v <;> exact .call rfl hfn (fun _ => rfl) body

private inductive Observation where
  | value (n : Nat)
  | stuck
  | fuelExhausted
  | unexpectedResult
  deriving DecidableEq, Inhabited

/-- Choose actual core steps for these deterministic examples. Every choice
carries a Lean proof of a Sem.Step, including the chosen internal call frame. -/
private def choose (p : Prog) (s : RunState) : Option {out // Sem.Step p {} Libc.ExtStep s out} :=
  match hd : stepDet p {} s with
  | some (.next _) => some ⟨_, .det hd⟩
  | some (.callFn sym _ args _ _ _ _ m _ _) =>
    match hf : p.fns sym with
    | none => none
    | some fn =>
      match hc : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic args with
      | none => none
      | some vals =>
        let base (j : Nat) := UInt64.ofNat (64 * (m.nextBlock + j + 1))
        match hp : pushCallParams p.tags m base 0 (fn.params.zip (vals.take fn.params.length))
            (p.fnStatics sym ++ p.globalEnv) [] with
        | none => none
        | some (_, _, _) => some ⟨_, .call_internal hd hf hc hp⟩
  | none => match s, hd with
    | .running .., h => some ⟨_, .det_ub h⟩
    | _, _ => none
  | _ => none

private def observe (p : Prog) : Nat → RunState × History → Observation
  | _, (.ub, _) => .stuck
  | _, (.returned (.int _ v) _ _, _) => .value v.toNat
  | _, (.returned .., _) => .unexpectedResult
  | 0, _ => .fuelExhausted
  | fuel + 1, (s, h) =>
    match choose p s with
    | some out => observe p fuel ((advance p {} h s).elim (.ub, h) (out.val, ·))
    | none => .unexpectedResult

private def fn (name : String) (args : List Param) (value : CExpr) : TopItem :=
  .fnDef { name, params := args, retTy := .int .i32, body := .returnStmt (some value) }

private def evaluate (e : CExpr) (qOffset : Int64 := 0) (qTy : CTy := .int .i32) : Observation :=
  let (b, m) := Mem.empty.alloc 8 4 .rw .stack 16 (fun _ => .byte 0) (by decide) (by decide) (by decide)
  let (p, m) := m.alloc 8 8 .rw .stack 24 (fun i => (Mem.encodePtr b 0)[i]?.getD .undef)
    (by decide) (by decide) (by decide)
  let (q, m) := m.alloc 8 8 .rw .stack 32 (fun i => (Mem.encodePtr b qOffset)[i]?.getD .undef)
    (by decide) (by decide) (by decide)
  let (a, m) := m.alloc 8 4 .rw .stack 40 (fun _ => .byte 0) (by decide) (by decide) (by decide)
  let bits := CTy.anonStruct [("lo", .bitField (.int .u32) 1 0), ("hi", .bitField (.int .u32) 1 0)]
  let pair := CTy.anonStruct [("x", .int .i32), ("y", .int .i32)]
  let globals : Env := [("a", a, .array (.int .i32) (some 2)), ("bits", b, bits), ("pair", b, pair),
    ("i", b, .int .i32), ("p", p, .ptr (.int .i32)), ("q", q, .ptr qTy)]
  let unit : TU := ⟨"sequencing.c", [fn "entry" [] e, fn "increment" [] (.incDec .postInc (.var "i")),
    fn "identity" [⟨"x", .int .i32⟩] (.var "x"),
    fn "first" [⟨"x", .int .i32⟩, ⟨"y", .int .i32⟩] (.var "x")]⟩
  let prog := { progOfTUs [unit] with globalEnv := globals }
  match C99.Spec.callState prog globals m ⟨0, none, none⟩ "entry" [] with
  | some s => observe prog 96 (s, fun _ => [])
  | none => .unexpectedResult

private def i : CExpr := .var "i"
private def inc (e : CExpr) : CExpr := .incDec .postInc e
private def add (l r : CExpr) : CExpr := .binary .add l r
private def pVal : CExpr := .deref (.var "p")
private def qVal : CExpr := .deref (.var "q")

#guard evaluate (add i (inc i)) == .stuck
#guard evaluate (add (inc i) i) == .stuck
#guard evaluate (.assign .eq i (add i (.lit 1))) == .value 1
#guard evaluate (.comma (inc i) i) == .value 1
#guard evaluate (.logAnd (.lit 0) (add i (inc i))) == .value 0
#guard evaluate (add i (.comma (.lit 1) (inc i))) == .stuck
#guard evaluate (add pVal (inc qVal)) == .stuck
#guard evaluate (add pVal (inc qVal)) 4 == .value 0
#guard evaluate (add pVal (inc qVal)) 2 (.int .u8) == .stuck
#guard evaluate (add pVal (inc qVal)) 4 (.int .u8) == .value 0

private def a : CExpr := .var "a"

-- Sequencing is checked across the address computation and the assigned value,
-- and across the base and index of a subscript in both value categories.
#guard evaluate (.assign .eq (.index a i) (inc i)) == .stuck
#guard evaluate (.assign .addEq (.index a i) (inc i)) == .stuck
#guard evaluate (.index (add a i) (inc i)) == .stuck
#guard evaluate (.assign .eq (.index (add a i) (inc i)) (.lit 2)) == .stuck
#guard evaluate (.assign .eq (.index a i) (inc qVal)) 4 == .value 0
#guard evaluate (.index (add a i) (inc qVal)) 4 == .value 0
#guard evaluate (.assign .addEq i i) == .value 0
#guard evaluate (.assign .addEq i (.comma (inc i) (.lit 0))) == .stuck
#guard evaluate (.assign .eq i (.comma (inc i) (.lit 0))) == .value 0
#guard evaluate (.assign .addEq pVal (.comma (inc qVal) (.lit 2))) == .stuck
#guard evaluate (.assign .addEq pVal (.comma (inc qVal) (.lit 2))) 4 == .value 2

-- The implicit read of a compound assignment also applies to a struct member.
private def addToMember (other : String) : CExpr :=
  let member name := CExpr.member (.var "pair") name
  .assign .addEq (member "x") (.comma (inc (member other)) (.lit 2))

#guard evaluate (addToMember "x") == .stuck
#guard evaluate (addToMember "y") == .value 2

-- The parent expression's store and selected-element read are outside the two operands.
#guard evaluate (.assign .eq (.deref (.comma (inc i) (.addrOf i))) (.lit 2)) == .value 2
#guard evaluate (.index (.comma (inc i) (.addrOf i)) (.lit 0)) == .value 1
#guard evaluate (add qVal (.assign .eq pVal (.lit 2))) == .stuck
#guard evaluate (add (.index (.var "q") (.lit 0)) (inc pVal)) == .stuck
#guard evaluate (.assign .eq i (inc i)) == .stuck

-- The callee executes separately; the caller's operands resume with their
-- prior effects. Argument evaluation takes place before entering the callee.
#guard evaluate (add i (.call (.var "increment") [])) == .value 0
#guard evaluate (add i (.comma (.call (.var "increment") []) (inc i))) == .stuck
#guard evaluate (add i (.call (.var "identity") [inc i])) == .stuck

private def first (a b : CExpr) : CExpr := .call (.var "first") [a, b]

#guard evaluate (first (inc pVal) qVal) == .stuck
#guard evaluate (first qVal (inc pVal)) == .stuck
#guard evaluate (first (inc pVal) qVal) 4 == .value 0
#guard evaluate (first (inc i) (.logAnd (.lit 0) i)) == .value 0
#guard evaluate (first (.comma (inc i) i) (.lit 0)) == .value 1
#guard evaluate (first (.call (.var "increment") []) i) == .value 0

-- Adjacent one-bit members share a byte but have distinct scalar ranges.
private def lo : CExpr := .member (.var "bits") "lo"
private def hi : CExpr := .member (.var "bits") "hi"
private def setBit (e : CExpr) : CExpr := .assign .eq e (.lit 1)

#guard evaluate (first lo (setBit lo)) == .stuck
#guard evaluate (first lo (setBit hi)) == .value 0
#guard evaluate (first (.comma (setBit lo) hi) (.lit 0)) == .value 0

private def aliasState (e : CExpr) : RunState :=
  let (b, m) := Mem.empty.alloc 4 4 .rw .stack 16 (fun _ => .byte 0) (by decide) (by decide) (by decide)
  let ptr (i : Nat) := (Mem.encodePtr b 0)[i]?.getD .undef
  let (p, m) := m.alloc 8 8 .rw .stack 24 ptr (by decide) (by decide) (by decide)
  let (q, m) := m.alloc 8 8 .rw .stack 32 ptr (by decide) (by decide) (by decide)
  let fnBytes (i : Nat) := (Mem.encodeFnPtr "first")[i]?.getD .undef
  let (f, m) := m.alloc 8 8 .rw .stack 40 fnBytes (by decide) (by decide) (by decide)
  let (arr, m) := m.alloc 8 4 .rw .stack 48 (fun _ => .byte 0) (by decide) (by decide) (by decide)
  let env := [("a", arr, .array (.int .i32) (some 2)), ("i", b, .int .i32),
    ("p", p, .ptr (.int .i32)), ("q", q, .ptr (.int .i32)),
    ("first", f, .fnPtr (.int .i32) [.int .i32, .int .i32])]
  .running (.stmt (.returnStmt (some e))) env [] m ⟨0, none, none⟩ (.stop (.int .i32))

private def coreReturns (p : Prog) (cfg : PointerConfig) : Nat → RunState → Bool
  | _ + 1, .returned .. => true
  | fuel + 1, s@(.running ..) =>
    match stepDet p cfg s with | some (.next out) => coreReturns p cfg fuel out | _ => false
  | _, _ => false

private theorem coreReturns_wp {p cfg ext fuel s} (run : coreReturns p cfg fuel s = true) :
    C99.Proof.WPTerm p cfg ext (fun _ _ _ => True) s := by
  induction fuel generalizing s with
  | zero => cases s <;> cases run
  | succ fuel ih =>
    cases s with
    | ub => cases run
    | returned => exact .returned trivial
    | running ctrl env blks m os k =>
      simp only [coreReturns] at run
      split at run
      · rename_i out hd
        exact C99.Proof.WPTerm.of_det_state hd (ih run)
      · contradiction

private def deterministicConflict (p : Prog) (track : History → RunState → Option History) : Nat → RunState → History → Bool
  | fuel + 1, s@(.running ..), h =>
    match stepDet p {} s with
    | some (.next out) =>
      match track h s with
      | none => true
      | some h' => deterministicConflict p track fuel out h'
    | _ => false
  | _, _, _ => false

private theorem deterministicConflict_trace {p ext fuel s h}
    (run : deterministicConflict p (advance p {}) fuel s h = true) :
    ∃ h', Star (Step p {} ext) (s, h) (.ub, h') := by
  induction fuel generalizing s h with
  | zero => cases s <;> cases run
  | succ fuel ih =>
    cases s with
    | ub | returned => cases run
    | running ctrl env blks m os k =>
      simp only [deterministicConflict] at run
      split at run
      · rename_i out hd
        split at run
        · rename_i hh
          exact ⟨h, .tail (.refl _) ⟨out, .det hd, by simp [hh, Option.elim]⟩⟩
        · rename_i h' hh
          obtain ⟨h₂, rest⟩ := ih run
          exact ⟨h₂, C99.Proof.star_head ⟨out, .det hd, by simp [hh, Option.elim]⟩ rest⟩
      · contradiction

-- Reduce scalar sizes with the proved layout equations when checking a
-- concrete trace in the kernel.
private def witnessSize (tags : TypeEnv) : CTy → Nat
  | .int k => k.bytes
  | .ptr _ | .fnPtr .. => 8
  | ty => sizeofTy tags ty

private theorem witnessSize_eq : witnessSize = sizeofTy := by
  funext tags ty
  cases ty <;> simp [witnessSize]
  unfold sizeofTy sizeofAux
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- Two pointers to the same integer give a complete program state where the
core machine returns normally but the checked machine reaches UB. -/
theorem exists_coreSafe_checkedUnsafe :
    ∃ p s, Sem.Safe p {} Libc.ExtStep s ∧ ¬ Safe p {} Libc.ExtStep s := by
  refine ⟨progOfTUs [], aliasState (add pVal (inc qVal)), ?_, ?_⟩
  · exact (coreReturns_wp (fuel := 24) (by decide +kernel)).safe
  · intro safe
    have run : deterministicConflict (progOfTUs []) (advance (progOfTUs []) {}) 24 (aliasState (add pVal (inc qVal)))
        (fun _ => []) = true := by
      unfold advance nextHistory regroup Access.ofPlace
      rw [← witnessSize_eq]
      decide +kernel
    obtain ⟨h, trace⟩ := deterministicConflict_trace (ext := Libc.ExtStep) run
    exact safe _ trace rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- The ordinary machine returns on `a[i] = i++` and `(a + i)[i++]`,
and on a compound assignment whose right operand increments its destination.
All three checked traces reach UB. The array and index occupy distinct blocks. -/
theorem assignment_and_subscript_reach_ub :
    ∀ e ∈ [.assign .eq (.index a i) (inc i), .index (add a i) (inc i),
      .assign .addEq i (.comma (inc i) (.lit 0))], let p := progOfTUs []
      let s := aliasState e
      Sem.TerminatesSafely p {} Libc.ExtStep s ∧ ∃ h, Star (Step p {} Libc.ExtStep) (s, fun _ => []) (.ub, h) := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    constructor
    · exact (coreReturns_wp (fuel := 40) (by decide +kernel)).terminatesSafely
    · apply deterministicConflict_trace (fuel := 40)
      unfold advance nextHistory regroup Access.ofPlace
      rw [← witnessSize_eq]
      decide +kernel

private def firstProgram : Prog :=
  progOfTUs [⟨"sequencing.c", [fn "first" [⟨"x", .int .i32⟩, ⟨"y", .int .i32⟩] (.var "x")]⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- Evaluation of `first(*q, (*p)++)` reaches UB while preparing the call. -/
theorem aliasing_call_arguments_reach_ub :
    ∃ h, Star (Step firstProgram {} Libc.ExtStep)
      (aliasState (first qVal (inc pVal)), fun _ => []) (.ub, h) := by
  apply deterministicConflict_trace (fuel := 48)
  unfold advance nextHistory regroup Access.ofPlace
  rw [← witnessSize_eq]
  decide +kernel

end C99.Sem.BinarySequencing

namespace C99.Sem.SequencingTests

open Machine

example {prog cfg ext x bop how fs ctx mods env blks m os k} :
    Step prog cfg ext (.running (.expr (.eval .rval
      (.binary bop (.var x) (.incDec how (.var x))) fs) ctx mods) env blks m os k) .ub := by
  apply Step.det_ub
  change Option.map _ (stepExprPure prog cfg env m mods
    (.eval .rval (.binary bop (.var x) (.incDec how (.var x))) fs)) = none
  simp [stepExprPure, readsThenModifies, bareOperand]

-- A call can diverge before the assignment has updated its destination.
example {prog cfg env m mods x f fs} :
    stepExprPure prog cfg env m mods (.eval .rval
      (.binary .add (.var x) (.assign .eq (.var x) (.call (.var f) []))) fs) =
      some (.eval .rval (.var x) (.binLhsF .add (.assign .eq (.var x) (.call (.var f) [])) :: fs), m, mods) :=
  rfl

private inductive Result where
  | value (n : Nat)
  | ub
  | other
  deriving DecidableEq

/-- Observe deterministic transitions of the actual statement machine. On a
running state, failure of stepDet is exactly the premise of Step.det_ub. -/
private def run : Nat → RunState → Result
  | _, .ub => .ub
  | _, .returned (.int _ n) _ _ => .value n.toNat
  | fuel + 1, s@(.running ..) =>
    match stepDet (progOfTUs []) {} s with
    | none => .ub
    | some (.next s') => run fuel s'
    | _ => .other
  | _, _ => .other

private def eval (e : CExpr) : Result :=
  let alloc (m : Mem) (base : UInt64) (ha : base.toNat % 4 = 0) :=
    m.alloc 4 4 .rw .stack base (fun _ => .byte 0) (by decide) (by decide) ha
  let (i, m) := alloc Mem.empty 16 (by decide)
  let (j, m) := alloc m 20 (by decide)
  run 64 (.running (.stmt (.returnStmt (some e)))
    [("i", i, .int .i32), ("j", j, .int .i32)] [] m ⟨0, none, none⟩ (.stop (.int .i32)))

private def i : CExpr := .var "i"
private def j : CExpr := .var "j"
private def inc (e : CExpr) : CExpr := .incDec .postInc e

#guard eval (.binary .add i (inc i)) == .ub
#guard eval (.binary .add (inc i) i) == .ub
#guard eval (.binary .add (.paren i) (.paren (.incDec .preDec (.paren i)))) == .ub
#guard eval (.binary .add i (.assign .eq i (.lit 1))) == .ub
#guard eval (.binary .add i (inc j)) == .value 0
#guard eval (.assign .eq i (.binary .add i (.lit 1))) == .value 1
#guard eval (.comma (inc i) i) == .value 1
#guard eval (.logAnd (.lit 0) (.binary .add i (inc i))) == .value 0

end C99.Sem.SequencingTests
