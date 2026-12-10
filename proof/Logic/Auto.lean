import Logic.WP.Ext
import Logic.WP.Field
import Logic.WP.Scope
import Logic.WP.Mem
import Logic.Interface.Auto

/-!
# Symbolic execution on the Iris proof mode (`Logic.Auto`)

A proof of a function body is a walk through its statements. This file makes the walk
mechanical for the statements whose expressions do not read memory, and for loads and stores of
a struct field through a pointer (`&base->field`):

* rules in the form the executor applies: the value of an expression is a Lean hypothesis
  (`PureEval.evalExpr env e = some v`), not a proposition of the logic;
* `wp_start` — begins the proof of `⊢ fnHolds prog ext fn S`: introduces the arguments and the
  return context, unfolds `S`, and puts the declared types and the entry environment of the
  function in normal form;
* `wp_step` — one step: reads the statement at the head of the goal (and, for `skip`, `break`
  and `continue`, the head of the known continuation), evaluates the expressions and casts the
  rule needs with the side-condition simp set, and applies the rule; a branch on a condition
  that is not decided gives one goal per case; a field access finds the `fieldPt` hypothesis of
  the field and the `lift (c99LivePtr p)` hypothesis of the pointer by their statements;
* `wp_run` — steps in every open goal until no rule applies: at a call, a memory access that
  is not a field access, a loop whose condition is not decided (it needs an invariant:
  `wpA_loeb`), or the end of the body of a function that returns a value;
* `wp_call fn H` — a call of a function with a proved specification; `wp_bind` — the result
  into the destination.

The side-condition simp set is the `@[c_vc]` set of `Logic.Interface` with `omega` for the
arithmetic conditions and the hypotheses in scope. The executor is not trusted: it only builds
applications of the rules.
-/

namespace Logic

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic.Soundness
open Logic.Interface (AbsVal AbsEnv castLocal)

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
variable {prog : Program} {ext : ExtFn}

local bi (IProp GF)

variable {K k : List ContItem} {c : Frame} {tysL : List (String × CTy)} {env : AbsEnv}
  {blks : List BlockId} {Q : Stmt → Frame → IProp GF}

/-- Whether an abstract value is a pointer or `NULL` (casts between object pointer types are the
identity without case-splitting on `NULL` vs non-`NULL`). -/
def isPtrOrNull : AbsVal → Prop
  | .null => True
  | .ptr _ _ _ _ => True
  | _ => False

@[c_vc] theorem evalCast_ptr_of_isPtrOrNull {ty : CTy} {v : AbsVal}
    (h : isPtrOrNull v) : Interface.PureEval.evalCast (.ptr ty) v = some v := by
  cases v <;> simp [isPtrOrNull, Interface.PureEval.evalCast, Core.CTy.unqual,
    Core.CTy.isVoid, Core.CTy.intKind?] at h ⊢

@[c_vc] theorem evalCast_sig_ign :
    Interface.PureEval.evalCast (.fnPtr .void [.int .i32] false) (.int .i32 1) =
      some (.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ (.fnPtr .void [.int .i32] false)) := rfl

@[c_vc] theorem evalCast_fnPtr_null (rty : CTy) (ptys : List CTy) (va : Bool) :
    Interface.PureEval.evalCast (.fnPtr rty ptys va) .null = some .null := rfl

/-- Whether an abstract value is a function pointer of signature `sig` or `NULL`. -/
def isFnPtrOrNull (sig : CTy) : AbsVal → Prop
  | .null => True
  | .fnPtr _ s => s = sig
  | _ => False

@[c_vc] theorem evalCast_fnPtr_of_isFnPtrOrNull {rty : CTy} {ptys : List CTy} {va : Bool}
    {v : AbsVal} (h : isFnPtrOrNull (.fnPtr rty ptys va) v) :
    Interface.PureEval.evalCast (.fnPtr rty ptys va) v = some v := by
  cases v <;> simp [isFnPtrOrNull, Interface.PureEval.evalCast, Core.CTy.unqual,
    Core.CTy.isVoid, Core.CTy.intKind?] at h ⊢
  subst h; intro _; rfl

/-- A program function `fn` callable through a function pointer of signature `(rty, ptys, va)`. -/
def CallableFn (prog : Program) (sym : SymRef) (rty : CTy) (ptys : List CTy) (va : Bool)
    (fn : FnDef) : Prop :=
  fn.sym = sym ∧ prog.findFn? sym = some fn ∧
  fn.locals.all (fun d => !d.isAddressTaken) = true ∧
  fn.retTy = rty ∧ fn.params.map (·.2) = ptys ∧ fn.variadic = va

theorem CallableFn.params_length {prog : Program} {sym : SymRef} {rty : CTy} {ptys : List CTy}
    {va : Bool} {fn : FnDef} (h : CallableFn prog sym rty ptys va fn) :
    fn.params.length = ptys.length := by
  have := congrArg List.length h.2.2.2.2.1; simpa using this

@[c_vc] theorem asInt?_int (k : IntKind) (v : Int) :
    Interface.PureEval.asInt? (.int k v) = some (k, v) := rfl

@[c_vc] theorem intKind_promote_i32 : Core.IntKind.promote .i32 = .i32 := rfl
@[c_vc] theorem intKind_promote_u32 : Core.IntKind.promote .u32 = .u32 := rfl
@[c_vc] theorem intKind_promote_i64 : Core.IntKind.promote .i64 = .i64 := rfl
@[c_vc] theorem intKind_promote_u64 : Core.IntKind.promote .u64 = .u64 := rfl
@[c_vc] theorem intKind_promote_i8  : Core.IntKind.promote .i8  = .i32 := rfl
@[c_vc] theorem intKind_promote_u8  : Core.IntKind.promote .u8  = .i32 := rfl
@[c_vc] theorem intKind_promote_i16 : Core.IntKind.promote .i16 = .i32 := rfl
@[c_vc] theorem intKind_promote_u16 : Core.IntKind.promote .u16 = .i32 := rfl

@[c_vc low] theorem evalCast_int_to_int (dst src : IntKind) (v : Int) :
    Interface.PureEval.evalCast (.int dst) (.int src v) =
      some (.int dst (Interface.PureEval.normInt dst v)) := by
  simp [Interface.PureEval.evalCast, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?,
    Interface.PureEval.ofIntCast]

@[c_vc] theorem evalCast_normInt_idem (k : IntKind) (v : Int) :
    Interface.PureEval.evalCast (.int k) (.int k (Interface.PureEval.normInt k v)) =
      some (.int k (Interface.PureEval.normInt k v)) := by
  simp only [Interface.PureEval.evalCast, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?,
    Interface.PureEval.ofIntCast, Interface.PureEval.normInt]
  cases hk : k.signed
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
    have hpos : (0 : Int) < ((2 ^ k.bits : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
    have hnn : 0 ≤ v % ((2 ^ k.bits : Nat) : Int) := Int.emod_nonneg v (Int.ne_of_gt hpos)
    have hlt : v % ((2 ^ k.bits : Nat) : Int) < ((2 ^ k.bits : Nat) : Int) := Int.emod_lt_of_pos v hpos
    rw [Int.toNat_of_nonneg hnn, Int.emod_eq_of_lt hnn hlt, Int.toNat_of_nonneg hnn]
  · simp

theorem beq_eq_true_of_eq {α : Type _} [BEq α] [LawfulBEq α] {a b : α} (h : a = b) :
    (a == b) = true := beq_iff_eq.mpr h

theorem beq_eq_false_of_ne {α : Type _} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false := beq_false_of_ne h

theorem bne_eq_true_of_ne {α : Type _} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a != b) = true := bne_iff_ne.mpr h

theorem bne_eq_false_of_eq {α : Type _} [BEq α] [LawfulBEq α] {a b : α} (h : a = b) :
    (a != b) = false := by simp [h]

theorem ite_of_pos {c : Prop} [Decidable c] {α : Sort u} {t e : α} (h : c) :
    (if c then t else e) = t := by simp [h]

theorem ite_of_neg {c : Prop} [Decidable c] {α : Sort u} {t e : α} (h : ¬c) :
    (if c then t else e) = e := by simp [h]

/-- Currying helper used by `wp_cut` / `return` frame unpacking. -/
theorem sep_wand_curry {P Q R : IProp GF} :
    iprop(P -∗ Q -∗ R) ⊢ iprop((P ∗ Q) -∗ R) := by
  iintro H ⟨Hp, Hq⟩; iapply H $$ Hp Hq

/-- Local variable names potentially assigned by statement `s` (excluding names declared in inner
`scope` blocks). Used by `wp_cut` and `wp_while` to frame unmodified locals automatically. -/
def stmtAssignedVars : Core.Stmt → List String
  | .skip | .store _ _ _ | .storeBitfield _ _ _ _ | .sealLocal _
  | .breakStmt | .continueStmt | .gotoStmt _ | .returnStmt _ => []
  | .setLocal x _ | .load x _ _ | .loadBitfield x _ _ _ => [x]
  | .call (some x) _ _ => [x]
  | .call none _ _ => []
  | .seq s1 s2 | .ifElse _ s1 s2 =>
    let xs := stmtAssignedVars s1
    xs ++ (stmtAssignedVars s2).filter (!xs.contains ·)
  | .scope decls b =>
    let names := decls.map (·.name)
    (stmtAssignedVars b).filter (!names.contains ·)
  | .switchStmt _ cases | .whileLoop _ cases | .labelStmt _ cases => stmtAssignedVars cases
  | .switchCase _ b next =>
    let xs := stmtAssignedVars b
    xs ++ (stmtAssignedVars next).filter (!xs.contains ·)

/-- Wrap a join/invariant assertion `P` with `⌜envFrameExcept mods env0 e⌝ ∗ P e`. -/
def withEnvFrame (mods : List String) (env0 : AbsEnv) (P : AbsEnv → IProp GF) :
    AbsEnv → IProp GF :=
  fun e => iprop(⌜envFrameExcept mods env0 e⌝ ∗ P e)

/-- Normal exit of a cut statement whose join assertion is wrapped with `withEnvFrame`. -/
theorem wpA_seq_cut_skip_frame {mods : List String} {env0 : AbsEnv} {F : IProp GF}
    {P : AbsEnv → IProp GF} (hfr : envFrameExcept mods env0 env) :
    P env ⊢ wpA prog ext K c .skip [] tysL env blks
      (seqPost c tysL blks F (withEnvFrame mods env0 P) Q) := by
  refine .trans ?_ wpA_seq_cut_skip
  unfold withEnvFrame
  iintro Hp
  isplitr
  · ipureintro; exact hfr
  · iexact Hp

/-- Framed control-flow cut with automatic `envFrameExcept mods env` propagation. -/
theorem wpA_cut_frame {s : Stmt} (mods : List String) (F : IProp GF) (P : AbsEnv → IProp GF) :
    iprop(F ∗
      (∀ K', wpA prog ext K' c s [] tysL env blks
        (seqPost c tysL blks F (withEnvFrame mods env P) Q)) ∗
      (∀ env', F -∗ ⌜envFrameExcept mods env env'⌝ -∗ P env' -∗
        wpA prog ext K c .skip k tysL env' blks Q))
    ⊢ wpA prog ext K c s k tysL env blks Q := by
  iintro ⟨Hf, H1, H2⟩
  iapply wpA_cut F (withEnvFrame mods env P)
  isplitl [Hf]; · iexact Hf
  isplitl [H1]; · iexact H1
  iintro %env' Hf Hw
  unfold withEnvFrame
  icases Hw with ⟨%hfr, Hp⟩
  iapply H2 $$ Hf %hfr Hp

/-- Framed `while` loop rule with automatic `envFrameExcept mods env` preservation in `I` and `E`. -/
theorem wpA_while_inv_frame {cond : Expr} {body : Stmt} (mods : List String)
    (F : IProp GF) (I E : AbsEnv → IProp GF) :
    iprop(F ∗ I env ∗
      (□ ∀ env', ∀ K', ⌜envFrameExcept mods env env'⌝ -∗ I env' -∗
          (▷ ∀ env'', ⌜envFrameExcept mods env env''⌝ -∗ I env'' -∗
            wpA prog ext K' c (.whileLoop cond body) [] tysL env'' blks
              (seqPost c tysL blks F (withEnvFrame mods env E) Q)) -∗
          wpA prog ext K' c (.whileLoop cond body) [] tysL env' blks
            (seqPost c tysL blks F (withEnvFrame mods env E) Q)) ∗
      (∀ env', F -∗ ⌜envFrameExcept mods env env'⌝ -∗ E env' -∗
        wpA prog ext K c .skip k tysL env' blks Q))
    ⊢ wpA prog ext K c (.whileLoop cond body) k tysL env blks Q := by
  iintro ⟨Hf, HI, #Hstep, Hexit⟩
  iapply wpA_while_inv F (withEnvFrame mods env I) (withEnvFrame mods env E)
  isplitl [Hf]; · iexact Hf
  isplitl [HI]
  · unfold withEnvFrame
    isplitr
    · ipureintro; exact envFrameExcept_refl
    · iexact HI
  isplitr [Hexit]
  · iintro !> %env' %K' Hw IH
    unfold withEnvFrame
    icases Hw with ⟨%hfr, HI⟩
    iapply Hstep $$ %env' %K' %hfr HI [IH]
    iintro !> %env'' %hfr'' HI''
    iapply IH
    isplitr
    · ipureintro; exact hfr''
    · iexact HI''
  · iintro %env' Hf Hw
    unfold withEnvFrame
    icases Hw with ⟨%hfr, HE⟩
    iapply Hexit $$ Hf %hfr HE

/-! ## Rules for expressions that do not read memory -/

/-- `x = rhs` for a right-hand side that does not read memory. -/
theorem wpA_setLocal_pure {x : String} {rhs : Expr} {av av' : AbsVal}
    (hnv : (match rhs with | .vaArg _ _ => false | _ => true) = true)
    (he : Interface.PureEval.evalExpr env rhs = some av) (hc : castLocal tysL x av = some av') :
    iprop(▷ wpA prog ext K c .skip k tysL (env.update x av') blks Q)
    ⊢ wpA prog ext K c (.setLocal x rhs) k tysL env blks Q := by
  iintro H
  iapply wpA_setLocal (fun a t h => by subst h; cases hnv) hc
  isplit
  · iapply evalA_pure he
  · iexact H

/-- `if` on a condition that does not read memory. -/
theorem wpA_if_pure {cond : Expr} {t e : Stmt} {av : AbsVal} {b : Bool}
    (he : Interface.PureEval.evalExpr env cond = some av)
    (ht : Interface.PureEval.isTruthy av = some b) :
    iprop(▷ wpA prog ext K c (if b then t else e) k tysL env blks Q)
    ⊢ wpA prog ext K c (.ifElse cond t e) k tysL env blks Q := by
  iintro H
  iapply wpA_if ht
  isplit
  · iapply evalA_pure he
  · iexact H

/-- One unfolding of a loop whose condition does not read memory. -/
theorem wpA_while_pure {cond : Expr} {body : Stmt} {av : AbsVal} {b : Bool}
    (he : Interface.PureEval.evalExpr env cond = some av)
    (ht : Interface.PureEval.isTruthy av = some b) :
    iprop(▷ wpA prog ext K c (if b then body else .skip)
      (if b then .loop cond body :: k else k) tysL env blks Q)
    ⊢ wpA prog ext K c (.whileLoop cond body) k tysL env blks Q := by
  iintro H
  iapply wpA_while ht
  isplit
  · iapply evalA_pure he
  · iexact H

/-- `return e` for a value that does not read memory, under any postcondition `Q'` that accepts
`fnPost` on `return` (such as `fnPost` itself or any nesting of `scopePost` around it). -/
theorem wpA_ret_pure_at {e : Expr} {av av' : AbsVal} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF}
    (hQ : ∀ fr, fnPost prog c R (.returnStmt (some e)) fr ⊢ Q' (.returnStmt (some e)) fr)
    (he : Interface.PureEval.evalExpr env e = some av)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(stackRes blks ∗ R av')
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks Q' := by
  iintro H
  iapply wpA_ret_at hQ hcast
  isplit
  · iapply evalA_pure he
  · iexact H

/-- `return e` for a value that does not read memory. -/
theorem wpA_ret_pure {e : Expr} {av av' : AbsVal} {R : AbsVal → IProp GF}
    (he : Interface.PureEval.evalExpr env e = some av)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(stackRes blks ∗ R av')
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks (fnPost prog c R) :=
  wpA_ret_pure_at (fun _ => .rfl) he hcast

/-- `return e` with no address-taken stack blocks (`blks = []`): discharges `stackRes []` and
passes through any nesting of `scopePost` / `seqPost` via `RetAccepts`, returning the accumulated
early-return frame `F` via `F -∗ R av'`. -/
theorem wpA_ret_pure_nil {e : Expr} {av av' : AbsVal} {F : IProp GF} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF} [hQ : RetAccepts prog c F R Q']
    (he : Interface.PureEval.evalExpr env e = some av)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(F -∗ R av') ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env [] Q' := by
  iintro Hr
  iapply wpA_ret_at_frame (hQ.ret_accepts (some e)) hcast
  isplit
  · iapply evalA_pure he
  · iintro Hf
    isplitr
    · iapply stackRes_nil
    · iapply Hr $$ Hf

/-- `return;` with no address-taken stack blocks (`blks = []`): discharges `stackRes []` and
passes through any nesting of `scopePost` / `seqPost` via `RetAccepts`, returning the accumulated
early-return frame `F` via `F -∗ R .void`. -/
theorem wpA_ret_void_nil {F : IProp GF} {R : AbsVal → IProp GF} {Q' : Stmt → Frame → IProp GF}
    [hQ : RetAccepts prog c F R Q']
    (hv : c.retTy.isVoid = true) :
    iprop(F -∗ R .void) ⊢ wpA prog ext K c (.returnStmt none) k tysL env [] Q' := by
  iintro Hr
  iapply wpA_ret_void_at_frame (hQ.ret_accepts none) hv
  iintro Hf
  isplitr
  · iapply stackRes_nil
  · iapply Hr $$ Hf

/-- `return e` with arbitrary `blks` under any `RetAccepts` postcondition. -/
theorem wpA_ret_pure_frame {e : Expr} {av av' : AbsVal} {F : IProp GF} {R : AbsVal → IProp GF}
    {Q' : Stmt → Frame → IProp GF} [hQ : RetAccepts prog c F R Q']
    (he : Interface.PureEval.evalExpr env e = some av)
    (hcast : Interface.PureEval.evalCast c.retTy av = some av') :
    iprop(F -∗ stackRes blks ∗ R av')
    ⊢ wpA prog ext K c (.returnStmt (some e)) k tysL env blks Q' := by
  iintro Hr
  iapply wpA_ret_at_frame (hQ.ret_accepts (some e)) hcast
  isplit
  · iapply evalA_pure he
  · iexact Hr

/-- `return;` with arbitrary `blks` under any `RetAccepts` postcondition. -/
theorem wpA_ret_void_frame {F : IProp GF} {R : AbsVal → IProp GF} {Q' : Stmt → Frame → IProp GF}
    [hQ : RetAccepts prog c F R Q']
    (hv : c.retTy.isVoid = true) :
    iprop(F -∗ stackRes blks ∗ R .void)
    ⊢ wpA prog ext K c (.returnStmt none) k tysL env blks Q' :=
  wpA_ret_void_at_frame (hQ.ret_accepts none) hv

/-- Reaching the end of a `void` function body with `blks = []`: discharges `stackRes []`. -/
theorem wpA_ret_end_nil {R : AbsVal → IProp GF} (hv : c.retTy.isVoid = true) :
    R .void ⊢ wpA prog ext K c .skip [] tysL env [] (fnPost prog c R) := by
  iintro Hr
  iapply wpA_ret_end hv
  isplitr
  · iapply stackRes_nil
  · iexact Hr

/-- Single-byte store (`i8`/`u8`) through `base + idx` into a `c99ByteSlice` backed by an owned
block (`c99BlockOwned`). The block ownership is non-consuming; the slice is updated in place. -/
theorem wpA_store_byte_owned {base idx val : Expr} {ek ik rk : IntKind}
    {b : Nat} {dom : AllocDomain} {baseOff off iv : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal} {iv' : Int}
    (hek : ek = .i8 ∨ ek = .u8) (hik : ik = .i8 ∨ ik = .u8)
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hidxE : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik iv'))
    (hbase0 : 0 ≤ baseOff) (hrel : off + iv = baseOff + (rel : Int))
    (h63 : off + iv < 2 ^ 63)
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99BlockOwned b dom sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv').toNat)] ++
                fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.ptrAdd base (.int ek) idx) (.int ik) val) k tysL env blks Q := by
  have h0 : 0 ≤ off + iv := by omega
  have hlo' : lo ≤ (off + iv).toNat := by omega
  have hhi' : (off + iv).toNat ≤ hi := by omega
  iintro H
  iapply wpA_store_byte_in_slice hik hval hcast hbase0 hlo hhi hsz hrelLt
  isplit
  · isplit
    · rw [← hrel]
      iapply evalA_ptrAdd_byte hek hbase hidxE h0 h63 hlo' hhi'
      icases H with ⟨Ho, -⟩
      iapply reads_live_of_owned hsz $$ Ho
    · icases H with ⟨Ho, -⟩
      iapply reads_writable_of_owned $$ Ho
  · icases H with ⟨-, H⟩
    iexact H

/-- Single-byte store (`i8`/`u8`) through `base + idx` into a `c99ByteSlice` backed by a writable
block (`c99WritableBlock`). The block metadata is non-consuming; the slice is updated in place. -/
theorem wpA_store_byte_writable {base idx val : Expr} {ek ik rk : IntKind}
    {b : Nat} {baseOff off iv : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal} {iv' : Int}
    (hek : ek = .i8 ∨ ek = .u8) (hik : ik = .i8 ∨ ik = .u8)
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hidxE : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik iv'))
    (hbase0 : 0 ≤ baseOff) (hrel : off + iv = baseOff + (rel : Int))
    (h63 : off + iv < 2 ^ 63)
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99WritableBlock b sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv').toNat)] ++
                fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.ptrAdd base (.int ek) idx) (.int ik) val) k tysL env blks Q := by
  have h0 : 0 ≤ off + iv := by omega
  have hlo' : lo ≤ (off + iv).toNat := by omega
  have hhi' : (off + iv).toNat ≤ hi := by omega
  iintro H
  iapply wpA_store_byte_in_slice hik hval hcast hbase0 hlo hhi hsz hrelLt
  isplit
  · isplit
    · rw [← hrel]
      iapply evalA_ptrAdd_byte hek hbase hidxE h0 h63 hlo' hhi'
      icases H with ⟨Hw, -⟩
      iapply reads_live_of_readable hsz
      iapply lift_writable_readable $$ Hw
    · icases H with ⟨Hw, -⟩
      iapply reads_writable $$ Hw
  · icases H with ⟨-, H⟩
    iexact H

/-- Single-byte store of NUL (`0`) through `base + idx` into a `c99ByteSlice` backed by
`c99BlockOwned`. Produces literal `[some 0]` so NUL-termination matches syntactically. -/
theorem wpA_store_zero_owned {base idx val : Expr} {ek ik rk : IntKind}
    {b : Nat} {dom : AllocDomain} {baseOff off iv : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal}
    (hek : ek = .i8 ∨ ek = .u8) (hik : ik = .i8 ∨ ik = .u8)
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hidxE : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik 0))
    (hbase0 : 0 ≤ baseOff) (hrel : off + iv = baseOff + (rel : Int))
    (h63 : off + iv < 2 ^ 63)
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99BlockOwned b dom sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some 0] ++ fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.ptrAdd base (.int ek) idx) (.int ik) val) k tysL env blks Q := by
  have hz : UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 := rfl
  rw [← hz]
  exact wpA_store_byte_owned hek hik hbase hidxE hval hcast hbase0 hrel h63 hlo hhi hsz hrelLt

/-- Single-byte store of NUL (`0`) through `base + idx` into a `c99ByteSlice` backed by
`c99WritableBlock`. -/
theorem wpA_store_zero_writable {base idx val : Expr} {ek ik rk : IntKind}
    {b : Nat} {baseOff off iv : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal}
    (hek : ek = .i8 ∨ ek = .u8) (hik : ik = .i8 ∨ ik = .u8)
    (hbase : Interface.PureEval.evalExpr env base = some (.ptr b off lo hi))
    (hidxE : Interface.PureEval.evalExpr env idx = some (.int rk iv))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik 0))
    (hbase0 : 0 ≤ baseOff) (hrel : off + iv = baseOff + (rel : Int))
    (h63 : off + iv < 2 ^ 63)
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99WritableBlock b sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some 0] ++ fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store (.ptrAdd base (.int ek) idx) (.int ik) val) k tysL env blks Q := by
  have hz : UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 := rfl
  rw [← hz]
  exact wpA_store_byte_writable hek hik hbase hidxE hval hcast hbase0 hrel h63 hlo hhi hsz hrelLt

/-- Single-byte store (`i8`/`u8`) through a plain pointer expression `addr` into a `c99ByteSlice`
backed by `c99BlockOwned`. -/
theorem wpA_store_byte_ptr_owned {addr val : Expr} {ik : IntKind}
    {b : Nat} {dom : AllocDomain} {baseOff off : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal} {iv' : Int}
    (hik : ik = .i8 ∨ ik = .u8)
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik iv'))
    (hbase0 : 0 ≤ baseOff) (hrel : off = baseOff + (rel : Int))
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99BlockOwned b dom sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv').toNat)] ++
                fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr (.int ik) val) k tysL env blks Q := by
  iintro H
  iapply wpA_store_byte_in_slice hik hval hcast hbase0 hlo hhi hsz hrelLt
  isplit
  · isplit
    · rw [← hrel]; iapply evalA_pure haddr
    · icases H with ⟨Ho, -⟩; iapply reads_writable_of_owned $$ Ho
  · icases H with ⟨-, H⟩; iexact H

/-- Single-byte store (`i8`/`u8`) through a plain pointer expression `addr` into a `c99ByteSlice`
backed by `c99WritableBlock`. -/
theorem wpA_store_byte_ptr_writable {addr val : Expr} {ik : IntKind}
    {b : Nat} {baseOff off : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal} {iv' : Int}
    (hik : ik = .i8 ∨ ik = .u8)
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik iv'))
    (hbase0 : 0 ≤ baseOff) (hrel : off = baseOff + (rel : Int))
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99WritableBlock b sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some (UInt8.ofNat (BitVec.ofInt 8 iv').toNat)] ++
                fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr (.int ik) val) k tysL env blks Q := by
  iintro H
  iapply wpA_store_byte_in_slice hik hval hcast hbase0 hlo hhi hsz hrelLt
  isplit
  · isplit
    · rw [← hrel]; iapply evalA_pure haddr
    · icases H with ⟨Hw, -⟩; iapply reads_writable $$ Hw
  · icases H with ⟨-, H⟩; iexact H

theorem wpA_store_zero_ptr_owned {addr val : Expr} {ik : IntKind}
    {b : Nat} {dom : AllocDomain} {baseOff off : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal}
    (hik : ik = .i8 ∨ ik = .u8)
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik 0))
    (hbase0 : 0 ≤ baseOff) (hrel : off = baseOff + (rel : Int))
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99BlockOwned b dom sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some 0] ++ fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr (.int ik) val) k tysL env blks Q := by
  have hz : UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 := rfl
  rw [← hz]
  exact wpA_store_byte_ptr_owned hik haddr hval hcast hbase0 hrel hlo hhi hsz hrelLt

theorem wpA_store_zero_ptr_writable {addr val : Expr} {ik : IntKind}
    {b : Nat} {baseOff off : Int} {lo hi sz rel : Nat}
    {fullBs : List (Option UInt8)} {v : AbsVal}
    (hik : ik = .i8 ∨ ik = .u8)
    (haddr : Interface.PureEval.evalExpr env addr = some (.ptr b off lo hi))
    (hval : Interface.PureEval.evalExpr env val = some v)
    (hcast : Interface.PureEval.evalCast (.int ik) v = some (.int ik 0))
    (hbase0 : 0 ≤ baseOff) (hrel : off = baseOff + (rel : Int))
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hsz : hi ≤ sz) (hrelLt : rel < fullBs.length) :
    iprop(lift (c99WritableBlock b sz) ∧
      (lift (c99ByteSlice b baseOff fullBs) ∗
        ▷ (lift (c99ByteSlice b baseOff
              (fullBs.take rel ++ [some 0] ++ fullBs.drop (rel + 1))) -∗
          wpA prog ext K c .skip k tysL env blks Q)))
    ⊢ wpA prog ext K c (.store addr (.int ik) val) k tysL env blks Q := by
  have hz : UInt8.ofNat (BitVec.ofInt 8 0).toNat = 0 := rfl
  rw [← hz]
  exact wpA_store_byte_ptr_writable hik haddr hval hcast hbase0 hrel hlo hhi hsz hrelLt

theorem evalA_ptr_eq_ptr {l r : Expr} {ty : CTy}
    {b1 b2 lo1 hi1 lo2 hi2 : Nat} {o1 o2 : Int}
    (ho1 : o1 < (hi1 : Int)) (ho2 : o2 < (hi2 : Int)) :
    iprop(((evalA (GF := GF) prog env l (.ptr b1 o1 lo1 hi1) ∧
        evalA prog env r (.ptr b2 o2 lo2 hi2)) ∧
        Reads (LiveAt (prog := prog) b1 hi1)) ∧
        Reads (LiveAt (prog := prog) b2 hi2))
    ⊢ evalA prog env (.binary .eq l r ty) (.int .i32 (if b1 = b2 ∧ o1 = o2 then 1 else 0)) :=
  evalA_ptrCmp_ptrs (Or.inl rfl) ho1 ho2

theorem evalA_ptr_ne_ptr {l r : Expr} {ty : CTy}
    {b1 b2 lo1 hi1 lo2 hi2 : Nat} {o1 o2 : Int}
    (ho1 : o1 < (hi1 : Int)) (ho2 : o2 < (hi2 : Int)) :
    iprop(((evalA (GF := GF) prog env l (.ptr b1 o1 lo1 hi1) ∧
        evalA prog env r (.ptr b2 o2 lo2 hi2)) ∧
        Reads (LiveAt (prog := prog) b1 hi1)) ∧
        Reads (LiveAt (prog := prog) b2 hi2))
    ⊢ evalA prog env (.binary .ne l r ty) (.int .i32 (if ¬(b1 = b2 ∧ o1 = o2) then 1 else 0)) :=
  evalA_ptrCmp_ptrs (Or.inr rfl) ho1 ho2

theorem evalA_ptr_eq_null {l r : Expr} {ty : CTy} {b lo hi : Nat} {o : Int} :
    iprop((evalA (GF := GF) prog env l (.ptr b o lo hi) ∧ evalA prog env r .null) ∧
        Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.binary .eq l r ty) (.int .i32 0) :=
  evalA_ptrCmp_ptr_null (Or.inl rfl)

theorem evalA_ptr_ne_null {l r : Expr} {ty : CTy} {b lo hi : Nat} {o : Int} :
    iprop((evalA (GF := GF) prog env l (.ptr b o lo hi) ∧ evalA prog env r .null) ∧
        Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.binary .ne l r ty) (.int .i32 1) :=
  evalA_ptrCmp_ptr_null (Or.inr rfl)

theorem evalA_null_eq_ptr {l r : Expr} {ty : CTy} {b lo hi : Nat} {o : Int} :
    iprop((evalA (GF := GF) prog env l .null ∧ evalA prog env r (.ptr b o lo hi)) ∧
        Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.binary .eq l r ty) (.int .i32 0) :=
  evalA_ptrCmp_null_ptr (Or.inl rfl)

theorem evalA_null_ne_ptr {l r : Expr} {ty : CTy} {b lo hi : Nat} {o : Int} :
    iprop((evalA (GF := GF) prog env l .null ∧ evalA prog env r (.ptr b o lo hi)) ∧
        Reads (LiveAt (prog := prog) b hi))
    ⊢ evalA prog env (.binary .ne l r ty) (.int .i32 1) :=
  evalA_ptrCmp_null_ptr (Or.inr rfl)

theorem evalA_null_eq_null {l r : Expr} {ty : CTy} :
    iprop(evalA (GF := GF) prog env l .null ∧ evalA prog env r .null)
    ⊢ evalA prog env (.binary .eq l r ty) (.int .i32 1) :=
  evalA_ptrCmp_null_null (Or.inl rfl)

theorem evalA_null_ne_null {l r : Expr} {ty : CTy} :
    iprop(evalA (GF := GF) prog env l .null ∧ evalA prog env r .null)
    ⊢ evalA prog env (.binary .ne l r ty) (.int .i32 0) :=
  evalA_ptrCmp_null_null (Or.inr rfl)

theorem wpA_load_i8_slice_eq {dst : String} {addr : Expr} {ty : CTy}
    {b : Nat} {baseOff off : Int} {rel lo hi : Nat} {fullBs : List (Option UInt8)}
    {byte : UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int .i8)
    (hbase : 0 ≤ baseOff) (hrel : off = baseOff + (rel : Int))
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hbyte : fullBs[rel]? = some (some byte))
    (hc : castLocal tysL dst (.int .i8 (Logic.Interface.u8ToI8 byte)) = some v') :
    iprop(((evalA prog env addr (.ptr b off lo hi) ∧
        Reads (LiveAt (prog := prog) b hi)) ∧
        lift (c99ByteSlice b baseOff fullBs)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  subst hrel
  exact wpA_load_i8_in_slice hty hbase hlo hhi hbyte hc

theorem wpA_load_u8_slice_eq {dst : String} {addr : Expr} {ty : CTy}
    {b : Nat} {baseOff off : Int} {rel lo hi : Nat} {fullBs : List (Option UInt8)}
    {byte : UInt8} {v' : AbsVal}
    (hty : ty.unqual = .int .u8)
    (hbase : 0 ≤ baseOff) (hrel : off = baseOff + (rel : Int))
    (hlo : lo ≤ baseOff.toNat + rel) (hhi : baseOff.toNat + rel + 1 ≤ hi)
    (hbyte : fullBs[rel]? = some (some byte))
    (hc : castLocal tysL dst (.int .u8 (byte.toNat : Int)) = some v') :
    iprop(((evalA prog env addr (.ptr b off lo hi) ∧
        Reads (LiveAt (prog := prog) b hi)) ∧
        lift (c99ByteSlice b baseOff fullBs)) ∧
      ▷ wpA prog ext K c .skip k tysL (env.update dst v') blks Q)
    ⊢ wpA prog ext K c (.load dst addr ty) k tysL env blks Q := by
  subst hrel
  exact wpA_load_u8_in_slice hty hbase hlo hhi hbyte hc

/-- A call whose callee and arguments do not read memory. -/
theorem wpA_call_pure {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    (S : FnSpec GF)
    (hcal : Interface.PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (hargsE : Interface.PureEval.evalExprList env args = some argVals)
    (hfind : prog.findFn? sym = some fn)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop(stackFuel 1 ∗ ▷ (fnHolds prog ext fn S ∗ S.pre argVals ∗
      ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
        (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_call S hfind hna hsig hargs hvoid
  isplit
  · isplit
    · iapply evalA_pure hcal
    · iapply evalListA_pure hargsE
  · iexact H

/-- A call of a function whose specification is proved. -/
theorem wpA_call_spec {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    {S : FnSpec GF} (Hfn : ⊢ fnHolds prog ext fn S)
    (hcal : Interface.PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (hargsE : Interface.PureEval.evalExprList env args = some argVals)
    (hfind : prog.findFn? sym = some fn)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop(stackFuel 1 ∗ ▷ (S.pre argVals ∗
      ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
        (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q)))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro ⟨Hf, H⟩
  iapply wpA_call_pure S hcal hargsE hfind hna hsig hargs hvoid
  isplitl [Hf]
  · iexact Hf
  · iintro !>
    isplitr
    · iapply Hfn
    · iexact H

/-- Call of a proved function with arbitrary `evalListA` argument evaluation (e.g. string literals
or byte-offset pointer arithmetic). -/
theorem wpA_call_spec_eval {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    {S : FnSpec GF} (Hfn : ⊢ fnHolds prog ext fn S)
    (hcal : Interface.PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (hfind : prog.findFn? sym = some fn)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop(evalListA prog env args argVals ∧
      (stackFuel 1 ∗ ▷ (S.pre argVals ∗
        ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
          (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q))))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_call S hfind hna hsig hargs hvoid
  isplit
  · isplit
    · iapply evalA_pure hcal
    · icases H with ⟨Ha, -⟩; iexact Ha
  · icases H with ⟨-, ⟨Hf, Hk⟩⟩
    isplitl [Hf]; · iexact Hf
    iintro !>
    isplitr
    · iapply Hfn
    · iexact Hk

/-- Call of a function whose `fnHolds` specification is held as an Iris hypothesis (for higher-order
function pointers such as destructors and callbacks). -/
theorem wpA_call_hyp_eval {dst? : Option String} {callee : Expr} {args : List Expr} {sym : SymRef}
    {rty : CTy} {ptys : List CTy} {va : Bool} {fn : FnDef} {argVals : List AbsVal}
    {S : FnSpec GF}
    (hcal : Interface.PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (hfind : prog.findFn? sym = some fn)
    (hna : fn.locals.all (fun d => !d.isAddressTaken) = true)
    (hsig : (CTy.fnPtr rty ptys va).unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
    (hargs : ArgsOk fn argVals)
    (hvoid : fn.retTy.isVoid = true → dst? = none) :
    iprop(evalListA prog env args argVals ∧
      (stackFuel 1 ∗ ▷ (fnHolds prog ext fn S ∗ S.pre argVals ∗
        ∀ rv, S.post argVals rv -∗ ∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗
          (stackFuel 1 -∗ wpA prog ext K c .skip k tysL env' blks Q))))
    ⊢ wpA prog ext K c (.call dst? callee args) k tysL env blks Q := by
  iintro H
  iapply wpA_call S hfind hna hsig hargs hvoid
  isplit
  · isplit
    · iapply evalA_pure hcal
    · icases H with ⟨Ha, -⟩; iexact Ha
  · icases H with ⟨-, Hk⟩; iexact Hk

end

/-- Lookup in an environment built from a list. -/
theorem envOfList_vals (l : List (String × AbsVal)) (x : String) :
    (envOfList l).vals x = l.lookup x := rfl

/-- Every value of the list is unchanged by the cast to the type it is paired with. -/
def CastsOk : List (CTy × AbsVal) → Prop
  | [] => True
  | p :: l => Interface.PureEval.evalCast p.1 p.2 = some p.2 ∧ CastsOk l

/-- `CastsOk` as a universally quantified cast condition (for `wpA_call_ext`). -/
theorem castsOk_forall {ptys : List CTy} {argVals : List AbsVal}
    (h : CastsOk (ptys.zip (argVals.take ptys.length))) :
    ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) →
      Interface.PureEval.evalCast t v = some v := by
  intro t v hm
  generalize ptys.zip (argVals.take ptys.length) = l at h hm
  induction l with
  | nil => cases hm
  | cons p l ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

/-- `ArgsOk`, one argument at a time. -/
theorem argsOk_of_casts {fn : FnDef} {args : List AbsVal}
    (hlen : if fn.variadic then fn.params.length ≤ args.length
      else args.length = fn.params.length)
    (h : CastsOk ((fn.params.map (·.2)).zip (args.take fn.params.length))) : ArgsOk fn args :=
  ⟨hlen, by simpa using castsOk_forall (ptys := fn.params.map (·.2)) (argVals := args) (by simpa using h)⟩

/-- The arguments of a function of two parameters, such as `main`. -/
theorem argsOk_two {fn : FnDef} {args : List AbsVal} {t0 t1 : CTy} (h : ArgsOk fn args)
    (hv : fn.variadic = false) (hp : fn.params.map (·.2) = [t0, t1]) :
    ∃ a0 a1, args = [a0, a1] ∧ Interface.PureEval.evalCast t0 a0 = some a0 ∧
      Interface.PureEval.evalCast t1 a1 = some a1 := by
  obtain ⟨hlen, hc⟩ := h
  have hpl : fn.params.length = 2 := by simpa using congrArg List.length hp
  rw [hv, hpl] at hlen
  rw [hp, hpl] at hc
  match args, hlen with
  | [a0, a1], _ => exact ⟨a0, a1, rfl, hc _ _ (.head _), hc _ _ (.tail _ (.head _))⟩

end Logic

namespace Logic.Auto

open Lean Elab Tactic Meta Iris.ProofMode

/-- Whether `e` is a linear arithmetic proposition (`Int`/`Nat` equality, `<`, `≤`, `>`, `≥`, or its
negation) worth passing to `omega`. -/
private def isArithProp (e : Expr) : Bool :=
  let e := if e.isAppOfArity ``Not 1 then e.appArg! else e
  match e.getAppFn.constName? with
  | some ``Eq | some ``Ne =>
    if e.getAppNumArgs == 3 then
      match (e.getArg! 0).constName? with
      | some ``Int | some ``Nat => true
      | _ => false
    else false
  | some ``LT.lt | some ``LE.le | some ``GT.gt | some ``GE.ge => true
  | _ => false

/-- Fast discharger for `evalTo` / `tryEvalAssert`: handles `Bool` and `String` goals directly,
uses `assumption` on all propositions, and only invokes `omega` on `Int`/`Nat` arithmetic goals. -/
private def evalDisch : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``Eq 3 then
    let eqTy := ty.getArg! 0
    if eqTy.isConstOf ``Bool then
      evalTactic (← `(tactic| decide)); return
    if eqTy.isConstOf ``String then
      evalTactic (← `(tactic| rfl)); return
  if ty.isAppOfArity ``Not 1 then
    let inner := ty.appArg!
    if inner.isAppOfArity ``Eq 3 && (inner.getArg! 0).isConstOf ``String then
      evalTactic (← `(tactic| decide)); return
  if isArithProp ty then
    evalTactic (← `(tactic| first | assumption | omega))
  else
    evalTactic (← `(tactic| assumption))

elab "wp_eval_disch" : tactic => evalDisch

/-- Build the `simp` context for `evalTo` / `tryEvalAssert`, adding `Logic.envFrameExcept_vals h`
for every `h : Logic.envFrameExcept …` in the local context so unmodified variable lookups rewrite
without free metavariables. -/
private def mkEvalSimpCtx : TacticM (Simp.Context × Simp.SimprocsArray × Simp.DischargeWrapper) := do
  let stx ← `(tactic| simp (disch := wp_eval_disch) [
    Logic.Interface.PureEval.evalExpr, Logic.Interface.PureEval.evalExprList,
    Logic.envOfList_vals,
    Logic.Interface.castLocal, Logic.bindRet, List.lookup_cons, List.lookup_nil,
    List.contains_cons, List.contains_nil,
    Logic.beq_eq_true_of_eq, Logic.beq_eq_false_of_ne,
    Logic.bne_eq_true_of_ne, Logic.bne_eq_false_of_eq,
    decide_eq_true, decide_eq_false, Logic.ite_of_pos, Logic.ite_of_neg,
    beq_iff_eq, bne_iff_ne, -BitVec.toInt_ofInt, -BitVec.toNat_ofInt,
    -BitVec.toInt_or, -BitVec.toInt_xor, -BitVec.toInt_and,
    -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_and, c_vc, *])
  let r ← mkSimpContext stx (eraseLocal := false)
  let mut thms := r.ctx.simpTheorems
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.isAppOfArity ``Logic.envFrameExcept 3 then
      let pf ← mkAppM ``Logic.envFrameExcept_vals #[decl.toExpr]
      let s ← thms[0]!.add (.other decl.userName) #[] pf
      thms := thms.set! 0 s
  return (r.ctx.setSimpTheorems thms, r.simprocs, r.dischargeWrapper)

/-- Evaluate `t` with the side-condition simp set (the `@[c_vc]` lemmas, the definitions of the
abstract evaluator and environment, `envFrameExcept` hypotheses in scope, decision/comparison
simplifications, and the hypotheses in scope; side conditions by `assumption`, `rfl`, or `omega`)
and add `h : t = value` to the goal. Returns the value. -/
private def evalTo (h : Name) (t : Expr) : TacticM Expr := withMainContext do
  let (ctx, simprocs, disch) ← mkEvalSimpCtx
  let (res, _) ← disch.with fun discharge? =>
    Lean.Meta.simp t ctx simprocs discharge?
  let pf ← res.getProof
  let g ← getMainGoal
  let g ← g.assert h (← mkEq t res.expr) pf
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  return res.expr

/-- The argument of `some`, or an error that shows what the evaluation got stuck on. -/
private def expectSome (what : String) (e : Expr) : TacticM Expr := do
  let e ← whnfR e
  if e.isAppOfArity ``Option.some 2 then return e.appArg!
  throwError "wp_step: {what} did not evaluate to a value; it is{indentExpr e}"

/-- The `wpA` goal of the proof mode: the goal, its parsed form and the arguments of `wpA`. -/
private def getWpA : TacticM (MVarId × IrisGoal × Expr × Array Expr) := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some ig := parseIrisGoal? ty
    | throwError "wp_step: the goal is not a goal of the Iris proof mode"
  let goal := (ig.goal : Expr).consumeMData
  unless goal.isAppOfArity ``Logic.wpA 13 do
    throwError "wp_step: the goal is not a `wpA`:{indentExpr goal}"
  return (g, ig, goal.getAppFn, goal.getAppArgs)

/-- Replace the arguments of the `wpA` goal by definitionally equal ones. -/
private def setWpA (g : MVarId) (ig : IrisGoal) (f : Expr) (args : Array Expr) : TacticM Unit := do
  let g ← g.replaceTargetDefEq ({ ig with goal := mkAppN f args }).toExpr
  replaceMainGoal [g]

/-- Unfold the specification `S` (a definition, possibly applied) in the goal, so that its
precondition and postcondition show. -/
private def unfoldSpec (S : Expr) : TacticM Unit := do
  if let some n := S.getAppFn.constName? then
    let n := mkIdent n
    evalTactic (← `(tactic| try dsimp only [$n:ident]))

/-- `wp_start`: begin the proof of `⊢ fnHolds prog ext fn S`. Introduces the arguments `args`,
the return context `c` and the facts `hsym : c.fnSym = fn.sym`, `hrty : c.retTy = …`,
`hargs : ArgsOk fn args`; unfolds `S`; puts the declared types and the entry environment in
normal form, so that lookups in them compute. The goal left is `S.pre args ⊢ wpA …`. -/
elab "wp_start" : tactic => do
  let ns := #[`args, `c, `hsym, `hrty, `hargs].map mkIdent
  evalTactic (← `(tactic| refine Logic.fnHolds_intro fun $ns* => ?_))
  withMainContext do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let wp := ty.appArg!
    unless wp.isAppOfArity ``Logic.wpA 13 do
      throwError "wp_start: the goal is not `⊢ fnHolds prog ext fn S`"
    let args := wp.getAppArgs
    let tysL ← reduce args[9]!
    let some env ← unfoldDefinition? args[10]! | throwError "wp_start: cannot unfold `entryEnv`"
    let env := mkApp env.appFn! (← reduce env.appArg!)
    let g ← g.replaceTargetDefEq
      (mkApp ty.appFn! (mkAppN wp.getAppFn ((args.set! 9 tysL).set! 10 env)))
    -- The return type, as a value.
    let hrty ← getLocalDeclFromUserName `hrty
    let rty ← instantiateMVars hrty.type
    let g ← g.replaceLocalDeclDefEq hrty.fvarId
      (mkApp rty.appFn! (← reduce rty.appArg!))
    replaceMainGoal [g]
    let pre := ty.appFn!.appArg!
    if pre.isAppOfArity ``Logic.FnSpec.pre 3 then
      unfoldSpec (pre.getArg! 1)

/-- The constructor at the head of a continuation, if it is not empty. -/
private def contHead (k : Expr) : TacticM (Option Name) := do
  if k.isAppOfArity ``List.cons 3 then
    return (← whnf (k.getArg! 1)).getAppFn.constName?
  return none

/-- `e` in head normal form if that is a constructor application; a conditional that does not
reduce stays a conditional. -/
private def headNorm (e : Expr) : MetaM Expr := do
  let w ← whnf e
  let lenv ← getEnv
  let isCtor := match w.getAppFn.constName? with
    | some n => lenv.isConstructor n
    | none => false
  if isCtor then pure w else whnfR e

/-- The hypotheses of the proof mode, with their names. -/
private partial def hypList {u prop bi} : ∀ {s}, @Hyps u prop bi s → List (Name × Expr)
  | _, .emp _ => []
  | _, .hyp _ name _ _ ty _ => [(name, ty)]
  | _, .sep _ _ _ _ lhs rhs => hypList lhs ++ hypList rhs

/-- The hypothesis `fieldPt tags b off lo hi tag fld fty v?` for the field `tag.fld` of the
struct the pointer `p` points to: its name and its statement. -/
private def findField (ig : IrisGoal) (p tag fld : Expr) : TacticM (Name × Expr) := do
  unless p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
    throwError "wp_step: the base of the field address is not a pointer:{indentExpr p}"
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.fieldPt then
      let a := ty.getAppArgs
      let n := a.size
      if (← isDefEq a[n - 8]! (p.getArg! 0)) && (← isDefEq a[n - 7]! (p.getArg! 1)) &&
          (← isDefEq a[n - 4]! tag) && (← isDefEq a[n - 3]! fld) then
        return (name, ty)
  throwError "wp_step: no hypothesis `fieldPt` for field {fld} of the struct at{indentExpr p}"

/-- The hypothesis `lift (c99LivePtr p)`: its name. -/
private def findLive (ig : IrisGoal) (p : Expr) : TacticM Name := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99LivePtr 1 then
        if ← isDefEq P.appArg! p then return name
  throwError "wp_step: no hypothesis `lift (c99LivePtr p)` for the pointer{indentExpr p}"

/-- The hypothesis `lift (c99GlobalPointsTo tags sym gty v?)`: its name, type `gty`, and `v?`. -/
private def findGlobal (ig : IrisGoal) (sym : Expr) : TacticM (Name × Expr × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99GlobalPointsTo 4 then
        if ← isDefEq (P.getArg! 1) sym then
          return (name, P.getArg! 2, P.getArg! 3)
  throwError "wp_step: no hypothesis `lift (c99GlobalPointsTo …)` for global{indentExpr sym}"

/-- The hypothesis `lift (c99PointsTo tags b off pty v?)`: its name, type `pty`, and `v?`. -/
private def findPointsTo (ig : IrisGoal) (p : Expr) : TacticM (Name × Expr × Expr) := do
  unless p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
    throwError "wp_step: the address is not a pointer:{indentExpr p}"
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99PointsTo 5 then
        if (← isDefEq (P.getArg! 1) (p.getArg! 0)) && (← isDefEq (P.getArg! 2) (p.getArg! 1)) then
          return (name, P.getArg! 3, P.getArg! 4)
  throwError "wp_step: no hypothesis `lift (c99PointsTo …)` for pointer{indentExpr p}"

/-- The hypothesis `lift (c99ByteSlice b baseOff bs)`: its name, `baseOff`, and `bs`. -/
private def findByteSlice (ig : IrisGoal) (b : Expr) : TacticM (Name × Expr × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99ByteSlice 3 then
        if ← isDefEq (P.getArg! 0) b then
          return (name, P.getArg! 1, P.getArg! 2)
  throwError "wp_step: no hypothesis `lift (c99ByteSlice …)` for block{indentExpr b}"

/-- Search the local context for a lemma `hm : ∀ h, M h → c99WritableBlock b sz h [∧ …]`. -/
private def findWritableBridge (M b : Expr) : TacticM (Option (Name × Bool × Expr)) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.isForall then
      let body1 := dty.bindingBody!
      if body1.isForall then
        let domM := body1.bindingDomain!
        let conc := body1.bindingBody!
        if domM.isApp && (← isDefEq domM.appFn! M) then
          if conc.isAppOfArity ``And 2 then
            let c1 := conc.getArg! 0
            if c1.isAppOfArity ``Logic.Soundness.c99WritableBlock 3 then
              if ← isDefEq (c1.getArg! 0) b then
                return some (decl.userName, true, c1.getArg! 1)
          else if conc.isAppOfArity ``Logic.Soundness.c99WritableBlock 3 then
            if ← isDefEq (conc.getArg! 0) b then
              return some (decl.userName, false, conc.getArg! 1)
  return none

/-- Search the local context for a lemma `hm : ∀ h, M h → c99WritableBlock bDst dsz h ∧ c99ReadableBlock bSrc ssz h`. -/
private def findMemcpyBridge (M bDst bSrc : Expr) : TacticM (Option (Name × Expr × Expr)) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.isForall then
      let body1 := dty.bindingBody!
      if body1.isForall then
        let domM := body1.bindingDomain!
        let conc := body1.bindingBody!
        if domM.isApp && (← isDefEq domM.appFn! M) && conc.isAppOfArity ``And 2 then
          let c1 := conc.getArg! 0
          let c2 := conc.getArg! 1
          if c1.isAppOfArity ``Logic.Soundness.c99WritableBlock 3 &&
              c2.isAppOfArity ``Logic.Soundness.c99ReadableBlock 3 then
            if (← isDefEq (c1.getArg! 0) bDst) && (← isDefEq (c2.getArg! 0) bSrc) then
              return some (decl.userName, c1.getArg! 1, c2.getArg! 1)
  return none

/-- A hypothesis witnessing writability of block `b`: `(tac, isOwned, sz)`. -/
private def findBlockWritable (ig : IrisGoal) (b : Expr) : TacticM (TSyntax `tactic × Bool × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      let h := mkIdent name
      if P.isAppOfArity ``Logic.Soundness.c99BlockOwned 3 then
        if ← isDefEq (P.getArg! 0) b then return (← `(tactic| iexact $h), true, P.getArg! 2)
      if P.isAppOfArity ``Logic.Soundness.c99WritableBlock 2 then
        if ← isDefEq (P.getArg! 0) b then return (← `(tactic| iexact $h), false, P.getArg! 1)
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let M := ty.appArg!
      if let some (hmName, isAnd, sz) ← findWritableBridge M b then
        let h := mkIdent name
        let hm := mkIdent hmName
        let tac ← if isAnd then
          `(tactic| (iapply Logic.lift_mono (fun h hh => ($hm h hh).1); iexact $h))
        else
          `(tactic| (iapply Logic.lift_mono $hm; iexact $h))
        return (tac, false, sz)
  throwError "wp_step: no `c99BlockOwned` or `c99WritableBlock` hypothesis for block{indentExpr b}"

/-- Find `lift (c99IsRoCStr p bs)` for a given string bytes `bs` (returning `(hypName, ptrVal)`). -/
private def findRoCStrByBytes (ig : IrisGoal) (bs : Expr) : TacticM (Option (Name × Expr)) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99IsRoCStr 2 then
        if ← isDefEq (P.getArg! 1) bs then
          return some (name, P.getArg! 0)
  return none

/-- Find `lift (c99IsRoCStr p bs)` for a given pointer `p` (returning `(hypName, bs)`). -/
private def findRoCStrByPtr (ig : IrisGoal) (p : Expr) : TacticM (Name × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99IsRoCStr 2 then
        if ← isDefEq (P.getArg! 0) p then
          return (name, P.getArg! 1)
  throwError "wp_open: no `lift (c99IsRoCStr …)` hypothesis for pointer{indentExpr p}"

/-- A tactic closing `Reads (LiveAt b hi)` from an Iris hypothesis in `ig` for block `b`. -/
private def findBlockLiveTac (ig : IrisGoal) (b : Expr) : TacticM (TSyntax `tactic) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      let h := mkIdent name
      if P.isAppOfArity ``Logic.Soundness.c99BlockOwned 3 then
        if ← isDefEq (P.getArg! 0) b then
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 2)
          return ← `(tactic| (iapply Logic.reads_live_of_owned (sz := $szStx) (by omega); iexact $h))
      if P.isAppOfArity ``Logic.Soundness.c99WritableBlock 2 then
        if ← isDefEq (P.getArg! 0) b then
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          return ← `(tactic| (iapply Logic.reads_live_of_readable (sz := $szStx) (by omega); iapply Logic.lift_writable_readable; iexact $h))
      if P.isAppOfArity ``Logic.Soundness.c99ReadableBlock 2 then
        if ← isDefEq (P.getArg! 0) b then
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          return ← `(tactic| (iapply Logic.reads_live_of_readable (sz := $szStx) (by omega); iexact $h))
      if P.isAppOfArity ``Logic.Soundness.c99SharedBlock 3 then
        if ← isDefEq (P.getArg! 0) b then
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          return ← `(tactic| (iapply Logic.reads_live_of_shared (sz := $szStx) (by omega); iexact $h))
      if P.isAppOfArity ``Logic.Soundness.c99LivePtr 1 then
        let ptr ← whnfR P.appArg!
        if ptr.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
          if ← isDefEq (ptr.getArg! 0) b then
            return ← `(tactic| (iapply Logic.reads_live; iexact $h))
      if P.isAppOfArity ``Logic.Soundness.c99ValidPtr 1 then
        let ptr ← whnfR P.appArg!
        if ptr.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
          if ← isDefEq (ptr.getArg! 0) b then
            return ← `(tactic| (iapply Logic.reads_live_of_valid; iexact $h))
    else if ty.getAppFn.isConstOf ``Iris.BI.BIBase.and then
      let a := ty.getAppArgs
      let lhs ← instantiateMVars a[a.size - 2]!
      if lhs.getAppFn.isConstOf ``Logic.lift then
        let P := lhs.appArg!
        if P.isAppOfArity ``Logic.Soundness.c99LivePtr 1 then
          let ptr ← whnfR P.appArg!
          if ptr.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
            if ← isDefEq (ptr.getArg! 0) b then
              let h := mkIdent name
              return ← `(tactic| (icases $h:ident with ⟨wp_hlive__, -⟩; iapply Logic.reads_live; iexact wp_hlive__))
  throwError "wp_call_ext: no block-liveness hypothesis for block{indentExpr b}"

/-- Extract a clean `Nat` expression `n` from an `Int` expression equal to `(n : Int)`. -/
private partial def pickNatExpr (iv : Expr) : MetaM Expr := do
  let zeroInt := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
  if ← isDefEq iv zeroInt then
    return mkNatLit 0
  if iv.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := (iv.getArg! 1).rawNatLit? then
      return mkNatLit n
  if iv.isAppOfArity ``NatCast.natCast 3 then
    return iv.appArg!
  if iv.isAppOfArity ``HAdd.hAdd 6 then
    let a ← pickNatExpr (iv.getArg! 4)
    let b ← pickNatExpr (iv.getArg! 5)
    return ← mkAppM ``HAdd.hAdd #[a, b]
  let iv' ← whnfR iv
  if iv'.isAppOfArity ``Int.ofNat 1 then
    return iv'.appArg!
  if iv'.isAppOfArity ``NatCast.natCast 3 then
    return iv'.appArg!
  mkAppM ``Int.toNat #[iv]

/-- Choose a clean `Nat` index `rel` such that `off + iv = baseOff + rel`. -/
private def pickRelIndex (off iv baseOff : Expr) : MetaM Expr := do
  let zeroInt := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
  if ← isDefEq off baseOff then
    return ← pickNatExpr iv
  if off.isAppOfArity ``HAdd.hAdd 6 then
    if ← isDefEq (off.getArg! 4) baseOff then
      let a ← pickNatExpr (off.getArg! 5)
      if ← isDefEq iv zeroInt then return a
      let b ← pickNatExpr iv
      return ← mkAppM ``HAdd.hAdd #[a, b]
  if ← isDefEq baseOff zeroInt then
    if ← isDefEq iv zeroInt then
      return ← pickNatExpr off
    let a ← pickNatExpr off
    let b ← pickNatExpr iv
    if ← isDefEq a (mkNatLit 0) then return b
    if ← isDefEq b (mkNatLit 0) then return a
    return ← mkAppM ``HAdd.hAdd #[a, b]
  let sum ← mkAppM ``HAdd.hAdd #[off, iv]
  let diff ← mkAppM ``HSub.hSub #[sum, baseOff]
  mkAppM ``Int.toNat #[diff]

/-- Whether `Q` is a `Logic.scopePost …` application. -/
private def isScopePost (Q : Expr) : MetaM Bool := do
  let Q ← whnfR Q
  return Q.getAppFn.isConstOf ``Logic.scopePost

/-- Whether `Q` is a `Logic.seqPost …` application. -/
private def isSeqPost (Q : Expr) : MetaM Bool := do
  let Q ← whnfR Q
  return Q.getAppFn.isConstOf ``Logic.seqPost

/-- Find `lift (c99BlockOwned b .libcHeap sz)` in `ig`: `(name, sz)`. -/
private def findOwnedHeapBlock (ig : IrisGoal) (b : Expr) : TacticM (Name × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99BlockOwned 3 then
        if ← isDefEq (P.getArg! 0) b then
          return (name, P.getArg! 2)
  throwError "wp_libc: no `lift (c99BlockOwned …)` hypothesis for block{indentExpr b}"

/-- Find `lift (c99SharedBlock b sz w)` in `ig`: `(name, sz, w)`. -/
private def findSharedBlock (ig : IrisGoal) (b : Expr) : TacticM (Name × Expr × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99SharedBlock 3 then
        if ← isDefEq (P.getArg! 0) b then
          return (name, P.getArg! 1, P.getArg! 2)
  throwError "wp_libc: no `lift (c99SharedBlock …)` hypothesis for block{indentExpr b}"

/-- Search the local context for `hm : ∀ h, M h → c99ReadableBlock b sz h` (or inside an `And`). -/
private def findReadableBridge (M b : Expr) : TacticM (Option (Name × Bool × Bool × Expr)) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.isForall then
      let body1 := dty.bindingBody!
      if body1.isForall then
        let domM := body1.bindingDomain!
        let conc := body1.bindingBody!
        if domM.isApp && (← isDefEq domM.appFn! M) then
          if conc.isAppOfArity ``And 2 then
            let c1 := conc.getArg! 0
            let c2 := conc.getArg! 1
            if c1.isAppOfArity ``Logic.Soundness.c99ReadableBlock 3 && (← isDefEq (c1.getArg! 0) b) then
              return some (decl.userName, true, true, c1.getArg! 1)
            if c2.isAppOfArity ``Logic.Soundness.c99ReadableBlock 3 && (← isDefEq (c2.getArg! 0) b) then
              return some (decl.userName, true, false, c2.getArg! 1)
          else if conc.isAppOfArity ``Logic.Soundness.c99ReadableBlock 3 && (← isDefEq (conc.getArg! 0) b) then
            return some (decl.userName, false, false, conc.getArg! 1)
  return none

/-- Find metadata `lift M` witnessing `c99WritableBlock b sz`: `(hypName, M, proofTerm, sz)`. -/
private def findBlockWritableMeta (ig : IrisGoal) (b : Expr) :
    TacticM (Name × Expr × TSyntax `term × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99BlockOwned 3 then
        if ← isDefEq (P.getArg! 0) b then
          let bStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 0)
          let domStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 2)
          return (name, P, ← `(term| Logic.Soundness.c99BlockOwned_writable $bStx $domStx $szStx), P.getArg! 2)
      if P.isAppOfArity ``Logic.Soundness.c99WritableBlock 2 then
        if ← isDefEq (P.getArg! 0) b then
          return (name, P, ← `(term| fun _ h => h), P.getArg! 1)
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let M := ty.appArg!
      if let some (hmName, isAnd, sz) ← findWritableBridge M b then
        let hm := mkIdent hmName
        let pf ← if isAnd then `(term| fun h hh => ($hm h hh).1) else `(term| $hm)
        return (name, M, pf, sz)
  throwError "wp_memset: no `c99BlockOwned`, `c99WritableBlock`, or writable `lift M` for block{indentExpr b}"

/-- Find metadata `lift M` witnessing `c99ReadableBlock b sz`: `(hypName, M, proofTerm, sz)`. -/
private def findBlockReadableMeta (ig : IrisGoal) (b : Expr) :
    TacticM (Name × Expr × TSyntax `term × Expr) := do
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let P := ty.appArg!
      if P.isAppOfArity ``Logic.Soundness.c99SharedBlock 3 then
        if ← isDefEq (P.getArg! 0) b then
          let bStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 0)
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          let wStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 2)
          return (name, P, ← `(term| Logic.Soundness.c99SharedBlock_readable $bStx $szStx $wStx), P.getArg! 1)
      if P.isAppOfArity ``Logic.Soundness.c99BlockOwned 3 then
        if ← isDefEq (P.getArg! 0) b then
          let bStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 0)
          let domStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 2)
          return (name, P, ← `(term| fun h hh => Logic.Soundness.c99Writable_readable $bStx $szStx h
            (Logic.Soundness.c99BlockOwned_writable $bStx $domStx $szStx h hh)), P.getArg! 2)
      if P.isAppOfArity ``Logic.Soundness.c99WritableBlock 2 then
        if ← isDefEq (P.getArg! 0) b then
          let bStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 0)
          let szStx ← Lean.Elab.Term.exprToSyntax (P.getArg! 1)
          return (name, P, ← `(term| Logic.Soundness.c99Writable_readable $bStx $szStx), P.getArg! 1)
      if P.isAppOfArity ``Logic.Soundness.c99ReadableBlock 2 then
        if ← isDefEq (P.getArg! 0) b then
          return (name, P, ← `(term| fun _ h => h), P.getArg! 1)
  for (name, ty) in hypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.lift then
      let M := ty.appArg!
      if let some (hmName, isAnd, isLeft, sz) ← findReadableBridge M b then
        let hm := mkIdent hmName
        let pf ← if !isAnd then `(term| $hm)
          else if isLeft then `(term| fun h hh => ($hm h hh).1)
          else `(term| fun h hh => ($hm h hh).2)
        return (name, M, pf, sz)
      if let some (hmName, isAnd, sz) ← findWritableBridge M b then
        let hm := mkIdent hmName
        let bStx ← Lean.Elab.Term.exprToSyntax b
        let szStx ← Lean.Elab.Term.exprToSyntax sz
        let pf ← if isAnd then
            `(term| fun h hh => Logic.Soundness.c99Writable_readable $bStx $szStx h ($hm h hh).1)
          else
            `(term| fun h hh => Logic.Soundness.c99Writable_readable $bStx $szStx h ($hm h hh))
        return (name, M, pf, sz)
  throwError "wp_strlen: no readable metadata hypothesis for block{indentExpr b}"

/-- Spatial hypotheses of the proof mode, with their names and types. -/
private partial def spatialHypList {u prop bi} : ∀ {s}, @Hyps u prop bi s → List (Name × Expr)
  | _, .emp _ => []
  | _, .hyp _ name _ p ty _ => if (p : Expr).isConstOf ``Bool.false then [(name, ty)] else []
  | _, .sep _ _ _ _ lhs rhs => spatialHypList lhs ++ spatialHypList rhs

/-- Whether `Q` is `Logic.seqPost … (Logic.withEnvFrame …) …`. -/
private def isSeqPostWithEnvFrame (Q : Expr) : MetaM Bool := do
  let Q ← whnfR Q
  unless Q.getAppFn.isConstOf ``Logic.seqPost do return false
  let a := Q.getAppArgs
  if a.size < 2 then return false
  let P ← whnfR a[a.size - 2]!
  return P.getAppFn.isConstOf ``Logic.withEnvFrame

/-- Close `Logic.envFrameExcept mods e0 e1` structurally over `update`, `clearVals`,
`restoreScope`, and existing `envFrameExcept` hypotheses in the local context. -/
private partial def solveFrameExcept : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Logic.envFrameExcept 3 do
    throwError "wp_frame_except: goal is not `envFrameExcept`:{indentExpr ty}"
  let e0 := ty.getArg! 1
  let e1 ← whnfR (ty.getArg! 2)
  if ← withTransparency .reducible (isDefEq e0 e1) then
    evalTactic (← `(tactic| exact Logic.envFrameExcept_refl))
    return
  if e1.isAppOfArity ``Logic.Interface.AbsEnv.update 3 then
    evalTactic (← `(tactic| refine Logic.envFrameExcept_update ?_ rfl))
    solveFrameExcept
    return
  if e1.isAppOfArity ``Logic.Interface.AbsEnv.clearVals 2 then
    evalTactic (← `(tactic| refine Logic.envFrameExcept_clearVals ?_ rfl))
    solveFrameExcept
    return
  if e1.isAppOfArity ``Logic.Interface.AbsEnv.restoreScope 3 then
    evalTactic (← `(tactic| refine Logic.envFrameExcept_restoreScope ?_ ?_))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solveFrameExcept
      setGoals [g2]; solveFrameExcept
      setGoals []
    | _ => throwError "wp_frame_except: unexpected subgoals"
    return
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.isAppOfArity ``Logic.envFrameExcept 3 then
      if ← withTransparency .reducible (isDefEq (dty.getArg! 2) e1) then
        let h := mkIdent decl.userName
        if ← withTransparency .reducible (isDefEq (dty.getArg! 1) e0) then
          evalTactic (← `(tactic| exact Logic.envFrameExcept_mono $h rfl))
          return
        else
          try
            evalTactic (← `(tactic|
              refine Logic.envFrameExcept_trans ?_ (Logic.envFrameExcept_mono $h rfl)))
            solveFrameExcept
            return
          catch _ => pure ()
  throwError "wp_frame_except: could not prove{indentExpr ty}"

/-- `wp_frame_except`: close an `envFrameExcept mods e0 e1` goal structurally. -/
elab "wp_frame_except" : tactic => solveFrameExcept

/-- Unpack an accumulated early-return frame wand `F -∗ R` into individual spatial hypotheses
(discarding `emp` pieces). -/
private partial def unpackRetFrame : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some ig := parseIrisGoal? ty | return
  let goal := (ig.goal : Expr).consumeMData
  unless goal.getAppFn.isConstOf ``Iris.BI.BIBase.wand do return
  let a := goal.getAppArgs
  let f := a[a.size - 2]!
  if f.getAppFn.isConstOf ``Iris.BI.BIBase.emp then
    evalTactic (← `(tactic| iintro _))
  else if f.getAppFn.isConstOf ``Iris.BI.BIBase.sep then
    evalTactic (← `(tactic| iapply Logic.sep_wand_curry))
    unpackRetFrame
    unpackRetFrame
  else
    let nm ← mkFreshUserName `wp_rf
    let id := mkIdent nm
    evalTactic (← `(tactic| iintro $id:ident))

/-- Find `stackFuel n` in `ig`: prefers `n = 1`, else returns `(name, n)` for any numeral `n ≥ 2`. -/
private def findStackFuel (ig : IrisGoal) : TacticM (Option (Name × Nat)) := do
  let mut larger : Option (Name × Nat) := none
  for (name, ty) in spatialHypList ig.hyps do
    let ty ← instantiateMVars ty
    if ty.getAppFn.isConstOf ``Logic.stackFuel then
      let arg ← whnf ty.appArg!
      if ← isDefEq arg (mkNatLit 1) then
        return some (name, 1)
      if let some n := arg.rawNatLit? then
        if n ≥ 2 && larger.isNone then
          larger := some (name, n)
  return larger

/-- Flatten a separating conjunction into `(pureConjuncts, spatialConjuncts)`, returning `none` if
an existential or disjunction appears at the top level. -/
private partial def flattenSep (e : Expr) : MetaM (Option (List Expr × List Expr)) := do
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Iris.BI.BIBase.sep then
    let a := e.getAppArgs
    let some (p1, s1) ← flattenSep a[a.size - 2]! | return none
    let some (p2, s2) ← flattenSep a[a.size - 1]! | return none
    return some (p1 ++ p2, s1 ++ s2)
  if e.getAppFn.isConstOf ``Iris.BI.BIBase.pure then
    return some ([e], [])
  if e.getAppFn.isConstOf ``Iris.BI.BIBase.emp then
    return some ([], [])
  if e.getAppFn.isConstOf ``Iris.BI.BIBase.sExists ||
      e.getAppFn.isConstOf ``Iris.BI.BIBase.or then
    return none
  return some ([], [e])

/-- `wp_post`: discharge pure conjuncts (`⌜P⌝ ∗ Q` / `⌜P⌝`) and frame matching spatial hypotheses. -/
macro "wp_post" : tactic => `(tactic| (
  try iframe
  repeat (isplitr; · (ipureintro; first | rfl | assumption | omega |
    ((repeat apply And.intro) <;> first | rfl | assumption | omega | (simp [*]; try omega))))
  try iframe
  try (ipureintro; first | rfl | assumption | omega |
    ((repeat apply And.intro) <;> first | rfl | assumption | omega | (simp [*]; try omega)))))

/-- `wp_next IH`: invoke the loop induction hypothesis `IH` of `wp_while`, proving `envFrameExcept`
automatically and leaving only the next-iteration invariant `I env'`. -/
elab "wp_next " ih:ident : tactic => withMainContext do
  evalTactic (← `(tactic| iapply $ih:ident $$ %_ %(by wp_frame_except)))

/-- Split `xs ++ ys` (`HAppend.hAppend` or `List.append`) into `(xs, ys)`. -/
private def splitAppendExpr (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAppend.hAppend 6 then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``List.append 3 then some (e.getArg! 1, e.getArg! 2)
  else none

/-- Try finding `lift (c99PointsTo tags b off pty v?)` for pointer `p`. -/
private def tryFindPointsTo (ig : IrisGoal) (p : Expr) : TacticM (Option (Name × Expr × Expr)) := do
  try return some (← findPointsTo ig p)
  catch _ => return none

/-- Search local context for `hg : g ∈ prog.globals` matching `sym` and optional
`he : evalPureConstBytes prog.tags g = some ubs`. -/
private def findRoGlobalHyp (prog sym : Expr) :
    TacticM (Option (Expr × Expr × Option (Expr × Expr))) := do
  let lctx ← getLCtx
  let progGlobals ← mkAppM ``Core.Program.globals #[prog]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.isAppOfArity ``Membership.mem 5 then
      let elem := dty.getArg! 4
      let coll := dty.getArg! 3
      if ← isDefEq coll progGlobals then
        let gSym ← reduce (← mkAppM ``Core.GlobalDef.sym #[elem])
        if ← isDefEq gSym sym then
          let mut foundEval : Option (Expr × Expr) := none
          for d2 in lctx do
            if d2.isImplementationDetail then continue
            let d2ty ← instantiateMVars d2.type
            if d2ty.isAppOfArity ``Eq 3 then
              let lhs := d2ty.getArg! 1
              let rhs := d2ty.getArg! 2
              if lhs.isAppOfArity ``Logic.Soundness.evalPureConstBytes 2 then
                if ← isDefEq (lhs.getArg! 1) elem then
                  let rhs' ← whnfR rhs
                  if rhs'.isAppOfArity ``Option.some 2 then
                    foundEval := some (d2.toExpr, rhs'.appArg!)
                    break
          return some (decl.toExpr, elem, foundEval)
  return none

/-- Evaluate `t` and, if it simplifies to `some value`, assert `h : t = some value` in the goal
and return `(value, h)`. -/
private def tryEvalAssert (h : Name) (t : Expr) : TacticM (Option (Expr × Name)) := withMainContext do
  let (ctx, simprocs, disch) ← mkEvalSimpCtx
  let (res, _) ← disch.with fun discharge? =>
    Lean.Meta.simp t ctx simprocs discharge?
  let e ← whnfR res.expr
  if e.isAppOfArity ``Option.some 2 then
    let pf ← res.getProof
    let g ← getMainGoal
    let g ← g.assert h (← mkEq t res.expr) pf
    let (_, g) ← g.intro1P
    replaceMainGoal [g]
    return some (e.appArg!, h)
  return none

/-- Compute the abstract value of an expression `e` (supporting byte `ptrAdd`, pointer `cast`s /
`CURL_UNCONST`, `.strLit`, and pointer `==`/`!=`), asserting pure evaluation lemmas as local
hypotheses and returning `(value, evalA_tactic, asserted_hyp_names)`. -/
private partial def evalArgExpr (ig : IrisGoal) (env e : Expr) (tag : String) :
    TacticM (Expr × TSyntax `tactic × List Name) := do
  let hName := Name.mkSimple s!"wp_a_{tag}"
  if let some (v, nm) ← tryEvalAssert hName (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, e]) then
    let hi := mkIdent nm
    return (v, ← `(tactic| iapply Logic.evalA_pure $hi), [nm])
  let e' ← whnf e
  if e'.isAppOfArity ``Core.Expr.strLit 1 then
    let bs := e'.getArg! 0
    if let some (hroNm, ptrV) ← findRoCStrByBytes ig bs then
      let hro := mkIdent hroNm
      return (ptrV, ← `(tactic| (iapply Logic.evalA_strLit; iexact $hro)), [])
    throwError "wp_call: string literal not introduced in context:{indentExpr bs}"
  if e'.isAppOfArity ``Core.Expr.cast 2 then
    let target := e'.getArg! 0
    let inner0 ← whnf (e'.getArg! 1)
    if inner0.isAppOfArity ``Core.Expr.cast 2 then
      let midTy ← whnf (inner0.getArg! 0)
      if midTy.isAppOfArity ``Core.CTy.int 1 then
        let is64 ← isDefEq (mkApp (mkConst ``Core.IntKind.bits) (midTy.getArg! 0)) (mkNatLit 64)
        let targetUnqual ← whnf (mkApp (mkConst ``Core.CTy.unqual) target)
        if is64 && targetUnqual.isAppOfArity ``Core.CTy.ptr 1 then
          let (v0, tac0, nms) ← evalArgExpr ig env (inner0.getArg! 1) (tag ++ "u")
          let v0' ← whnfR v0
          if v0'.isConstOf ``Logic.Interface.AbsVal.null then
            return (v0', ← `(tactic| (iapply Logic.evalA_unconst_null rfl rfl; $tac0:tactic)), nms)
          if v0'.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
            let liveTac ← findBlockLiveTac ig (v0'.getArg! 0)
            return (v0', ← `(tactic|
              (iapply Logic.evalA_unconst_ptr rfl rfl; isplit; $tac0:tactic; $liveTac:tactic)), nms)
    let (v0, tac0, nms) ← evalArgExpr ig env (e'.getArg! 1) (tag ++ "c")
    let hCast := Name.mkSimple s!"wp_ac_{tag}"
    let some (v, nm) ← tryEvalAssert hCast (← mkAppM ``Logic.Interface.PureEval.evalCast #[target, v0])
      | throwError "wp_call_ext: cast of argument did not evaluate:{indentExpr e}"
    let hi := mkIdent nm
    return (v, ← `(tactic| (iapply Logic.evalA_cast rfl $hi; $tac0:tactic)), nm :: nms)
  if e'.isAppOfArity ``Core.Expr.ptrAdd 3 then
    let (p, tacB, nmsB) ← evalArgExpr ig env (e'.getArg! 0) (tag ++ "b")
    let p ← whnfR p
    unless p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
      throwError "wp_call_ext: base of `ptrAdd` is not a pointer:{indentExpr p}"
    let (idxV, tacI, nmsI) ← evalArgExpr ig env (e'.getArg! 2) (tag ++ "i")
    let idxV ← whnfR idxV
    unless idxV.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
      throwError "wp_call_ext: index of `ptrAdd` is not an integer:{indentExpr idxV}"
    let liveTac ← findBlockLiveTac ig (p.getArg! 0)
    let sum ← mkAppM ``HAdd.hAdd #[p.getArg! 1, idxV.getArg! 1]
    let res := mkAppN p.getAppFn #[p.getArg! 0, sum, p.getArg! 2, p.getArg! 3]
    let bStx ← Lean.Elab.Term.exprToSyntax (p.getArg! 0)
    let offStx ← Lean.Elab.Term.exprToSyntax (p.getArg! 1)
    let ivStx ← Lean.Elab.Term.exprToSyntax (idxV.getArg! 1)
    let loStx ← Lean.Elab.Term.exprToSyntax (p.getArg! 2)
    let hiStx ← Lean.Elab.Term.exprToSyntax (p.getArg! 3)
    return (res, ← `(tactic|
      (iapply Logic.evalA_ptrAdd_byte_ty (b := $bStx) (off := $offStx) (iv := $ivStx) (lo := $loStx) (hi := $hiStx)
        (by first | exact Or.inl rfl | exact Or.inr rfl)
        (by omega) (by omega) (by omega) (by omega);
       isplit; (isplit; $tacB:tactic; $tacI:tactic); $liveTac:tactic)), nmsB ++ nmsI)
  if e'.isAppOfArity ``Core.Expr.binary 4 then
    let op ← whnf (e'.getArg! 0)
    let isEq := op.isConstOf ``Core.BinOp.eq
    let isNe := op.isConstOf ``Core.BinOp.ne
    if isEq || isNe then
      let (v1, tac1, nms1) ← evalArgExpr ig env (e'.getArg! 1) (tag ++ "l")
      let (v2, tac2, nms2) ← evalArgExpr ig env (e'.getArg! 2) (tag ++ "r")
      let v1 ← whnfR v1
      let v2 ← whnfR v2
      let i32 := mkConst ``Core.IntKind.i32
      let zeroI := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
      let oneI := mkApp (mkConst ``Int.ofNat) (mkNatLit 1)
      if v1.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 && v2.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
        let live1 ← findBlockLiveTac ig (v1.getArg! 0)
        let live2 ← findBlockLiveTac ig (v2.getArg! 0)
        let bEq ← mkEq (v1.getArg! 0) (v2.getArg! 0)
        let oEq ← mkEq (v1.getArg! 1) (v2.getArg! 1)
        let both := mkApp2 (mkConst ``And) bEq oEq
        let condProp := if isEq then both else mkApp (mkConst ``Not) both
        let iteVal ← mkAppM ``ite #[condProp, oneI, zeroI]
        let res := mkApp2 (mkConst ``Logic.Interface.AbsVal.int) i32 iteVal
        let rule := mkIdent (if isEq then ``Logic.evalA_ptr_eq_ptr else ``Logic.evalA_ptr_ne_ptr)
        let b1Stx ← Lean.Elab.Term.exprToSyntax (v1.getArg! 0)
        let o1Stx ← Lean.Elab.Term.exprToSyntax (v1.getArg! 1)
        let lo1Stx ← Lean.Elab.Term.exprToSyntax (v1.getArg! 2)
        let hi1Stx ← Lean.Elab.Term.exprToSyntax (v1.getArg! 3)
        let b2Stx ← Lean.Elab.Term.exprToSyntax (v2.getArg! 0)
        let o2Stx ← Lean.Elab.Term.exprToSyntax (v2.getArg! 1)
        let lo2Stx ← Lean.Elab.Term.exprToSyntax (v2.getArg! 2)
        let hi2Stx ← Lean.Elab.Term.exprToSyntax (v2.getArg! 3)
        return (res, ← `(tactic|
          (iapply $rule:ident (b1 := $b1Stx) (o1 := $o1Stx) (lo1 := $lo1Stx) (hi1 := $hi1Stx)
             (b2 := $b2Stx) (o2 := $o2Stx) (lo2 := $lo2Stx) (hi2 := $hi2Stx)
             (by omega) (by omega);
           isplit; (isplit; (isplit; $tac1:tactic; $tac2:tactic); $live1:tactic); $live2:tactic)),
          nms1 ++ nms2)
      if v1.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 && v2.isConstOf ``Logic.Interface.AbsVal.null then
        let live1 ← findBlockLiveTac ig (v1.getArg! 0)
        let res := mkApp2 (mkConst ``Logic.Interface.AbsVal.int) i32 (if isEq then zeroI else oneI)
        let rule := mkIdent (if isEq then ``Logic.evalA_ptr_eq_null else ``Logic.evalA_ptr_ne_null)
        return (res, ← `(tactic|
          (iapply $rule:ident; isplit; (isplit; $tac1:tactic; $tac2:tactic); $live1:tactic)),
          nms1 ++ nms2)
      if v1.isConstOf ``Logic.Interface.AbsVal.null && v2.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
        let live2 ← findBlockLiveTac ig (v2.getArg! 0)
        let res := mkApp2 (mkConst ``Logic.Interface.AbsVal.int) i32 (if isEq then zeroI else oneI)
        let rule := mkIdent (if isEq then ``Logic.evalA_null_eq_ptr else ``Logic.evalA_null_ne_ptr)
        return (res, ← `(tactic|
          (iapply $rule:ident; isplit; (isplit; $tac1:tactic; $tac2:tactic); $live2:tactic)),
          nms1 ++ nms2)
      if v1.isConstOf ``Logic.Interface.AbsVal.null && v2.isConstOf ``Logic.Interface.AbsVal.null then
        let res := mkApp2 (mkConst ``Logic.Interface.AbsVal.int) i32 (if isEq then oneI else zeroI)
        let rule := mkIdent (if isEq then ``Logic.evalA_null_eq_null else ``Logic.evalA_null_ne_null)
        return (res, ← `(tactic|
          (iapply $rule:ident; isplit; $tac1:tactic; $tac2:tactic)), nms1 ++ nms2)
  throwError "wp_call_ext: argument did not evaluate:{indentExpr e}"

/-- One step of symbolic execution.
* `auto = true`: leaves undecided `while` loops alone (needs an invariant).
* `straight = true`: also leaves undecided `if` branches alone (stops at join/cut points). -/
private def stepCore (auto : Bool) (straight : Bool := false) : TacticM Unit := withMainContext do
  let (g, ig, f, args) ← getWpA
  let s ← headNorm args[7]!
  let k ← headNorm args[8]!
  let c := args[6]!
  let tysL := args[9]!
  let env := args[10]!
  let Q := args[12]!
  setWpA g ig f ((args.set! 7 s).set! 8 k)
  let evalExpr (e : Expr) : TacticM Expr := do
    expectSome "the expression"
      (← evalTo `wp_he (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, e]))
  let truthy (v : Expr) : TacticM Expr := do
    expectSome "the condition"
      (← evalTo `wp_ht (← mkAppM ``Logic.Interface.PureEval.isTruthy #[v]))
  let kHead ← contHead k
  let he := mkIdent `wp_he
  let hc := mkIdent `wp_hc
  let ht := mkIdent `wp_ht
  match s.getAppFn.constName?, kHead with
  | some ``Core.Stmt.seq, _ => evalTactic (← `(tactic| (iapply Logic.wpA_seq; iintro !>)))
  | some ``Core.Stmt.labelStmt, _ => evalTactic (← `(tactic| (iapply Logic.wpA_label; iintro !>)))
  | some ``Core.Stmt.scope, _ =>
    evalTactic (← `(tactic| (iapply Logic.wpA_scope rfl; iintro !> %wp_K)))
    withMainContext do
      let (g2, ig2, f2, args2) ← getWpA
      let tysL2 ← reduce args2[9]!
      let env2 := args2[10]!
      let env2 ← if env2.isAppOfArity ``Logic.Interface.AbsEnv.clearVals 2 then
          pure (mkApp env2.appFn! (← reduce env2.appArg!))
        else pure env2
      setWpA g2 ig2 f2 ((args2.set! 9 tysL2).set! 10 env2)
  | some ``Core.Stmt.skip, some ``Semantics.ContItem.stmt =>
    evalTactic (← `(tactic| (iapply Logic.wpA_skip_stmt; iintro !>)))
  | some ``Core.Stmt.skip, some ``Semantics.ContItem.loop =>
    evalTactic (← `(tactic| (iapply Logic.wpA_skip_loop; iintro !>)))
  | some ``Core.Stmt.skip, some ``Semantics.ContItem.switchBreak =>
    evalTactic (← `(tactic| (iapply Logic.wpA_skip_switch; iintro !>)))
  | some ``Core.Stmt.breakStmt, some ``Semantics.ContItem.stmt =>
    evalTactic (← `(tactic| iapply Logic.wpA_break_stmt))
  | some ``Core.Stmt.breakStmt, some ``Semantics.ContItem.loop =>
    evalTactic (← `(tactic| (iapply Logic.wpA_break_loop; iintro !>)))
  | some ``Core.Stmt.breakStmt, some ``Semantics.ContItem.switchBreak =>
    evalTactic (← `(tactic| (iapply Logic.wpA_break_switch; iintro !>)))
  | some ``Core.Stmt.breakStmt, none =>
    unless k.isAppOfArity ``List.nil 1 && (← isScopePost Q) do
      throwError "wp_step: no rule applies to `breakStmt` here"
    evalTactic (← `(tactic| iapply Logic.wpA_scope_break))
  | some ``Core.Stmt.continueStmt, some ``Semantics.ContItem.stmt =>
    evalTactic (← `(tactic| iapply Logic.wpA_continue_stmt))
  | some ``Core.Stmt.continueStmt, some ``Semantics.ContItem.switchBreak =>
    evalTactic (← `(tactic| iapply Logic.wpA_continue_switch))
  | some ``Core.Stmt.continueStmt, some ``Semantics.ContItem.loop =>
    evalTactic (← `(tactic| (iapply Logic.wpA_continue_loop; iintro !>)))
  | some ``Core.Stmt.continueStmt, none =>
    unless k.isAppOfArity ``List.nil 1 && (← isScopePost Q) do
      throwError "wp_step: no rule applies to `continueStmt` here"
    evalTactic (← `(tactic| iapply Logic.wpA_scope_continue))
  | some ``Core.Stmt.setLocal, _ =>
    let rhs ← whnf (s.getArg! 1)
    if rhs.isAppOfArity ``Core.Expr.strLit 1 then
      let bsStx ← Lean.Elab.Term.exprToSyntax (rhs.getArg! 0)
      let bNm := mkIdent (← mkFreshUserName `bStr)
      let hroNm := mkIdent (← mkFreshUserName `Hro)
      evalTactic (← `(tactic|
        (iapply Logic.wpA_setLocal_strLit $bsStx (by first | assumption | decide)
          (by intro _; simp [Logic.Interface.castLocal, List.lookup_cons, c_vc]);
         iintro %$bNm $hroNm:ident !>)))
    else if let some (v, nm) ← tryEvalAssert `wp_he
        (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 1]) then
      let heNm := mkIdent nm
      discard <| expectSome "the cast to the type of the local"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
      evalTactic (← `(tactic| iapply Logic.wpA_setLocal_pure rfl $heNm $hc))
      evalTactic (← `(tactic| (iintro !>; clear $heNm $hc)))
    else
      let (v, evalTac, auxNms) ← evalArgExpr ig env (s.getArg! 1) "sl"
      discard <| expectSome "the cast to the type of the local"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
      let allClear := (hc :: auxNms.map mkIdent).toArray
      evalTactic (← `(tactic|
        (iapply Logic.wpA_setLocal (fun _ _ h => by cases h) $hc;
         isplit; $evalTac:tactic; iintro !>; try clear $allClear*)))
  | some ``Core.Stmt.ifElse, _ =>
    if let some (v, nm) ← tryEvalAssert `wp_he
        (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 0]) then
      let heNm := mkIdent nm
      let b ← truthy v
      if straight && !(b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
        throwError "wp_straight: the branch condition is not decided"
      evalTactic (← `(tactic| (iapply Logic.wpA_if_pure $heNm $ht; iintro !>; clear $heNm $ht)))
    else
      let (v, evalTac, auxNms) ← evalArgExpr ig env (s.getArg! 0) "if"
      let b ← truthy v
      if straight && !(b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
        throwError "wp_straight: the branch condition is not decided"
      let allClear := (ht :: auxNms.map mkIdent).toArray
      evalTactic (← `(tactic|
        (iapply Logic.wpA_if $ht; isplit; $evalTac:tactic; iintro !>; try clear $allClear*)))
  | some ``Core.Stmt.whileLoop, _ =>
    let noopPat := mkApp2 (mkConst ``Core.Stmt.whileLoop)
      (mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1)))
      (mkApp3 (mkConst ``Core.Stmt.ifElse)
        (mkApp3 (mkConst ``Core.Expr.unary) (mkConst ``Core.UnOp.logNot)
          (mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
          (mkApp (mkConst ``Core.CTy.int) (mkConst ``Core.IntKind.i32)))
        (mkConst ``Core.Stmt.breakStmt) (mkConst ``Core.Stmt.skip))
    if ← withTransparency .reducible (isDefEq s noopPat) then
      evalTactic (← `(tactic| iapply Logic.wpA_noop_do_while))
    else
      let condE ← whnf (s.getArg! 0)
      let bodyE ← whnf (s.getArg! 1)
      let breakZeroPat := mkApp3 (mkConst ``Core.Stmt.ifElse)
        (mkApp3 (mkConst ``Core.Expr.unary) (mkConst ``Core.UnOp.logNot)
          (mkApp2 (mkConst ``Core.Expr.intLit) (mkConst ``Core.IntKind.i32) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
          (mkApp (mkConst ``Core.CTy.int) (mkConst ``Core.IntKind.i32)))
        (mkConst ``Core.Stmt.breakStmt) (mkConst ``Core.Stmt.skip)
      let isDoWhileZero ←
        if bodyE.isAppOfArity ``Core.Stmt.seq 2 then
          withTransparency .reducible (isDefEq (bodyE.getArg! 1) breakZeroPat)
        else
          withTransparency .reducible (isDefEq bodyE breakZeroPat)
      let b ← truthy (← evalExpr condE)
      let stopAuto := match b.isConstOf ``Bool.true, b.isConstOf ``Bool.false with
        | true, _ => condE.isAppOfArity ``Core.Expr.intLit 2 && !isDoWhileZero
        | false, true => false
        | false, false => true
      if auto && stopAuto then
        throwError "wp_run: the loop condition is not decided; the loop needs an invariant"
      evalTactic (← `(tactic| iapply Logic.wpA_while_pure $he $ht))
      evalTactic (← `(tactic| (iintro !>; clear $he $ht)))
  | some ``Core.Stmt.load, _ =>
    let prog := args[3]!
    let addr ← whnf (s.getArg! 1)
    let tyUnqual ← whnf (mkApp (mkConst ``Core.CTy.unqual) (s.getArg! 2))
    let byteKind? : Option Bool :=
      if tyUnqual.isAppOfArity ``Core.CTy.int 1 then
        let ik := tyUnqual.getArg! 0
        if ik.isConstOf ``Core.IntKind.i8 then some true
        else if ik.isConstOf ``Core.IntKind.u8 then some false
        else none
      else none
    let loadFromByteSlice (isI8 : Bool) (addrExpr : Expr) : TacticM Unit := do
      let (p, addrTac, auxNms) ← evalArgExpr ig env addrExpr "ld"
      let p ← whnfR p
      unless p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
        throwError "wp_step: byte-slice load address is not a pointer:{indentExpr p}"
      let b := p.getArg! 0
      let off := p.getArg! 1
      let (hbsNm, baseOff, fullBs) ← findByteSlice ig b
      let liveTac ← findBlockLiveTac ig b
      let zeroInt := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
      let relExpr ← pickRelIndex off zeroInt baseOff
      let lookupExpr ← mkAppM ``GetElem?.getElem? #[fullBs, relExpr]
      let some (optByte, nmBy) ← tryEvalAssert `wp_hby lookupExpr
        | throwError "wp_step: byte slice lookup did not evaluate:{indentExpr lookupExpr}"
      let optByte ← whnfR optByte
      unless optByte.isAppOfArity ``Option.some 2 do
        throwError "wp_step: byte slice element is uninitialized:{indentExpr optByte}"
      let byteExpr := optByte.appArg!
      let loadedVal ← if isI8 then
          let i8v ← mkAppM ``Logic.Interface.u8ToI8 #[byteExpr]
          pure (mkApp2 (mkConst ``Logic.Interface.AbsVal.int) (mkConst ``Core.IntKind.i8) i8v)
        else
          let u8n ← mkAppM ``UInt8.toNat #[byteExpr]
          let u8i ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some u8n]
          pure (mkApp2 (mkConst ``Logic.Interface.AbsVal.int) (mkConst ``Core.IntKind.u8) u8i)
      discard <| expectSome "the cast to the type of the local"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, loadedVal]))
      let hbs := mkIdent hbsNm
      let hby := mkIdent nmBy
      let bStx ← Lean.Elab.Term.exprToSyntax b
      let offStx ← Lean.Elab.Term.exprToSyntax off
      let loStx ← Lean.Elab.Term.exprToSyntax (p.getArg! 2)
      let hiStx ← Lean.Elab.Term.exprToSyntax (p.getArg! 3)
      let baseOffStx ← Lean.Elab.Term.exprToSyntax baseOff
      let fullBsStx ← Lean.Elab.Term.exprToSyntax fullBs
      let relStx ← Lean.Elab.Term.exprToSyntax relExpr
      let rule := mkIdent (if isI8 then ``Logic.wpA_load_i8_slice_eq else ``Logic.wpA_load_u8_slice_eq)
      let allClear := (hc :: hby :: auxNms.map mkIdent).toArray
      evalTactic (← `(tactic|
        (iapply $rule:ident (b := $bStx) (baseOff := $baseOffStx) (off := $offStx)
          (rel := $relStx) (lo := $loStx) (hi := $hiStx) (fullBs := $fullBsStx)
          rfl (by omega) (by omega) (by omega) (by omega) $hby $hc;
         isplit; (isplit; (isplit; $addrTac:tactic; $liveTac:tactic); iexact $hbs:ident);
         iintro !>; try clear $allClear*)))
    if addr.isAppOfArity ``Core.Expr.fieldAddr 3 then
      let p ← whnfR (← evalExpr (addr.getArg! 0))
      let (hp, fp) ← findField ig p (addr.getArg! 1) (addr.getArg! 2)
      let some v := (← whnf fp.appArg!).getAppArgs[1]?
        | throwError "wp_step: the field `{hp}` is not initialised"
      let hl ← findLive ig p
      discard <| expectSome "the cast to the type of the local"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
      let hp := mkIdent hp
      let hl := mkIdent hl
      let fty ← Lean.Elab.Term.exprToSyntax fp.appFn!.appArg!
      let ty ← Lean.Elab.Term.exprToSyntax (s.getArg! 2)
      evalTactic (← `(tactic|
        (iapply Logic.wpA_load_field (ty := $ty) (fty := $fty) $he rfl $hc; isplit; isplit)))
      evalTactic (← `(tactic| (iexact $hl; iexact $hp; iintro !>; clear $he $hc)))
    else if addr.isAppOfArity ``Core.Expr.addrOfGlobal 2 then
      let (hgp, gty, vOpt) ← findGlobal ig (addr.getArg! 0)
      let some v := (← whnfR vOpt).getAppArgs[1]?
        | throwError "wp_step: the global `{hgp}` is not initialised"
      discard <| expectSome "the cast to the type of the local"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
      let hgp := mkIdent hgp
      let gty ← Lean.Elab.Term.exprToSyntax gty
      let ty ← Lean.Elab.Term.exprToSyntax (s.getArg! 2)
      evalTactic (← `(tactic|
        (iapply Logic.wpA_load_global (ty := $ty) (gty := $gty) rfl $hc; isplit; iexact $hgp; iintro !>; clear $hc)))
    else if addr.isAppOfArity ``Core.Expr.ptrAdd 3 && byteKind?.isSome then
      let isI8 := byteKind?.get!
      let base ← whnf (addr.getArg! 0)
      if base.isAppOfArity ``Core.Expr.addrOfGlobal 2 then
        let sym := base.getArg! 0
        let some (hgExpr, gExpr, evalOpt) ← findRoGlobalHyp prog sym
          | throwError "wp_step: no `g ∈ prog.globals` hypothesis for read-only global{indentExpr sym}"
        let idxV ← whnfR (← expectSome "the global index"
          (← evalTo `wp_hi (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, addr.getArg! 2])))
        unless idxV.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
          throwError "wp_step: index of global array is not an integer:{indentExpr idxV}"
        let iExpr ← pickNatExpr (idxV.getArg! 1)
        let (ubsExpr, heTerm) ← match evalOpt with
          | some (heExpr, ubs) => pure (ubs, ← Lean.Elab.Term.exprToSyntax heExpr)
          | none =>
            let evalE ← mkAppM ``Logic.Soundness.evalPureConstBytes #[← mkAppM ``Core.Program.tags #[prog], gExpr]
            let r ← whnfR (← reduce evalE)
            unless r.isAppOfArity ``Option.some 2 do
              throwError "wp_step: `evalPureConstBytes` did not reduce to `some` for{indentExpr gExpr}"
            pure (r.appArg!, ← `(term| rfl))
        let zeroU8 := mkApp (mkConst ``UInt8.ofNat) (mkNatLit 0)
        let byteExpr ← mkAppM ``List.getD #[ubsExpr, iExpr, zeroU8]
        let loadedVal ← if isI8 then
            let i8v ← mkAppM ``Logic.Interface.u8ToI8 #[byteExpr]
            pure (mkApp2 (mkConst ``Logic.Interface.AbsVal.int) (mkConst ``Core.IntKind.i8) i8v)
          else
            let u8n ← mkAppM ``UInt8.toNat #[byteExpr]
            let u8i ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some u8n]
            pure (mkApp2 (mkConst ``Logic.Interface.AbsVal.int) (mkConst ``Core.IntKind.u8) u8i)
        discard <| expectSome "the cast to the type of the local"
          (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, loadedVal]))
        let hgStx ← Lean.Elab.Term.exprToSyntax hgExpr
        let symStx ← Lean.Elab.Term.exprToSyntax sym
        let hi := mkIdent `wp_hi
        let iStx ← Lean.Elab.Term.exprToSyntax iExpr
        let rule := mkIdent (if isI8 then ``Logic.wpA_load_ro_global_i8 else ``Logic.wpA_load_ro_global_u8)
        evalTactic (← `(tactic|
          (iapply $rule:ident (sym := $symStx) (i := $iStx) ($hgStx) rfl rfl rfl ($heTerm)
            (by first | exact Or.inl rfl | exact Or.inr rfl) rfl $hi (by omega)
            (by first | omega | (simp [*]; try omega) | decide) $hc;
           iintro !>; clear $hi $hc)))
      else
        loadFromByteSlice isI8 addr
    else
      let p ← whnfR (← evalExpr addr)
      match ← tryFindPointsTo ig p with
      | some (hp, pty, vOpt) =>
        let some v := (← whnfR vOpt).getAppArgs[1]?
          | throwError "wp_step: the slot `{hp}` is not initialised"
        let hl ← findLive ig p
        discard <| expectSome "the cast to the type of the local"
          (← evalTo `wp_hc (← mkAppM ``Logic.Interface.castLocal #[tysL, s.getArg! 0, v]))
        let hp := mkIdent hp
        let hl := mkIdent hl
        let pty ← Lean.Elab.Term.exprToSyntax pty
        let ty ← Lean.Elab.Term.exprToSyntax (s.getArg! 2)
        evalTactic (← `(tactic|
          (iapply Logic.wpA_load_ptr (ty := $ty) (pty := $pty) $he rfl (by omega)
            (by dsimp [Core.CTy.unqual, Core.sizeofTy, Core.IntKind.bytes, Core.IntKind.bits]; omega) $hc;
           isplit; isplit; iexact $hl; iexact $hp; iintro !>; clear $he $hc)))
      | none =>
        match byteKind? with
        | some isI8 =>
          evalTactic (← `(tactic| clear $he))
          loadFromByteSlice isI8 addr
        | none =>
          throwError "wp_step: no hypothesis `lift (c99PointsTo …)` for pointer{indentExpr p}"
  | some ``Core.Stmt.store, _ =>
    let addr ← whnf (s.getArg! 0)
    if addr.isAppOfArity ``Core.Expr.fieldAddr 3 then
      let p ← whnfR (← evalExpr (addr.getArg! 0))
      let (hp, fp) ← findField ig p (addr.getArg! 1) (addr.getArg! 2)
      let hl ← findLive ig p
      let v ← expectSome "the stored value"
        (← evalTo `wp_hv (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 2]))
      discard <| expectSome "the cast to the type of the field"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast #[fp.appFn!.appArg!, v]))
      let hp := mkIdent hp
      let hl := mkIdent hl
      let hv := mkIdent `wp_hv
      evalTactic (← `(tactic|
        iapply Logic.wpA_store_field $he $hv $hc
          (by intro _ h; first
            | (cases h; done)
            | (subst h; have h__ := $hc;
               simp [Logic.Interface.PureEval.evalCast, Core.CTy.unqual,
                 Core.CTy.isVoid, Core.CTy.intKind?] at h__))
          rfl))
      evalTactic (← `(tactic| (isplit; iexact $hl; isplitl [$hp:ident]; iexact $hp)))
      evalTactic (← `(tactic| (iintro !> $hp:ident; clear $he $hv $hc)))
    else if addr.isAppOfArity ``Core.Expr.addrOfGlobal 2 then
      let (hgp, _gty, _oldOpt) ← findGlobal ig (addr.getArg! 0)
      let v ← expectSome "the stored value"
        (← evalTo `wp_hv (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 2]))
      discard <| expectSome "the cast to the type of the global"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast #[s.getArg! 1, v]))
      let hgp := mkIdent hgp
      let hv := mkIdent `wp_hv
      evalTactic (← `(tactic|
        (iapply Logic.wpA_store_global $hv $hc
          (by intro _ h; first
            | (cases h; done)
            | (subst h; have h__ := $hc;
               simp [Logic.Interface.PureEval.evalCast, Core.CTy.unqual,
                 Core.CTy.isVoid, Core.CTy.intKind?] at h__))
          rfl;
         isplitl [$hgp:ident]; iexact $hgp; iintro !> $hgp:ident; clear $hv $hc)))
    else if addr.isAppOfArity ``Core.Expr.ptrAdd 3 &&
        ((← whnf (s.getArg! 1)).isAppOfArity ``Core.CTy.int 1) then
      let p ← whnfR (← evalExpr (addr.getArg! 0))
      unless p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
        throwError "wp_step: base of `ptrAdd` is not a pointer:{indentExpr p}"
      let idxVal ← whnfR (← expectSome "the index"
        (← evalTo `wp_hi (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, addr.getArg! 2])))
      unless idxVal.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
        throwError "wp_step: index of `ptrAdd` is not an integer:{indentExpr idxVal}"
      let v ← expectSome "the stored byte"
        (← evalTo `wp_hv (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 2]))
      let vc ← whnfR (← expectSome "the cast to byte"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast #[s.getArg! 1, v])))
      let isZeroByte ← if vc.isAppOfArity ``Logic.Interface.AbsVal.int 2 then
          isDefEq (vc.getArg! 1) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
        else pure false
      let (hbs, baseOff, fullBs) ← findByteSlice ig (p.getArg! 0)
      let (hownTac, isOwned, sz) ← findBlockWritable ig (p.getArg! 0)
      let relExpr ← pickRelIndex (p.getArg! 1) (idxVal.getArg! 1) baseOff
      let rel ← Lean.Elab.Term.exprToSyntax relExpr
      let baseOffStx ← Lean.Elab.Term.exprToSyntax baseOff
      let szStx ← Lean.Elab.Term.exprToSyntax sz
      let fullBsStx ← Lean.Elab.Term.exprToSyntax fullBs
      let hbs := mkIdent hbs
      let hi := mkIdent `wp_hi
      let hv := mkIdent `wp_hv
      let rule := mkIdent (match isOwned, isZeroByte with
        | true, true => ``Logic.wpA_store_zero_owned
        | true, false => ``Logic.wpA_store_byte_owned
        | false, true => ``Logic.wpA_store_zero_writable
        | false, false => ``Logic.wpA_store_byte_writable)
      evalTactic (← `(tactic|
        iapply $rule:ident (baseOff := $baseOffStx) (sz := $szStx)
          (fullBs := $fullBsStx) (rel := $rel)
          (by first | exact Or.inl rfl | exact Or.inr rfl)
          (by first | exact Or.inl rfl | exact Or.inr rfl)
          $he $hi $hv $hc
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [Logic.Interface.Libc.spliceOptBytes, *]; try omega)))
      evalTactic (← `(tactic| (isplit; $hownTac:tactic; isplitl [$hbs:ident]; iexact $hbs)))
      evalTactic (← `(tactic| (iintro !> $hbs:ident; clear $he $hi $hv $hc)))
    else
      let p ← whnfR (← evalExpr addr)
      match ← tryFindPointsTo ig p with
      | some (hp, _pty, _oldOpt) =>
        let hl ← findLive ig p
        let v ← expectSome "the stored value"
          (← evalTo `wp_hv (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 2]))
        discard <| expectSome "the cast to the target type"
          (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast #[s.getArg! 1, v]))
        let hp := mkIdent hp
        let hl := mkIdent hl
        let hv := mkIdent `wp_hv
        let ty ← Lean.Elab.Term.exprToSyntax (s.getArg! 1)
        evalTactic (← `(tactic|
          iapply Logic.wpA_store_ptr (ty := $ty) $he $hv $hc
            (by intro _ h; first
              | (cases h; done)
              | (subst h; have h__ := $hc;
                 simp [Logic.Interface.PureEval.evalCast, Core.CTy.unqual,
                   Core.CTy.isVoid, Core.CTy.intKind?] at h__))
            rfl (by omega)
            (by dsimp [Core.CTy.unqual, Core.sizeofTy, Core.IntKind.bytes, Core.IntKind.bits]; omega)))
        evalTactic (← `(tactic| (isplit; iexact $hl; isplitl [$hp:ident]; iexact $hp)))
        evalTactic (← `(tactic| (iintro !> $hp:ident; clear $he $hv $hc)))
      | none =>
        let tyW ← whnf (s.getArg! 1)
        unless tyW.isAppOfArity ``Core.CTy.int 1 && p.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
          throwError "wp_step: no hypothesis `lift (c99PointsTo …)` for pointer{indentExpr p}"
        let v ← expectSome "the stored byte"
          (← evalTo `wp_hv (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 2]))
        let vc ← whnfR (← expectSome "the cast to byte"
          (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast #[s.getArg! 1, v])))
        let isZeroByte ← if vc.isAppOfArity ``Logic.Interface.AbsVal.int 2 then
            isDefEq (vc.getArg! 1) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
          else pure false
        let (hbs, baseOff, fullBs) ← findByteSlice ig (p.getArg! 0)
        let (hownTac, isOwned, sz) ← findBlockWritable ig (p.getArg! 0)
        let zeroInt := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
        let relExpr ← pickRelIndex (p.getArg! 1) zeroInt baseOff
        let rel ← Lean.Elab.Term.exprToSyntax relExpr
        let baseOffStx ← Lean.Elab.Term.exprToSyntax baseOff
        let szStx ← Lean.Elab.Term.exprToSyntax sz
        let fullBsStx ← Lean.Elab.Term.exprToSyntax fullBs
        let hbs := mkIdent hbs
        let hv := mkIdent `wp_hv
        let rule := mkIdent (match isOwned, isZeroByte with
          | true, true => ``Logic.wpA_store_zero_ptr_owned
          | true, false => ``Logic.wpA_store_byte_ptr_owned
          | false, true => ``Logic.wpA_store_zero_ptr_writable
          | false, false => ``Logic.wpA_store_byte_ptr_writable)
        evalTactic (← `(tactic|
          iapply $rule:ident (baseOff := $baseOffStx) (sz := $szStx)
            (fullBs := $fullBsStx) (rel := $rel)
            (by first | exact Or.inl rfl | exact Or.inr rfl)
            $he $hv $hc
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [Logic.Interface.Libc.spliceOptBytes, *]; try omega)))
        evalTactic (← `(tactic| (isplit; $hownTac:tactic; isplitl [$hbs:ident]; iexact $hbs)))
        evalTactic (← `(tactic| (iintro !> $hbs:ident; clear $he $hv $hc)))
  | some ``Core.Stmt.skip, none =>
    unless k.isAppOfArity ``List.nil 1 do
      throwError "wp_step: the continuation is not decided:{indentExpr k}"
    if ← isScopePost Q then
      evalTactic (← `(tactic| (iapply Logic.wpA_scope_skip; iintro !>)))
    else if ← isSeqPost Q then
      if ← isSeqPostWithEnvFrame Q then
        evalTactic (← `(tactic| iapply Logic.wpA_seq_cut_skip_frame (by wp_frame_except)))
      else
        evalTactic (← `(tactic| iapply Logic.wpA_seq_cut_skip))
    else if (← whnfR args[11]!).isAppOfArity ``List.nil 1 then
      -- The end of the body of a `void` function with no address-taken locals.
      evalTactic (← `(tactic| iapply Logic.wpA_ret_end_nil (by simp [Core.CTy.isVoid, Core.CTy.unqual, *])))
    else
      evalTactic (← `(tactic| iapply Logic.wpA_ret_end (by simp [Core.CTy.isVoid, Core.CTy.unqual, *])))
  | some ``Core.Stmt.returnStmt, _ =>
    let e? ← whnf (s.getArg! 0)
    let blksNil := (← whnfR args[11]!).isAppOfArity ``List.nil 1
    unless e?.isAppOfArity ``Option.some 2 do
      if blksNil then
        evalTactic (← `(tactic|
          iapply Logic.wpA_ret_void_nil (by simp [Core.CTy.isVoid, Core.CTy.unqual, *])))
      else
        evalTactic (← `(tactic|
          iapply Logic.wpA_ret_void_frame (by simp [Core.CTy.isVoid, Core.CTy.unqual, *])))
      unpackRetFrame
      return
    if let some (v, nm) ← tryEvalAssert `wp_he
        (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, e?.appArg!]) then
      let heNm := mkIdent nm
      discard <| expectSome "the cast to the return type"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast
          #[← mkAppM ``Semantics.Frame.retTy #[c], v]))
      if blksNil then
        evalTactic (← `(tactic| (iapply Logic.wpA_ret_pure_nil $heNm $hc; clear $heNm $hc)))
      else
        evalTactic (← `(tactic| (iapply Logic.wpA_ret_pure_frame $heNm $hc; clear $heNm $hc)))
      unpackRetFrame
    else
      let (v, evalTac, auxNms) ← evalArgExpr ig env e?.appArg! "ret"
      discard <| expectSome "the cast to the return type"
        (← evalTo `wp_hc (← mkAppM ``Logic.Interface.PureEval.evalCast
          #[← mkAppM ``Semantics.Frame.retTy #[c], v]))
      let rule := mkIdent (if blksNil then ``Logic.wpA_ret_eval_nil else ``Logic.wpA_ret_eval_frame)
      let allClear := (hc :: auxNms.map mkIdent).toArray
      evalTactic (← `(tactic| (iapply $rule:ident $hc; isplit; $evalTac:tactic; try clear $allClear*)))
      unpackRetFrame
  | some ``ite, _ =>
    -- A branch on a condition that is not decided: both cases, with the condition as `wp_hb`.
    let cond ← Lean.Elab.Term.exprToSyntax (s.getArg! 1)
    let hb := mkIdent `wp_hb
    evalTactic (← `(tactic| by_cases $hb:ident : $cond <;>
      (simp only [$hb:ident, Bool.false_eq_true, ↓reduceIte];
       try simp only [decide_eq_true_eq] at $hb:ident)))
  | some n, _ =>
    throwError "wp_step: no rule applies to `{n}` here (continuation head: {kHead})"
  | none, _ =>
    throwError "wp_step: the statement is not in head normal form:{indentExpr s}"

/-- `wp_step`: one step of symbolic execution. A branch on a condition that is not decided gives
one goal per case, with the condition as `wp_hb`. -/
elab "wp_step" : tactic => stepCore false

/-- `wp_step_auto`: as `wp_step`, but a loop whose condition is not decided is left alone. -/
elab "wp_step_auto" : tactic => stepCore true

/-- `wp_step_straight`: as `wp_step_auto`, also stops at undecided `if` branches. -/
elab "wp_step_straight" : tactic => stepCore true true

/-- `wp_run`: symbolic execution of every open goal until no rule applies: at a call, a memory
access, a loop whose condition is not decided, or the end of the body. -/
macro "wp_run" : tactic => `(tactic| repeat (any_goals wp_step_auto))

/-- `wp_straight`: symbolic execution through straight-line code and decided branches, stopping at
undecided `if` branches, undecided `while` loops, and calls (ideal before `wp_cut` / `wp_while`). -/
macro "wp_straight" : tactic => `(tactic| repeat (any_goals wp_step_straight))

/-- The pairs of a list in head normal form, with their first components evaluated. -/
private partial def normPairs (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let p ← whnf (e.getArg! 1)
    let p ← if p.isAppOfArity ``Prod.mk 4 then
        pure (mkAppN p.getAppFn #[p.getArg! 0, p.getArg! 1, ← reduce (p.getArg! 2), p.getArg! 3])
      else pure p
    return mkAppN e.getAppFn #[e.getArg! 0, p, ← normPairs (e.getArg! 2)]
  return e

/-- `wp_casts`: a goal `CastsOk l`, by the side-condition simp set. -/
elab "wp_casts" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Logic.CastsOk 1 do
    throwError "wp_casts: the goal is not a `CastsOk`"
  let g ← g.replaceTargetDefEq (mkApp ty.appFn! (← normPairs ty.appArg!))
  replaceMainGoal [g]
  evalTactic (← `(tactic| simp (disch := omega) [Logic.CastsOk, List.zip, List.take, c_vc, *]))

/-- Extract the list of expression elements from a concrete `List Core.Expr`. -/
private partial def unpackExprList (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    return (e.getArg! 1) :: (← unpackExprList (e.getArg! 2))
  if e.isAppOfArity ``List.nil 1 then
    return []
  throwError "wp_call_ext: argument list is not concrete:{indentExpr e}"

/-- Shared implementation of `wp_call fn H` (Lean theorem `⊢ fnHolds …`) and
`wp_call_hyp fn Hhyp` (Iris hypothesis `Hhyp : fnHolds …`). -/
private def wpCallCore (fn : TSyntax `term) (H : TSyntax `term) (isIrisHyp : Bool) : TacticM Unit :=
  withMainContext do
    let (g, ig, f, args) ← getWpA
    let s ← whnf args[7]!
    unless s.isAppOfArity ``Core.Stmt.call 3 do
      throwError "wp_call: the statement is not a call:{indentExpr s}"
    setWpA g ig f (args.set! 7 s)
    let env := args[10]!
    let calleeV ← whnfR (← expectSome "the callee"
      (← evalTo `wp_he (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 1])))
    let dst ← Lean.Elab.Term.exprToSyntax (s.getArg! 0)
    let he := mkIdent `wp_he
    let hargs := mkIdent `wp_hargs
    let hv := mkIdent `wp_hv
    if !isIrisHyp then
      if let some (vsE, nmA) ← tryEvalAssert `wp_ha (← mkAppM ``Logic.Interface.PureEval.evalExprList #[env, s.getArg! 2]) then
        let vs ← Lean.Elab.Term.exprToSyntax vsE
        let ha := mkIdent nmA
        evalTactic (← `(tactic| have $hargs : Logic.ArgsOk $fn $vs :=
          Logic.argsOk_of_casts
            (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl | simp [List.length_map, *])
            (by wp_casts)))
        evalTactic (← `(tactic|
          have $hv : Core.CTy.isVoid (Core.FnDef.retTy $fn) = true → $dst = none := by
            first | decide | simp [Core.CTy.isVoid, Core.CTy.unqual, *]))
        evalTactic (← `(tactic|
          iapply Logic.wpA_call_spec (fn := $fn) $H $he $ha
            (by first | rfl | assumption) (by first | rfl | assumption)
            (by first | rfl | assumption | simp [Core.CTy.unqual, *]) $hargs $hv))
        evalTactic (← `(tactic| clear $he $ha $hargs $hv))
      else
        -- Auto-introduce any `.strLit bs` arguments not yet in context
        let argExprs ← unpackExprList (s.getArg! 2)
        for ae in argExprs do
          let ae' ← whnf ae
          if ae'.isAppOfArity ``Core.Expr.strLit 1 then
            let (_, igCur, _, _) ← getWpA
            if (← findRoCStrByBytes igCur (ae'.getArg! 0)).isNone then
              let bsStx ← Lean.Elab.Term.exprToSyntax (ae'.getArg! 0)
              let bNm := mkIdent (← mkFreshUserName `bStr)
              let hroNm := mkIdent (← mkFreshUserName `Hro)
              evalTactic (← `(tactic|
                (iapply Logic.wpA_intro_strLit $bsStx (by first | assumption | decide);
                 iintro %$bNm $hroNm:ident)))
        let (_, ig2, _, _) ← getWpA
        let mut vals : List Expr := []
        let mut tacs : List (TSyntax `tactic) := []
        let mut auxHyps : List Name := []
        let mut idx := 0
        for ae in argExprs do
          let (v, tac, nms) ← evalArgExpr ig2 env ae s!"{idx}"
          vals := vals ++ [v]
          tacs := tacs ++ [tac]
          auxHyps := auxHyps ++ nms
          idx := idx + 1
        let valsExpr ← mkListLit (mkConst ``Logic.Interface.AbsVal) vals
        let vs ← Lean.Elab.Term.exprToSyntax valsExpr
        let evalListTac ← tacs.foldrM
          (fun t acc => `(tactic| (iapply Logic.evalListA_cons; isplit; $t:tactic; $acc:tactic)))
          (← `(tactic| iapply Logic.evalListA_nil))
        evalTactic (← `(tactic| have $hargs : Logic.ArgsOk $fn $vs :=
          Logic.argsOk_of_casts
            (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl | simp [List.length_map, *])
            (by wp_casts)))
        evalTactic (← `(tactic|
          have $hv : Core.CTy.isVoid (Core.FnDef.retTy $fn) = true → $dst = none := by
            first | decide | simp [Core.CTy.isVoid, Core.CTy.unqual, *]))
        evalTactic (← `(tactic|
          iapply Logic.wpA_call_spec_eval (fn := $fn) $H $he
            (by first | rfl | assumption) (by first | rfl | assumption)
            (by first | rfl | assumption | simp [Core.CTy.unqual, *]) $hargs $hv))
        evalTactic (← `(tactic| isplit))
        evalTactic evalListTac
        let allClear := (he :: hargs :: hv :: auxHyps.map mkIdent).toArray
        evalTactic (← `(tactic| clear $allClear*))
    else
      -- Unpack any `CallableFn … fn` hypothesis in context so `wp_casts` / `ArgsOk` / `wpA_call_hyp_eval`
      -- discharge cleanly without repeating 6 field projections at every call site.
      let mut cfHyps : List Name := []
      let fnExpr ← Lean.Elab.Term.elabTerm fn none
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let dty ← instantiateMVars decl.type
        if dty.isAppOfArity ``Logic.CallableFn 6 then
          if ← isDefEq (dty.getArg! 5) fnExpr then
            let hcf := mkIdent decl.userName
            let iSym := mkIdent `wp_cfsym
            let iFind := mkIdent `wp_cffind
            let iNa := mkIdent `wp_cfna
            let iRet := mkIdent `wp_cfret
            let iParams := mkIdent `wp_cfparams
            let iVar := mkIdent `wp_cfvar
            let iPlen := mkIdent `wp_cfplen
            evalTactic (← `(tactic| (
              have ⟨$iSym, $iFind, $iNa, $iRet, $iParams, $iVar⟩ := $hcf
              have $iPlen := Logic.CallableFn.params_length $hcf)))
            cfHyps := [`wp_cfsym, `wp_cffind, `wp_cfna, `wp_cfret, `wp_cfparams, `wp_cfvar, `wp_cfplen]
            break
      let (_, igC, _, _) ← getWpA
      let argExprs ← unpackExprList (s.getArg! 2)
      let mut vals : List Expr := []
      let mut tacs : List (TSyntax `tactic) := []
      let mut auxHyps : List Name := []
      let mut idx := 0
      for ae in argExprs do
        let (v, tac, nms) ← evalArgExpr igC env ae s!"{idx}"
        vals := vals ++ [v]
        tacs := tacs ++ [tac]
        auxHyps := auxHyps ++ nms
        idx := idx + 1
      let valsExpr ← mkListLit (mkConst ``Logic.Interface.AbsVal) vals
      let vs ← Lean.Elab.Term.exprToSyntax valsExpr
      let evalListTac ← tacs.foldrM
        (fun t acc => `(tactic| (iapply Logic.evalListA_cons; isplit; $t:tactic; $acc:tactic)))
        (← `(tactic| iapply Logic.evalListA_nil))
      unless calleeV.isAppOfArity ``Logic.Interface.AbsVal.fnPtr 2 do
        throwError "wp_call_hyp: callee is not a function pointer:{indentExpr calleeV}"
      let sig ← whnf (calleeV.getArg! 1)
      unless sig.isAppOfArity ``Core.CTy.fnPtr 3 do
        throwError "wp_call_hyp: callee signature is not a `fnPtr`:{indentExpr sig}"
      let rtyStx ← Lean.Elab.Term.exprToSyntax (sig.getArg! 0)
      let ptysStx ← Lean.Elab.Term.exprToSyntax (sig.getArg! 1)
      let vaStx ← Lean.Elab.Term.exprToSyntax (sig.getArg! 2)
      evalTactic (← `(tactic| have $hargs : Logic.ArgsOk $fn $vs :=
        Logic.argsOk_of_casts
          (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl | simp [List.length_map, *])
          (by wp_casts)))
      evalTactic (← `(tactic|
        have $hv : Core.CTy.isVoid (Core.FnDef.retTy $fn) = true → $dst = none := by
          first | decide | simp [Core.CTy.isVoid, Core.CTy.unqual, *]))
      let hId : TSyntax `ident := ⟨H.raw⟩
      let some (_, hypTy) := (hypList igC.hyps).find? (·.1 == hId.getId)
        | throwError "wp_call_hyp: Iris hypothesis `{hId.getId}` not found"
      let hypTy ← instantiateMVars hypTy
      unless hypTy.getAppFn.isConstOf ``Logic.fnHolds do
        throwError "wp_call_hyp: hypothesis `{hId.getId}` is not a `fnHolds`:{indentExpr hypTy}"
      let specStx ← Lean.Elab.Term.exprToSyntax hypTy.appArg!
      evalTactic (← `(tactic|
        iapply Logic.wpA_call_hyp_eval (fn := $fn) (rty := $rtyStx) (ptys := $ptysStx)
          (va := $vaStx) (argVals := $vs) (S := $specStx) $he
          (by first | rfl | assumption) (by first | rfl | assumption)
          (by first | rfl | assumption | simp [Core.CTy.unqual, *]) $hargs $hv))
      evalTactic (← `(tactic| isplit))
      evalTactic evalListTac
      let allClear := (he :: hargs :: hv :: (auxHyps ++ cfHyps).map mkIdent).toArray
      evalTactic (← `(tactic| try clear $allClear*))
    if let some (hfName, n) ← findStackFuel ig then
      let hf := mkIdent hfName
      if n == 1 then
        evalTactic (← `(tactic| isplitl [$hf:ident]))
        evalTactic (← `(tactic| iexact $hf:ident))
        evalTactic (← `(tactic| iintro !>))
      else
        let remStx := Syntax.mkNumLit (toString (n - 1))
        let hf1 := mkIdent (← mkFreshUserName `wp_hf1)
        evalTactic (← `(tactic|
          icases (Logic.stackFuel_split 1 $remStx).mp $$ $hf:ident with ⟨$hf1:ident, $hf:ident⟩))
        evalTactic (← `(tactic| isplitl [$hf1:ident]))
        evalTactic (← `(tactic| iexact $hf1:ident))
        evalTactic (← `(tactic| iintro !>))
    if isIrisHyp then
      let hId : TSyntax `ident := ⟨H.raw⟩
      evalTactic (← `(tactic| first | (isplitr; · iexact $hId:ident) | (isplitl [$hId:ident]; · iexact $hId:ident)))
    let ty ← instantiateMVars (← (← getMainGoal).getType)
    if let some p := ty.find? (·.isAppOfArity ``Logic.FnSpec.pre 3) then
      unfoldSpec (p.getArg! 1)
    -- Attempt automatic frame inference when `S.pre` is a conjunction of matching spatial resources.
    withMainContext do
      let ty ← instantiateMVars (← (← getMainGoal).getType)
      if let some ig' := parseIrisGoal? ty then
        let goal := (ig'.goal : Expr).consumeMData
        if goal.getAppFn.isConstOf ``Iris.BI.BIBase.sep then
          let ga := goal.getAppArgs
          let preExpr := ga[ga.size - 2]!
          if let some (_pures, spatials) ← flattenSep preExpr then
            if !spatials.isEmpty then
              let avail := spatialHypList ig'.hyps
              let mut matched : Array Name := #[]
              let mut ok := true
              for sp in spatials do
                let mut found : Option Name := none
                for (hn, hty) in avail do
                  if !matched.contains hn then
                    if ← isDefEq (← instantiateMVars hty) sp then
                      found := some hn
                      break
                if let some hn := found then
                  matched := matched.push hn
                else
                  ok := false
                  break
              if ok then
                let mIdents := matched.map mkIdent
                evalTactic (← `(tactic| isplitl [$mIdents*]))
                let gs ← getGoals
                match gs with
                | [gPre, gCont] =>
                  setGoals [gPre]
                  evalTactic (← `(tactic| try wp_post))
                  let rem ← getGoals
                  setGoals (rem ++ [gCont])
                | _ => pure ()

/-- `wp_call fn H`: a call of the function `fn`, proved to satisfy a specification by
`H : ⊢ fnHolds prog ext fn S`. Automatically evaluates arguments, splits `stackFuel`, unfolds `S`,
and frames matching spatial resources. -/
elab "wp_call " fn:term:max H:term:max : tactic => wpCallCore fn H false

/-- `wp_call_hyp fn Hhyp`: higher-order call of `fn` whose specification `fnHolds prog ext fn S`
is held as an Iris hypothesis `Hhyp`. -/
elab "wp_call_hyp " fn:term:max H:ident : tactic => wpCallCore fn H true

/-- Common implementation of `wp_call_ext` (`useEmp = false`) and `wp_call_ext_emp` (`useEmp = true`). -/
private def callExtCore (H : TSyntax `term) (useEmp : Bool) : TacticM Unit := withMainContext do
  let (g, ig, f, args) ← getWpA
  let s ← whnf args[7]!
  unless s.isAppOfArity ``Core.Stmt.call 3 do
    throwError "wp_call_ext: the statement is not a call:{indentExpr s}"
  setWpA g ig f (args.set! 7 s)
  let env := args[10]!
  let calleeV ← whnfR (← expectSome "the callee"
    (← evalTo `wp_he (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 1])))
  unless calleeV.isAppOfArity ``Logic.Interface.AbsVal.fnPtr 2 do
    throwError "wp_call_ext: callee is not a function pointer:{indentExpr calleeV}"
  let sig ← whnf (calleeV.getArg! 1)
  unless sig.isAppOfArity ``Core.CTy.fnPtr 3 do
    throwError "wp_call_ext: callee signature is not a `fnPtr`:{indentExpr sig}"
  let argExprs ← unpackExprList (s.getArg! 2)
  let mut vals : List Expr := []
  let mut tacs : List (TSyntax `tactic) := []
  let mut auxHyps : List Name := []
  let mut idx := 0
  for ae in argExprs do
    let (v, tac, nms) ← evalArgExpr ig env ae (toString idx)
    vals := vals ++ [v]
    tacs := tacs ++ [tac]
    auxHyps := auxHyps ++ nms
    idx := idx + 1
  let valsExpr ← mkListLit (mkConst ``Logic.Interface.AbsVal) vals
  let valsStx ← Lean.Elab.Term.exprToSyntax valsExpr
  let ptysStx ← Lean.Elab.Term.exprToSyntax (sig.getArg! 1)
  let vaStx ← Lean.Elab.Term.exprToSyntax (sig.getArg! 2)
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    have $hcast : ∀ t v, (t, v) ∈ ($ptysStx).zip (($valsStx).take ($ptysStx).length) →
        Logic.Interface.PureEval.evalCast t v = some v :=
      Logic.castsOk_forall (by wp_casts)))
  let evalListTac ← tacs.foldrM
    (fun t acc => `(tactic| (iapply Logic.evalListA_cons; isplit; $t:tactic; $acc:tactic)))
    (← `(tactic| iapply Logic.evalListA_nil))
  let closeBind ← `(tactic| (
    simp (disch := omega) [Logic.bindRet, Logic.Interface.castLocal,
      List.lookup_cons, List.lookup_nil, c_vc, *]
    try exact ⟨_, rfl⟩))
  let dstTac ← `(tactic| (
    intro rv _ hpost
    first
    | exact ⟨_, rfl⟩
    | (simp only [Logic.Interface.Libc.freeSummary, Logic.Interface.Libc.reallocSummary,
        Logic.Interface.Libc.memcpySummary, Logic.Interface.Libc.memmoveSummary,
        Logic.Interface.Libc.memsetSummary, Logic.Interface.Libc.strlenSummary,
        Logic.Interface.Libc.strcmpSummary, Logic.Interface.Libc.mallocSummary,
        Logic.Interface.Libc.callocSummary, Logic.Interface.Libc.fcntlGetfdSummary,
        Logic.Interface.Libc.openRoCStrSummary, Logic.Interface.Libc.signalIgnSummary,
        Logic.Soundness.c99Logic] at hpost
       first
       | (cases hpost with
          | inl h => rcases h with ⟨rfl, _⟩; $closeBind:tactic
          | inr h => rcases h with ⟨_, rfl, _⟩; $closeBind:tactic)
       | (rcases hpost with ⟨_, _, _, _, ⟨hhead, _⟩, _⟩;
          simp only [List.head?, Option.some.injEq] at hhead; subst hhead; $closeBind:tactic)
       | (rcases hpost with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩; $closeBind:tactic)
       | (rcases hpost with ⟨⟨_, rfl, _⟩, _⟩; $closeBind:tactic))))
  let allClear := (mkIdent `wp_he :: mkIdent `wp_hcast :: auxHyps.map mkIdent).toArray
  if useEmp then
    evalTactic (← `(tactic|
      (iapply Logic.wpA_call_ext_emp (va := $vaStx) (argVals := $valsStx) _
        (by first | rfl | assumption) (by exact $H)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
        $hcast (by $dstTac:tactic) ?_
       rotate_left
       isplit
       · isplit
         · iapply Logic.evalA_pure $he
         · $evalListTac:tactic
       rotate_left
       all_goals (try clear $allClear*))))
  else
    evalTactic (← `(tactic|
      (iapply Logic.wpA_call_ext (va := $vaStx) (argVals := $valsStx) _
        (by first | rfl | assumption) (by exact $H)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
        $hcast (by $dstTac:tactic)
       isplit
       · isplit
         · iapply Logic.evalA_pure $he
         · $evalListTac:tactic
       try clear $allClear*)))

/-- `wp_call_ext H`: a call of an external function described by `H : c99ExtValid (extRel ext) name S`.
Evaluates the callee and arguments (including byte `ptrAdd` and pointer `cast`s), discharges the
coercion and return-binding side conditions, and leaves `lift (S.pre args) ∗ ▷ …`. -/
elab "wp_call_ext " H:term:max : tactic => callExtCore H false

/-- `wp_call_ext_emp H`: as `wp_call_ext H`, when `S.pre args Heaplet.empty` holds (no heap
fragment is consumed). Leaves the pure goal `S.pre args Heaplet.empty` and the continuation. -/
elab "wp_call_ext_emp " H:term:max : tactic => callExtCore H true

/-- `wp_bind`: after a call, bind the result to the destination: computes the environment of
`∃ env', ⌜bindRet tysL env dst? rv = some env'⌝ ∗ G` and leaves `G`. -/
elab "wp_bind" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some t := ty.find? (·.isAppOfArity ``Logic.bindRet 4)
    | throwError "wp_bind: no `bindRet` in the goal"
  discard <| expectSome "the cast of the result to the type of the destination"
    (← evalTo `wp_hr t)
  let hr := mkIdent `wp_hr
  evalTactic (← `(tactic| (iexists _; isplitr; · (ipureintro; exact $hr)); clear $hr))

/-! ## Control-flow segmentation (`wp_cut`, `wp_while`) and Iris-native libc tactics -/

/-- Build the framed resource `F` for all spatial hypotheses not in `keptNames`, together with
tactics to discharge `F ∗ _` and restore `F -∗ _` back into the original hypothesis names. -/
private def buildFrameHelpers (ig : IrisGoal) (keptNames : List Name) :
    TacticM (TSyntax `term × TacticM Unit × TacticM Unit) := do
  let framed := (spatialHypList ig.hyps).filter (fun (n, _) => !keptNames.contains n)
  let propTy ← inferType ig.goal
  if framed.isEmpty then
    let empExpr ← mkAppOptM ``Iris.BI.BIBase.emp #[some propTy, none]
    let fStx ← Lean.Elab.Term.exprToSyntax empExpr
    let dischargeF : TacticM Unit := evalTactic (← `(tactic| iapply Iris.BI.emp_sep.mpr))
    let restoreF : TacticM Unit := evalTactic (← `(tactic| iintro _))
    return (fStx, dischargeF, restoreF)
  let mut fExpr := framed[framed.length - 1]!.2
  for i in List.range (framed.length - 1) do
    let idx := framed.length - 2 - i
    fExpr ← mkAppM ``Iris.BI.BIBase.sep #[framed[idx]!.2, fExpr]
  let fStx ← Lean.Elab.Term.exprToSyntax fExpr
  let fIdents := framed.map (fun (n, _) => mkIdent n) |>.toArray
  let dischargeF : TacticM Unit := do
    evalTactic (← `(tactic| isplitl [$fIdents*]))
    evalTactic (← `(tactic| iframe))
  let restoreF : TacticM Unit := do
    for i in List.range (framed.length - 1) do
      let id := mkIdent framed[i]!.1
      evalTactic (← `(tactic| iapply Logic.sep_wand_curry))
      evalTactic (← `(tactic| iintro $id:ident))
    let lastId := mkIdent framed[framed.length - 1]!.1
    evalTactic (← `(tactic| iintro $lastId:ident))
  return (fStx, dischargeF, restoreF)

private def wpCutCore (P : TSyntax `term) (keptNames : Option (List Name)) : TacticM Unit :=
  withMainContext do
    let (g, ig, f, args) ← getWpA
    let s ← headNorm args[7]!
    setWpA g ig f (args.set! 7 s)
    if s.getAppFn.isConstOf ``Core.Stmt.seq then
      evalTactic (← `(tactic| (iapply Logic.wpA_seq; iintro !>)))
    withMainContext do
      let (_, ig, _, args) ← getWpA
      let s := args[7]!
      let mods ← reduce (mkApp (mkConst ``Logic.stmtAssignedVars) s)
      let modsStx ← Lean.Elab.Term.exprToSyntax mods
      let kept := match keptNames with
        | some ns => ns
        | none => (spatialHypList ig.hyps).map (·.1)
      let (fStx, dischargeF, restoreF) ← buildFrameHelpers ig kept
      evalTactic (← `(tactic| iapply Logic.wpA_cut_frame $modsStx $fStx $P))
      dischargeF
      evalTactic (← `(tactic| isplitr []))
      let gs ← getGoals
      match gs with
      | [g1, g2] =>
        setGoals [g1]
        let kId := mkIdent (← mkFreshUserName `wp_K)
        evalTactic (← `(tactic| iintro %$kId:ident))
        let g1' ← getGoals
        setGoals [g2]
        let eId := mkIdent (← mkFreshUserName `wp_e)
        let frId := mkIdent (← mkFreshUserName `wp_hfr)
        evalTactic (← `(tactic| iintro %$eId:ident))
        restoreF
        evalTactic (← `(tactic| iintro %$frId:ident))
        let g2' ← getGoals
        setGoals (g1' ++ g2')
      | _ => throwError "wp_cut: unexpected subgoal structure"

/-- `wp_cut P keep [H1 ...]`: zero-step framed control-flow cut of the current statement (or left
branch of `.seq`) from its continuation. Automatically:
* frames every spatial hypothesis outside `[H1 ...]` across the cut AND restores them with their
  original names on normal exit and into any early `return` inside the segment;
* computes `stmtAssignedVars` and preserves every unmodified local via `envFrameExcept` (discharged
  automatically by `wp_run`). -/
elab "wp_cut " P:term:max " keep " "[" kept:ident* "]" : tactic =>
  wpCutCore P (some (kept.toList.map (·.getId)))

/-- `wp_cut P`: as `wp_cut P keep [...]`, keeping all spatial hypotheses in the segment. -/
elab "wp_cut " P:term:max : tactic =>
  wpCutCore P none

private def wpWhileCore (I E : TSyntax `term) (keptNames : Option (List Name)) : TacticM Unit :=
  withMainContext do
    let (g, ig, f, args) ← getWpA
    let s ← headNorm args[7]!
    setWpA g ig f (args.set! 7 s)
    let mods ← reduce (mkApp (mkConst ``Logic.stmtAssignedVars) s)
    let modsStx ← Lean.Elab.Term.exprToSyntax mods
    let kept := match keptNames with
      | some ns => ns
      | none => (spatialHypList ig.hyps).map (·.1)
    let (fStx, dischargeF, restoreF) ← buildFrameHelpers ig kept
    evalTactic (← `(tactic| iapply Logic.wpA_while_inv_frame $modsStx $fStx $I $E))
    dischargeF
    evalTactic (← `(tactic| isplitr []))
    let gs ← getGoals
    match gs with
    | [gInit, gRest] =>
      setGoals [gRest]
      evalTactic (← `(tactic| isplitr []))
      let gs2 ← getGoals
      match gs2 with
      | [gStep, gExit] =>
        setGoals [gStep]
        let eId := mkIdent (← mkFreshUserName `wp_e)
        let kId := mkIdent (← mkFreshUserName `wp_K)
        let frId := mkIdent (← mkFreshUserName `wp_hfr)
        evalTactic (← `(tactic| iintro !> %$eId:ident %$kId:ident %$frId:ident))
        let gStep' ← getGoals
        setGoals [gExit]
        let eId2 := mkIdent (← mkFreshUserName `wp_e)
        let frId2 := mkIdent (← mkFreshUserName `wp_hfr)
        evalTactic (← `(tactic| iintro %$eId2:ident))
        restoreF
        evalTactic (← `(tactic| iintro %$frId2:ident))
        let gExit' ← getGoals
        setGoals ([gInit] ++ gStep' ++ gExit')
      | _ => throwError "wp_while: unexpected subgoal structure"
    | _ => throwError "wp_while: unexpected subgoal structure"

/-- `wp_while I E keep [H1 ...]`: framed Löb loop rule with automatic `envFrameExcept` local
preservation and early-return frame restoration. Leaves three goals: initial invariant `I env`,
loop step `I e -∗ IH -∗ wpA …` (use `wp_next IH` to step), and loop exit `E e -∗ wpA …` with all
framed hypotheses restored under their original names. -/
elab "wp_while " I:term:max E:term:max " keep " "[" kept:ident* "]" : tactic =>
  wpWhileCore I E (some (kept.toList.map (·.getId)))

/-- `wp_while I E`: as `wp_while I E keep [...]`, keeping all spatial hypotheses in the loop. -/
elab "wp_while " I:term:max E:term:max : tactic =>
  wpWhileCore I E none

/-- Shared call-argument evaluator for Iris-native libc tactics (`wp_free`, `wp_realloc`,
`wp_memcpy`, `wp_memmove`, `wp_strlen`). Returns `(ig, tysL, env, dst?, sym, va, vals, evalListTac, allClear)`. -/
private def evalLibcCall (who : String) :
    TacticM (IrisGoal × Expr × Expr × Expr × Expr × Expr × List Expr × TSyntax `tactic × Array (TSyntax `ident)) := do
  let (g, ig, f, args) ← getWpA
  let s ← whnf args[7]!
  unless s.isAppOfArity ``Core.Stmt.call 3 do
    throwError "{who}: the statement is not a call:{indentExpr s}"
  setWpA g ig f (args.set! 7 s)
  let tysL := args[9]!
  let env := args[10]!
  let calleeV ← whnfR (← expectSome "the callee"
    (← evalTo `wp_he (← mkAppM ``Logic.Interface.PureEval.evalExpr #[env, s.getArg! 1])))
  unless calleeV.isAppOfArity ``Logic.Interface.AbsVal.fnPtr 2 do
    throwError "{who}: callee is not a function pointer:{indentExpr calleeV}"
  let sym := calleeV.getArg! 0
  let sig ← whnf (calleeV.getArg! 1)
  unless sig.isAppOfArity ``Core.CTy.fnPtr 3 do
    throwError "{who}: callee signature is not a `fnPtr`:{indentExpr sig}"
  let argExprs ← unpackExprList (s.getArg! 2)
  let mut vals : List Expr := []
  let mut tacs : List (TSyntax `tactic) := []
  let mut auxHyps : List Name := []
  let mut idx := 0
  for ae in argExprs do
    let (v, tac, nms) ← evalArgExpr ig env ae (toString idx)
    vals := vals ++ [v]
    tacs := tacs ++ [tac]
    auxHyps := auxHyps ++ nms
    idx := idx + 1
  let valsExpr ← mkListLit (mkConst ``Logic.Interface.AbsVal) vals
  let valsStx ← Lean.Elab.Term.exprToSyntax valsExpr
  let ptysStx ← Lean.Elab.Term.exprToSyntax (sig.getArg! 1)
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    have $hcast : ∀ t v, (t, v) ∈ ($ptysStx).zip (($valsStx).take ($ptysStx).length) →
        Logic.Interface.PureEval.evalCast t v = some v :=
      Logic.castsOk_forall (by wp_casts)))
  let evalListTac ← tacs.foldrM
    (fun t acc => `(tactic| (iapply Logic.evalListA_cons; isplit; $t:tactic; $acc:tactic)))
    (← `(tactic| iapply Logic.evalListA_nil))
  let allClear := (mkIdent `wp_he :: mkIdent `wp_hcast :: auxHyps.map mkIdent).toArray
  return (ig, tysL, env, s.getArg! 0, sym, sig.getArg! 2, vals, evalListTac, allClear)

/-- `wp_malloc H`: step through `dst = malloc(n)` using `H : AllocAxioms (c99Logic (extRel ext))`.
Splits into OOM (`dst = NULL`) and fresh block `(bNew, n)` branches. -/
elab "wp_malloc " H:term:max : tactic => withMainContext do
  let (_ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_malloc"
  unless vals.length == 1 do
    throwError "wp_malloc: expected 1 argument, got {vals.length}"
  let v0 ← whnfR vals[0]!
  unless v0.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
    throwError "wp_malloc: size argument is not an integer:{indentExpr v0}"
  let nExpr ← pickNatExpr (v0.getArg! 1)
  let nStx ← Lean.Elab.Term.exprToSyntax nExpr
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    iapply Logic.wpA_malloc (sym := $symStx) (va := $vaStx) (n := $nStx) $H rfl
      (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast (by omega) (by omega)
      (by simp [Logic.Interface.castLocal, List.lookup_cons, c_vc])
      (by intro _; simp [Logic.Interface.castLocal, List.lookup_cons, c_vc])))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| (iintro !>; isplit <;> (try clear $allClear*))))

/-- `wp_free H`: step through `free(p)` (`p = NULL` or owned `.libcHeap` block) using
`H : AllocAxioms (c99Logic (extRel ext))`. Consumes `BlockOwned` and `ByteSlice` when non-null. -/
elab "wp_free " H:term:max : tactic => withMainContext do
  let (ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_free"
  unless vals.length == 1 do
    throwError "wp_free: expected 1 argument, got {vals.length}"
  let v0 ← whnfR vals[0]!
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  if v0.isConstOf ``Logic.Interface.AbsVal.null then
    evalTactic (← `(tactic|
      iapply Logic.wpA_free_null (sym := $symStx) (va := $vaStx) $H rfl (by first | rfl | assumption)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl) $hcast))
    evalTactic (← `(tactic| isplit))
    evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
    evalTactic (← `(tactic| (iintro !>; clear $allClear*)))
  else if v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
    let b := v0.getArg! 0
    let (hownNm, sz) ← findOwnedHeapBlock ig b
    let (hbsNm, _, bs) ← findByteSlice ig b
    let hown := mkIdent hownNm
    let hbs := mkIdent hbsNm
    let szStx ← Lean.Elab.Term.exprToSyntax sz
    let bsStx ← Lean.Elab.Term.exprToSyntax bs
    evalTactic (← `(tactic|
      iapply Logic.wpA_free_block (sym := $symStx) (va := $vaStx) (sz := $szStx) (bs := $bsStx) $H rfl
        (by first | rfl | assumption)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
        $hcast (by simp [*]; try omega)))
    evalTactic (← `(tactic| isplit))
    evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
    evalTactic (← `(tactic| isplitl [$hown:ident]))
    evalTactic (← `(tactic| iexact $hown:ident))
    evalTactic (← `(tactic| isplitl [$hbs:ident]))
    evalTactic (← `(tactic| iexact $hbs:ident))
    evalTactic (← `(tactic| (iintro !>; clear $allClear*)))
  else
    throwError "wp_free: argument is neither `.null` nor `.ptr`:{indentExpr v0}"

/-- `wp_realloc H`: step through `dst = realloc(p, n)` (`p = NULL` or owned `.libcHeap` block)
using `H : AllocAxioms (c99Logic (extRel ext))`. Splits into OOM and fresh-block branches with
`dst` already bound in the environment. -/
elab "wp_realloc " H:term:max : tactic => withMainContext do
  let (ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_realloc"
  unless vals.length == 2 do
    throwError "wp_realloc: expected 2 arguments, got {vals.length}"
  let v0 ← whnfR vals[0]!
  let v1 ← whnfR vals[1]!
  unless v1.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
    throwError "wp_realloc: size argument is not an integer:{indentExpr v1}"
  let nExpr ← pickNatExpr (v1.getArg! 1)
  let nStx ← Lean.Elab.Term.exprToSyntax nExpr
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  if v0.isConstOf ``Logic.Interface.AbsVal.null then
    evalTactic (← `(tactic|
      iapply Logic.wpA_realloc_null (sym := $symStx) (va := $vaStx) (n := $nStx) $H rfl
        (by first | rfl | assumption)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
        $hcast (by omega)
        (by simp [Logic.Interface.castLocal, List.lookup_cons, c_vc])
        (by intro _; simp [Logic.Interface.castLocal, List.lookup_cons, c_vc])))
    evalTactic (← `(tactic| isplit))
    evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
    evalTactic (← `(tactic| (iintro !>; isplit <;> (try clear $allClear*))))
  else if v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 then
    let bOld := v0.getArg! 0
    let (hownNm, oldSz) ← findOwnedHeapBlock ig bOld
    let (hbsNm, _, oldBs) ← findByteSlice ig bOld
    let hown := mkIdent hownNm
    let hbs := mkIdent hbsNm
    let oldSzStx ← Lean.Elab.Term.exprToSyntax oldSz
    let oldBsStx ← Lean.Elab.Term.exprToSyntax oldBs
    evalTactic (← `(tactic|
      iapply Logic.wpA_realloc_block (sym := $symStx) (va := $vaStx) (oldSz := $oldSzStx) (n := $nStx)
        (oldBs := $oldBsStx) $H rfl (by first | rfl | assumption)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
        $hcast (by omega) (by omega) (by simp [*]; try omega)
        (by simp [Logic.Interface.castLocal, List.lookup_cons, c_vc])
        (by intro _; simp [Logic.Interface.castLocal, List.lookup_cons, c_vc])))
    evalTactic (← `(tactic| isplit))
    evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
    evalTactic (← `(tactic| isplitl [$hown:ident]))
    evalTactic (← `(tactic| iexact $hown:ident))
    evalTactic (← `(tactic| isplitl [$hbs:ident]))
    evalTactic (← `(tactic| iexact $hbs:ident))
    evalTactic (← `(tactic| (iintro !>; isplit <;> (try clear $allClear*))))
  else
    throwError "wp_realloc: first argument is neither `.null` nor `.ptr`:{indentExpr v0}"

/-- `wp_memcpy H`: step through `memcpy(dst + pfx.length, src, n)` into an owned buffer
`pfx ++ restBs` using `H : MemStrAxioms (c99Logic (extRel ext))`. Updates the destination byte
slice in place and preserves all four resources. -/
elab "wp_memcpy " H:term:max : tactic => withMainContext do
  let (ig, tysL, env, dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_memcpy"
  unless vals.length == 3 do
    throwError "wp_memcpy: expected 3 arguments, got {vals.length}"
  let v0 ← whnfR vals[0]!
  let v1 ← whnfR vals[1]!
  let v2 ← whnfR vals[2]!
  unless v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 &&
      v1.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 &&
      v2.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
    throwError "wp_memcpy: unexpected argument shapes"
  let bDst := v0.getArg! 0
  let bSrc := v1.getArg! 0
  let nExpr ← pickNatExpr (v2.getArg! 1)
  let (hbsDstNm, offDst, fullDst) ← findByteSlice ig bDst
  let (hbsSrcNm, _, srcBs) ← findByteSlice ig bSrc
  let nStx ← Lean.Elab.Term.exprToSyntax nExpr
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let srcBsStx ← Lean.Elab.Term.exprToSyntax srcBs
  let hbsDst := mkIdent hbsDstNm
  let hbsSrc := mkIdent hbsSrcNm
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  let hret := mkIdent `wp_hret
  -- Check if we have `c99BlockOwned` + `c99SharedBlock` (owned buffer path) or generic `lift M` + `hM`
  let ownedPath ← try
    let (hownNm, dsz) ← findOwnedHeapBlock ig bDst
    let (hshNm, ssz, wSrc) ← findSharedBlock ig bSrc
    let some (pfx, restBs) := splitAppendExpr fullDst | pure none
    pure (some (hownNm, dsz, hshNm, ssz, wSrc, pfx, restBs))
  catch _ => pure none
  if let some (hownNm, dsz, hshNm, ssz, wSrc, pfx, restBs) := ownedPath then
    let dstOff ← pickNatExpr (v0.getArg! 1)
    let dstOffStx ← Lean.Elab.Term.exprToSyntax dstOff
    let dszStx ← Lean.Elab.Term.exprToSyntax dsz
    let sszStx ← Lean.Elab.Term.exprToSyntax ssz
    let wSrcStx ← Lean.Elab.Term.exprToSyntax wSrc
    let pfxStx ← Lean.Elab.Term.exprToSyntax pfx
    let restStx ← Lean.Elab.Term.exprToSyntax restBs
    let hown := mkIdent hownNm
    let hsh := mkIdent hshNm
    let dstOffInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some dstOff]
    let retVal ← mkAppM ``Logic.Interface.AbsVal.ptr #[bDst, dstOffInt, v0.getArg! 2, v0.getArg! 3]
    discard <| expectSome "bindRet for memcpy"
      (← evalTo `wp_hret (← mkAppM ``Logic.bindRet #[tysL, env, dst?, retVal]))
    evalTactic (← `(tactic|
      iapply Logic.wpA_memcpy_owned (sym := $symStx) (va := $vaStx) (dsz := $dszStx) (ssz := $sszStx)
        (wSrc := $wSrcStx) (dstOff := $dstOffStx) (n := $nStx)
        (pfx := $pfxStx) (restBs := $restStx) (srcBs := $srcBsStx)
        $H rfl (by first | rfl | assumption)
        (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
        $hcast (by simp [*]) (by simp [*])
        (by simp [*]; try omega) (by omega)
        (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) $hret))
    evalTactic (← `(tactic| isplit))
    evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
    evalTactic (← `(tactic| isplitl [$hown:ident]))
    evalTactic (← `(tactic| iexact $hown:ident))
    evalTactic (← `(tactic| isplitl [$hbsDst:ident]))
    evalTactic (← `(tactic| iexact $hbsDst:ident))
    evalTactic (← `(tactic| isplitl [$hsh:ident]))
    evalTactic (← `(tactic| iexact $hsh:ident))
    evalTactic (← `(tactic| isplitl [$hbsSrc:ident]))
    evalTactic (← `(tactic| iexact $hbsSrc:ident))
    evalTactic (← `(tactic| (iintro !> $hown:ident $hbsDst:ident $hsh:ident $hbsSrc:ident; clear $hret $allClear*)))
  else
    let ownedSlicePath ← try
      let (hownNm, dsz) ← findOwnedHeapBlock ig bDst
      let (hshNm, ssz, wSrc) ← findSharedBlock ig bSrc
      pure (some (hownNm, dsz, hshNm, ssz, wSrc))
    catch _ => pure none
    if let some (hownNm, dsz, hshNm, ssz, wSrc) := ownedSlicePath then
      let dszStx ← Lean.Elab.Term.exprToSyntax dsz
      let sszStx ← Lean.Elab.Term.exprToSyntax ssz
      let wSrcStx ← Lean.Elab.Term.exprToSyntax wSrc
      let dstBsStx ← Lean.Elab.Term.exprToSyntax fullDst
      let hown := mkIdent hownNm
      let hsh := mkIdent hshNm
      let _ := offDst
      discard <| expectSome "bindRet for memcpy"
        (← evalTo `wp_hret (← mkAppM ``Logic.bindRet #[tysL, env, dst?, v0]))
      evalTactic (← `(tactic|
        iapply Logic.wpA_memcpy_owned_slice (sym := $symStx) (va := $vaStx)
          (dsz := $dszStx) (ssz := $sszStx) (wSrc := $wSrcStx)
          (n := $nStx) (dstBs := $dstBsStx) (srcBs := $srcBsStx)
          $H rfl (by first | rfl | assumption)
          (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
          $hcast (by first | rfl | simp [*]) (by first | omega | (simp [*]; try omega)) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) $hret))
      evalTactic (← `(tactic| isplit))
      evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
      evalTactic (← `(tactic| isplitl [$hown:ident]))
      evalTactic (← `(tactic| iexact $hown:ident))
      evalTactic (← `(tactic| isplitl [$hbsDst:ident]))
      evalTactic (← `(tactic| iexact $hbsDst:ident))
      evalTactic (← `(tactic| isplitl [$hsh:ident]))
      evalTactic (← `(tactic| iexact $hsh:ident))
      evalTactic (← `(tactic| isplitl [$hbsSrc:ident]))
      evalTactic (← `(tactic| iexact $hbsSrc:ident))
      evalTactic (← `(tactic| (iintro !> $hown:ident $hbsDst:ident $hsh:ident $hbsSrc:ident; clear $hret $allClear*)))
    else
      let mut foundM : Option (Name × Expr × Name × Expr × Expr) := none
      for (name, ty) in hypList ig.hyps do
        let ty ← instantiateMVars ty
        if ty.getAppFn.isConstOf ``Logic.lift then
          let M := ty.appArg!
          if let some (hmNm, dsz, ssz) ← findMemcpyBridge M bDst bSrc then
            foundM := some (name, M, hmNm, dsz, ssz)
            break
      let some (hMNm, M, hmNm, dsz, ssz) := foundM
        | throwError "wp_memcpy: no `c99BlockOwned`+`c99SharedBlock` or `lift M` bridge found"
      let _ := offDst
      let hM := mkIdent hMNm
      let hm := mkIdent hmNm
      let MStx ← Lean.Elab.Term.exprToSyntax M
      let dszStx ← Lean.Elab.Term.exprToSyntax dsz
      let sszStx ← Lean.Elab.Term.exprToSyntax ssz
      let dstBsStx ← Lean.Elab.Term.exprToSyntax fullDst
      discard <| expectSome "bindRet for memcpy"
        (← evalTo `wp_hret (← mkAppM ``Logic.bindRet #[tysL, env, dst?, v0]))
      evalTactic (← `(tactic|
        iapply Logic.wpA_memcpy_slice (sym := $symStx) (va := $vaStx) (dsz := $dszStx) (ssz := $sszStx)
          (n := $nStx) (dstBs := $dstBsStx) (srcBs := $srcBsStx) $MStx
          $H $hm rfl (by first | rfl | assumption)
          (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
          $hcast (by first | rfl | simp [*]) (by first | omega | (simp [*]; try omega)) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) $hret))
      evalTactic (← `(tactic| isplit))
      evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
      evalTactic (← `(tactic| isplitl [$hM:ident]))
      evalTactic (← `(tactic| iexact $hM:ident))
      evalTactic (← `(tactic| isplitl [$hbsDst:ident]))
      evalTactic (← `(tactic| iexact $hbsDst:ident))
      evalTactic (← `(tactic| isplitl [$hbsSrc:ident]))
      evalTactic (← `(tactic| iexact $hbsSrc:ident))
      evalTactic (← `(tactic| (iintro !> $hM:ident $hbsDst:ident $hbsSrc:ident; clear $hret $allClear*)))

/-- `wp_memset H`: step through `memset(dst, c, n)` on a writable byte slice using
`H : MemStrAxioms (c99Logic (extRel ext))`. Updates the destination byte slice in place and
preserves the writable metadata resource. -/
elab "wp_memset " H:term:max : tactic => withMainContext do
  let (ig, tysL, env, dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_memset"
  unless vals.length == 3 do
    throwError "wp_memset: expected 3 arguments, got {vals.length}"
  let v0 ← whnfR vals[0]!
  let v1 ← whnfR vals[1]!
  let v2 ← whnfR vals[2]!
  unless v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 &&
      v1.isAppOfArity ``Logic.Interface.AbsVal.int 2 &&
      v2.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
    throwError "wp_memset: unexpected argument shapes"
  let bDst := v0.getArg! 0
  let nExpr ← pickNatExpr (v2.getArg! 1)
  let (hbsDstNm, _, fullDst) ← findByteSlice ig bDst
  let (hMNm, M, hMTerm, dsz) ← findBlockWritableMeta ig bDst
  let isZero ← isDefEq (v1.getArg! 1) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
  let nStx ← Lean.Elab.Term.exprToSyntax nExpr
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let MStx ← Lean.Elab.Term.exprToSyntax M
  let dszStx ← Lean.Elab.Term.exprToSyntax dsz
  let dstBsStx ← Lean.Elab.Term.exprToSyntax fullDst
  let hM := mkIdent hMNm
  let hbsDst := mkIdent hbsDstNm
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  let hret := mkIdent `wp_hret
  let rule := mkIdent (if isZero then ``Logic.wpA_memset_zero_slice else ``Logic.wpA_memset_slice)
  discard <| expectSome "bindRet for memset"
    (← evalTo `wp_hret (← mkAppM ``Logic.bindRet #[tysL, env, dst?, v0]))
  evalTactic (← `(tactic|
    iapply $rule:ident (sym := $symStx) (va := $vaStx) (dsz := $dszStx)
      (n := $nStx) (dstBs := $dstBsStx) $MStx
      $H ($hMTerm) rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast (by first | omega | (simp [*]; try omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) $hret))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| isplitl [$hM:ident]))
  evalTactic (← `(tactic| iexact $hM:ident))
  evalTactic (← `(tactic| isplitl [$hbsDst:ident]))
  evalTactic (← `(tactic| iexact $hbsDst:ident))
  evalTactic (← `(tactic| (iintro !> $hM:ident $hbsDst:ident; clear $hret $allClear*)))

/-- `wp_memmove H`: step through intra-block `memmove(b + dstOff, b + srcOff, n)` on an owned
heap block using `H : MemStrAxioms (c99Logic (extRel ext))`. Updates the byte slice in place with
`spliceOptBytes`. -/
elab "wp_memmove " H:term:max : tactic => withMainContext do
  let (ig, tysL, env, dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_memmove"
  unless vals.length == 3 do
    throwError "wp_memmove: expected 3 arguments, got {vals.length}"
  let v0 ← whnfR vals[0]!
  let v1 ← whnfR vals[1]!
  let v2 ← whnfR vals[2]!
  unless v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 &&
      v1.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 &&
      v2.isAppOfArity ``Logic.Interface.AbsVal.int 2 do
    throwError "wp_memmove: unexpected argument shapes"
  let b := v0.getArg! 0
  let dstOff ← pickNatExpr (v0.getArg! 1)
  let srcOff ← pickNatExpr (v1.getArg! 1)
  let nExpr ← pickNatExpr (v2.getArg! 1)
  let (hownNm, sz) ← findOwnedHeapBlock ig b
  let (hbsNm, _, fullBs) ← findByteSlice ig b
  let dstOffStx ← Lean.Elab.Term.exprToSyntax dstOff
  let srcOffStx ← Lean.Elab.Term.exprToSyntax srcOff
  let nStx ← Lean.Elab.Term.exprToSyntax nExpr
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let szStx ← Lean.Elab.Term.exprToSyntax sz
  let fullBsStx ← Lean.Elab.Term.exprToSyntax fullBs
  let hown := mkIdent hownNm
  let hbs := mkIdent hbsNm
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  let hret := mkIdent `wp_hret
  let dstOffInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some dstOff]
  let retVal ← mkAppM ``Logic.Interface.AbsVal.ptr #[b, dstOffInt, v0.getArg! 2, v0.getArg! 3]
  discard <| expectSome "bindRet for memmove"
    (← evalTo `wp_hret (← mkAppM ``Logic.bindRet #[tysL, env, dst?, retVal]))
  evalTactic (← `(tactic|
    iapply Logic.wpA_memmove_owned (sym := $symStx) (va := $vaStx) (sz := $szStx)
      (dstOff := $dstOffStx) (srcOff := $srcOffStx) (n := $nStx) (fullBs := $fullBsStx)
      $H rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by simp [*]; try omega) (by simp [*]; try omega) $hret))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| isplitl [$hown:ident]))
  evalTactic (← `(tactic| iexact $hown:ident))
  evalTactic (← `(tactic| isplitl [$hbs:ident]))
  evalTactic (← `(tactic| iexact $hbs:ident))
  evalTactic (← `(tactic| (iintro !> $hown:ident $hbs:ident; clear $hret $allClear*)))

/-- `wp_strlen H`: step through `dst = strlen(src)` on a NUL-terminated byte slice backed by any
readable metadata (`c99SharedBlock`, `c99BlockOwned`, `c99WritableBlock`, `c99ReadableBlock`, or
`lift M`) using `H : MemStrAxioms (c99Logic (extRel ext))`. -/
elab "wp_strlen " H:term:max : tactic => withMainContext do
  let (ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_strlen"
  unless vals.length == 1 do
    throwError "wp_strlen: expected 1 argument, got {vals.length}"
  let v0 ← whnfR vals[0]!
  unless v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
    throwError "wp_strlen: argument is not a pointer:{indentExpr v0}"
  let bSrc := v0.getArg! 0
  let (hMNm, M, hMTerm, ssz) ← findBlockReadableMeta ig bSrc
  let (hbsNm, _, fullBs) ← findByteSlice ig bSrc
  let some (pfx, _) := splitAppendExpr fullBs
    | throwError "wp_strlen: byte slice is not `str.map some ++ [some 0]`:{indentExpr fullBs}"
  unless pfx.isAppOfArity ``List.map 4 do
    throwError "wp_strlen: prefix of byte slice is not `List.map some str`:{indentExpr pfx}"
  let strExpr := pfx.getArg! 3
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let MStx ← Lean.Elab.Term.exprToSyntax M
  let sszStx ← Lean.Elab.Term.exprToSyntax ssz
  let strStx ← Lean.Elab.Term.exprToSyntax strExpr
  let hM := mkIdent hMNm
  let hbs := mkIdent hbsNm
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    iapply Logic.wpA_strlen_meta (sym := $symStx) (va := $vaStx) (ssz := $sszStx) (str := $strStx)
      $MStx $H ($hMTerm) rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast (by assumption) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp (disch := omega) [Logic.Interface.castLocal, List.lookup_cons, c_vc, *])))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| isplitl [$hM:ident]))
  evalTactic (← `(tactic| iexact $hM:ident))
  evalTactic (← `(tactic| isplitl [$hbs:ident]))
  evalTactic (← `(tactic| iexact $hbs:ident))
  evalTactic (← `(tactic| (iintro !> $hM:ident $hbs:ident; clear $allClear*)))

/-- `wp_fcntl H`: step through `dst = fcntl(fd, F_GETFD)` using `H : c99ExtValid … "fcntl" …`.
Leaves `∀ r, ⌜r = -1 ∨ (0 ≤ r ∧ r ≤ IntKind.i32.maxVal)⌝ -∗ wpA …` for the caller to `iintro`. -/
elab "wp_fcntl " H:term:max : tactic => withMainContext do
  let (_ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_fcntl"
  unless vals.length == 2 do
    throwError "wp_fcntl: expected 2 arguments, got {vals.length}"
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    iapply Logic.wpA_fcntl_getfd (sym := $symStx) (va := $vaStx)
      $H rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast
      (by intro r hr
          have : -2147483648 ≤ r ∧ r ≤ 2147483647 := by
            simp only [Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits, ↓reduceIte] at hr; omega
          simp (disch := omega) [Logic.Interface.castLocal, List.lookup_cons, c_vc])))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| (iintro !>; clear $allClear*)))

/-- `wp_open H`: step through `dst = open(path, flags)` on a `.rodata` string literal using
`H : c99ExtValid … "open" …`. Leaves `∀ fd bs', ⌜…⌝ -∗ lift (c99IsRoCStr p bs') -∗ wpA …`. -/
elab "wp_open " H:term:max : tactic => withMainContext do
  let (ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_open"
  unless vals.length == 2 do
    throwError "wp_open: expected 2 arguments, got {vals.length}"
  let (hroNm, bs) ← findRoCStrByPtr ig vals[0]!
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let bsStx ← Lean.Elab.Term.exprToSyntax bs
  let hro := mkIdent hroNm
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    iapply Logic.wpA_open_cstr (sym := $symStx) (va := $vaStx) (bs := $bsStx)
      $H rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast (by decide) (by decide)
      (by intro fd hlo hhi
          simp only [Core.IntKind.minVal, Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits,
            ↓reduceIte] at hlo hhi
          simp (disch := omega) [Logic.Interface.castLocal, List.lookup_cons, c_vc])))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| isplitl [$hro:ident]))
  evalTactic (← `(tactic| iexact $hro:ident))
  evalTactic (← `(tactic| (iintro !>; clear $allClear*)))

/-- `wp_signal H`: step through `dst = signal(signum, SIG_IGN)` using `H : c99ExtValid … "signal" …`. -/
elab "wp_signal " H:term:max : tactic => withMainContext do
  let (_ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_signal"
  unless vals.length == 2 do
    throwError "wp_signal: expected 2 arguments, got {vals.length}"
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  let rvNm := mkIdent (← mkFreshUserName `rvSig)
  evalTactic (← `(tactic|
    iapply Logic.wpA_signal_ign (sym := $symStx) (va := $vaStx)
      $H rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      rfl $hcast
      (by intro rv hrv
          rcases hrv with heq | ⟨s, sig', heq, hsig'⟩
          · subst heq
            simp [Logic.Interface.castLocal, List.lookup_cons, c_vc]
          · subst heq
            simp [Logic.Interface.castLocal, List.lookup_cons,
              Logic.Interface.PureEval.evalCast, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?, hsig'])))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| (iintro !> %$rvNm; clear $allClear*)))

/-- `wp_strcmp H`: step through `dst = strcmp(s1, s2)` on two disjoint NUL-terminated byte slices
backed by readable metadata using `H : MemStrAxioms (c99Logic (extRel ext))`. Leaves
`∀ r, ⌜…⌝ -∗ lift M1 -∗ lift bs1 -∗ lift M2 -∗ lift bs2 -∗ wpA …`. -/
elab "wp_strcmp " H:term:max : tactic => withMainContext do
  let (ig, _tysL, _env, _dst?, sym, va, vals, evalListTac, allClear) ← evalLibcCall "wp_strcmp"
  unless vals.length == 2 do
    throwError "wp_strcmp: expected 2 arguments, got {vals.length}"
  let v0 ← whnfR vals[0]!
  let v1 ← whnfR vals[1]!
  unless v0.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 &&
      v1.isAppOfArity ``Logic.Interface.AbsVal.ptr 4 do
    throwError "wp_strcmp: arguments must be pointers"
  let b1 := v0.getArg! 0
  let b2 := v1.getArg! 0
  let (hM1Nm, M1, hM1Term, sz1) ← findBlockReadableMeta ig b1
  let (hM2Nm, M2, hM2Term, sz2) ← findBlockReadableMeta ig b2
  let (hbs1Nm, _, fullBs1) ← findByteSlice ig b1
  let (hbs2Nm, _, fullBs2) ← findByteSlice ig b2
  let some (pfx1, _) := splitAppendExpr fullBs1
    | throwError "wp_strcmp: first byte slice is not `s1.map some ++ [some 0]`"
  let some (pfx2, _) := splitAppendExpr fullBs2
    | throwError "wp_strcmp: second byte slice is not `s2.map some ++ [some 0]`"
  unless pfx1.isAppOfArity ``List.map 4 && pfx2.isAppOfArity ``List.map 4 do
    throwError "wp_strcmp: byte slices must have `List.map some s` prefixes"
  let s1Stx ← Lean.Elab.Term.exprToSyntax (pfx1.getArg! 3)
  let s2Stx ← Lean.Elab.Term.exprToSyntax (pfx2.getArg! 3)
  let symStx ← Lean.Elab.Term.exprToSyntax sym
  let vaStx ← Lean.Elab.Term.exprToSyntax va
  let M1Stx ← Lean.Elab.Term.exprToSyntax M1
  let M2Stx ← Lean.Elab.Term.exprToSyntax M2
  let sz1Stx ← Lean.Elab.Term.exprToSyntax sz1
  let sz2Stx ← Lean.Elab.Term.exprToSyntax sz2
  let hM1 := mkIdent hM1Nm
  let hM2 := mkIdent hM2Nm
  let hbs1 := mkIdent hbs1Nm
  let hbs2 := mkIdent hbs2Nm
  let he := mkIdent `wp_he
  let hcast := mkIdent `wp_hcast
  evalTactic (← `(tactic|
    iapply Logic.wpA_strcmp_sep (sym := $symStx) (va := $vaStx)
      (sz1 := $sz1Stx) (sz2 := $sz2Stx) (s1 := $s1Stx) (s2 := $s2Stx)
      $M1Stx $M2Stx $H ($hM1Term) ($hM2Term) rfl (by first | rfl | assumption)
      (by first | decide | exact (rfl : (_ : Nat) = _) | exact Nat.le_of_ble_eq_true rfl)
      $hcast (by assumption) (by assumption) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by intro r hlo hhi
          simp only [Core.IntKind.minVal, Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits,
            ↓reduceIte] at hlo hhi
          simp (disch := omega) [Logic.Interface.castLocal, List.lookup_cons, c_vc])))
  evalTactic (← `(tactic| isplit))
  evalTactic (← `(tactic| (isplit; (iapply Logic.evalA_pure $he); $evalListTac:tactic)))
  evalTactic (← `(tactic| isplitl [$hM1:ident]))
  evalTactic (← `(tactic| iexact $hM1:ident))
  evalTactic (← `(tactic| isplitl [$hbs1:ident]))
  evalTactic (← `(tactic| iexact $hbs1:ident))
  evalTactic (← `(tactic| isplitl [$hM2:ident]))
  evalTactic (← `(tactic| iexact $hM2:ident))
  evalTactic (← `(tactic| isplitl [$hbs2:ident]))
  evalTactic (← `(tactic| iexact $hbs2:ident))
  evalTactic (← `(tactic| (iintro !>; clear $allClear*)))

end Logic.Auto
