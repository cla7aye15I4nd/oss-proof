import SepLogic.Spec
import SepLogic.Slot

/-!
# Symbolic-Execution Rules (`SepLogic.Rules`)

One rule per kind of step that touches memory or consults the spec table. Every rule
has the shape "symbolic state `St m atoms F` + small side conditions ⇒ it suffices to
continue from the next state with an updated symbolic state", holds at every index,
and never exposes `Mem` to the user. Steps that touch neither are discharged by
`SafeN.of_det rfl`.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Pure helper facts -/

theorem readPlace_scalar {tags : TypeEnv} {m : Mem} {mods : ModSet} {b : BlockId} {off : Int64}
    {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk)
    (hmods : mods.conflicts b off (sizeofTy tags ty) = false)
    (hrd : readVal tags m b off ty = some v) :
    readPlace tags m mods .rval b off ty = some (.rval v ty.decay) := by
  unfold scalarKind? at hsk
  unfold readPlace
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk <;> simp [hmods, hrd]

/-- A scalar field reached through an allocation address has the value stored at its offset. -/
theorem readField?_scalar_layout {tags m b off tag fld foff fty sk}
    (hfl : fieldLayout? tags (.structTy tag) fld = some (foff, fty))
    (hsk : scalarKind? fty = some sk) :
    C99.Spec.readField? tags m (.ptr b off) tag fld =
      readVal tags m b (Int64.ofInt (off.toInt + foff)) fty := by
  simp only [C99.Spec.readField?, PtrOrigin.covers, Option.all_none, guard_true, hfl, bind, Option.bind_some]
  rw [readSelection_scalar_root (isArray_of_scalar hsk)]
  unfold scalarKind? at hsk
  cases hu : fty.unqual <;> rw [hu] at hsk <;> simp at hsk
  all_goals
    simp only [readPlace, hu, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]
    cases readVal tags m b (Int64.ofInt (off.toInt + foff)) fty <;> rfl

/-- Load a scalar through an allocation address, including selection of a scalar field. -/
theorem readSelection_scalar {tags m} {mods : ModSet} {fs b off ty sk v field}
    (hsk : scalarKind? ty = some sk) (hmods : mods.conflicts b off (sizeofTy tags ty) = false)
    (hrd : readVal tags m b off ty = some v) :
    readSelection tags m mods .rval fs b off ty none field = some (.rval v ty.decay) := by
  rw [readSelection_scalar_root (isArray_of_scalar hsk)]
  exact readPlace_scalar hsk hmods hrd

theorem writePlace_scalar {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64}
    {ty vty : CTy} {sk : ScalarKind} {v cv : Val}
    (hsk : scalarKind? ty = some sk)
    (hcast : castVal m ty v = some cv)
    (hwr : writeVal m b off ty cv = some m') :
    writePlace tags m b off ty (.rval v vty) = some (.rval cv ty, m') := by
  unfold scalarKind? at hsk
  unfold writePlace
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk <;> simp [hcast, hwr]

/-- A value produced by a cast to a scalar type is canonical for that type. -/
theorem castVal_canon {m : Mem} {ty : CTy} {sk : ScalarKind} {v cv : Val}
    (hsk : scalarKind? ty = some sk) (hcast : castVal m ty v = some cv) : Canon sk cv := by
  unfold scalarKind? at hsk
  unfold castVal at hcast
  cases hu : ty.unqual <;> rw [hu] at hsk <;> simp at hsk
  · subst hsk
    simp only [hu, CTy.isVoid, CTy.unqual, CTy.intKind?] at hcast
    cases v <;> simp [ofIntCast] at hcast
    · subst hcast; rfl
    · obtain ⟨a, _, rfl⟩ := hcast; rfl
    · subst hcast; rfl
  · subst hsk
    simp only [hu, CTy.isVoid, CTy.unqual, CTy.intKind?] at hcast
    cases v <;> simp at hcast
    · obtain ⟨_, rfl⟩ := hcast; trivial
    · subst hcast; trivial
    · subst hcast; trivial
  · subst hsk
    simp only [hu, CTy.isVoid, CTy.unqual, CTy.intKind?] at hcast
    cases v <;> simp [ofIntCast] at hcast
    · subst hcast; rfl
    · obtain ⟨a, _, rfl⟩ := hcast; rfl
    · subst hcast; rfl
  · subst hsk
    simp only [hu, CTy.isVoid, CTy.unqual, CTy.intKind?] at hcast
    cases v <;> simp at hcast
    · obtain ⟨_, rfl⟩ := hcast; trivial
    · subst hcast; trivial
    · subst hcast; trivial

theorem freeStack_append (m : Mem) (as bs : List BlockId) :
    (m.freeStack as).freeStack bs = m.freeStack (as ++ bs) := by
  induction as generalizing m with
  | nil => rw [freeStack_nil]; rfl
  | cons a as ih =>
    rw [freeStack_cons m a as, ih, List.cons_append, freeStack_cons m a (as ++ bs)]

/-- What `return` unwinds to, independently of the memory. -/
def retInfo : List BlockId → Cont →
    Option (Env × List BlockId × CTy × List BlockId × List ExprFrame × ExprCtx × Cont)
  | blks, .stmts _ rest => retInfo blks rest
  | blks, .loop _ _ _ _ rest => retInfo blks rest
  | blks, .switchCont rest => retInfo blks rest
  | blks, .blockEnd _ savedBlks rest =>
    (retInfo savedBlks rest).map fun (re, rb, rt, acc, fs, ctx, rk) => (re, rb, rt, blks ++ acc, fs, ctx, rk)
  | blks, .callFrame re rb rt _ fs ctx rest => some (re, rb, rt, blks, fs, ctx, rest)
  | _, .stop _ => none

theorem unwindReturn_eq (m : Mem) (blks : List BlockId) (k : Cont) :
    unwindReturn m blks k =
      (retInfo blks k).map fun (re, rb, rt, acc, fs, ctx, rk) =>
        (re, rb, rt, m.freeStack acc, fs, ctx, rk) := by
  induction k generalizing m blks with
  | stop _ => rfl
  | stmts _ rest ih => simpa [unwindReturn, retInfo] using ih m blks
  | loop _ _ _ _ rest ih => simpa [unwindReturn, retInfo] using ih m blks
  | switchCont rest ih => simpa [unwindReturn, retInfo] using ih m blks
  | blockEnd _ savedBlks rest ih =>
    simp only [unwindReturn, retInfo, ih]
    cases retInfo savedBlks rest with
    | none => rfl
    | some r =>
      obtain ⟨re, rb, rt, acc, fs, ctx, rk⟩ := r
      simp [freeStack_append]
  | callFrame _ _ _ _ _ _ _ _ => rfl

/-- What `break` unwinds to, independently of the memory. -/
def breakInfo : Env → List BlockId → Cont → Option (Env × List BlockId × List BlockId × Cont)
  | env, blks, .stmts _ rest => breakInfo env blks rest
  | _, blks, .blockEnd savedEnv savedBlks rest =>
    (breakInfo savedEnv savedBlks rest).map fun (e, b, acc, k) => (e, b, blks ++ acc, k)
  | env, blks, .loop _ _ _ _ rest => some (env, blks, [], rest)
  | env, blks, .switchCont rest => some (env, blks, [], rest)
  | _, _, .stop _ => none
  | _, _, .callFrame _ _ _ _ _ _ _ => none

theorem unwindBreak_eq (m : Mem) (env : Env) (blks : List BlockId) (k : Cont) :
    unwindBreak m env blks k =
      (breakInfo env blks k).map fun (e, b, acc, k') => (e, b, m.freeStack acc, k') := by
  induction k generalizing m env blks with
  | stop _ => rfl
  | stmts _ rest ih => simpa [unwindBreak, breakInfo] using ih m env blks
  | loop _ _ _ _ rest ih => simp [unwindBreak, breakInfo, freeStack_nil]
  | switchCont rest ih => simp [unwindBreak, breakInfo, freeStack_nil]
  | blockEnd savedEnv savedBlks rest ih =>
    simp only [unwindBreak, breakInfo, ih]
    cases breakInfo savedEnv savedBlks rest with
    | none => rfl
    | some r =>
      obtain ⟨e, b, acc, k'⟩ := r
      simp [freeStack_append]
  | callFrame _ _ _ _ _ _ _ _ => rfl

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Variables -/

/-- Read a scalar variable. -/
theorem SafeN.read_var {n : Nat} {x : String} {b : BlockId} {ty : CTy} {kd : AllocKind}
    {v : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = some (b, ty))
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some v)))
    (hsk : scalarKind? ty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.rval v ty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, readPlace_scalar hsk hmods (hS.slot_read hi)]

/-- Read through a pointer to a scalar object. -/
theorem SafeN.read_deref {n : Nat} {b : BlockId} {ty el pty : CTy} {kd : AllocKind}
    {v : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hpty : pty.unqual = .ptr el)
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some v)))
    (hel : el.unqual = ty.unqual)
    (hsk : scalarKind? ty = some sk)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags el) = false)
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) pty) (.derefF .rval :: fs)) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  have hske : scalarKind? el = some sk := by
    unfold scalarKind? at hsk ⊢; rw [hel]; exact hsk
  have hrd : readVal prog.tags m b 0 el = some v := by
    rw [← readVal_unqual, hel, readVal_unqual]; exact hS.slot_read hi
  unfold stepExprPure
  simp [hpty, readSelection_scalar hske hmods hrd]

/-- The size of a typed expression is computed without evaluating the expression. -/
theorem SafeN.sizeof_expr {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {e : CExpr} {ty : CTy} {size : Nat} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (ht : exprType? p.tags env p.fnProtos e = some ty) (hs : sizeofTy p.tags ty = size)
    (hk : SafeN p cfg ext n (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 size)) (.int .u64)) fs) ctx mods)
      env blks m os k)) :
    SafeN p cfg ext n (.running (.expr (.eval .rval (.sizeOfExpr e) fs) ctx mods) env blks m os k) := by
  apply SafeN.of_exprPure _ hk
  simp [stepExprPure, ht, hs]

theorem exprType_var_of_binding {p : Prog} {env : Env} {x : String} {b : BlockId} {ty : CTy}
    (h : env.lookup x = some (b,ty)) : exprType? p.tags env p.fnProtos (.var x) = some ty := by
  simp [exprType?, h]

/-- Plain assignment to a scalar object. -/
theorem SafeN.assign {n : Nat} {b : BlockId} {ty vty : CTy} {kd : AllocKind}
    {v0 : Option Val} {v cv : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty v0))
    (hsk : scalarKind? ty = some sk) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hcast : castVal m ty v = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some cv))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv ty) fs) ctx (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF .eq b 0 ty :: fs)) ctx mods) env blks m os k) := by
  have hcan := castVal_canon hsk hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.slot_write hi hsk rfl hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, assignOpToBin?, writePlace_scalar hsk hcast hwr]

/-- Compound assignment (`+=`, `<<=`, …) to a scalar object. -/
theorem SafeN.assign_op {n : Nat} {b : BlockId} {ty vty nty : CTy} {kd : AllocKind}
    {op : AssignOp} {bop : BinOp}
    {old v nv cv : Val} {sk : ScalarKind} {i : Nat} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hbop : assignOpToBin? op = some bop)
    (hS : St m atoms F)
    (hi : nth? atoms i = some (slot prog.tags kd b ty (some old)))
    (hsk : scalarKind? ty = some sk) (hnc : ty.isConst = false)
    (hmods : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hop : applyBinary cfg prog.tags m bop old ty v vty = some (nv, nty))
    (hcast : castVal m ty nv = some cv)
    (hk : ∀ m', St m' (replaceAt atoms i (slot prog.tags kd b ty (some cv))) F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval cv ty) fs) ctx (⟨b, 0, sizeofTy prog.tags ty⟩ :: mods))
          env blks m' os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.assignRhsF op b 0 ty :: fs)) ctx mods) env blks m os k) := by
  have hcan := castVal_canon hsk hcast
  obtain ⟨m', hwr, hS', _⟩ := hS.slot_write hi hsk rfl hnc hcan.storable
  rw [canonVal_of_canon hcan] at hS'
  refine SafeN.of_exprPure ?_ (hk m' hS')
  unfold stepExprPure
  simp [hmods, hbop, hS.slot_read hi, hop, writePlace_scalar hsk hcast hwr]

/-! ## Pure operators whose result needs a side condition -/

theorem SafeN.binop {n : Nat} {op : BinOp} {v1 v2 rv : Val} {t1 t2 rt : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hop : applyBinary cfg prog.tags m op v1 t1 v2 t2 = some (rv, rt))
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.rval rv rt) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v2 t2) (.binRhsF op v1 t1 :: fs)) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hop]

theorem SafeN.cast {n : Nat} {v cv : Val} {vty ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hcast : castVal m ty v = some cv)
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.rval cv ty) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.castF ty :: fs)) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hcast]

theorem SafeN.unop {n : Nat} {op : UnOp} {v rv : Val} {vty rt : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hop : evalUnary op v = some (rv, rt))
    (hk : SafeN prog cfg ext n (.running (.expr (.ret (.rval rv rt) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v vty) (.unaryF op :: fs)) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hop]

/-- `sizeof(T)` for a scalar type. `sizeofTy` is defined by well-founded recursion and
does not reduce in the kernel, so the literal is produced here. -/
theorem SafeN.size_of {n : Nat} {ty : CTy} {sk : ScalarKind}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hsk : scalarKind? ty = some sk)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 sk.bytes)) (.int .u64)) fs) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.sizeOfTy ty) fs) ctx mods) env blks m os k) := by
  have hk' : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (sizeofTy prog.tags ty))) (.int .u64))
        fs) ctx mods) env blks m os k) := by
    rw [sizeofTy_scalar prog.tags hsk]; exact hk
  exact SafeN.of_det rfl hk'

/-! ## Structural steps that must not inspect a symbolic value

`stepDet` and `stepExprPure` are compiled to decision trees that may scrutinise the
value on top of the expression stack before the frame below it, so `rfl` gets stuck
when that value is a variable. These rules state the step for an arbitrary value. -/

theorem SafeN.bin_lhs {n : Nat} {op : BinOp} {r : CExpr} {v1 : Val} {t1 : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hk : SafeN prog cfg ext n
      (.running (.expr (.eval .rval r (.binRhsF op v1 t1 :: fs)) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v1 t1) (.binLhsF op r :: fs)) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp

theorem SafeN.call_arg_next {n : Nat} {sym : String} {fnTy : CTy} {done : List (Val × CTy)}
    {arg : CExpr} {rest : List CExpr} {v : Val} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hk : SafeN prog cfg ext n
      (.running (.expr (.eval .rval arg (.callArgF sym fnTy (done ++ [(v, ty)]) rest :: fs)) ctx mods)
        env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done (arg :: rest) :: fs)) ctx mods)
        env blks m os k) := by
  refine SafeN.of_det ?_ hk
  cases v <;> rfl

theorem SafeN.discard {n : Nat} {v : Val} {ty : CTy}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hk : SafeN prog cfg ext n (.running (.stmt .nop) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.ret (.rval v ty) []) .discard mods) env blks m os k) := by
  refine SafeN.of_det ?_ hk
  cases v <;> rfl

theorem stepDet_callArg_last (sym : String) (fnTy : CTy) (done : List (Val × CTy)) (v : Val)
    (ty : CTy) (fs : List ExprFrame) (ctx : ExprCtx) (mods : ModSet) (env : Env)
    (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    stepDet prog cfg
      (.running (.expr (.ret (.rval v ty) (.callArgF sym fnTy done [] :: fs)) ctx mods) env blks m os k) =
      some (.callFn sym fnTy (done ++ [(v, ty)]) fs ctx env blks m os k) := by
  cases v <;> rfl

theorem stepDet_varInit (d : VarDecl) (rest : List VarDecl) (v : Val) (ty : CTy) (mods : ModSet)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    stepDet prog cfg (.running (.expr (.ret (.rval v ty) []) (.varInit d rest) mods) env blks m os k) =
      some (.allocLocal d (some (.rval v ty)) rest env blks m os k) := by
  cases v <;> rfl

/-! ## Declarations and scopes -/

/-- Allocate an uninitialised automatic object whose size is representable. -/
theorem SafeN.decl_storage {n : Nat} {s : RunState} {d : VarDecl} {rest : List VarDecl}
    {atoms : List HProp} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hS : St m atoms F)
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hk : ∀ m1, St m1 (slot prog.tags .stack m.nextBlock d.ty none :: atoms) F →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, m.nextBlock, d.ty) :: env) (m.nextBlock :: blks) m1 os k)) :
    SafeN prog cfg ext n s := by
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := by omega
  refine SafeN.of_localDecl_none hd hsz hal ?_
  intro base bid m1 hba halloc
  obtain ⟨rfl, hS1, _⟩ := St.alloc_slot hS halloc
  exact hk m1 hS1

/-- Declare an uninitialised scalar local. -/
theorem SafeN.decl_none {n : Nat} {s : RunState} {d : VarDecl} {rest : List VarDecl}
    {sk : ScalarKind} {atoms : List HProp} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d none rest env blks m os k))
    (hS : St m atoms F)
    (hsk : scalarKind? d.ty = some sk)
    (hk : ∀ m1, St m1 (slot prog.tags .stack m.nextBlock d.ty none :: atoms) F →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, m.nextBlock, d.ty) :: env) (m.nextBlock :: blks) m1 os k)) :
    SafeN prog cfg ext n s := by
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    rw [sizeofTy_scalar prog.tags hsk]
    have := sk.bytes_lt; have := sk.bytes_pos
    omega
  exact SafeN.decl_storage hd hS hsz hk

/-- Declare a scalar local with an initialiser. -/
theorem SafeN.decl_some {n : Nat} {s : RunState} {d : VarDecl} {rest : List VarDecl}
    {v cv : Val} {vty : CTy} {sk : ScalarKind} {atoms : List HProp} {F : PMem}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (hd : stepDet prog cfg s = some (.allocLocal d (some (.rval v vty)) rest env blks m os k))
    (hS : St m atoms F)
    (hsk : scalarKind? d.ty = some sk)
    (hcast : ∀ m', castVal m' d.ty.stripConst v = some cv)
    (hk : ∀ m2, St m2 (slot prog.tags .stack m.nextBlock d.ty (some cv) :: atoms) F →
      SafeN prog cfg ext n
        (.running (.stmt (.decls rest)) ((d.name, m.nextBlock, d.ty) :: env) (m.nextBlock :: blks) m2 os k)) :
    SafeN prog cfg ext n s := by
  have hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit := by
    rw [sizeofTy_scalar prog.tags hsk]
    have := sk.bytes_lt; have := sk.bytes_pos
    omega
  have hal : 0 < max 1 (alignofTy prog.tags d.ty) := by omega
  refine SafeN.of_localDecl_some hd hsz hal ?_
  intro base bid m1 hba halloc
  obtain ⟨rfl, hS1, _⟩ := St.alloc_slot hS halloc
  have hsks : scalarKind? d.ty.stripConst = some sk := (scalarKind?_stripConst d.ty).trans hsk
  have hcan := castVal_canon hsks (hcast m1)
  obtain ⟨m2, hwr, hS2, _⟩ := St.slot_write (i := 0) (wty := d.ty.stripConst) hS1 rfl hsk
    (stripConst_unqual d.ty) (stripConst_isConst d.ty) hcan.storable
  rw [canonVal_of_canon hcan] at hS2
  exact ⟨_, m2, writePlace_scalar hsks (hcast m1) hwr, hk m2 hS2⟩

/-- Leave a block: its locals are popped. -/
theorem SafeN.block_end {n : Nat} {atoms atoms' : List HProp} {F : PMem}
    {env savedEnv : Env} {blks savedBlks : List BlockId} {m : Mem} {os : OSState} {rest : Cont}
    (hS : St m atoms F) (hp : PopSlots prog.tags blks atoms atoms')
    (hk : ∀ m', St m' atoms' F →
      SafeN prog cfg ext n (.running (.stmt .nop) savedEnv savedBlks m' os rest)) :
    SafeN prog cfg ext n (.running (.stmt .nop) env blks m os (.blockEnd savedEnv savedBlks rest)) :=
  SafeN.of_det (s' := .running (.stmt .nop) savedEnv savedBlks (m.freeStack blks) os rest) rfl
    (hk _ (hS.pops hp))

theorem stepDet_returnVal (rv : Val) (ty : CTy) (mods : ModSet)
    (env : Env) (blks : List BlockId) (m : Mem) (os : OSState) (k : Cont) :
    stepDet prog cfg (.running (.expr (.ret (.rval rv ty) []) .returnVal mods) env blks m os k) =
      if k.topRetTy.isVoid then some (.next (match unwindReturn m blks k with
        | some (re, rb, _, m', fs, rctx, rk) =>
          .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
        | none => .returned .void (m.freeStack blks) os))
      else (castVal m k.topRetTy rv).map fun cv => .next (match unwindReturn m blks k with
        | some (re, rb, _, m', fs, rctx, rk) =>
          .running (.expr (.ret (.rval cv k.topRetTy) fs) rctx []) re rb m' os rk
        | none => .returned cv (m.freeStack blks) os) := by
  cases rv <;> rfl

/-- `return e;` from a non-void function: every enclosing scope is popped. -/
theorem SafeN.return_val {n : Nat} {v cv : Val} {vty rt0 : CTy} {mods : ModSet}
    {atoms atoms' : List HProp} {F : PMem} {acc : List BlockId}
    {env re : Env} {blks rb : List BlockId} {m : Mem} {os : OSState} {k rk : Cont}
    {rfs : List ExprFrame} {rctx : ExprCtx}
    (hinfo : retInfo blks k = some (re, rb, rt0, acc, rfs, rctx, rk))
    (hvoid : k.topRetTy.isVoid = false)
    (hcast : castVal m k.topRetTy v = some cv)
    (hS : St m atoms F) (hp : PopSlots prog.tags acc atoms atoms')
    (hk : ∀ m', St m' atoms' F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval cv k.topRetTy) rfs) rctx []) re rb m' os rk)) :
    SafeN prog cfg ext n (.running (.expr (.ret (.rval v vty) []) .returnVal mods) env blks m os k) := by
  refine SafeN.of_det
    (s' := .running (.expr (.ret (.rval cv k.topRetTy) rfs) rctx []) re rb (m.freeStack acc) os rk)
    ?_ (hk _ (hS.pops hp))
  rw [stepDet_returnVal, unwindReturn_eq, hinfo]
  simp [hvoid, hcast]

/-- `return;` from a void function. -/
theorem SafeN.return_void {n : Nat} {rt0 : CTy}
    {atoms atoms' : List HProp} {F : PMem} {acc : List BlockId}
    {env re : Env} {blks rb : List BlockId} {m : Mem} {os : OSState} {k rk : Cont}
    {rfs : List ExprFrame} {rctx : ExprCtx}
    (hinfo : retInfo blks k = some (re, rb, rt0, acc, rfs, rctx, rk))
    (hvoid : k.topRetTy.isVoid = true)
    (hS : St m atoms F) (hp : PopSlots prog.tags acc atoms atoms')
    (hk : ∀ m', St m' atoms' F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval .void .void) rfs) rctx []) re rb m' os rk)) :
    SafeN prog cfg ext n (.running (.stmt (.returnStmt none)) env blks m os k) := by
  refine SafeN.of_det
    (s' := .running (.expr (.ret (.rval .void .void) rfs) rctx []) re rb (m.freeStack acc) os rk)
    ?_ (hk _ (hS.pops hp))
  have hd : stepDet prog cfg (.running (.stmt (.returnStmt none)) env blks m os k) =
      if k.topRetTy.isVoid then some (.next (match unwindReturn m blks k with
        | some (re, rb, _, m', fs, rctx, rk) =>
          .running (.expr (.ret (.rval .void .void) fs) rctx []) re rb m' os rk
        | none => .returned .void (m.freeStack blks) os))
      else none := rfl
  rw [hd, unwindReturn_eq, hinfo]
  simp [hvoid]

/-- Falling off the end of a function body. -/
theorem SafeN.fall_off {n : Nat} {rt : CTy} {body : CStmt}
    {atoms atoms' : List HProp} {F : PMem}
    {env re : Env} {blks rb : List BlockId} {m : Mem} {os : OSState} {rest : Cont}
    {fs : List ExprFrame} {ctx : ExprCtx}
    (hS : St m atoms F) (hp : PopSlots prog.tags blks atoms atoms')
    (hk : ∀ m', St m' atoms' F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (if rt.isVoid then .void else .undef) rt) fs) ctx []) re rb m' os rest)) :
    SafeN prog cfg ext n
      (.running (.stmt .nop) env blks m os (.callFrame re rb rt body fs ctx rest)) :=
  SafeN.of_det
    (s' := .running (.expr (.ret (.rval (if rt.isVoid then .void else .undef) rt) fs) ctx [])
      re rb (m.freeStack blks) os rest) rfl
    (hk _ (hS.pops hp))

/-- `break;` -/
theorem SafeN.break_stmt {n : Nat} {atoms atoms' : List HProp} {F : PMem} {acc : List BlockId}
    {env e' : Env} {blks b' : List BlockId} {m : Mem} {os : OSState} {k k' : Cont}
    (hinfo : breakInfo env blks k = some (e', b', acc, k'))
    (hS : St m atoms F) (hp : PopSlots prog.tags acc atoms atoms')
    (hk : ∀ m', St m' atoms' F → SafeN prog cfg ext n (.running (.stmt .nop) e' b' m' os k')) :
    SafeN prog cfg ext n (.running (.stmt .breakStmt) env blks m os k) := by
  refine SafeN.of_det (s' := .running (.stmt .nop) e' b' (m.freeStack acc) os k') ?_
    (hk _ (hS.pops hp))
  have hd : stepDet prog cfg (.running (.stmt .breakStmt) env blks m os k) =
      (unwindBreak m env blks k).map fun (e', b', m', k') =>
        .next (.running (.stmt .nop) e' b' m' os k') := rfl
  rw [hd, unwindBreak_eq, hinfo]
  rfl

/-- A string literal allocates a read-only block, which is simply not tracked. -/
theorem SafeN.str_lit {n : Nat} {str : String} {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hS : St m atoms F)
    (hk : ∀ bid m', St m' atoms F →
      SafeN prog cfg ext n
        (.running (.expr (.ret (.rval (.ptr bid 0) (.ptr (.const_ (.int .i8)))) fs) ctx mods)
          env blks m' os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.strLit str) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_strLit (str := str) rfl hsz ?_
  intro base bid m' halloc
  refine hk bid m' (hS.mono ?_)
  intro b blk hb
  have h2 : m' = (m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)).2 :=
    (congrArg Prod.snd halloc).symm
  subst h2
  rw [alloc_blocks_ne m _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some hb))]
  exact hb

/-! ## Control flow on symbolic integers -/

/-- `if` on an integer condition: two continuations. -/
theorem SafeN.branch_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {t f : CStmt} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont}
    (ht : bv.toNat ≠ 0 → SafeN prog cfg ext n (.running (.stmt t) env blks m os k))
    (hf : bv.toNat = 0 → SafeN prog cfg ext n (.running (.stmt f) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.branch t f) mods) env blks m os k) := by
  have hd : stepDet prog cfg
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.branch t f) mods) env blks m os k) =
      some (.next (.running (.stmt (if (bv.toNat != 0) then t else f)) env blks m os k)) := rfl
  by_cases h : bv.toNat = 0
  · have hc : (bv.toNat != 0) = false := by simp [h]
    rw [hc] at hd
    exact SafeN.of_det hd (hf h)
  · have hc : (bv.toNat != 0) = true := by simp [h]
    rw [hc] at hd
    exact SafeN.of_det hd (ht h)

theorem step_det_unique {s s1 s' : RunState}
    (hd : stepDet prog cfg s = some (.next s1)) (hstep : Step prog cfg ext s s') : s' = s1 := by
  cases hstep with
  | det hd' => rw [hd] at hd'; cases hd'; rfl
  | det_ub hd' => rw [hd] at hd'; cases hd'
  | readUndefInt hd' _ => rw [hd] at hd'; cases hd'
  | strLit hd' | localDecl hd' | localDecl_ub hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

/-- The loop condition (a `while` loop after its first test, or a `for` loop) on an
integer: enter the body, or leave the loop. -/
theorem SafeN.loop_cond_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy}
    {c : CExpr} {stp? : Option CExpr} {body : CStmt} {mods : ModSet} {env : Env}
    {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    (ht : bv.toNat ≠ 0 → SafeN prog cfg ext n
      (.running (.stmt body) env blks m os (.loop (some c) stp? body false k)))
    (hf : bv.toNat = 0 → SafeN prog cfg ext n (.running (.stmt .nop) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.forCond c stp? body) mods) env blks m os k) := by
  have hd : stepDet prog cfg
      (.running (.expr (.ret (.rval (.int kk bv) vty) []) (.forCond c stp? body) mods) env blks m os k) =
      some (.next (if (bv.toNat != 0) then
        .running (.stmt body) env blks m os (.loop (some c) stp? body false k)
        else .running (.stmt .nop) env blks m os k)) := rfl
  by_cases h : bv.toNat = 0
  · have hc : (bv.toNat != 0) = false := by simp [h]
    rw [hc] at hd
    exact SafeN.of_det hd (hf h)
  · have hc : (bv.toNat != 0) = true := by simp [h]
    rw [hc] at hd
    exact SafeN.of_det hd (ht h)

/-- Löb-style rule for a program point that is reached again (a loop head): assuming
the point is safe for `n` steps under the invariant, show the state after its first
(deterministic) step is safe for `n` steps. No termination measure is needed. -/
theorem SafeN.loop_inv {α : Type} {Inv : α → Prop} {head next : α → RunState}
    (hdet : ∀ a, stepDet prog cfg (head a) = some (.next (next a)))
    (hbody : ∀ n, (∀ a, Inv a → SafeN prog cfg ext n (head a)) →
      ∀ a, Inv a → SafeN prog cfg ext n (next a)) :
    ∀ n a, Inv a → SafeN prog cfg ext n (head a) := by
  intro n
  induction n with
  | zero => exact fun a _ => not_isUB_of_callFn (hdet a)
  | succ n ih =>
    intro a ha
    refine ⟨not_isUB_of_callFn (hdet a), ?_⟩
    intro s' hstep
    have hs' : s' = next a := step_det_unique (hdet a) hstep
    subst hs'
    exact hbody n ih a ha

/-- A name that is not a variable: an enumeration constant is excluded, so it is a
function designator. -/
theorem SafeN.fn_name {n : Nat} {x : String} {r : CTy} {ps : List CTy} {va : Bool}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = none)
    (henum : enumConst? prog.tags x = none)
    (hproto : prog.fnProtos x = some (r, ps, va))
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.fnPtr x) (.fnPtr r ps va)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, henum, hproto]

/-- A name that is not a variable but an enumeration constant: an `int`. -/
theorem SafeN.enum_const {n : Nat} {x : String} {ev : Int}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = none)
    (henum : enumConst? prog.tags x = some ev)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (ofIntCast .i32 ev) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, henum]

/-- `enumConst?` by structural recursion. The trusted definition is a nested recursion
that does not unfold by computation; this one does, so the value of an enumeration
constant of a concrete translation unit is found by `decide`. -/
def enumScanC (name : String) : Int → List (String × Option Int) → Option Int
  | _, [] => none
  | nextVal, (k, v?) :: tl =>
    let v := v?.getD nextVal
    if k == name then some v else enumScanC name (v + 1) tl

def enumConstC : TypeEnv → String → Option Int
  | [], _ => none
  | (_, .enumDef items _) :: rest, name =>
    match enumScanC name 0 items with
    | some v => some v
    | none => enumConstC rest name
  | _ :: rest, name => enumConstC rest name

private theorem enumConst?_scan_eq (rest : TypeEnv) (name : String) (n : Int)
    (items : List (String × Option Int)) (hrest : enumConst? rest name = enumConstC rest name) :
    enumConst?.scan rest name n items = (enumScanC name n items).or (enumConstC rest name) := by
  induction items generalizing n with
  | nil => simp [enumConst?.scan, enumScanC, hrest]
  | cons hd tl ih =>
    rcases hd with ⟨k, v?⟩
    simp only [enumConst?.scan, enumScanC]
    by_cases hk : (k == name) = true
    · simp [hk]
    · have hkf : (k == name) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      exact ih _

theorem enumConst?_eq_C (tags : TypeEnv) (name : String) :
    enumConst? tags name = enumConstC tags name := by
  induction tags with
  | nil => simp [enumConst?, enumConstC]
  | cons hd tl ih =>
    rcases hd with ⟨k, td⟩
    cases td with
    | structDef _ _ => simp only [enumConst?, enumConstC, ih]
    | unionDef _ _ => simp only [enumConst?, enumConstC, ih]
    | enumDef items u =>
      simp only [enumConst?, enumConstC]
      rw [enumConst?_scan_eq tl name 0 items ih]
      cases enumScanC name 0 items <;> rfl

/-- No parameter is called `x`. -/
def paramNamesFree (x : String) : List (Param × Val) → Bool
  | [] => true
  | (p, _) :: rest => !(x == p.name) && paramNamesFree x rest

theorem lookup_cons_eq {x n : String} {v : BlockId × CTy} {env : Env} {r : Option (BlockId × CTy)}
    (hne : (x == n) = false) (h : env.lookup x = r) :
    List.lookup x ((n, v) :: env) = r := by
  simp [List.lookup, hne, h]

theorem lookup_paramEnv_eq {x : String} {r : Option (BlockId × CTy)} :
    ∀ {pvs : List (Param × Val)} {nb : Nat} {env : Env},
      paramNamesFree x pvs = true → env.lookup x = r →
      (paramEnv nb pvs env).lookup x = r
  | [], _, _, _, h => h
  | (p, _) :: rest, nb, env, hfree, h => by
    simp only [paramNamesFree, Bool.and_eq_true, Bool.not_eq_true'] at hfree
    exact lookup_paramEnv_eq (pvs := rest) hfree.2 (lookup_cons_eq hfree.1 h)

/-! ## Arrays and persistent data -/

/-- A variable of array type evaluates to a pointer to its first element. -/
theorem SafeN.var_array {n : Nat} {x : String} {b : BlockId} {ty el : CTy} {len : Option Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hlook : env.lookup x = some (b, ty))
    (harr : ty.unqual = .array el len)
    (hk : SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b 0) ty.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) := by
  refine SafeN.of_exprPure ?_ hk
  unfold stepExprPure
  simp [hlook, readPlace, harr]

/-- Block `blk` holds an array of `len` readable scalars of type `el`. -/
def ArrBlk (tags : TypeEnv) (el : CTy) (len : Nat) (blk : Block) : Prop :=
  len * sizeofTy tags el ≤ blk.size ∧
  ∀ i : Nat, i < len → ∀ (m : Mem) (b : BlockId), m.blocks b = some blk →
    ∃ v, readVal tags m b (Int64.ofInt ((i : Int) * (sizeofTy tags el : Int))) el = some v

theorem evalPtrAdd_base {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {el : CTy}
    {idx : Int} (hb : m.blocks b = some blk)
    (h0 : 0 ≤ idx * (max 1 (sizeofTy tags el) : Int))
    (h1 : idx * (max 1 (sizeofTy tags el) : Int) ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr b 0) el idx =
      some (.ptr b (Int64.ofInt (idx * (max 1 (sizeofTy tags el) : Int)))) := by
  unfold evalPtrAdd
  by_cases hz : (idx == 0 && cfg.allowAddZeroAny) = true
  · have hidx : idx = 0 := by
      have := (Bool.and_eq_true _ _).mp hz
      exact beq_iff_eq.mp this.1
    subst hidx
    have : Int64.ofInt (0 * (max 1 (sizeofTy tags el) : Int)) = 0 := by
      rw [Int.zero_mul]; rfl
    simp only [hz, ↓reduceIte, this]
  · have hz' : (idx == 0 && cfg.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hz
    simp [hz', hb, Int64.toInt_zero, h0, h1, PtrOrigin.covers, bind, Option.bind]

/-- Read element `idx` of an array that lives in the frame (for instance a read-only
global): nobody owns it, so it cannot change while this function runs. -/
theorem SafeN.index_frame_value {n : Nat} {iv : Val} {ity pty el : CTy} {b : BlockId} {blk : Block}
    {len : Nat} {kk : IntKind} {idx : Int} {sk : ScalarKind}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hF : F b = some blk) (harr : ArrBlk prog.tags el len blk)
    (hpty : pty.unqual = .ptr el)
    (hidx : valAsInt? iv = some (kk, idx))
    (hsk : scalarKind? el = some sk)
    (hmods : mods = [])
    (hlo : 0 ≤ idx) (hhi : idx < len)
    (hk : ∀ v, Canon sk v →
      readVal prog.tags m b (Int64.ofInt (idx * (sizeofTy prog.tags el : Int))) el = some v →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval iv ity) (.indexIdxF .rval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os k) := by
  subst hmods
  have hb := hS.frame_block hF
  have hsz : sizeofTy prog.tags el = sk.bytes := sizeofTy_scalar _ hsk
  have hpos := sk.bytes_pos
  have hmax : (max 1 (sizeofTy prog.tags el : Int) : Int) = (sizeofTy prog.tags el : Int) :=
    Int.max_eq_right (by omega)
  obtain ⟨v, hrd⟩ := harr.2 idx.toNat (by omega) m b hb
  have hcast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg hlo
  rw [hcast] at hrd
  have hle : idx * (sizeofTy prog.tags el : Int) ≤ blk.size := by
    have h1 : idx.toNat * sizeofTy prog.tags el ≤ len * sizeofTy prog.tags el :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : ((idx.toNat * sizeofTy prog.tags el : Nat) : Int) ≤ (blk.size : Int) :=
      Int.ofNat_le.mpr (Nat.le_trans h1 harr.1)
    rw [Int.natCast_mul, hcast] at h2
    exact h2
  have hadd : evalPtrAdd cfg prog.tags m (.ptr b 0) el idx =
      some (.ptr b (Int64.ofInt (idx * (sizeofTy prog.tags el : Int)))) := by
    have := evalPtrAdd_base (cfg := cfg) (tags := prog.tags) (el := el) (idx := idx) hb
      (by rw [hmax]; exact Int.mul_nonneg hlo (Int.natCast_nonneg _)) (by rw [hmax]; exact hle)
    rw [hmax] at this
    exact this
  refine SafeN.of_exprPure ?_ (hk v (readVal_canon hsk hrd) hrd)
  unfold stepExprPure
  simp only [hpty, hidx, hadd, readSelection_scalar (mods := []) hsk rfl hrd, bind, Option.bind]
  rfl

/-- Reading a frame element when only its scalar type is needed. -/
theorem SafeN.index_frame {n : Nat} {iv : Val} {ity pty el : CTy} {b : BlockId} {blk : Block}
    {len : Nat} {kk : IntKind} {idx : Int} {sk : ScalarKind}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (hS : St m atoms F) (hF : F b = some blk) (harr : ArrBlk prog.tags el len blk)
    (hpty : pty.unqual = .ptr el)
    (hidx : valAsInt? iv = some (kk, idx))
    (hsk : scalarKind? el = some sk)
    (hmods : mods = [])
    (hlo : 0 ≤ idx) (hhi : idx < len)
    (hk : ∀ v, Canon sk v →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval iv ity) (.indexIdxF .rval (.ptr b 0) pty :: fs)) ctx mods)
        env blks m os k) :=
  SafeN.index_frame_value hS hF harr hpty hidx hsk hmods hlo hhi (fun v hc _ => hk v hc)

/-! ## Branching inside expressions on symbolic integers -/

/-- `a || b` when `a` is a symbolic integer. -/
theorem SafeN.log_or_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy} {r : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (ht : bv.toNat ≠ 0 → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k))
    (hf : bv.toNat = 0 → SafeN prog cfg ext n
      (.running (.expr (.eval .rval r (.logOrEndF :: fs)) ctx []) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.logOrF r :: fs)) ctx mods) env blks m os k) := by
  by_cases h : bv.toNat = 0
  · refine SafeN.of_exprPure ?_ (hf h)
    unfold stepExprPure
    simp [isTruthy, h, bind, Option.bind]
  · refine SafeN.of_exprPure ?_ (ht h)
    unfold stepExprPure
    simp [isTruthy, h, bind, Option.bind]

/-- `a && b` when `a` is a symbolic integer. -/
theorem SafeN.log_and_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy} {r : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (ht : bv.toNat ≠ 0 → SafeN prog cfg ext n
      (.running (.expr (.eval .rval r (.logAndEndF :: fs)) ctx []) env blks m os k))
    (hf : bv.toNat = 0 → SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.logAndF r :: fs)) ctx mods) env blks m os k) := by
  by_cases h : bv.toNat = 0
  · refine SafeN.of_exprPure ?_ (hf h)
    unfold stepExprPure
    simp [isTruthy, h, bind, Option.bind]
  · refine SafeN.of_exprPure ?_ (ht h)
    unfold stepExprPure
    simp [isTruthy, h, bind, Option.bind]

/-- `c ? t : f` when `c` is a symbolic integer. -/
theorem SafeN.cond_int {n : Nat} {kk : IntKind} {bv : BitVec kk.bits} {vty : CTy} {t f : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (ht : bv.toNat ≠ 0 → SafeN prog cfg ext n
      (.running (.expr (.eval .rval t fs) ctx []) env blks m os k))
    (hf : bv.toNat = 0 → SafeN prog cfg ext n
      (.running (.expr (.eval .rval f fs) ctx []) env blks m os k)) :
    SafeN prog cfg ext n
      (.running (.expr (.ret (.rval (.int kk bv) vty) (.condF t f :: fs)) ctx mods) env blks m os k) := by
  by_cases h : bv.toNat = 0
  · refine SafeN.of_exprPure ?_ (hf h)
    unfold stepExprPure
    simp [isTruthy, h, bind, Option.bind]
  · refine SafeN.of_exprPure ?_ (ht h)
    unfold stepExprPure
    simp [isTruthy, h, bind, Option.bind]

/-! ## Signed `int` arithmetic: the result must be representable -/

theorem applyBinary_i32_sub {tags : TypeEnv} {m : Mem} {a b : BitVec 32}
    (h : -2147483648 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt ≤ 2147483647) :
    applyBinary cfg tags m .sub (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 (a.toInt - b.toInt)), .int .i32) := by
  have hr : IntKind.i32.inRange (a.toInt - b.toInt) = true := by
    simp [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, h.1, h.2]
  have ha : a.toInt.bmod 4294967296 = a.toInt := by
    have h1 : (BitVec.ofInt 32 a.toInt).toInt = a.toInt.bmod (2 ^ 32) := BitVec.toInt_ofInt _
    rw [BitVec.ofInt_toInt] at h1
    exact h1.symm
  have hb : b.toInt.bmod 4294967296 = b.toInt := by
    have h1 : (BitVec.ofInt 32 b.toInt).toInt = b.toInt.bmod (2 ^ 32) := BitVec.toInt_ofInt _
    rw [BitVec.ofInt_toInt] at h1
    exact h1.symm
  simp [applyBinary, evalIntBinary, CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed,
    IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.bits, ofIntExact, ha, hb, hr,
    bind, Option.bind]

theorem applyBinary_i32_add {tags : TypeEnv} {m : Mem} {a b : BitVec 32}
    (h : -2147483648 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ 2147483647) :
    applyBinary cfg tags m .add (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 (a.toInt + b.toInt)), .int .i32) := by
  have hr : IntKind.i32.inRange (a.toInt + b.toInt) = true := by
    simp [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, h.1, h.2]
  have ha : a.toInt.bmod 4294967296 = a.toInt := by
    have h1 : (BitVec.ofInt 32 a.toInt).toInt = a.toInt.bmod (2 ^ 32) := BitVec.toInt_ofInt _
    rw [BitVec.ofInt_toInt] at h1
    exact h1.symm
  have hb : b.toInt.bmod 4294967296 = b.toInt := by
    have h1 : (BitVec.ofInt 32 b.toInt).toInt = b.toInt.bmod (2 ^ 32) := BitVec.toInt_ofInt _
    rw [BitVec.ofInt_toInt] at h1
    exact h1.symm
  simp [applyBinary, evalIntBinary, CTy.isPtr, CTy.unqual, valAsInt?, IntKind.signed,
    IntKind.usualArith, IntKind.promote, IntKind.rank, IntKind.bits, ofIntExact, ha, hb, hr,
    bind, Option.bind]

/-- Bounded form of `SafeN.loop_inv`: the loop is entered at index `N`, and everything
known at `N` (the caller's continuation, the spec table) is still usable at the
smaller indices of later iterations. -/
theorem SafeN.loop_inv_le {α : Type} {Inv : α → Prop} {head next : α → RunState} (N : Nat)
    (hdet : ∀ a, stepDet prog cfg (head a) = some (.next (next a)))
    (hbody : ∀ n, n ≤ N → (∀ a, Inv a → SafeN prog cfg ext n (head a)) →
      ∀ a, Inv a → SafeN prog cfg ext n (next a)) :
    ∀ n, n ≤ N → ∀ a, Inv a → SafeN prog cfg ext n (head a) := by
  intro n
  induction n with
  | zero => exact fun _ a _ => not_isUB_of_callFn (hdet a)
  | succ n ih =>
    intro hle a ha
    have hn : n ≤ N := Nat.le_of_succ_le hle
    refine ⟨not_isUB_of_callFn (hdet a), ?_⟩
    intro s' hstep
    have hs' : s' = next a := step_det_unique (hdet a) hstep
    subst hs'
    exact hbody n hn (ih hn) a ha

/-- **Loops.** The loop head is the state in which the condition is about to be
evaluated (`forCond`: every iteration of a `for` loop, and every iteration but the
first of a `while` loop — see `SafeN.whileCond_of_forCond`). `I a` is the symbolic
heap at the head, as a function of the logical variables `a` that change from one
iteration to the next. Assuming the head is safe for `n ≤ N` steps whenever the
invariant holds, show that the state after the head's first step is. The body proof
ends by applying that assumption with the new `a`; the exit path simply continues
past the loop. No measure is needed. -/
theorem SafeN.loop_head_inv {α : Type} (I : α → List HProp) {c : CExpr} {stp? : Option CExpr}
    {body : CStmt} {env : Env} {blks : List BlockId} {k : Cont} {F : PMem}
    {next : Mem → OSState → RunState} {N : Nat}
    (hdet : ∀ m os, stepDet prog cfg
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) =
        some (.next (next m os)))
    (hbody : ∀ n, n ≤ N →
      (∀ a m os, St m (I a) F → SafeN prog cfg ext n
        (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k)) →
      ∀ a m os, St m (I a) F → SafeN prog cfg ext n (next m os)) :
    ∀ a m os, St m (I a) F → SafeN prog cfg ext N
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) := by
  intro a m os hS
  exact SafeN.loop_inv_le (α := α × Mem × OSState) (Inv := fun p => St p.2.1 (I p.1) F)
    (head := fun p =>
      .running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks p.2.1 p.2.2 k)
    (next := fun p => next p.2.1 p.2.2) N
    (fun p => hdet p.2.1 p.2.2)
    (fun n hn ih p hp => hbody n hn (fun a m os h => ih (a, m, os) h) p.1 p.2.1 p.2.2 hp)
    N (Nat.le_refl N) (a, m, os) hS

/-- A loop head whose condition reads an owned local slot. Unlike `loop_head_inv`, the
deterministic first-step fact is required only for memories satisfying the symbolic heap
invariant. This supports conditions such as `n` in `for (; n; n--)`, where reading the
condition is justified by an owned `n` slot. -/
theorem SafeN.loop_head_inv_st {α : Type} {I : α → List HProp} {F : PMem}
    {c : CExpr} {stp? : Option CExpr} {body : CStmt} {env : Env}
    {blks : List BlockId} {k : Cont} {N : Nat}
    (hstep : ∀ a m os, St m (I a) F → ∃ s',
      stepDet prog cfg
        (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) =
          some (.next s'))
    (hbody : ∀ j, j ≤ N →
      (∀ a m os, St m (I a) F → SafeN prog cfg ext j
        (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k)) →
      ∀ a m os, St m (I a) F → ∀ s',
        stepDet prog cfg
          (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) =
            some (.next s') → SafeN prog cfg ext j s') :
    ∀ a m os, St m (I a) F → SafeN prog cfg ext N
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) := by
  have noUB {s : RunState} (hdet : ∃ s', stepDet prog cfg s = some (.next s')) : ¬ s.isUB := by
    cases s with
    | ub => rcases hdet with ⟨_, hdet⟩; cases hdet
    | returned rv m os => rcases hdet with ⟨_, hdet⟩; cases hdet
    | running c env blks m os k => simp [RunState.isUB]
  have go : ∀ j, j ≤ N → ∀ a m os, St m (I a) F → SafeN prog cfg ext j
      (.running (.expr (.eval .rval c []) (.forCond c stp? body) []) env blks m os k) := by
    intro j
    induction j with
    | zero =>
        intro _ a m os hS
        exact noUB (hstep a m os hS)
    | succ j ih =>
        intro hle a m os hS
        obtain ⟨s', hdet⟩ := hstep a m os hS
        refine ⟨noUB ⟨s', hdet⟩, ?_⟩
        intro s'' hsem
        have heq : s'' = s' := step_det_unique hdet hsem
        subst s''
        exact hbody j (by omega) (fun a m os hS => ih (by omega) a m os hS)
          a m os hS s' hdet
  exact go N (Nat.le_refl N)

/-! ## Calls through the spec table -/

/-- General call rule: split the symbolic heap into what the callee needs and the
rest; the rest (and the anonymous frame) come back untouched. -/
theorem SafeN.call {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms rest : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hsplit : ∀ h, sepList atoms h → sep (S.pre g args) (sepList rest) h)
    (hro : ∀ h2, sepList rest h2 → PMem.Disj h2 F → S.ro g args (PMem.union h2 F))
    (hk : ∀ rv m' os', St m' (S.post g args rv :: rest) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s := by
  obtain ⟨h, hl, hH⟩ := hS
  obtain ⟨h1, h2, hd12, rfl, hpre, hrest⟩ := hsplit h hl
  refine hΓ n (Nat.le_refl n) s fnTy argVals fs ctx env blks m os k args g h1 (PMem.union h2 F) hd hsig hco hpre
    (hro h2 hrest (PMem.disj_union_left.mp hH.1).2) (hH.assoc_in hd12) (hG.union_right (PMem.disj_union_left.mp hH.1).2) ?_
  intro rv m' os' h' hq hH'
  obtain ⟨hH'', hd'⟩ := hH'.assoc_out (PMem.disj_union_left.mp hH.1).2
  exact hk rv m' os' (St.of_cons hq hrest hd' hH'')

/-- Call whose precondition owns nothing. -/
theorem SafeN.call_emp {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hpre : S.pre g args PMem.empty)
    (hro : ∀ F', PMem.Sub F F' → S.ro g args F')
    (hk : ∀ rv m' os', St m' (S.post g args rv :: atoms) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call g hd hΓ hsig hco hS hG
    (fun h hl => ⟨PMem.empty, h, PMem.disj_empty_left h, rfl, hpre, hl⟩)
    (fun _ _ hd => hro _ ((PMem.Sub.refl F).union_right hd)) hk

/-- Call whose precondition is implied by the atom at position `i`. -/
theorem SafeN.call_atom {n : Nat} {s : RunState} {f : String} {S : FnSpec} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    (g : S.ghost)
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals fs ctx env blks m os k))
    (hΓ : FnValid prog cfg ext G n f S)
    (hsig : fnTy.unqual = .fnPtr S.retTy S.paramTys S.variadic)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hS : St m atoms F) (hG : PMem.Sub G F)
    (hi : nth? atoms i = some A)
    (hpre : ∀ h, A h → S.pre g args h)
    (hro : ∀ F', PMem.Sub F F' → S.ro g args F')
    (hk : ∀ rv m' os', St m' (S.post g args rv :: removeAt atoms i) F →
      SafeN prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k)) :
    SafeN prog cfg ext n s :=
  SafeN.call g hd hΓ hsig hco hS hG
    (fun _ hl => sep_mono_left hpre ((sepList_nth hi).mp hl))
    (fun _ _ hd => hro _ ((PMem.Sub.refl F).union_right hd)) hk

/-! ## Entering and leaving a function body -/

/-- The argument list is the image of some values under the parameter casts. -/
def Coerced (m : Mem) : List CTy → List Val → Prop
  | [], [] => True
  | t :: ts, a :: as => (∃ v, castVal m t v = some a) ∧ Coerced m ts as
  | _, _ => False

private theorem mapM_coerced {m : Mem} :
    ∀ (ptys : List CTy) (avs : List (Val × CTy)) (args : List Val),
      ptys.length = avs.length →
      (ptys.zip avs).mapM (fun (x : CTy × Val × CTy) => castVal m x.1 x.2.1) = some args →
      Coerced m ptys args
  | [], [], args, _, h => by
    simp only [List.zip_nil_left, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; trivial
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | t :: ts, (v, _) :: avs, args, hl, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, bind, Option.bind] at h
    cases hc : castVal m t v with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      cases hr : (ts.zip avs).mapM (fun (x : CTy × Val × CTy) => castVal m x.1 x.2.1) with
      | none => simp [hr] at h
      | some cs =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        exact ⟨⟨v, hc⟩, mapM_coerced ts avs cs (by simpa using hl) hr⟩

theorem coerce_inv {m : Mem} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
    (h : coerceCallArgs m ptys false argVals = some args) : Coerced m ptys args := by
  simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
  by_cases hlen : argVals.length = ptys.length
  · simp only [hlen, beq_self_eq_true, guard_true] at h
    exact mapM_coerced ptys argVals args hlen.symm h
  · have hb : (argVals.length == ptys.length) = false := beq_false_of_ne hlen
    simp [hb, guard] at h

/-- Parameter slots holding the arguments themselves. -/
def paramSlotsC (tags : TypeEnv) : Nat → List (Param × Val) → List HProp → List HProp
  | _, [], acc => acc
  | nb, (p, v) :: rest, acc =>
    paramSlotsC tags (nb + 1) rest (slot tags .stack nb p.ty (some v) :: acc)

/-- Every parameter has a scalar type. -/
def AllScalar : List Param → Prop
  | [] => True
  | p :: ps => (∃ sk, scalarKind? p.ty = some sk) ∧ AllScalar ps

private theorem params_of_coerced {m : Mem} (tags : TypeEnv) :
    ∀ (params : List Param) (args : List Val) (nb : Nat) (acc : List HProp),
      AllScalar params → Coerced m (params.map (·.ty)) args →
      params.length = args.length ∧ ParamsOK (params.zip args) ∧
        paramSlots tags nb (params.zip args) acc = paramSlotsC tags nb (params.zip args) acc
  | [], [], _, _, _, _ => ⟨rfl, trivial, rfl⟩
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h
  | p :: ps, a :: as, nb, acc, hsc, hco => by
    obtain ⟨⟨sk, hsk⟩, hsc'⟩ := hsc
    obtain ⟨⟨v, hc⟩, hco'⟩ := hco
    have hcan := castVal_canon hsk hc
    have hsko : skOf p.ty = sk := by simp [skOf, hsk]
    obtain ⟨hl, hok, heq⟩ := params_of_coerced tags ps as (nb + 1)
      (slot tags .stack nb p.ty (some a) :: acc) hsc' hco'
    refine ⟨by simp [hl], ⟨⟨sk, hsk, hcan.storable⟩, hok⟩, ?_⟩
    simp only [List.zip_cons_cons, paramSlots, paramSlotsC, hsko, canonVal_of_canon hcan]
    exact heq

/-- **Function entry.** With scalar parameters, parameter passing cannot fail, and the
body starts in a symbolic state consisting of one stack slot per parameter in front of
whatever the precondition provided. -/
theorem body_enter {n : Nat} {f : String} {fn : FnDef} {S : FnSpec}
    {args : List Val} {argVals : List (Val × CTy)} {h F : PMem} {m : Mem} {os : OSState}
    {atoms0 : List HProp} {K : Cont}
    (hparams : fn.params.map (·.ty) = S.paramTys) (hvar : S.variadic = false)
    (hsc : AllScalar fn.params)
    (hco : coerceCallArgs m S.paramTys S.variadic argVals = some args)
    (hH : Holds m h F) (hl : sepList atoms0 h)
    (hbody : ∀ m1,
      St m1 (paramSlotsC prog.tags m.nextBlock (fn.params.zip args) atoms0) F →
      SafeN prog cfg ext n
        (.running (.stmt fn.body)
          (paramEnv m.nextBlock (fn.params.zip args) (prog.fnStatics f ++ prog.globalEnv))
          (paramBlks m.nextBlock (fn.params.zip args) []) m1 os K)) :
    (∃ callEnv callBlks m1,
      pushCallParams prog.tags m (fun _ => 0) 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics f ++ prog.globalEnv) [] = some (callEnv, callBlks, m1)) ∧
    ∀ base callEnv callBlks m1,
      pushCallParams prog.tags m base 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics f ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      SafeN prog cfg ext n (.running (.stmt fn.body) callEnv callBlks m1 os K) := by
  rw [hvar, ← hparams] at hco
  obtain ⟨hlen, hok, heq⟩ := params_of_coerced prog.tags fn.params args m.nextBlock atoms0 hsc
    (coerce_inv hco)
  have htake : args.take fn.params.length = args := by rw [hlen]; exact List.take_length
  rw [htake]
  refine ⟨push_exists hok m 0 _ _, ?_⟩
  intro base callEnv callBlks m1 hpush
  obtain ⟨rfl, rfl, hS⟩ := push_inv hok (atoms := atoms0) ⟨h, hl, hH⟩ hpush
  rw [heq] at hS
  exact hbody m1 hS

/-- **Function exit.** Hand the final symbolic state back to the caller. -/
theorem body_exit {n : Nat} {S : FnSpec} {g : S.ghost} {args : List Val} {rv : Val} {F : PMem}
    {atoms : List HProp} {m' : Mem} {os' : OSState} {P : Val → Mem → OSState → RunState}
    (hk : ∀ rv m' os' h', S.post g args rv h' → Holds m' h' F → SafeN prog cfg ext n (P rv m' os'))
    (hS : St m' atoms F)
    (hpost : ∀ h, sepList atoms h → S.post g args rv h) :
    SafeN prog cfg ext n (P rv m' os') := by
  obtain ⟨h, hl, hH⟩ := hS
  exact hk rv m' os' h (hpost h hl) hH

/-! ## Reshaping the front atom -/

theorem St.head_elim {m : Mem} {A : HProp} {atoms : List HProp} {F : PMem}
    (hS : St m (A :: atoms) F) :
    ∃ h1, A h1 ∧ ∀ B : HProp, B h1 → St m (B :: atoms) F := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, hA, hrest⟩, hH⟩ := hS
  exact ⟨h1, hA, fun B hB => ⟨_, ⟨h1, h2, hd, rfl, hB, hrest⟩, hH⟩⟩

theorem St.drop_emp {m : Mem} {A : HProp} {atoms : List HProp} {F : PMem}
    (hS : St m (A :: atoms) F) (hA : ∀ h, A h → h = PMem.empty) : St m atoms F := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, hA1, hrest⟩, hH⟩ := hS
  rw [hA h1 hA1, PMem.union_empty_left] at hH
  exact ⟨h2, hrest, hH⟩

/-- Drop an atom that owns nothing, wherever it sits in the symbolic heap. -/
theorem St.drop_at {m : Mem} {A : HProp} {atoms : List HProp} {F : PMem} {i : Nat}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (hA : ∀ h, A h → h = PMem.empty) :
    St m (removeAt atoms i) F := by
  obtain ⟨h1, h2, hA1, hrest, _, hH⟩ := hS.focus hi
  rw [hA h1 hA1, PMem.union_empty_left] at hH
  exact ⟨h2, hrest, hH⟩

end

/-- The heaplet of a symbolic heap contains the block of each of its block atoms. -/
theorem sepList_dom {atoms : List HProp} : ∀ {h : PMem} {i : Nat} {A : HProp} {b : BlockId},
    sepList atoms h → nth? atoms i = some A → IsBlock b A → ∃ blk, h b = some blk := by
  induction atoms with
  | nil => intro h i A b _ hi; cases hi
  | cons X rest ih =>
    intro h i A b hl hi hA
    obtain ⟨h1, h2, hd, rfl, hX, hrest⟩ := hl
    cases i with
    | zero =>
      cases hi
      obtain ⟨blk, rfl⟩ := hA h1 hX
      exact ⟨blk, PMem.union_some.mpr (.inl (PMem.single_self b blk))⟩
    | succ i =>
      obtain ⟨blk, hb⟩ := ih hrest hi hA
      have h1b : h1 b = none := by
        rcases hd b with h | h
        · exact h
        · rw [hb] at h; cases h
      exact ⟨blk, PMem.union_some.mpr (.inr ⟨h1b, hb⟩)⟩

/-- Atoms at different positions describe different blocks. -/
theorem sepList_blocks_ne {atoms : List HProp} : ∀ {h : PMem} {i j : Nat} {A B : HProp} {a b : BlockId},
    sepList atoms h → i ≠ j → nth? atoms i = some A → nth? atoms j = some B →
    IsBlock a A → IsBlock b B → a ≠ b := by
  induction atoms with
  | nil => intro h i j A B a b _ _ hi; cases hi
  | cons X rest ih =>
    intro h i j A B a b hl hij hi hj hA hB
    obtain ⟨h1, h2, hd, rfl, hX, hrest⟩ := hl
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        cases hi
        obtain ⟨blk, rfl⟩ := hA h1 hX
        obtain ⟨blk', hb⟩ := sepList_dom hrest hj hB
        intro hab
        subst hab
        rcases hd a with h | h
        · rw [PMem.single_self] at h; cases h
        · rw [hb] at h; cases h
    | succ i =>
      cases j with
      | zero =>
        cases hj
        obtain ⟨blk, rfl⟩ := hB h1 hX
        obtain ⟨blk', ha⟩ := sepList_dom hrest hi hA
        intro hab
        subst hab
        rcases hd a with h | h
        · rw [PMem.single_self] at h; cases h
        · rw [ha] at h; cases h
      | succ j => exact ih hrest (fun h => hij (by rw [h])) hi hj hA hB

/-! ## Modifications recorded earlier in the same expression

Between two sequence points the semantics records which objects were modified and makes
a second access to one of them undefined. The accesses in `a += *p++` are to different
objects; that is true because they are different atoms of the symbolic heap. -/

/-- Every entry of `mods` is a block atom at a position other than `i`. -/
def ModsAt (atoms : List HProp) (i : Nat) : ModSet → Prop
  | [] => True
  | e :: ms => (∃ j A, j ≠ i ∧ nth? atoms j = some A ∧ IsBlock e.bid A) ∧ ModsAt atoms i ms

/-- Every entry of `mods` is a block atom. -/
def ModsOwned (atoms : List HProp) : ModSet → Prop
  | [] => True
  | e :: ms => (∃ j A, nth? atoms j = some A ∧ IsBlock e.bid A) ∧ ModsOwned atoms ms

theorem conflicts_of_ne {b : BlockId} : ∀ {mods : ModSet}, (∀ e, e ∈ mods → e.bid ≠ b) →
    ∀ (off : Int64) (n : Nat), mods.conflicts b off n = false
  | [], _, _, _ => rfl
  | e :: ms, h, off, n => by
    have he : (e.bid == b) = false := beq_false_of_ne (h e (List.mem_cons_self ..))
    have hrest := conflicts_of_ne (mods := ms) (fun e' he' => h e' (List.mem_cons_of_mem _ he')) off n
    simp only [ModSet.conflicts, List.any_cons, he, Bool.false_and, Bool.false_or] at hrest ⊢
    exact hrest

/-- Accessing the block of one atom does not conflict with modifications of others. -/
theorem St.no_conflict {m : Mem} {atoms : List HProp} {F : PMem} {i : Nat} {A : HProp}
    {b : BlockId} {mods : ModSet}
    (hS : St m atoms F) (hi : nth? atoms i = some A) (hA : IsBlock b A)
    (hm : ModsAt atoms i mods) (off : Int64) (n : Nat) : mods.conflicts b off n = false := by
  obtain ⟨h, hl, _⟩ := hS
  refine conflicts_of_ne ?_ off n
  induction mods with
  | nil => intro e he; cases he
  | cons e ms ih =>
    obtain ⟨⟨j, B, hji, hj, hB⟩, hrest⟩ := hm
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact sepList_blocks_ne hl hji hj hi hB hA
    · exact ih hrest e' he'

/-- Reading a block of the frame does not conflict with modifications of owned atoms. -/
theorem St.no_conflict_frame {m : Mem} {atoms : List HProp} {F : PMem} {b : BlockId} {blk : Block}
    {mods : ModSet}
    (hS : St m atoms F) (hF : F b = some blk) (hm : ModsOwned atoms mods) (off : Int64) (n : Nat) :
    mods.conflicts b off n = false := by
  obtain ⟨h, hl, hH⟩ := hS
  refine conflicts_of_ne ?_ off n
  induction mods with
  | nil => intro e he; cases he
  | cons e ms ih =>
    obtain ⟨⟨j, B, hj, hB⟩, hrest⟩ := hm
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · obtain ⟨blk', hb⟩ := sepList_dom hl hj hB
      intro hab
      rcases hH.1 e'.bid with h1 | h1
      · rw [hb] at h1; cases h1
      · rw [hab, hF] at h1; cases h1
    · exact ih hrest e' he'

end C99.Logic
