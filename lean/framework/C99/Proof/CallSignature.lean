import C99.CallSignature
import C99.Spec

namespace C99.Sem

/-- The ordinary internal-call rule has exactly the UB successor at a mismatched call. -/
theorem incompatible_internal_step_iff {p cfg ext s t name ty vals frames ctx env blocks m os k fn}
    (dispatch : stepDet p cfg s = some (.callFn name ty vals frames ctx env blocks m os k))
    (found : p.fns name = some fn) (mismatch : internalCallCompatible ty fn = false) :
    Step p cfg ext s t ↔ t = .ub := by
  constructor
  · intro one
    cases one with
    | det hd | det_ub hd | strLit hd | readUndefInt hd | localDecl hd | localDecl_ub hd =>
      rw [dispatch] at hd <;> cases hd
    | call_ext hd missing | call_ext_ub hd missing =>
      rw [dispatch] at hd <;> cases hd <;> rw [found] at missing <;> cases missing
    | call_internal hd fn' args _ =>
      rw [dispatch] at hd; cases hd; rw [found] at fn'; cases fn'
      simp [coerceInternalArgs, mismatch] at args
    | call_internal_ub => rfl
  · rintro rfl
    apply Step.call_internal_ub dispatch found
    simp [coerceInternalArgs, mismatch]

theorem signatureChecked_step_iff {p cfg ext s t} :
    SignatureCheckedStep p cfg ext s t ↔ Step p cfg ext s t := Iff.rfl

/-- Safety of ordinary C executions covers the signature of every reachable internal dispatch. -/
theorem signatureOK_of_reachable_safe {p cfg ext start s}
    (safe : Safe p cfg ext start) (run : Star (Step p cfg ext) start s) :
    internalCallSignatureOK p cfg s = true := by
  unfold internalCallSignatureOK
  cases hd : stepDet p cfg s with
  | none => rfl
  | some d =>
    cases d <;> try rfl
    rename_i sym ty argVals fs ctx env blks m os k
    change (p.fns sym).all (internalCallCompatible ty) = true
    cases found : p.fns sym with
    | none => rfl
    | some fn =>
      change internalCallCompatible ty fn = true
      cases sig : internalCallCompatible ty fn with
      | true => rfl
      | false =>
        have ub : Step p cfg ext s .ub := (incompatible_internal_step_iff hd found sig).mpr rfl
        exact False.elim (safe .ub (.tail run ub) rfl)

theorem signatureChecked_reachable_iff {p cfg ext start finish} :
    Star (SignatureCheckedStep p cfg ext) start finish ↔ Star (Step p cfg ext) start finish := Iff.rfl

/-- Safe checked executions are ordinary safe executions with compatible reachable signatures. -/
theorem signatureChecked_safe_iff {p cfg ext start} :
    (∀ s, Star (SignatureCheckedStep p cfg ext) start s → ¬ s.isUB) ↔
    Safe p cfg ext start ∧
      ∀ s, Star (Step p cfg ext) start s → internalCallSignatureOK p cfg s = true := by
  exact ⟨fun h => ⟨h, fun _ => signatureOK_of_reachable_safe h⟩, And.left⟩

/-- A resolved definition comes from the input and carries its lookup name. -/
theorem resolvedFunction_mem {tus : List TU} {sym : String} {fn : FnDef}
    (found : (progOfTUs tus).fns sym = some fn) :
    (.fnDef fn : TopItem) ∈ tus.flatMap TU.items ∧ fn.name = sym := by
  let entries := (tus.flatMap TU.items).filterMap fun item => match item with
    | .fnDef f => some (f.name, f) | _ => none
  change entries.lookup sym = some fn at found
  obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp found
  have member : (sym, fn) ∈ entries := by rw [shape]; simp
  obtain ⟨item, present, eq⟩ := List.mem_filterMap.mp member
  cases item <;> simp_all <;> grind

/-- Entry through the ABI uses precisely the signature checked by the prototype audit. -/
theorem signatureOK_callState {p cfg env m os name args s}
    (linked : internalPrototypeOK p name = true)
    (entry : C99.Spec.callState p env m os name args = some s) :
    internalCallSignatureOK p cfg s = true := by
  unfold internalPrototypeOK at linked
  split at linked <;> try contradiction
  rename_i ret ps variadic fn proto found
  unfold C99.Spec.callState at entry
  simp only [proto, bind, Option.bind] at entry
  split at entry
  · cases entry
    change (p.fns name).all _ = true
    simpa [found] using linked
  · rename_i last rest _
    cases entry
    cases last <;> change (p.fns name).all _ = true <;> simpa [found] using linked

/-- Regression for the unchecked dispatch of an `int f(void)` through a `void (*)(void)`. -/
private def returnsInt : FnDef :=
  { name := "f", retTy := .int .i32, params := [], body := .returnStmt (some (.lit 0 .i32)) }

private def expressionState (e : ExprState) : RunState :=
  .running (.expr e .discard []) [] [] Machine.Mem.empty { errnoBlk := 0 } (.stop .void)

private def callF (ty : CTy) : RunState :=
  expressionState (.ret (.rval (.fnPtr "f") ty) [.callFnF []])

private def testProgram := progOfTUs [⟨"f.c", [.fnDef returnsInt]⟩]

/-- Evaluating the cast succeeds. Dispatching the resulting value through its incompatible
expression type reaches UB under the ordinary C semantics. -/
example : Star (Step testProgram {} Machine.Libc.ExtStep)
    (expressionState (.eval .rval (.call (.cast (.fnPtr .void []) (.var "f")) []) [])) .ub := by
  let ty := CTy.fnPtr .void []
  let callee := expressionState (.eval .rval (.cast ty (.var "f")) [.callFnF []])
  let name := expressionState (.eval .rval (.var "f") [.castF ty, .callFnF []])
  let beforeCast := expressionState (.ret (.rval (.fnPtr "f") (.fnPtr (.int .i32) [])) [.castF ty, .callFnF []])
  have noEnum : enumConst? testProgram.tags "f" = none := by
    change enumConst? [] "f" = none
    rw [enumConst?]
  have resolve : stepDet testProgram {} name = some (.next beforeCast) := by
    unfold name expressionState stepDet stepExprPure
    simp only [List.lookup_nil, noEnum]
    rfl
  have mismatch : internalCallCompatible ty returnsInt = false := by decide +kernel
  have ub : Step testProgram {} Machine.Libc.ExtStep (callF ty) .ub :=
    .call_internal_ub (fn := returnsInt) rfl rfl (by simp [coerceInternalArgs, mismatch])
  exact .tail (.tail (.tail (.tail (.tail (.refl _) (.det (s2 := callee) rfl))
    (.det (s2 := name) rfl)) (.det resolve)) (.det (s2 := callF ty) rfl)) ub

example (s : RunState) :
    SignatureCheckedStep testProgram {} Machine.Libc.ExtStep (callF (.fnPtr .void [])) s ↔ s = .ub := by
  have h : internalCallSignatureOK testProgram {} (callF (.fnPtr .void [])) = false := by decide +kernel
  exact incompatible_internal_step_iff (fn := returnsInt) rfl rfl h

example : SignatureCheckedStep testProgram {} Machine.Libc.ExtStep
    (callF (.fnPtr (.typedef "result" (.int .i32)) []))
    (.running (.stmt returnsInt.body) [] [] Machine.Mem.empty { errnoBlk := 0 }
      (.callFrame [] [] (.int .i32) returnsInt.body [] .discard (.stop .void))) := by
  have h : internalCallSignatureOK testProgram {} (callF (.fnPtr (.typedef "result" (.int .i32)) [])) =
        true := by decide +kernel
  have sig : internalCallCompatible (.fnPtr (.typedef "result" (.int .i32)) []) returnsInt = true := h
  apply Step.call_internal (fn := returnsInt) (base := fun _ => 0) (coerced := []) rfl rfl ?_ rfl
  unfold coerceInternalArgs
  rw [sig] <;> rfl

private def takesConstPtr : FnDef :=
  { name := "g", retTy := .void, params := [⟨"v", .ptr (.const_ (.int .i32))⟩], body := .nop }

example : internalCallCompatible (.fnPtr .void [.const_ (.ptr (.typedef "cint" (.const_ (.int .i32))))])
    takesConstPtr = true := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.array (.const_ (.int .i32)) (some 7)])
    takesConstPtr = true := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.ptr (.int .i32)]) takesConstPtr = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [] true) takesConstPtr = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.ptr (.const_ (.int .i32))] true) takesConstPtr = false := by decide +kernel

example : internalCallCompatible (.fnPtr .void [.const_ (.typedef "array" (.array (.int .i32) (some 7)))])
    takesConstPtr = true := by decide +kernel

private def unaryFunction (arg : CTy) (ret : CTy := .void) : FnDef :=
  { name := "f", retTy := ret, params := [⟨"x", arg⟩], body := .nop }

private def longLong := CTy.typedef "long long" (.int .i64)
private def ulongLong := CTy.typedef "unsigned long long" (.int .u64)
private def signedChar := CTy.typedef "signed char" (.int .i8)

example : internalCallCompatible (.fnPtr .void [.int .i64]) (unaryFunction longLong) = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [ulongLong]) (unaryFunction (.int .u64)) = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.ptr (.int .i8)]) (unaryFunction (.ptr signedChar)) = false := by decide +kernel
example : internalCallCompatible (.fnPtr signedChar [.int .i32]) (unaryFunction (.int .i32) (.int .i8)) = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.const_ (.typedef "wide" longLong)]) (unaryFunction longLong) = true := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.typedef "byte" signedChar]) (unaryFunction signedChar) = true := by decide +kernel

private def takesPointerTo (t : CTy) : FnDef :=
  { name := "f", retTy := .void, params := [⟨"p", .ptr t⟩], body := .nop }

example : internalCallCompatible (.fnPtr .void [.ptr (.int .i32)])
    (takesPointerTo (.typedef "volatile" (.int .i32))) = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.ptr (.ptr (.int .i32))])
    (takesPointerTo (.typedef "restrict" (.ptr (.int .i32)))) = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.typedef "restrict" (.ptr (.int .i32))])
    (takesPointerTo (.int .i32)) = true := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.ptr (.const_ (.typedef "volatile" (.int .i32)))])
    (takesPointerTo (.typedef "volatile" (.const_ (.int .i32)))) = true := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.typedef "volatile" (.array (.int .i32) (some 3))])
    (takesPointerTo (.int .i32)) = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.typedef "volatile" (.array (.int .i32) (some 3))])
    (takesPointerTo (.typedef "volatile" (.int .i32))) = true := by decide +kernel

private def anonymousParam (name : String) : CTy := .typedef name (.anonStruct [("x", .int .i32)])
private def takesA : FnDef :=
  { name := "g", retTy := .void, params := [⟨"v", .ptr (anonymousParam "A")⟩], body := .nop }

example : internalCallCompatible (.fnPtr .void [.ptr (anonymousParam "B")]) takesA = false := by decide +kernel
example : internalCallCompatible (.fnPtr .void [.ptr (.typedef "alias" (anonymousParam "A"))]) takesA = true :=
  by decide +kernel

end C99.Sem
