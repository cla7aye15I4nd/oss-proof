import Logic.Interface.WPRules
import Logic.Interface.VCGen

/-!
# `@[c_vc]` Pure-Eval Simplification Lemmas (`Logic.Interface.Auto`)

0-TCB pure-evaluation lemmas used by the Iris symbolic executor (`Logic.Auto`).
-/

namespace Logic.Interface

@[c_vc] theorem evalCast_const (ty : Core.CTy) (v : AbsVal) :
    PureEval.evalCast (.const_ ty) v = PureEval.evalCast ty v := by
  simp [PureEval.evalCast, Core.CTy.unqual]

@[c_vc] theorem evalCast_ptr_null (ty : Core.CTy) :
    PureEval.evalCast (.ptr ty) .null = some .null := rfl

@[c_vc] theorem evalCast_ptr_ptr (ty : Core.CTy) (b : Nat) (off : Int) (lo hi : Nat) :
    PureEval.evalCast (.ptr ty) (.ptr b off lo hi) = some (.ptr b off lo hi) := rfl

@[c_vc] theorem evalCast_fnPtr_same (rty : Core.CTy) (ptys : List Core.CTy) (va : Bool)
    (sym : Core.SymRef) :
    PureEval.evalCast (.fnPtr rty ptys va) (.fnPtr sym (.fnPtr rty ptys va)) =
      some (.fnPtr sym (.fnPtr rty ptys va)) := by
  simp [PureEval.evalCast, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?]

@[c_vc] theorem isTruthy_null : PureEval.isTruthy .null = some false := rfl

@[c_vc] theorem isTruthy_ptr (b : Nat) (off : Int) (lo hi : Nat) :
    PureEval.isTruthy (.ptr b off lo hi) = some true := rfl

@[c_vc] theorem isTruthy_int (k : Core.IntKind) (v : Int) :
    PureEval.isTruthy (.int k v) = some (v != 0) := rfl

@[c_vc high] theorem isTruthy_ite_i32 (P : Prop) [Decidable P] :
    PureEval.isTruthy (.int .i32 (if P then 1 else 0)) = some (decide P) := by
  by_cases h : P <;> simp [h, PureEval.isTruthy]

@[c_vc high] theorem isTruthy_ite_logNot (b : Bool) :
    PureEval.isTruthy (.int .i32 (if b = true then 0 else 1)) = some (!b) := by
  cases b <;> rfl

@[c_vc] theorem absEnv_update_vals (env : AbsEnv) (k : String) (v : AbsVal) (y : String) :
    (env.update k v).vals y = if y = k then some v else env.vals y := by
  simp [AbsEnv.update]

@[c_vc] theorem absEnv_ofFn_vals (f : String → Option AbsVal) (y : String) :
    (AbsEnv.ofFn f).vals y = f y := rfl

@[c_vc] theorem absEnv_clearVals_vals (env : AbsEnv) (names : List String) (y : String) :
    (env.clearVals names).vals y = if names.contains y then none else env.vals y := rfl

@[c_vc] theorem absEnv_restoreScope_vals (outer inner : AbsEnv) (names : List String) (y : String) :
    (AbsEnv.restoreScope outer inner names).vals y =
      if names.contains y then outer.vals y else inner.vals y := rfl

end Logic.Interface
