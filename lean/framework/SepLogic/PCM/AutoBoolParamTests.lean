import SepLogic.PCM.AutoSegment
import C99.DSL

/-!
# Tests for `pcm_enter_ext`

Functions with `_Bool` parameters, each proved by `pcm_enter_ext` and `pcm_run`:

- `retb`: the parameter returned as an `int`;
- `pick`: the parameter tested in an `if`;
- `setf`: the parameter stored through a pointer into a `_Bool` member;
- `seten`: the parameter selecting a value in a conditional expression stored into an `int`
  member (`p->x = enable ? 1 : 0;`);
- `both`: two `_Bool` parameters, one `const`, combined by `&&`;
- `plain`: a function without a `_Bool` parameter, entered by `pcm_enter`.
-/

set_option maxRecDepth 100000

namespace SepLogic.PCM.BoolParamTests

open Machine C99 C99.Sem C99.Spec C99.DSL SepLogic.PCM

/-- `int retb(_Bool b) { return b; }` -/
def fnRetb : FnDef :=
  { name := "retb", retTy := .int .i32, params := [{ name := "b", ty := .bool }]
    body := .block [ .returnStmt (some (.var "b")) ] }

def specRetb : PCMFnSpec where
  paramTys := [.bool]
  retTy := .int .i32
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_retb {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "retb" fnRetb specRetb := by
  pcm_enter_ext
  pcm_run

/-- `int pick(int x, _Bool b) { if (b) return x; return 0; }` -/
def fnPick : FnDef :=
  { name := "pick", retTy := .int .i32
    params := [{ name := "x", ty := .int .i32 }, { name := "b", ty := .bool }]
    body := .block
      [ .ifStmt (.var "b") (.returnStmt (some (.var "x"))) none
      , .returnStmt (some (.lit 0 .i32)) ] }

def specPick : PCMFnSpec where
  paramTys := [.int .i32, .bool]
  retTy := .int .i32
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_pick {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pick" fnPick specPick := by
  pcm_enter_ext
  pcm_run

/-- `struct sb { int x; _Bool flag; };` -/
def sbPtr : CTy := .ptr (.structTy "sb")

/-- `void setf(struct sb *p, _Bool en) { p->flag = en; }` -/
def fnSetf : FnDef :=
  { name := "setf", retTy := .void
    params := [{ name := "p", ty := sbPtr }, { name := "en", ty := .bool }]
    body := .block [ .expr (.assign .eq (.arrow (.var "p") "flag") (.var "en")) ] }

def specSetf (tags : TypeEnv) : PCMFnSpec where
  paramTys := [sbPtr, .bool]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2 : Int))) ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8)
  post := fun g _ _ => pexists fun c : BitVec 8 => PointsToRW tags g.1 (g.2 + 4) (.int .u8) (.int .u8 c)

theorem valid_setf {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl : fieldLayout? prog.tags (.structTy "sb") "flag" = some (4, .bool)) :
    PCMBodyValid prog cfg ext n "setf" fnSetf (specSetf prog.tags) := by
  pcm_enter_ext
  rcases _g with ⟨bS, o⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

/-- `void seten(struct sb *p, _Bool enable) { p->x = enable ? 1 : 0; }` -/
def fnSeten : FnDef :=
  { name := "seten", retTy := .void
    params := [{ name := "p", ty := sbPtr }, { name := "enable", ty := .bool }]
    body := .block
      [ .expr (.assign .eq (.arrow (.var "p") "x")
          (.cond (.var "enable") (.lit 1 .i32) (.lit 0 .i32))) ] }

def specSeten (tags : TypeEnv) : PCMFnSpec where
  paramTys := [sbPtr, .bool]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2 : Int))) ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .i32)
  post := fun g _ _ => pexists fun v : Val => PointsToRW tags g.1 (g.2 + 0) (.int .i32) v

theorem valid_seten {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl : fieldLayout? prog.tags (.structTy "sb") "x" = some (0, .int .i32)) :
    PCMBodyValid prog cfg ext n "seten" fnSeten (specSeten prog.tags) := by
  pcm_enter_ext
  rcases _g with ⟨bS, o⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

/-- `int both(_Bool a, const _Bool b) { return a && b; }` -/
def fnBoth : FnDef :=
  { name := "both", retTy := .int .i32
    params := [{ name := "a", ty := .bool }, { name := "b", ty := .const_ .bool }]
    body := .block [ .returnStmt (some (.logAnd (.var "a") (.var "b"))) ] }

def specBoth : PCMFnSpec where
  paramTys := [.bool, .const_ .bool]
  retTy := .int .i32
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_both {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "both" fnBoth specBoth := by
  pcm_enter_ext
  pcm_run

/-- `int plain(int x) { return x; }`: no `_Bool` parameter, entered by `pcm_enter`. -/
def fnPlain : FnDef :=
  { name := "plain", retTy := .int .i32, params := [{ name := "x", ty := .int .i32 }]
    body := .block [ .returnStmt (some (.var "x")) ] }

def specPlain : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .int .i32
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_plain {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "plain" fnPlain specPlain := by
  pcm_enter_ext
  pcm_run

/-- info: 'SepLogic.PCM.BoolParamTests.valid_retb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_retb

/-- info: 'SepLogic.PCM.BoolParamTests.valid_pick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_pick

/-- info: 'SepLogic.PCM.BoolParamTests.valid_setf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_setf

/-- info: 'SepLogic.PCM.BoolParamTests.valid_seten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_seten

/-- info: 'SepLogic.PCM.BoolParamTests.valid_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_both

/-- info: 'SepLogic.PCM.BoolParamTests.valid_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_plain

end SepLogic.PCM.BoolParamTests
