import SepLogic.PCM.AutoSegment
import SepLogic.PCM.AutoStepExt
import C99.DSL

/-!
# Tests for `pcm_step_ext`

The tests prove each function for programs with the stated field layouts. Nested member
accesses use the enclosing struct declaration to derive the available byte extent.

- `getB`, `setB`, `arr`: member access through a nested struct (`p->s.b`), a member store,
  and array members decaying to pointers (`p->s.c[1]`, `p->arr[2]`).
- `flags`, `deref`: `_Bool` objects (struct fields, a local, and through a `_Bool *`), owned
  as their byte with `bv.toNat ≤ 1`.
-/

set_option maxRecDepth 100000

namespace SepLogic.PCM.StepExtTests

open Machine C99 C99.Sem C99.Spec C99.DSL SepLogic.PCM

/-- Equal C addresses select the true branch even when their tracked origins differ. -/
example {prog cfg ext n b off origin₁ origin₂ fs ctx mods env blks m os k Φ}
    (h : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.expr (.ret (.rval (.ptr b off origin₂) (.ptr .void))
      (.binRhsF .eq (.ptr b off origin₁) (.ptr .void) :: fs)) ctx mods) env blks m os k) Φ := by
  apply WP.cmp_ptr_canon rfl rfl (by trivial) (by trivial) (Or.inl rfl)
  · intro _
    exact h
  · intro hne
    exact (hne rfl).elim

def sInner : TagDef := .structDef [("a", .int .u32), ("b", .int .u64), ("c", .array (.int .u8) (some 4))]
def sOuter : TagDef :=
  .structDef [("x", .int .u64), ("s", .structTy "inner"), ("arr", .array (.int .u8) (some 4))]

private theorem inner_layout {tags : TypeEnv} (h : tags.lookup "inner" = some sInner) :
    sizeofTy tags (.structTy "inner") = 24 ∧
    fieldLayout? tags (.structTy "inner") "b" = some (8, .int .u64) ∧
    fieldLayout? tags (.structTy "inner") "a" = some (0, .int .u32) ∧
    fieldLayout? tags (.structTy "inner") "c" = some (16, .array (.int .u8) (some 4)) := by
  simp only [sizeofTy, sizeofAux, fieldLayout?, CTy.unqual, h, sInner]
  simp only [sizeofStructFields, sizeofAux, alignofAux, findStructField, sizeofTy, alignofTy]
  exact ⟨rfl, rfl, rfl, rfl⟩

def oPtr : CTy := .ptr (.structTy "outer")

/-- `return p->s.b;` -/
def fnGetB : FnDef :=
  { name := "getB", retTy := .int .u64, params := [{ name := "p", ty := oPtr }]
    body := .block [ .returnStmt (some (.member (.arrow (.var "p") "s") "b")) ] }

/-- `p->s.b = v; p->s.a = 1; return p->s.a;` -/
def fnSetB : FnDef :=
  { name := "setB", retTy := .int .u32, params := [{ name := "p", ty := oPtr }, { name := "v", ty := .int .u64 }]
    body := .block
      [ .expr (.assign .eq (.member (.arrow (.var "p") "s") "b") (.var "v"))
      , .expr (.assign .eq (.member (.arrow (.var "p") "s") "a") (.lit 1 .u32))
      , .returnStmt (some (.member (.arrow (.var "p") "s") "a")) ] }

/-- `return p->s.c[1] | p->arr[2];` -/
def fnArr : FnDef :=
  { name := "arr", retTy := .int .i32, params := [{ name := "p", ty := oPtr }]
    body := .block
      [ .returnStmt (some (.binary .bitOr (.index (.member (.arrow (.var "p") "s") "c") (.lit 1 .i32))
          (.index (.arrow (.var "p") "arr") (.lit 2 .i32)))) ] }

def specGetB (tags : TypeEnv) : PCMFnSpec where
  paramTys := [oPtr]
  retTy := .int .u64
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) g.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u64) rv⌝

theorem valid_getB {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hInner : prog.tags.lookup "inner" = some sInner)
    (hfl0 : fieldLayout? prog.tags (.structTy "outer") "s" = some (8, .structTy "inner"))
    : PCMBodyValid prog cfg ext n "getB" fnGetB (specGetB prog.tags) := by
  obtain ⟨hsize, hb, ha, hc⟩ := inner_layout hInner
  pcm_enter
  rcases _g with ⟨bS, o, q, v⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.cons.injEq, and_true] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

def specSetB (tags : TypeEnv) : PCMFnSpec where
  paramTys := [oPtr, .int .u64]
  retTy := .int .u32
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.int .u64) g.2.2 ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .u32)
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u32) rv⌝

theorem valid_setB {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hInner : prog.tags.lookup "inner" = some sInner)
    (hfl0 : fieldLayout? prog.tags (.structTy "outer") "s" = some (8, .structTy "inner"))
    : PCMBodyValid prog cfg ext n "setB" fnSetB (specSetB prog.tags) := by
  obtain ⟨hsize, hb, ha, hc⟩ := inner_layout hInner
  pcm_enter
  rcases _g with ⟨bS, o, v⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

def specArr (tags : TypeEnv) : PCMFnSpec where
  paramTys := [oPtr]
  retTy := .int .i32
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 25) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 34) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_arr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hInner : prog.tags.lookup "inner" = some sInner)
    (hfl0 : fieldLayout? prog.tags (.structTy "outer") "s" = some (8, .structTy "inner"))
    (hfl2 : fieldLayout? prog.tags (.structTy "outer") "arr" = some (32, .array (.int .u8) (some 4)))
    : PCMBodyValid prog cfg ext n "arr" fnArr (specArr prog.tags) := by
  obtain ⟨hsize, hb, ha, hc⟩ := inner_layout hInner
  pcm_enter
  rcases _g with ⟨bS, o, q, v1, v2⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.cons.injEq, and_true] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

def bPtr : CTy := .ptr (.structTy "bs")

/-- `bs.s.ok = (v != 0); _Bool t = p->flag; t = !t; return t && p->s.ok;` -/
def fnFlags : FnDef :=
  { name := "flags", retTy := .bool, params := [{ name := "p", ty := bPtr }, { name := "v", ty := .int .u32 }]
    body := .block
      [ .expr (.assign .eq (.member (.arrow (.var "p") "s") "ok") (.binary .ne (.var "v") (.lit 0 .u32)))
      , .decl { name := "t", ty := .bool, init? := some (.expr (.arrow (.var "p") "flag")) }
      , .expr (.assign .eq (.var "t") (.unary .logNot (.var "t")))
      , .returnStmt (some (.logAnd (.var "t") (.member (.arrow (.var "p") "s") "ok"))) ] }

/-- `*q = 1; return *q;` -/
def fnDeref : FnDef :=
  { name := "deref", retTy := .bool, params := [{ name := "q", ty := .ptr .bool }]
    body := .block
      [ .expr (.assign .eq (.deref (.var "q")) (.lit 1 .i32))
      , .returnStmt (some (.deref (.var "q"))) ] }

/-- `struct bs { _Bool flag; struct { int x; _Bool ok; } s; }`, with a named inner struct. -/
def sIn : TagDef := .structDef [("x", .int .i32), ("ok", .bool)]
def sBs : TagDef := .structDef [("flag", .bool), ("s", .structTy "bin")]

private theorem bin_layout {tags : TypeEnv} (h : tags.lookup "bin" = some sIn) :
    sizeofTy tags (.structTy "bin") = 8 ∧ fieldLayout? tags (.structTy "bin") "ok" = some (4, .bool) := by
  simp only [sizeofTy, sizeofAux, fieldLayout?, CTy.unqual, h, sIn]
  simp only [sizeofStructFields, sizeofAux, alignofAux, findStructField, sizeofTy, alignofTy]
  exact ⟨rfl, rfl⟩

def specFlags (tags : TypeEnv) : PCMFnSpec where
  paramTys := [bPtr, .int .u32]
  retTy := .bool
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 12 < ptrDiffLimit ∧
      g.2.2.2.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 4 + 4) (.int .u8)
  post := fun _ _ rv => ⌜PCMRetCanon .bool rv⌝

theorem valid_flags {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bs") "flag" = some (0, .bool))
    (hfl1 : fieldLayout? prog.tags (.structTy "bs") "s" = some (4, .structTy "bin"))
    (hBin : prog.tags.lookup "bin" = some sIn) :
    PCMBodyValid prog cfg ext n "flags" fnFlags (specFlags prog.tags) := by
  obtain ⟨hsize, hok⟩ := bin_layout hBin
  pcm_enter
  rcases _g with ⟨bS, o, q, fv⟩
  have ⟨⟨heq, hlim, hfv⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at hlim hfv _hSt
  pcm_run

def specDeref (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr .bool]
  retTy := .bool
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 g.2 (.int .u8)
  post := fun _ _ rv => ⌜PCMRetCanon .bool rv⌝

theorem valid_deref {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "deref" fnDeref (specDeref prog.tags) := by
  pcm_enter
  rcases _g with ⟨bS, o⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.cons.injEq, and_true] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

/-- info: 'SepLogic.PCM.StepExtTests.valid_getB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_getB

/-- info: 'SepLogic.PCM.StepExtTests.valid_setB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_setB

/-- info: 'SepLogic.PCM.StepExtTests.valid_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_arr

/-- info: 'SepLogic.PCM.StepExtTests.valid_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_flags

/-- info: 'SepLogic.PCM.StepExtTests.valid_deref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_deref

end SepLogic.PCM.StepExtTests
