import SepLogic.PCM.AutoSegment
import SepLogic.PCM.AutoBitField
import C99.DSL

/-!
# Tests for `pcm_step_bits`

`struct bf { unsigned a : 1; unsigned b : 3; unsigned x; }`: `a` and `b` share byte 0, owned as
one `unsigned char` cell; `x` is an ordinary member at offset 4. Each function is proved by
`pcm_enter` and `pcm_run`, for any program whose tag environment has the
stated field layouts.

- `setA`: store into `a`, then read the neighbour `b` from the same byte.
- `testA`: `a` as the condition of an `if`.
- `inner`: the bit-fields of a struct member (`p->in.b = v; return p->in.a;`), a store of a
  value that is not a constant.
- `kinds`: `struct bk { unsigned a : 1; int s : 2; _Bool c : 1; unsigned long l : 2; }`, all in
  byte 0: an unsigned, a signed (sign-extended on read), a `_Bool` (stored as `0`/`1`) and a
  64-bit-based bit-field, each stored and read back.
-/

set_option maxRecDepth 100000

namespace SepLogic.PCM.BitFieldTests

open Machine C99 C99.Sem C99.Spec C99.DSL SepLogic.PCM

def bfPtr : CTy := .ptr (.structTy "bf")
def tyA : CTy := .bitField (.int .u32) 1 0
def tyB : CTy := .bitField (.int .u32) 3 1

/-- `p->a = 1; return p->b;` -/
def fnSetA : FnDef :=
  { name := "setA", retTy := .int .i32, params := [{ name := "p", ty := bfPtr }]
    body := .block
      [ .expr (.assign .eq (.arrow (.var "p") "a") (.lit 1 .i32))
      , .returnStmt (some (.arrow (.var "p") "b")) ] }

/-- `if (p->a) p->x = 1; return 0;` -/
def fnTestA : FnDef :=
  { name := "testA", retTy := .int .i32, params := [{ name := "p", ty := bfPtr }]
    body := .block
      [ .ifStmt (.arrow (.var "p") "a") (.expr (.assign .eq (.arrow (.var "p") "x") (.lit 1 .u32))) none
      , .returnStmt (some (.lit 0 .i32)) ] }

def outPtr : CTy := .ptr (.structTy "out")

/-- `p->in.b = v; return p->in.a;` with `struct out { unsigned y; struct bf in; }`. -/
def fnInner : FnDef :=
  { name := "inner", retTy := .int .i32, params := [{ name := "p", ty := outPtr }, { name := "v", ty := .int .u32 }]
    body := .block
      [ .expr (.assign .eq (.member (.arrow (.var "p") "in") "b") (.var "v"))
      , .returnStmt (some (.member (.arrow (.var "p") "in") "a")) ] }

def specSetA (tags : TypeEnv) : PCMFnSpec where
  paramTys := [bfPtr]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_setA {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflA : fieldLayout? prog.tags (.structTy "bf") "a" = some (0, tyA))
    (hflB : fieldLayout? prog.tags (.structTy "bf") "b" = some (0, tyB)) :
    PCMBodyValid prog cfg ext n "setA" fnSetA (specSetA prog.tags) := by
  pcm_enter
  rcases _g with ⟨bS, o, x⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.cons.injEq, and_true] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

def specTestA (tags : TypeEnv) : PCMFnSpec where
  paramTys := [bfPtr]
  retTy := .int .i32
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .u32)
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_testA {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflA : fieldLayout? prog.tags (.structTy "bf") "a" = some (0, tyA))
    (hflX : fieldLayout? prog.tags (.structTy "bf") "x" = some (4, .int .u32)) :
    PCMBodyValid prog cfg ext n "testA" fnTestA (specTestA prog.tags) := by
  pcm_enter
  rcases _g with ⟨bS, o, q, x⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.cons.injEq, and_true] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

def specInner (tags : TypeEnv) : PCMFnSpec where
  paramTys := [outPtr, .int .u32]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 4 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

private theorem bitFieldMemberOrigin {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty base : CTy} {w sh : Nat} {parent : Option PtrOrigin} {field : String}
    (ht : ty = .bitField base w sh) (hc : PtrOrigin.covers parent off.toInt (sizeofTy tags ty) = true) :
    selectionOrigin tags m .lval false b off ty parent (some field) =
      some (some ⟨off.toInt, off.toInt + sizeofTy tags ty, (off.toInt, some field) :: (parent.map (·.path)).getD []⟩) := by
  subst ht
  have hs : (off.toInt + ↑(sizeofTy tags (.bitField base w sh)) - off.toInt).toNat = sizeofTy tags (.bitField base w sh) := by omega
  simp only [selectionOrigin, Bool.false_eq_true, ↓reduceIte, hc,
    bind, Option.bind, Option.isNone, Bool.false_and, CTy.unqual, pure, hs]
  rfl

theorem valid_inner {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflI : fieldLayout? prog.tags (.structTy "out") "in" = some (4, .structTy "bf"))
    (hflA : fieldLayout? prog.tags (.structTy "bf") "a" = some (0, tyA))
    (hflB : fieldLayout? prog.tags (.structTy "bf") "b" = some (0, tyB)) :
    PCMBodyValid prog cfg ext n "inner" fnInner (specInner prog.tags) := by
  have hbyte : 0 < sizeofTy prog.tags (.structTy "bf") :=
    C99.Logic.sizeof_struct_pos_of_bitField (base := .int .u32) (w := 1) (sh := 0) hflA (by decide)
  pcm_enter
  rcases _g with ⟨bS, o, x⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run
  refine WP.member_lval (by pcm_ext_field) (by pcm_ext_bound) ?_ (by
    apply bitFieldMemberOrigin (ty := tyB) (base := .int .u32) (w := 3) (sh := 1) rfl
    simp only [tyB, C99.Logic.sizeofTy_bitField, Nat.add_zero]
    exact covers_first_byte hbyte)
  pcm_run

def bkPtr : CTy := .ptr (.structTy "bk")
def tyKA : CTy := .bitField (.int .u32) 1 0
def tyKS : CTy := .bitField (.int .i32) 2 1
def tyKC : CTy := .bitField .bool 1 3
def tyKL : CTy := .bitField (.int .u64) 2 4

/-- `p->a = 1; p->s = -1; p->c = 5; p->l = 3; p->l; return p->a | p->s | p->c;` -/
def fnKinds : FnDef :=
  { name := "kinds", retTy := .int .i32, params := [{ name := "p", ty := bkPtr }]
    body := .block
      [ .expr (.assign .eq (.arrow (.var "p") "a") (.lit 1 .i32))
      , .expr (.assign .eq (.arrow (.var "p") "s") (.unary .neg (.lit 1 .i32)))
      , .expr (.assign .eq (.arrow (.var "p") "c") (.lit 5 .i32))
      , .expr (.assign .eq (.arrow (.var "p") "l") (.lit 3 .i32))
      , .expr (.arrow (.var "p") "l")
      , .returnStmt (some (.binary .bitOr (.binary .bitOr (.arrow (.var "p") "a")
          (.arrow (.var "p") "s")) (.arrow (.var "p") "c"))) ] }

def specKinds (tags : TypeEnv) : PCMFnSpec where
  paramTys := [bkPtr]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

theorem valid_kinds {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflA : fieldLayout? prog.tags (.structTy "bk") "a" = some (0, tyKA))
    (hflS : fieldLayout? prog.tags (.structTy "bk") "s" = some (0, tyKS))
    (hflC : fieldLayout? prog.tags (.structTy "bk") "c" = some (0, tyKC))
    (hflL : fieldLayout? prog.tags (.structTy "bk") "l" = some (0, tyKL)) :
    PCMBodyValid prog cfg ext n "kinds" fnKinds (specKinds prog.tags) := by
  pcm_enter
  rcases _g with ⟨bS, o, x⟩
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.cons.injEq, and_true] at heq
  subst heq
  dsimp only at hlim _hSt
  pcm_run

/-- info: 'SepLogic.PCM.BitFieldTests.valid_setA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_setA

/-- info: 'SepLogic.PCM.BitFieldTests.valid_testA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_testA

/-- info: 'SepLogic.PCM.BitFieldTests.valid_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_inner

/-- info: 'SepLogic.PCM.BitFieldTests.valid_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms valid_kinds

end SepLogic.PCM.BitFieldTests
