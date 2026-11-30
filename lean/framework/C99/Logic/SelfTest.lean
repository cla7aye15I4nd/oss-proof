import C99.Logic
import C99.DSL

/-!
# Framework self-test: recursion, mutual recursion, callbacks (`C99.Logic.SelfTest`)

A small C translation unit, written for this test (it is not upstream code), that
exercises exactly the call structures the previous proof architecture could not
express: mutual recursion (`even` / `odd`), direct recursion (`walk`), a call through a
function-pointer parameter (`cb`), and a pointer to a caller's local variable that is
passed down two calls and written through (`*acc = 1`), a loop over a local array, and a
function that reads and writes the members of a struct through a pointer (`touch`), and
one that declares a struct, writes its members directly, through `&s.f` and with `+=`,
and lends it to `touch` (`local_cell`). `span` reads and writes members of members.

`selftest_safety` proves every function valid against its spec for any program that
links the unit, with no ordering of the call graph and no termination measure.

A second unit (`strTU`) exercises NUL-terminated strings (`C99.Logic.CStr`):
`count_dots` walks a string with an index bounded by `strlen`, and `scan_end` walks it
with a pointer until it reads the terminator.

A third unit (`arithTU`, at the end of the file) exercises arithmetic on bytes and control
flow: `digit_sum` has a `for (;;)` loop, reads a `char` string through an
`unsigned char *`, computes in `int` with operands that promote to it, uses an enumeration
constant and divides `unsigned` values; `upto` reads after a loop a variable that the
loop initialises.
-/

namespace C99.Logic.SelfTest

open C99 C99.Sem C99.Logic C99.Proof

c_tu_begin selfTU "selftest.c"

c_typedef int (*visit_fn)(int *acc, unsigned n);

c_proto static int odd(unsigned n);

c_fn static int even(unsigned n) {
  if (n == 0) return 1;
  return odd(n - 1);
}

c_fn static int odd(unsigned n) {
  if (n == 0) return 0;
  return even(n - 1);
}

c_fn static int mark(int *acc, unsigned n) {
  *acc = 1;
  return 0;
}

c_fn static int walk(visit_fn cb, int *acc, unsigned n) {
  if (n == 0) return 0;
  if (cb(acc, n)) return 1;
  return walk(cb, acc, n - 1);
}

c_fn static unsigned count_down(unsigned n) {
  unsigned steps = 0;
  while (n != 0) {
    n = n - 1;
    steps = steps + 1;
  }
  return steps;
}

c_fn static unsigned fill(unsigned n) {
  unsigned short buf[8];
  unsigned i;
  for (i = 0; i < 8; i++)
    buf[i] = (unsigned short)(n + i);
  return buf[n & 7];
}

c_struct cell {
  int * link;
  unsigned count;
  unsigned last;
};

c_fn static unsigned touch(struct cell * c) {
  if (c->link == 0) return 0;
  c->last = c->count;
  return c->count + 1;
}

c_fn static unsigned local_cell(unsigned n) {
  struct cell s;
  unsigned * q;
  s.link = 0;
  s.count = n;
  q = &s.count;
  *q = *q + 1;
  s.count += 2;
  return s.count + touch(&s);
}

c_struct pt {
  int x;
  int y;
};

c_struct seg {
  unsigned id;
  struct pt a;
  struct pt b;
};

c_fn static int span(struct seg * s) {
  s->b.y = s->a.x;
  return s->b.y;
}

c_fn static unsigned drain(unsigned n) {
  unsigned steps = 0;
  for (; n; n.-)
    steps++;
  return steps;
}

c_fn int run(unsigned n) {
  int acc;
  acc = 0;
  walk(mark, &acc, n);
  return even(n);
}

c_tu_end selfTU

/-! ## Specs -/

/-- `even`, `odd` and `run`: an `unsigned` in, an `int` out, nothing owned. -/
def paritySpec : FnSpec where
  paramTys := [.int .u32]
  retTy := .int .i32
  pre := fun _ args h => (∃ n, args = [.int .u32 n]) ∧ h = PMem.empty
  post := fun _ _ rv h => (∃ r, rv = .int .i32 r) ∧ h = PMem.empty

/-- The contract of a visitor callback, and the spec of `mark`: it borrows one
initialised `int` object — of any allocation kind — and gives it back initialised.
The logical variables say which block and which kind. -/
def visitSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .i32), .int .u32]
  retTy := .int .i32
  ghost := BlockId × AllocKind × Val
  pre := fun g args h => (∃ n, args = [.ptr g.1 0, .int .u32 n]) ∧
    slot tags g.2.1 g.1 (.int .i32) (some g.2.2) h
  post := fun g _ rv h => (∃ r, rv = .int .i32 r) ∧
    ∃ v', slot tags g.2.1 g.1 (.int .i32) (some v') h

/-- The functions that may be passed as a visitor. -/
def IsVisitor (sym : String) : Prop := sym = "mark"

abbrev visitFnTy : CTy :=
  .typedef "visit_fn" (.fnPtr (.int .i32) [.ptr (.int .i32), .int .u32])

/-- `walk(cb, acc, n)`: `cb` is a visitor and `acc` points to a borrowed `int`. -/
def walkSpec (tags : TypeEnv) : FnSpec where
  paramTys := [visitFnTy, .ptr (.int .i32), .int .u32]
  retTy := .int .i32
  ghost := BlockId × AllocKind × Val
  pre := fun g args h =>
    (∃ cb n, args = [.fnPtr cb, .ptr g.1 0, .int .u32 n] ∧ IsVisitor cb) ∧
    slot tags g.2.1 g.1 (.int .i32) (some g.2.2) h
  post := fun g _ rv h => (∃ r, rv = .int .i32 r) ∧
    ∃ v', slot tags g.2.1 g.1 (.int .i32) (some v') h

/-- `count_down`: an `unsigned` in, an `unsigned` out, nothing owned. -/
def countSpec : FnSpec where
  paramTys := [.int .u32]
  retTy := .int .u32
  pre := fun _ args h => (∃ n : BitVec 32, args = [.int .u32 n]) ∧ h = PMem.empty
  post := fun _ _ rv h => (∃ r, rv = .int .u32 r) ∧ h = PMem.empty

/-- How `struct cell` is laid out: three scalar members. -/
def cellL : SLayout where
  size := 16
  align := 8
  cells := [("link", 0, .ptr (.int .i32)), ("count", 8, .int .u32), ("last", 12, .int .u32)]

/-- `touch(c)`: `c` points to a borrowed `struct cell` — of any allocation kind — whose
members `link` and `count` are initialised. It comes back with those two unchanged;
`last` may have been written. -/
def touchSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "cell")]
  retTy := .int .u32
  ghost := BlockId × AllocKind × Val × BitVec 32
  pre := fun g args h => args = [.ptr g.1 0] ∧
    sobj tags g.2.1 g.1 cellL (recOf [("link", g.2.2.1), ("count", .int .u32 g.2.2.2)]) h
  post := fun g _ rv h => (∃ r, rv = .int .u32 r) ∧
    ∃ vals, sobj tags g.2.1 g.1 cellL vals h ∧
      vals "link" = some g.2.2.1 ∧ vals "count" = some (.int .u32 g.2.2.2)

/-- `struct pt`: two `int`s. -/
def ptL : SLayout where
  size := 8
  align := 4
  cells := [("x", 0, .int .i32), ("y", 4, .int .i32)]

/-- How member access sees `struct seg`: `a` and `b` are themselves structs. -/
def segT : SLayout where
  size := 20
  align := 4
  cells := [("id", 0, .int .u32), ("a", 4, .structTy "pt"), ("b", 12, .structTy "pt")]

/-- The scalar cells of a `struct seg` object, nested members flattened. -/
def segL : SLayout where
  size := 20
  align := 4
  cells := [("id", 0, .int .u32), ("a.x", 4, .int .i32), ("a.y", 8, .int .i32),
    ("b.x", 12, .int .i32), ("b.y", 16, .int .i32)]

/-- `span(s)`: borrows a `struct seg` whose `a.x` is initialised and gives it back. -/
def spanSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "seg")]
  retTy := .int .i32
  ghost := BlockId × AllocKind × BitVec 32
  pre := fun g args h => args = [.ptr g.1 0] ∧
    sobj tags g.2.1 g.1 segL (recOf [("a.x", .int .i32 g.2.2)]) h
  post := fun g _ rv h => (∃ r, rv = .int .i32 r) ∧ ∃ vals, sobj tags g.2.1 g.1 segL vals h

def specs (tags : TypeEnv) : List (String × FnSpec) := [
  ("even", paritySpec),
  ("odd", paritySpec),
  ("mark", visitSpec tags),
  ("walk", walkSpec tags),
  ("run", paritySpec),
  ("count_down", countSpec),
  ("fill", countSpec),
  ("touch", touchSpec tags),
  ("local_cell", countSpec),
  ("span", spanSpec tags),
  ("drain", countSpec)
]

def Γ (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs tags)

/-- `prog` links the unit. -/
structure Linked (prog : Prog) : Prop where
  even : prog.fns "even" = some selfTU_fn_even
  odd : prog.fns "odd" = some selfTU_fn_odd
  mark : prog.fns "mark" = some selfTU_fn_mark
  walk : prog.fns "walk" = some selfTU_fn_walk
  run : prog.fns "run" = some selfTU_fn_run
  count_down : prog.fns "count_down" = some selfTU_fn_count_down
  fill : prog.fns "fill" = some selfTU_fn_fill
  touch : prog.fns "touch" = some selfTU_fn_touch
  local_cell : prog.fns "local_cell" = some selfTU_fn_local_cell
  span : prog.fns "span" = some selfTU_fn_span
  seg_layout : HasLayout prog.tags (.structTy "seg") segT
  pt_layout : HasLayout prog.tags (.structTy "pt") ptL
  cell_layout : HasLayout prog.tags (.structTy "cell") cellL
  cell_size : HasSize prog.tags (.structTy "cell") cellL
  touch_proto : prog.fnProtos "touch" = some (.int .u32, [.ptr (.structTy "cell")], false)
  touch_enum : enumConst? prog.tags "touch" = none
  touch_unbound : (prog.fnStatics "local_cell" ++ prog.globalEnv).lookup "touch" = none
  drain : prog.fns "drain" = some selfTU_fn_drain
  even_proto : prog.fnProtos "even" = some (.int .i32, [.int .u32], false)
  odd_proto : prog.fnProtos "odd" = some (.int .i32, [.int .u32], false)
  mark_proto : prog.fnProtos "mark" = some (.int .i32, [.ptr (.int .i32), .int .u32], false)
  walk_proto : prog.fnProtos "walk" =
    some (.int .i32, [visitFnTy, .ptr (.int .i32), .int .u32], false)
  even_enum : enumConst? prog.tags "even" = none
  odd_enum : enumConst? prog.tags "odd" = none
  mark_enum : enumConst? prog.tags "mark" = none
  walk_enum : enumConst? prog.tags "walk" = none
  unbound : ∀ f x, f ∈ ["even", "odd", "walk", "run"] → x ∈ ["even", "odd", "mark", "walk"] →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Bodies -/

theorem even_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "even" selfTU_fn_even paritySpec := by
  have hproto := hL.odd_proto
  have henum := hL.odd_enum
  have hunbound := hL.unbound "even" "odd" (by simp) (by simp)
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · c_steps
    c_fn_name []
    c_steps
    c_call_emp () ⟨⟨_, rfl⟩, rfl⟩
    obtain ⟨h1, ⟨⟨r, rfl⟩, rfl⟩, hre⟩ := hS.head_elim
    replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem odd_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "odd" selfTU_fn_odd paritySpec := by
  have hproto := hL.even_proto
  have henum := hL.even_enum
  have hunbound := hL.unbound "odd" "even" (by simp) (by simp)
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · c_steps
    c_fn_name []
    c_steps
    c_call_emp () ⟨⟨_, rfl⟩, rfl⟩
    obtain ⟨h1, ⟨⟨r, rfl⟩, rfl⟩, hre⟩ := hS.head_elim
    replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `mark` writes through its pointer argument into an object it only borrows. -/
theorem mark_body (n : Nat) :
    BodyValid prog cfg ext G n "mark" selfTU_fn_mark (visitSpec prog.tags) := by
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨b, kd, v⟩ := g
  obtain ⟨⟨n0, rfl⟩, hslot⟩ := hpre
  refine body_enter (atoms0 := [slot prog.tags kd b (.int .i32) (some v)]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hslot) ?_
  intro m1 hS
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)

/-- `walk` calls its function-pointer parameter and then itself. -/
theorem walk_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "walk" selfTU_fn_walk (walkSpec prog.tags) := by
  have hproto := hL.walk_proto
  have henum := hL.walk_enum
  have hunbound := hL.unbound "walk" "walk" (by simp) (by simp)
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨b, kd, v⟩ := g
  obtain ⟨⟨cb, n0, rfl, hvis⟩, hslot⟩ := hpre
  cases hvis
  refine body_enter (atoms0 := [slot prog.tags kd b (.int .i32) (some v)]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hslot) ?_
  intro m1 hS
  c_steps
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)
  · c_steps
    -- the indirect call `cb(acc, n)`: lend the borrowed object to the visitor
    c_call_atom 3 (b, kd, v) (fun _ hh => ⟨⟨_, rfl⟩, hh⟩)
    obtain ⟨h1, ⟨⟨r, rfl⟩, v', hsl⟩, hre⟩ := hS.head_elim
    replace hS := hre _ hsl
    c_steps
    · c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)
    · c_steps
      c_fn_name []
      c_steps
      -- the recursive call
      c_call_atom 0 (b, kd, v') (fun _ hh => ⟨⟨_, _, rfl, rfl⟩, hh⟩)
      obtain ⟨h2, ⟨⟨r2, rfl⟩, v'', hsl2⟩, hre2⟩ := hS.head_elim
      replace hS := hre2 _ hsl2
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)

/-- `run` lends its own local variable down the call chain and gets it back. -/
theorem run_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "run" selfTU_fn_run paritySpec := by
  have hp1 := hL.walk_proto
  have hp2 := hL.mark_proto
  have hp3 := hL.even_proto
  have he1 := hL.walk_enum
  have he2 := hL.mark_enum
  have he3 := hL.even_enum
  have hu1 := hL.unbound "run" "walk" (by simp) (by simp)
  have hu2 := hL.unbound "run" "mark" (by simp) (by simp)
  have hu3 := hL.unbound "run" "even" (by simp) (by simp)
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_fn_name []
  c_steps
  c_call_atom 0 (_, _, _) (fun _ hh => ⟨⟨_, _, rfl, rfl⟩, hh⟩)
  obtain ⟨h1, ⟨⟨r, rfl⟩, v', hsl⟩, hre⟩ := hS.head_elim
  replace hS := hre _ hsl
  c_steps
  c_fn_name []
  c_steps
  c_call_emp () ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨h2, ⟨⟨r2, rfl⟩, rfl⟩, hre2⟩ := hS.head_elim
  replace hS := (hre2 emp rfl).drop_emp (fun _ hh => hh)
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `count_down` loops: the invariant says only that the two variables are still
initialised `unsigned` slots. No termination measure is needed. -/
theorem count_down_body (n : Nat) :
    BodyValid prog cfg ext G n "count_down" selfTU_fn_count_down countSpec := by
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : BitVec 32 × BitVec 32) =>
    [slot prog.tags .stack m1.nextBlock (.int .u32) (some (.int .u32 a.1)),
     slot prog.tags .stack m.nextBlock (.int .u32) (some (.int .u32 a.2))]) (_, n0)
  obtain ⟨s, x⟩ := a
  c_steps
  · -- n != 0: run the body, come back to the head with new values
    c_steps
    exact ih (_, _) _ _ hS
  · -- n == 0: leave the loop
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- What changes while `fill` runs: the counter, and which elements of the local array
are initialised. -/
structure FillV where
  i : BitVec 32
  vals : Nat → Option Val
  hi : i.toNat ≤ 8
  hinit : ∀ j, j < i.toNat → ∃ x : BitVec 16, vals j = some (.int .u16 x)

/-- `fill` writes a local array in a `for` loop and then reads one element at an index
computed from its argument: the invariant says that the elements below the counter are
initialised, and the read is in bounds because the index is masked. -/
theorem fill_body (n : Nat) :
    BodyValid prog cfg ext G n "fill" selfTU_fn_fill countSpec := by
  c_intro
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : FillV) =>
    [slot _ _ _ _ (some (.int .u32 a.i)), arr _ _ _ _ _ a.vals, _])
    ⟨0, fun _ => none, by decide, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨iv, vals, hi, hinit⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · c_steps
    refine ih ⟨_, _, ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
    · rw [toNat_add_one32 iv (by omega)]; omega
    · intro j hj
      rw [toNat_add_one32 iv (by omega)] at hj
      by_cases hji : j = iv.toNat
      · subst hji
        rw [Int.toNat_natCast]
        exact ⟨_, setAt_same vals _ _⟩
      · obtain ⟨x, hx⟩ := hinit j (by omega)
        rw [Int.toNat_natCast]
        exact ⟨x, (setAt_ne vals _ hji).trans hx⟩
  · c_steps
    c_arr_read_from (show ∀ j, j < 8 → ∃ x, vals j = some x from
      fun j hj => let ⟨x, hx⟩ := hinit j (by omega); ⟨_, hx⟩)
    obtain ⟨bv, rfl⟩ := hcan.int_cases
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `touch` reads a pointer member and an integer member of a borrowed struct and writes
a third member. -/
theorem touch_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "touch" selfTU_fn_touch (touchSpec prog.tags) := by
  have hcell := hL.cell_layout
  c_intro
  obtain ⟨b, kd, lk, cnt⟩ := g
  obtain ⟨rfl, hobj⟩ := hpre
  refine body_enter
    (atoms0 := [sobj prog.tags kd b cellL (recOf [("link", lk), ("count", .int .u32 cnt)])])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  -- what `link` contains is a pointer value: null, or an address
  have hlk : Canon .ptr lk := (hS.sobj_in (i := 1) rfl).canon (o := 0) rfl rfl rfl
  rcases hlk.ptr_cases with rfl | ⟨lb, lo, rfl⟩
  · -- `c->link == 0`: nothing is written
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl, rfl, rfl⟩)
  · -- otherwise `last` is written; `link` and `count` are as before
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl, rfl, rfl⟩)

/-- `local_cell` declares a struct, writes its members directly, through the address of a
member and with a compound assignment, and lends it to `touch`. -/
theorem local_cell_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "local_cell" selfTU_fn_local_cell countSpec := by
  have hcell := hL.cell_layout
  have hsize := hL.cell_size
  have hproto := hL.touch_proto
  have henum := hL.touch_enum
  have hunbound := hL.touch_unbound
  c_intro
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  -- lend the local struct to `touch`, as the two members its spec asks for
  c_call [1] (_, _, _, _)
    (fun _ hh => ⟨rfl, sobj_of_rec (sep_emp_right.mp hh) (by exact ⟨rfl, rfl, trivial⟩)⟩)
  obtain ⟨h1, ⟨⟨r, rfl⟩, vals', hso, _, _⟩, hre⟩ := hS.head_elim
  replace hS := hre _ hso
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `span` reads and writes members of members (`s->a.x`, `s->b.y`): the offsets add up.
The member table of `struct seg`, whose members are structs, is computed from the tag
environment like any other (`hasLayout_of_tags`). -/
theorem span_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "span" selfTU_fn_span (spanSpec prog.tags) := by
  have hseg := hL.seg_layout
  have hpt := hL.pt_layout
  c_intro
  obtain ⟨b, kd, v⟩ := g
  obtain ⟨rfl, hobj⟩ := hpre
  refine body_enter (atoms0 := [sobj prog.tags kd b segL (recOf [("a.x", .int .i32 v)])])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)

/-- `drain`: the condition of the loop is the variable `n` itself, so the loop rule reads
it under the invariant. -/
theorem drain_body (n : Nat) :
    BodyValid prog cfg ext G n "drain" selfTU_fn_drain countSpec := by
  c_intro
  obtain ⟨⟨n0, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : BitVec 32 × BitVec 32) =>
    [slot _ _ _ _ (some (.int .u32 a.1)), slot _ _ _ _ (some (.int .u32 a.2))]) (_, n0)
  obtain ⟨s, x⟩ := a
  dsimp only at hS
  c_steps
  · c_steps
    exact ih (_, _) _ _ hS
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-! ## The table -/

/-- **Every function of the unit is valid against its spec**, in any program that
links it, for any pointer configuration and any external-call handler. There is no
hypothesis about other functions: the table is closed. -/
theorem selftest_safety (hL : Linked prog) :
    ∀ n, TableValid prog cfg ext G (Γ prog.tags) n :=
  table_valid_ofList (specs prog.tags)
    ⟨.body _ hL.even ⟨rfl, rfl, rfl⟩ (fun n hΓ => even_body hL n hΓ),
     .body _ hL.odd ⟨rfl, rfl, rfl⟩ (fun n hΓ => odd_body hL n hΓ),
     .body _ hL.mark ⟨rfl, rfl, rfl⟩ (fun n _ => mark_body n),
     .body _ hL.walk ⟨rfl, rfl, rfl⟩ (fun n hΓ => walk_body hL n hΓ),
     .body _ hL.run ⟨rfl, rfl, rfl⟩ (fun n hΓ => run_body hL n hΓ),
     .body _ hL.count_down ⟨rfl, rfl, rfl⟩ (fun n _ => count_down_body n),
     .body _ hL.fill ⟨rfl, rfl, rfl⟩ (fun n _ => fill_body n),
     .body _ hL.touch ⟨rfl, rfl, rfl⟩ (fun n _ => touch_body hL n),
     .body _ hL.local_cell ⟨rfl, rfl, rfl⟩ (fun n hΓ => local_cell_body hL n hΓ),
     .body _ hL.span ⟨rfl, rfl, rfl⟩ (fun n _ => span_body hL n),
     .body _ hL.drain ⟨rfl, rfl, rfl⟩ (fun n _ => drain_body n),
     trivial⟩

end

/-! ## End to end: from the spec table to the trusted `Safe` -/

/-- The program consisting of the unit alone links it; every fact is computed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env) (hst : ∀ f, st f = [])
    (hg : ∀ x, x ∈ ["even", "odd", "mark", "walk", "touch"] → gEnv.lookup x = none) :
    Linked (mkProg [selfTU] gEnv st) where
  even := rfl
  odd := rfl
  mark := rfl
  walk := rfl
  run := rfl
  count_down := rfl
  fill := rfl
  touch := rfl
  local_cell := rfl
  span := rfl
  seg_layout := hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
  pt_layout := hasLayout_of_struct rfl ⟨_, rfl⟩
  cell_layout := hasLayout_of_struct rfl ⟨_, rfl⟩
  cell_size := hasSize_of_struct rfl rfl rfl rfl
  touch_proto := rfl
  touch_enum := by
    show enumConst? [("cell", TagDef.structDef _ _), ("pt", TagDef.structDef _ _),
      ("seg", TagDef.structDef _ _)] "touch" = none
    simp [enumConst?]
  touch_unbound := by
    show List.lookup "touch" (st "local_cell" ++ gEnv) = none
    rw [hst]
    exact hg "touch" (by simp)
  drain := rfl
  even_proto := rfl
  odd_proto := rfl
  mark_proto := rfl
  walk_proto := rfl
  even_enum := by
    show enumConst? [("cell", TagDef.structDef _ _), ("pt", TagDef.structDef _ _),
      ("seg", TagDef.structDef _ _)] "even" = none
    simp [enumConst?]
  odd_enum := by
    show enumConst? [("cell", TagDef.structDef _ _), ("pt", TagDef.structDef _ _),
      ("seg", TagDef.structDef _ _)] "odd" = none
    simp [enumConst?]
  mark_enum := by
    show enumConst? [("cell", TagDef.structDef _ _), ("pt", TagDef.structDef _ _),
      ("seg", TagDef.structDef _ _)] "mark" = none
    simp [enumConst?]
  walk_enum := by
    show enumConst? [("cell", TagDef.structDef _ _), ("pt", TagDef.structDef _ _),
      ("seg", TagDef.structDef _ _)] "walk" = none
    simp [enumConst?]
  unbound := by
    intro f x _ hx
    show List.lookup x (st f ++ gEnv) = none
    rw [hst f]
    exact hg x (List.mem_append_left ["touch"] hx)

/-- **`run(x)` never reaches undefined behaviour**, for every input, every initial
memory and every OS state, in the sense of the trusted definition `C99.Sem.Safe`.
The only hypotheses are about the environment the program is started in. -/
theorem run_safe (cfg : PointerConfig) (ext : ExtHandler) (gEnv : Env) (st : String → Env)
    (hst : ∀ f, st f = [])
    (hg : ∀ x, x ∈ ["even", "odd", "mark", "walk", "touch"] → gEnv.lookup x = none)
    (m : Mem) (os : OSState) (x : BitVec 32) :
    Safe (mkProg [selfTU] gEnv st) cfg ext
      (.running
        (.expr (.ret (.rval (.int .u32 x) (.int .u32))
          [.callArgF "run" (.fnPtr (.int .i32) [.int .u32] false) [] []]) .returnVal [])
        gEnv [] m os (.stop (.int .i32))) := by
  refine entry_safe (G := PMem.empty) (F := PMem.empty)
    (Γ := Γ (mkProg [selfTU] gEnv st).tags) (S := paritySpec) (g := ())
    (args := [.int .u32 x]) (h := PMem.empty)
    (selftest_safety (linked_mkProg gEnv st hst hg)) rfl (stepDet_callArg_last ..) rfl ?_
    ⟨⟨x, rfl⟩, rfl⟩ trivial ⟨PMem.disj_empty_left _, ?_⟩ (PMem.Sub.refl _) ?_
  · have hc : castVal m (.int .u32) (.int .u32 x) = some (.int .u32 x) := castVal_int_self m .u32 x
    simp [coerceCallArgs, paritySpec, hc]
  · intro b blk hb
    rcases hb with hb | hb <;> cases hb
  · rintro rv h' m' ⟨⟨r, rfl⟩, _⟩
    exact .inr ⟨_, castVal_int_self m' .i32 r⟩

/-! ## NUL-terminated strings -/

c_tu_begin strTU "strtest.c"

c_proto extern unsigned long strlen(const char * __s);

c_fn static unsigned count_dots(const char *s) {
  unsigned long i;
  unsigned long n = strlen(s);
  unsigned c = 0;
  for (i = 0; i < n; i++) {
    if (s[i] == '.')
      c++;
  }
  return c;
}

c_fn static unsigned long scan_end(const char *s) {
  const char *p = s;
  while (*p)
    p++;
  return (unsigned long)(p - s);
}

c_fn static unsigned long lend_len(void) {
  char buf[4];
  buf[0] = 'a';
  buf[1] = 0;
  return strlen(buf);
}

c_tu_end strTU

/-- `count_dots(s)`: `s` points to a string of the caller's frame, which is only read. -/
def countDotsSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .u32
  ghost := StrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [] h
  ro := fun g _ F => CStr tags F g.b (.int .i8) g.o g.n
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .u32 r) ∧ sepList [] h

/-- `scan_end(s)`: the same contract, and the result is the length of the string. -/
def scanEndSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .u64
  ghost := StrG
  pre := fun g args h => args = [.ptr g.b (Int64.ofInt g.o)] ∧ sepList [] h
  ro := fun g _ F => CStr tags F g.b (.int .i8) g.o g.n
  post := fun g _ rv h => (∃ r : BitVec 64, rv = .int .u64 r ∧ r.toNat = g.n) ∧ sepList [] h

/-- `lend_len()`: nothing in, an `unsigned long` out, nothing owned. -/
def lendLenSpec : FnSpec where
  paramTys := []
  retTy := .int .u64
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 64, rv = .int .u64 r) ∧ sepList [] h

def strSpecs (tags : TypeEnv) : List (String × FnSpec) := [
  ("strlen", strlenSpec),
  ("count_dots", countDotsSpec tags),
  ("scan_end", scanEndSpec tags),
  ("lend_len", lendLenSpec)
]

def strΓ (tags : TypeEnv) : SpecTable := SpecTable.ofList (strSpecs tags)

/-- `prog` links the string unit, and `strlen` is the library function. -/
structure StrLinked (prog : Prog) : Prop where
  count_dots : prog.fns "count_dots" = some strTU_fn_count_dots
  scan_end : prog.fns "scan_end" = some strTU_fn_scan_end
  lend_len : prog.fns "lend_len" = some strTU_fn_lend_len
  strlen_proto : prog.fnProtos "strlen" = some (.int .u64, [.ptr (.const_ (.int .i8))], false)
  strlen_enum : enumConst? prog.tags "strlen" = none
  strlen_unbound : (prog.fnStatics "count_dots" ++ prog.globalEnv).lookup "strlen" = none
  strlen_unbound' : (prog.fnStatics "lend_len" ++ prog.globalEnv).lookup "strlen" = none

/-- What changes while `count_dots` loops: the index, at most the length, and the count. -/
structure DotsV (sn : Nat) where
  i : BitVec 64
  c : BitVec 32
  hi : i.toNat ≤ sn

/-- What changes while `scan_end` loops: where `p` points, inside the string. -/
structure ScanV (o : Int) (sn : Nat) where
  q : Int
  hq : o ≤ q ∧ q ≤ o + sn

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- `count_dots`: `s[i]` is in bounds because `i < strlen(s)`. -/
theorem count_dots_body (hL : StrLinked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (strΓ prog.tags) n) :
    BodyValid prog cfg ext G n "count_dots" strTU_fn_count_dots (countDotsSpec prog.tags) := by
  have hproto := hL.strlen_proto
  have henum := hL.strlen_enum
  have hunbound := hL.strlen_unbound
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : CStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.fstr.mono hs)
  c_open ⟨⟨r, rfl, hr⟩, hl⟩
  have hr64 := r.isLt
  c_steps
  c_loop (fun (a : DotsV sn) =>
    [slot _ _ _ _ (some (.int .u32 a.c)), _, slot _ _ _ _ (some (.int .u64 a.i)), _]) ⟨0, 0, by simp⟩
  obtain ⟨iv, cv, hi⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · -- `s[i] == '.'`
    refine ih ⟨_, _, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
    rw [toNat_add_one64 iv (by omega)]; omega
  · c_steps
    refine ih ⟨_, _, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
    rw [toNat_add_one64 iv (by omega)]; omega
  · -- `i == n`
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `scan_end`: `p++` stays inside the string because the byte just read was not the
terminator; at the exit `p` is at the terminator, so `p - s` is the length. -/
theorem scan_end_body (n : Nat) :
    BodyValid prog cfg ext G n "scan_end" strTU_fn_scan_end (scanEndSpec prog.tags) := by
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  have hstr : CStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  have hbound := hstr.fstr.bound
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : ScanV o sn) => [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q))), _]) ⟨o, by omega⟩
  obtain ⟨q, hq0, hq1⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · -- `*p != 0`: the body has run
    c_continue ⟨q + 1, by omega⟩
  · -- `*p == 0`
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl, by
      rw [toNat_u64_of_ptrdiff (by omega) (by omega)]
      show (q - o).toNat = sn
      omega⟩, hl⟩)

/-- `lend_len`: a string is built in a local array, which the function owns, and passed to
`strlen`, whose contract asks for a string in its frame: the array is lent
(`c_call_lend_arr`, `arr_cstr`). -/
theorem lend_len_body (hL : StrLinked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (strΓ prog.tags) n) :
    BodyValid prog cfg ext G n "lend_len" strTU_fn_lend_len lendLenSpec := by
  have hproto := hL.strlen_proto
  have henum := hL.strlen_enum
  have hunbound := hL.strlen_unbound'
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call_lend_arr (⟨_, 0, 1⟩ : StrG) ⟨rfl, rfl⟩
    (fun h2 F' hl2 hsub _ =>
      (arr_cstr (n := 1) hl2 (i := 0) rfl ⟨rfl, rfl⟩ (by decide) ⟨_, setAt_same _ _ _, by decide⟩
        (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨_, (setAt_ne _ _ (by decide)).trans (setAt_same _ _ _), by decide⟩)
        hsub).fstr)
  c_open ⟨⟨r, rfl, hr⟩, hl⟩
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- **The functions are valid against their specs**, in any program that links the unit
and in which `strlen` meets `strlenSpec`. -/
theorem strtest_safety (hL : StrLinked prog)
    (hstrlen : ∀ n, FnValid prog cfg ext G n "strlen" strlenSpec) :
    ∀ n, TableValid prog cfg ext G (strΓ prog.tags) n :=
  table_valid_ofList (strSpecs prog.tags)
    ⟨.valid hstrlen,
     .body _ hL.count_dots ⟨rfl, rfl, rfl⟩ (fun n hΓ => count_dots_body hL n hΓ),
     .body _ hL.scan_end ⟨rfl, rfl, rfl⟩ (fun n _ => scan_end_body n),
     .body _ hL.lend_len ⟨rfl, rfl, rfl⟩ (fun n hΓ => lend_len_body hL n hΓ),
     trivial⟩

end

/-- The program consisting of the string unit alone links it. -/
theorem str_linked_mkProg (gEnv : Env) (st : String → Env) (hst : st "count_dots" = [])
    (hst' : st "lend_len" = [])
    (hg : gEnv.lookup "strlen" = none) : StrLinked (mkProg [strTU] gEnv st) where
  count_dots := rfl
  scan_end := rfl
  lend_len := rfl
  strlen_proto := rfl
  strlen_enum := by show enumConst? [] "strlen" = none; simp [enumConst?]
  strlen_unbound := by simp [mkProg, hst, hg]
  strlen_unbound' := by simp [mkProg, hst', hg]

/-- **`count_dots(s)` never reaches undefined behaviour** when `s` points to a string, in
the sense of the trusted definition `C99.Sem.Safe` and under the trusted libc model: no
function is assumed, `strlen` being the model's. The string may be anywhere in memory;
the whole memory is the frame. -/
theorem count_dots_safe (cfg : PointerConfig) (gEnv : Env) (st : String → Env)
    (hst : st "count_dots" = []) (hst' : st "lend_len" = []) (hg : gEnv.lookup "strlen" = none)
    (m : Mem) (os : OSState) (b : BlockId) (o : Int) (sn : Nat)
    (hstr : CStr (mkProg [strTU] gEnv st).tags m.blocks b (.int .i8) o sn) :
    Safe (mkProg [strTU] gEnv st) cfg Libc.ExtStep
      (.running
        (.expr (.ret (.rval (.ptr b (Int64.ofInt o)) (.ptr (.const_ (.int .i8))))
          [.callArgF "count_dots" (.fnPtr (.int .u32) [.ptr (.const_ (.int .i8))] false) [] []])
          .returnVal [])
        gEnv [] m os (.stop (.int .u32))) := by
  refine entry_safe (G := PMem.empty) (F := m.blocks)
    (Γ := strΓ (mkProg [strTU] gEnv st).tags) (S := countDotsSpec (mkProg [strTU] gEnv st).tags)
    (g := ⟨b, o, sn⟩) (args := [.ptr b (Int64.ofInt o)]) (h := PMem.empty)
    (strtest_safety (str_linked_mkProg gEnv st hst hst' hg) (strlen_valid rfl)) rfl
    (stepDet_callArg_last ..) rfl ?_ ⟨rfl, rfl⟩ hstr ⟨PMem.disj_empty_left _, ?_⟩
    (PMem.sub_empty _) ?_
  · have hc : castVal m (.ptr (.const_ (.int .i8))) (.ptr b (Int64.ofInt o)) =
        some (.ptr b (Int64.ofInt o)) := castVal_ptr_ptr rfl
    simp [coerceCallArgs, countDotsSpec, hc]
  · intro b' blk hb
    rcases hb with hb | hb
    · cases hb
    · exact hb
  · rintro rv h' m' ⟨⟨r, rfl⟩, _⟩
    exact .inr ⟨_, castVal_int_self m' .u32 r⟩

/-! ## Arithmetic on bytes, enumeration constants, loops without a condition -/

c_tu_begin arithTU "arithtest.c"

c_enum digit_base { radix = 10 };

c_fn static unsigned digit_sum(const char *s, unsigned m) {
  unsigned total = 0;
  for (;;) {
    unsigned char c = *((unsigned char *)s);
    if (!c)
      break;
    total += (c - '0') * radix;
    s++;
  }
  return total / ((m & 7) + 1);
}

c_fn static unsigned upto(unsigned m) {
  unsigned i;
  for (i = 0; i < 4; i++) {
    if (i == m)
      break;
  }
  return i;
}

c_tu_end arithTU

/-- `digit_sum(s, m)`: `s` points to a string of the caller's frame, which is only read. -/
def digitSumSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .int .u32]
  retTy := .int .u32
  ghost := StrG
  pre := fun g args h => (∃ m : BitVec 32, args = [.ptr g.b (Int64.ofInt g.o), .int .u32 m]) ∧
    sepList [] h
  ro := fun g _ F => CStr tags F g.b (.int .i8) g.o g.n
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .u32 r) ∧ sepList [] h

/-- `upto(m)`: an `unsigned` in, an `unsigned` out. -/
def uptoSpec : FnSpec where
  paramTys := [.int .u32]
  retTy := .int .u32
  pre := fun _ args h => (∃ m : BitVec 32, args = [.int .u32 m]) ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .u32 r) ∧ sepList [] h

/-- `prog` links the arithmetic unit: the two bodies, and `radix` is the enumeration
constant of the unit. -/
structure ArithLinked (prog : Prog) : Prop where
  digit_sum : prog.fns "digit_sum" = some arithTU_fn_digit_sum
  upto : prog.fns "upto" = some arithTU_fn_upto
  radix_val : enumConst? prog.tags "radix" = some 10
  radix_unbound : (prog.fnStatics "digit_sum" ++ prog.globalEnv).lookup "radix" = none

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- What changes while `digit_sum` loops: where `s` points, inside the string, and the
sum. -/
structure SumV (o : Int) (sn : Nat) where
  q : Int
  t : BitVec 32
  hq : o ≤ q ∧ q ≤ o + sn

/-- `digit_sum`: a `for (;;)` loop (`c_inv`), a `char` string read through an
`unsigned char *`, `(c - '0') * radix` in `int` with its range condition discharged from
the bound on a byte, an enumeration constant, and an unsigned division by a divisor that
is not zero. -/
theorem digit_sum_body (hL : ArithLinked prog) (n : Nat) :
    BodyValid prog cfg ext G n "digit_sum" arithTU_fn_digit_sum (digitSumSpec prog.tags) := by
  have hv := hL.radix_val
  have hu := hL.radix_unbound
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨⟨m0, rfl⟩, hl⟩ := hpre
  have hstr : CStr prog.tags F b (.int .i8) o sn := hro
  have ho := hstr.nonneg
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_inv (fun (a : SumV o sn) =>
    [slot _ _ _ _ (some (.int .u32 a.t)), _, slot _ _ _ _ (some (.ptr b (Int64.ofInt a.q)))])
    ⟨o, _, by omega⟩
  obtain ⟨q, t, hq0, hq1⟩ := a
  dsimp only at hS
  c_steps
  · -- the terminator: `break`, then the division, whose divisor is between 1 and 8
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- another character: the sum is given a name, and what was learnt about the
    -- character is dropped once `s + 1` is known to be inside the string
    c_steps
    have hq2 : q + 1 ≤ o + sn := by omega
    c_name 0 t' ht'
    clear ht'
    c_forget x
    c_continue ⟨q + 1, t', by omega⟩

/-- What `upto` knows after its loop: `i` has been assigned. -/
theorem upto_body (n : Nat) :
    BodyValid prog cfg ext G n "upto" arithTU_fn_upto uptoSpec := by
  c_intro
  obtain ⟨⟨m0, rfl⟩, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_to_loop
  -- `i` is not initialised before the loop and is read after it: the heap at the meeting
  -- point of the two ways out of the loop has a different shape from the current one
  c_join_via (fun (c : Option Val) => [slot _ _ _ _ c, _]) none
    (fun (i : BitVec 32) => some (.int .u32 i))
  · c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · c_steps
    c_loop (fun (i : BitVec 32) => [slot _ _ _ _ (some (.int .u32 i)), _]) _
    c_step_core
    c_steps
    · -- `i == m`: `break`
      c_joined a
    · -- next `i`
      c_steps
      c_continue _
    · -- `i == 4`
      c_joined a

def arithSpecs (tags : TypeEnv) : List (String × FnSpec) := [
  ("digit_sum", digitSumSpec tags),
  ("upto", uptoSpec)
]

def arithΓ (tags : TypeEnv) : SpecTable := SpecTable.ofList (arithSpecs tags)

/-- **Both functions are valid against their specs**, in any program that links the unit. -/
theorem arithtest_safety (hL : ArithLinked prog) :
    ∀ n, TableValid prog cfg ext G (arithΓ prog.tags) n :=
  table_valid_ofList (arithSpecs prog.tags)
    ⟨.body _ hL.digit_sum ⟨rfl, rfl, rfl⟩ (fun n _ => digit_sum_body hL n),
     .body _ hL.upto ⟨rfl, rfl, rfl⟩ (fun n _ => upto_body n),
     trivial⟩

end

/-- The program consisting of the arithmetic unit alone links it; the value of the
enumeration constant is computed from the unit (`enumConstC`). -/
theorem arith_linked_mkProg (gEnv : Env) (st : String → Env) (hst : st "digit_sum" = [])
    (hg : gEnv.lookup "radix" = none) : ArithLinked (mkProg [arithTU] gEnv st) where
  digit_sum := rfl
  upto := rfl
  radix_val := by
    show enumConst? (progOfTUs [arithTU]).tags "radix" = some 10
    rw [enumConst?_eq_C]
    decide
  radix_unbound := by simp [mkProg, hst, hg]

end C99.Logic.SelfTest
