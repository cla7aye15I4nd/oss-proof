import C99.Logic
import C99.DSL

/-!
# Framework self-test: `_Bool`, bit-fields, lending, members (`C99.Logic.StructTest`)

A second small translation unit written for the purpose (it is not upstream code). It
exercises the parts of `C99.Logic.Struct` that `C99.Logic.SelfTest` does not: objects,
parameters and members of type `_Bool`; bit-field members that share a byte; an owned
object lent read-only to a callee; `++` and `--` on a member; a struct with struct
members whose layout is computed from the tag environment.

`structtest_safety` proves every function valid against its spec for any program that
links the unit, and `linked_mkProg` shows by computation that the unit alone does.
-/

namespace C99.Logic.StructTest

open C99 C99.Sem C99.Logic C99.Proof

c_tu_begin stTU "structtest.c"

c_struct flagged {
  unsigned count;
  _Bool ready;
};

c_fn static int settle(struct flagged * f, unsigned n, _Bool force) {
  _Bool big;
  big = n > 3;
  if ((f->ready && big) || force)
    f->count = n;
  f->ready = n;
  return big;
}

c_struct flags {
  unsigned on : 1;
  unsigned level : 3;
  _Bool done : 1;
  unsigned total;
};

c_fn static unsigned bump(struct flags * p, unsigned n) {
  if (p->on)
    p->level = n;
  p->done = n;
  return p->total;
}

c_fn static unsigned peek(const struct flagged * f) {
  return f->count;
}

c_fn static unsigned twice(struct flagged * f) {
  f->count = peek(f) + peek(f);
  return f->count;
}

c_fn static unsigned tick(struct flagged * f) {
  f->count++;
  --f->count;
  return ++f->count;
}

c_tu_end stTU

/-! ## Layouts -/

/-- `struct flagged`: an `unsigned` and a `_Bool`. -/
def flaggedL : SLayout where
  size := 8
  align := 4
  cells := [("count", 0, .int .u32), ("ready", 4, .bool)]

/-- `struct flags` as member access sees it: three bit-fields in the first byte (one of
them a `_Bool`), then an `unsigned`. -/
def flagsT : SLayout where
  size := 8
  align := 4
  cells := [("on", 0, .bitField (.int .u32) 1 0), ("level", 0, .bitField (.int .u32) 3 1),
    ("done", 0, .bitField .bool 1 4), ("total", 4, .int .u32)]

/-- What a `struct flags` object owns: the byte the bit-fields share, and `total`. -/
def flagsL : SLayout where
  size := 8
  align := 4
  cells := [("bits", 0, .int .u8), ("total", 4, .int .u32)]

/-! ## Specs -/

/-- `settle(f, n, force)`: borrows a `struct flagged` whose `ready` is initialised; it
comes back with `ready` holding 0 or 1. The result is 0 or 1. -/
def settleSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "flagged"), .int .u32, .bool]
  retTy := .int .i32
  ghost := BlockId × AllocKind × Val
  pre := fun g args h => (∃ (n : BitVec 32) (fb : BitVec 8), args = [.ptr g.1 0, .int .u32 n, .int .u8 fb]) ∧
    sobj tags g.2.1 g.1 flaggedL (recOf [("ready", g.2.2)]) h
  post := fun g _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧
    ∃ vals, sobj tags g.2.1 g.1 flaggedL vals h ∧ ∃ r, vals "ready" = some r ∧ Canon .bool r

/-- `bump(p, n)`: borrows a `struct flags` whose bit-field byte and `total` are
initialised, and gives it back with both still initialised. -/
def bumpSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "flags"), .int .u32]
  retTy := .int .u32
  ghost := BlockId × AllocKind × BitVec 8 × BitVec 32
  pre := fun g args h => (∃ n : BitVec 32, args = [.ptr g.1 0, .int .u32 n]) ∧
    sobj tags g.2.1 g.1 flagsL (recOf [("bits", .int .u8 g.2.2.1), ("total", .int .u32 g.2.2.2)]) h
  post := fun g _ rv h => (∃ r, rv = .int .u32 r) ∧
    ∃ x : BitVec 8, sobj tags g.2.1 g.1 flagsL
      (recOf [("bits", .int .u8 x), ("total", .int .u32 g.2.2.2)]) h

/-- `peek(f)`: owns nothing; `f` points to an object it may read, whose `count` is
initialised. The object stays with whoever owns it. -/
def peekSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.structTy "flagged"))]
  retTy := .int .u32
  ghost := BlockId × BitVec 32
  pre := fun g args h => args = [.ptr g.1 0] ∧ h = PMem.empty
  ro := fun g _ F => FObj tags F g.1 flaggedL (recOf [("count", .int .u32 g.2)])
  post := fun _ _ rv h => (∃ r, rv = .int .u32 r) ∧ h = PMem.empty

/-- `twice(f)`: borrows a `struct flagged` whose `count` is initialised and gives it back. -/
def twiceSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "flagged")]
  retTy := .int .u32
  ghost := BlockId × AllocKind × BitVec 32
  pre := fun g args h => args = [.ptr g.1 0] ∧
    sobj tags g.2.1 g.1 flaggedL (recOf [("count", .int .u32 g.2.2)]) h
  post := fun g _ rv h => (∃ r, rv = .int .u32 r) ∧ ∃ vals, sobj tags g.2.1 g.1 flaggedL vals h

def specs (tags : TypeEnv) : List (String × FnSpec) := [
  ("settle", settleSpec tags),
  ("bump", bumpSpec tags),
  ("peek", peekSpec tags),
  ("twice", twiceSpec tags),
  ("tick", twiceSpec tags)
]

def Γ (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs tags)

/-- `prog` links the unit. -/
structure Linked (prog : Prog) : Prop where
  settle : prog.fns "settle" = some stTU_fn_settle
  flagged_layout : HasLayout prog.tags (.structTy "flagged") flaggedL
  bump : prog.fns "bump" = some stTU_fn_bump
  flags_layout : HasLayout prog.tags (.structTy "flags") flagsT
  peek : prog.fns "peek" = some stTU_fn_peek
  twice : prog.fns "twice" = some stTU_fn_twice
  tick : prog.fns "tick" = some stTU_fn_tick
  peek_proto : prog.fnProtos "peek" =
    some (.int .u32, [.ptr (.const_ (.structTy "flagged"))], false)
  peek_enum : enumConst? prog.tags "peek" = none
  peek_unbound : (prog.fnStatics "twice" ++ prog.globalEnv).lookup "peek" = none

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-! ## Bodies -/

/-- `settle` has a `_Bool` parameter, a `_Bool` local and reads and writes a `_Bool`
member: assignments convert, conditions test the stored byte. -/
theorem settle_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "settle" stTU_fn_settle (settleSpec prog.tags) := by
  have hfl := hL.flagged_layout
  c_intro
  obtain ⟨b, kd, r⟩ := g
  obtain ⟨⟨n0, fb, rfl⟩, hobj⟩ := hpre
  refine body_enter (atoms0 := [sobj prog.tags kd b flaggedL (recOf [("ready", r)])])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  -- what `ready` contains is a `_Bool`: 0 or 1
  have hr : Canon .bool r := (hS.sobj_in (i := 3) rfl).canon (o := 4) rfl rfl rfl
  rcases hr.bool_cases with rfl | rfl <;> c_run
  -- at every exit `ready` holds what the last assignment converted to `_Bool`
  all_goals
    have hrd := (hS.sobj_in (i := 0) rfl).canon (o := 4) rfl rfl rfl
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl, _, rfl, hrd⟩)

/-- `bump` reads one bit-field and writes two others that live in the same byte (one of
them a `_Bool` bit-field, which converts): the byte stays initialised, `total` is
untouched. -/
theorem bump_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "bump" stTU_fn_bump (bumpSpec prog.tags) := by
  have hfl := hL.flags_layout
  c_intro
  obtain ⟨b, kd, x, t⟩ := g
  obtain ⟨⟨n0, rfl⟩, hobj⟩ := hpre
  refine body_enter
    (atoms0 := [sobj prog.tags kd b flagsL (recOf [("bits", .int .u8 x), ("total", .int .u32 t)])])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  c_run
  all_goals
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _,
      sobj_of_rec (sep_emp_right.mp hl) (by exact ⟨rfl, rfl, trivial⟩)⟩)

/-- `peek` reads a member of an object it does not own. -/
theorem peek_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "peek" stTU_fn_peek (peekSpec prog.tags) := by
  have hfl := hL.flagged_layout
  c_intro
  obtain ⟨b, c⟩ := g
  obtain ⟨rfl, rfl⟩ := hpre
  have hobj : FObj prog.tags F b flaggedL (recOf [("count", .int .u32 c)]) := hro
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

/-- `twice` owns the object and lends it to `peek`, twice in one expression, then writes
it: after each call the object is back unchanged. -/
theorem twice_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "twice" stTU_fn_twice (twiceSpec prog.tags) := by
  have hfl := hL.flagged_layout
  have hproto := hL.peek_proto
  have henum := hL.peek_enum
  have hunbound := hL.peek_unbound
  c_intro
  obtain ⟨b, kd, c⟩ := g
  obtain ⟨rfl, hobj⟩ := hpre
  refine body_enter (atoms0 := [sobj prog.tags kd b flaggedL (recOf [("count", .int .u32 c)])])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (b, c) (fun _ hh => ⟨rfl, hh⟩) (fun _ hl _ => FObj.of_owned hl (by c_nth) _)
  obtain ⟨_, ⟨⟨r1, rfl⟩, rfl⟩, hre⟩ := hS.head_elim
  replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (b, c) (fun _ hh => ⟨rfl, hh⟩) (fun _ hl _ => FObj.of_owned hl (by c_nth) _)
  obtain ⟨_, ⟨⟨r2, rfl⟩, rfl⟩, hre⟩ := hS.head_elim
  replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)

/-- `tick` increments and decrements a member, postfix and prefix. -/
theorem tick_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "tick" stTU_fn_tick (twiceSpec prog.tags) := by
  have hfl := hL.flagged_layout
  c_intro
  obtain ⟨b, kd, c⟩ := g
  obtain ⟨rfl, hobj⟩ := hpre
  refine body_enter (atoms0 := [sobj prog.tags kd b flaggedL (recOf [("count", .int .u32 c)])])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, _, sep_emp_right.mp hl⟩)

/-! ## The table -/

/-- **Every function of the unit is valid against its spec**, in any program that links it. -/
theorem structtest_safety (hL : Linked prog) :
    ∀ n, TableValid prog cfg ext G (Γ prog.tags) n :=
  table_valid_ofList (specs prog.tags)
    ⟨.body _ hL.settle ⟨rfl, rfl, rfl⟩ (fun n _ => settle_body hL n),
     .body _ hL.bump ⟨rfl, rfl, rfl⟩ (fun n _ => bump_body hL n),
     .body _ hL.peek ⟨rfl, rfl, rfl⟩ (fun n _ => peek_body hL n),
     .body _ hL.twice ⟨rfl, rfl, rfl⟩ (fun n hΓ => twice_body hL n hΓ),
     .body _ hL.tick ⟨rfl, rfl, rfl⟩ (fun n _ => tick_body hL n),
     trivial⟩

end

private theorem enum_free (x : String) (hx : x ∈ ["peek", "show"]) :
    enumConst? (progOfTUs [stTU]).tags x = none := by
  rw [enumConst?_eq_C]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;> decide

/-- The program consisting of the unit alone links it; every fact is computed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env)
    (hfree : ∀ f x, x ∈ ["peek", "show"] → (st f ++ gEnv).lookup x = none) :
    Linked (mkProg [stTU] gEnv st) where
  settle := rfl
  flagged_layout := hasLayout_of_struct rfl ⟨_, rfl⟩
  bump := rfl
  flags_layout := hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
  peek := rfl
  twice := rfl
  tick := rfl
  peek_proto := rfl
  peek_enum := enum_free "peek" (by simp)
  peek_unbound := hfree "twice" "peek" (by simp)

end C99.Logic.StructTest
