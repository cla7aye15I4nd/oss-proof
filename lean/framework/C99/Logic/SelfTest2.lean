import C99.Logic
import C99.Logic.Unit
import C99.DSL

/-!
# Framework self-test: globals, offset pointers, lending, literals (`C99.Logic.SelfTest2`)

A small translation unit written for the purpose (it is not upstream code), with one
function per rule of `C99.Logic.Global`, `C99.Logic.ArrOff`, `C99.Logic.Perm`,
`C99.Logic.Calls` and `C99.Logic.HeapArr`, and one for pointer minus integer:

* `get_limit` reads a `static const` global (`SafeN.read_var_frame`, `c_read_global`);
* `cell_addr` returns the address of a global (`SafeN.var_lval`, `c_global_lval`);
* `twice_limit` calls a function without arguments (`c_call0`);
* `put` writes through a pointer into the middle of an owned `char` array
  (`SafeN.oarr_index_lval`, `c_oarr_lval`), and `mid` passes it `buf + 2`
  (`SafeN.oarr_ptr_add`, `c_oarr_add`);
* `lend` lends the initialised prefix of a local array to `first`, which only reads it
  (`arr_farr`, `FArr.retype`);
* `use_lit` passes a string literal to `lit0`, which reads its first character
  (`SafeN.str_lit_own_litStr`, `c_str_lit`, `litStr_farr`, `St.forget_at`);
* `heap` allocates, reorders its symbolic heap, writes and frees (`heapBlock_arr_bytes`,
  `arr_heapBlock`, `St.perm`, `c_perm`);
* `back` reads the last character of a buffer through `s + n - 1` (`SafeN.bptr_sub` of
  `C99.Logic.Buf`, which the executor applies);
* `cp` reads an element of a readable buffer after a side effect in the same expression,
  `v[i++] = a[0]` (`SafeN.index_frame_mods`, `c_index_frame_mods`).

`selftest2_safety` proves every function valid against its spec for any program that links
the unit.
-/

namespace C99.Logic.SelfTest2

open C99 C99.Sem C99.Logic C99.Proof

/-- Imports preserve both the symbol and the full contract when selecting from a
larger table. Missing suppliers and mismatched contracts must leave an obligation. -/
example {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem} {n : Nat}
    (A B : FnSpec)
    (provider : TableValid prog cfg ext G (SpecTable.ofList [("a", A), ("b", B)]) n)
    (_wrong : FnValid prog cfg ext G n "b" A) :
    TableValid prog cfg ext G (SpecTable.ofList [("b", B)]) n := by
  fail_if_success c_imports []
  fail_if_success c_imports [_wrong]
  fail_if_success c_imports [provider "a" A rfl]
  c_imports [provider]

c_tu_begin st2TU "selftest2.c"

c_proto extern void * malloc(unsigned long __size);

c_proto extern void free(void * __ptr);

c_global static const unsigned limit = 7;

c_global static int cell;

c_fn static unsigned get_limit(void) {
  return limit;
}

c_fn static int * cell_addr(void) {
  return &cell;
}

c_fn static unsigned twice_limit(void) {
  return get_limit() + get_limit();
}

c_fn static void put(char * p, char c) {
  p[1] = c;
}

c_fn static void mid(void) {
  char buf[8];
  put(buf + 2, 'x');
}

c_fn static unsigned first(const unsigned * a) {
  return a[0];
}

c_fn static unsigned lend(void) {
  unsigned v[4];
  v[0] = 1;
  return first(v);
}

c_fn static char lit0(const char * s) {
  return s[0];
}

c_fn static char use_lit(void) {
  return lit0("ab");
}

c_fn static int heap(void) {
  char * p = malloc(4);
  if (!p)
    return 0;
  p[0] = 1;
  free(p);
  return 1;
}

c_fn static char back(const char * s, unsigned long n) {
  const char * p = s + n - 1;
  return *p;
}

c_fn static void cp(const unsigned * a) {
  unsigned v[2];
  unsigned i = 0;
  v[i++] = a[0];
}

c_tu_end st2TU

/-! ## Specs -/

/-- Nothing in, an `unsigned` out, nothing owned. -/
def u32Spec : FnSpec where
  paramTys := []
  retTy := .int .u32
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .u32 r) ∧ sepList [] h

/-- `cell_addr()`: the address of the global `cell`, which is block `bc`. -/
def cellAddrSpec (bc : BlockId) : FnSpec where
  paramTys := []
  retTy := .ptr (.int .i32)
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => rv = .ptr bc 0 ∧ sepList [] h

/-- Logical variables of `put`: the array and the offset `p` is at. -/
structure PutG where
  b : BlockId
  kd : AllocKind
  cap : Nat
  vals : Nat → Option Val
  q : Int

/-- `put(p, c)`: `p` points into an owned `char` array, with at least two elements from
`p` on; the array comes back. -/
def putSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.int .i8), .int .i8]
  retTy := .void
  ghost := PutG
  pre := fun g args h => (∃ c : BitVec 8, args = [.ptr g.b (Int64.ofInt g.q), .int .i8 c] ∧
      0 ≤ g.q ∧ g.q + 1 < g.cap) ∧ sepList [arr tags g.kd g.b (.int .i8) g.cap g.vals] h
  post := fun g _ _ h => ∃ vals', sepList [arr tags g.kd g.b (.int .i8) g.cap vals'] h

/-- Nothing in, nothing out, nothing owned. -/
def voidSpec : FnSpec where
  paramTys := []
  retTy := .void
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ _ h => sepList [] h

/-- `first(a)`: `a` is the start of a readable buffer of at least one `unsigned`. -/
def firstSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .u32))]
  retTy := .int .u32
  ghost := BlockId × Nat
  pre := fun g args h => (args = [.ptr g.1 0] ∧ 1 ≤ g.2) ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.1 (.const_ (.int .u32)) g.2
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .u32 r) ∧ sepList [] h

/-- `lit0(s)`: `s` is the start of a readable buffer of at least one `char`. -/
def lit0Spec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .i8
  ghost := BlockId × Nat
  pre := fun g args h => (args = [.ptr g.1 (Int64.ofInt 0)] ∧ 1 ≤ g.2) ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.1 (.const_ (.int .i8)) g.2
  post := fun _ _ rv h => (∃ r : BitVec 8, rv = .int .i8 r) ∧ sepList [] h

/-- Nothing in, a `char` out. -/
def charSpec : FnSpec where
  paramTys := []
  retTy := .int .i8
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 8, rv = .int .i8 r) ∧ sepList [] h

/-- Nothing in, an `int` out. -/
def intSpec : FnSpec where
  paramTys := []
  retTy := .int .i32
  pre := fun _ args h => args = [] ∧ sepList [] h
  post := fun _ _ rv h => (∃ r : BitVec 32, rv = .int .i32 r) ∧ sepList [] h

/-- `back(s, n)`: `s` is the start of a readable buffer of at least `n` characters, and `n`
is not zero. -/
def backSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8)), .int .u64]
  retTy := .int .i8
  ghost := BlockId × Nat
  pre := fun g args h => (∃ n : BitVec 64, args = [.ptr g.1 (Int64.ofInt 0), .int .u64 n] ∧
      1 ≤ n.toNat ∧ n.toNat ≤ g.2) ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.1 (.const_ (.int .i8)) g.2
  post := fun _ _ rv h => (∃ r : BitVec 8, rv = .int .i8 r) ∧ sepList [] h

/-- `cp(a)`: `a` is the start of a readable buffer of at least one `unsigned`. -/
def cpSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .u32))]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args h => (args = [.ptr g.1 0] ∧ 1 ≤ g.2) ∧ sepList [] h
  ro := fun g _ F => FArr tags F g.1 (.const_ (.int .u32)) g.2
  post := fun _ _ _ h => sepList [] h

def specs (tags : TypeEnv) (bc : BlockId) : List (String × FnSpec) := [
  ("malloc", mallocSpec),
  ("free", freeSpec),
  ("get_limit", u32Spec),
  ("cell_addr", cellAddrSpec bc),
  ("twice_limit", u32Spec),
  ("put", putSpec tags),
  ("mid", voidSpec),
  ("first", firstSpec tags),
  ("lend", u32Spec),
  ("lit0", lit0Spec tags),
  ("use_lit", charSpec),
  ("heap", intSpec),
  ("back", backSpec tags),
  ("cp", cpSpec tags)
]

def Γ (tags : TypeEnv) (bc : BlockId) : SpecTable := SpecTable.ofList (specs tags bc)

/-- The functions that call, and what they call. -/
def callers : List String := ["twice_limit", "mid", "lend", "use_lit", "heap"]
def callees : List String := ["get_limit", "put", "first", "lit0", "malloc", "free"]

/-- `prog` links the unit. -/
structure Linked (prog : Prog) : Prop where
  get_limit : prog.fns "get_limit" = some st2TU_fn_get_limit
  cell_addr : prog.fns "cell_addr" = some st2TU_fn_cell_addr
  twice_limit : prog.fns "twice_limit" = some st2TU_fn_twice_limit
  put : prog.fns "put" = some st2TU_fn_put
  mid : prog.fns "mid" = some st2TU_fn_mid
  first : prog.fns "first" = some st2TU_fn_first
  lend : prog.fns "lend" = some st2TU_fn_lend
  lit0 : prog.fns "lit0" = some st2TU_fn_lit0
  use_lit : prog.fns "use_lit" = some st2TU_fn_use_lit
  heap : prog.fns "heap" = some st2TU_fn_heap
  back : prog.fns "back" = some st2TU_fn_back
  cp : prog.fns "cp" = some st2TU_fn_cp
  proto_get_limit : prog.fnProtos "get_limit" = some (.int .u32, [], false)
  proto_put : prog.fnProtos "put" = some (.void, [.ptr (.int .i8), .int .i8], false)
  proto_first : prog.fnProtos "first" = some (.int .u32, [.ptr (.const_ (.int .u32))], false)
  proto_lit0 : prog.fnProtos "lit0" = some (.int .i8, [.ptr (.const_ (.int .i8))], false)
  proto_malloc : prog.fnProtos "malloc" = some (.ptr .void, [.int .u64], false)
  proto_free : prog.fnProtos "free" = some (.void, [.ptr .void], false)
  no_enum : ∀ x, x ∈ callees → enumConst? prog.tags x = none
  unbound : ∀ f x, f ∈ callers → x ∈ callees →
    (prog.fnStatics f ++ prog.globalEnv).lookup x = none

/-- What initialisation establishes about the two globals: `limit` is bound in `get_limit`
and holds 7 in the persistent frame; `cell` is bound to block `bc` in `cell_addr`. -/
structure Globals (prog : Prog) (G : PMem) (bc : BlockId) : Prop where
  limit : ∃ b, (prog.fnStatics "get_limit" ++ prog.globalEnv).lookup "limit" =
      some (b, .const_ (.int .u32)) ∧
    FVal prog.tags G b (.const_ (.int .u32)) (.int .u32 7)
  cell : (prog.fnStatics "cell_addr" ++ prog.globalEnv).lookup "cell" = some (bc, .int .i32)

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem} {bc : BlockId}

/-! ## Bodies -/

theorem get_limit_body (hGl : Globals prog G bc) (n : Nat) :
    BodyValid prog cfg ext G n "get_limit" st2TU_fn_get_limit u32Spec := by
  obtain ⟨bl, hlook, hval⟩ := hGl.limit
  c_intro
  have hF := hval.mono hG
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_read_global hF
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem cell_addr_body (hGl : Globals prog G bc) (n : Nat) :
    BodyValid prog cfg ext G n "cell_addr" st2TU_fn_cell_addr (cellAddrSpec bc) := by
  have hlook := hGl.cell
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_global_lval
  c_steps
  c_exit (fun _ hl => ⟨rfl, hl⟩)

theorem twice_limit_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags bc) n) :
    BodyValid prog cfg ext G n "twice_limit" st2TU_fn_twice_limit u32Spec := by
  have hp := hL.proto_get_limit
  have he := hL.no_enum "get_limit" (by simp [callees])
  have hu := hL.unbound "twice_limit" "get_limit" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_call0 () (fun _ hl => ⟨rfl, hl⟩)
  c_open ⟨⟨r1, rfl⟩, hl⟩
  c_steps
  c_fn_name []
  c_call0 () (fun _ hl => ⟨rfl, hl⟩)
  c_open ⟨⟨r2, rfl⟩, hl⟩
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem put_body (n : Nat) :
    BodyValid prog cfg ext G n "put" st2TU_fn_put (putSpec prog.tags) := by
  c_intro
  obtain ⟨b, kd, cap, vals, q⟩ := g
  obtain ⟨⟨c, rfl, hq0, hq1⟩, hl⟩ := hpre
  dsimp only at hq0 hq1 hl
  refine body_enter (atoms0 := [arr prog.tags kd b (.int .i8) cap vals]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_oarr_lval q
  c_steps
  c_exit (fun _ hl => ⟨_, hl⟩)

theorem mid_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags bc) n) :
    BodyValid prog cfg ext G n "mid" st2TU_fn_mid voidSpec := by
  have hp := hL.proto_put
  have he := hL.no_enum "put" (by simp [callees])
  have hu := hL.unbound "mid" "put" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_oarr_add 0
  c_steps
  c_call [0] (⟨_, .stack, 8, fun _ => none, _⟩ : PutG)
    (fun _ hl => ⟨⟨_, rfl, by dsimp only; decide, by dsimp only; decide⟩, hl⟩)
  c_open ⟨vals', hl⟩
  c_steps
  c_exit (fun _ hl => hl)

theorem first_body (n : Nat) :
    BodyValid prog cfg ext G n "first" st2TU_fn_first (firstSpec prog.tags) := by
  c_intro
  obtain ⟨b, len⟩ := g
  obtain ⟨⟨rfl, hlen⟩, hl⟩ := hpre
  obtain ⟨blk, hF, harr⟩ : FArr prog.tags F b (.const_ (.int .u32)) len := hro
  dsimp only at hlen
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_index_frame hF harr
  · c_arith
  · c_arith
  intro v hcan
  obtain ⟨x, rfl⟩ := hcan.int_cases
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem lend_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags bc) n) :
    BodyValid prog cfg ext G n "lend" st2TU_fn_lend u32Spec := by
  have hp := hL.proto_first
  have he := hL.no_enum "first" (by simp [callees])
  have hu := hL.unbound "lend" "first" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  -- the array is lent with its first element, the one that is initialised
  c_call_lend_arr (_, 1) ⟨⟨rfl, Nat.le_refl 1⟩, rfl⟩
    (fun h2 F' hl2 hsub _ => (arr_farr hl2 (i := 0) rfl rfl (by decide : 1 ≤ 4)
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨_, setAt_same _ _ _⟩) hsub).retype rfl)
  c_open ⟨⟨r, rfl⟩, hl⟩
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem lit0_body (n : Nat) :
    BodyValid prog cfg ext G n "lit0" st2TU_fn_lit0 (lit0Spec prog.tags) := by
  c_intro
  obtain ⟨b, len⟩ := g
  obtain ⟨⟨rfl, hlen⟩, hl⟩ := hpre
  have harr : FArr prog.tags F b (.const_ (.int .i8)) len := hro
  dsimp only at hlen
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem use_lit_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags bc) n) :
    BodyValid prog cfg ext G n "use_lit" st2TU_fn_use_lit charSpec := by
  have hp := hL.proto_lit0
  have he := hL.no_enum "lit0" (by simp [callees])
  have hu := hL.unbound "use_lit" "lit0" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  -- into the argument, which is the literal: its block is kept and lent
  c_step
  c_str_lit
  c_call_lend_arr (_, "ab".utf8ByteSize + 1) ⟨⟨rfl, by dsimp only; decide⟩, rfl⟩
    (fun h2 F' hl2 hsub _ => litStr_farr hl2 (i := 0) rfl ⟨rfl, rfl⟩ hsub)
  c_open ⟨⟨r, rfl⟩, hl⟩
  c_steps
  replace hS := hS.forget_at (i := 0) rfl
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem heap_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags bc) n) :
    BodyValid prog cfg ext G n "heap" st2TU_fn_heap intSpec := by
  have hp1 := hL.proto_malloc
  have hp2 := hL.proto_free
  have he1 := hL.no_enum "malloc" (by simp [callees])
  have he2 := hL.no_enum "free" (by simp [callees])
  have hu1 := hL.unbound "heap" "malloc" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "heap" "free" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call_emp () ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨h1, hpost, hre⟩ := hS.head_elim
  rcases hpost with ⟨rfl, rfl⟩ | ⟨hb, n', hargs, rfl, hblk⟩
  · replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- the block is an array of `char` with at least one element
    have hn : 1 ≤ n'.toNat := by
      cases hargs
      decide
    replace hS := hre (arr prog.tags .heap hb (.int .i8) 1 (fun _ => none))
      (heapBlock_arr_bytes ⟨rfl, rfl⟩ hn hblk)
    c_steps
    -- the order of the atoms does not matter
    c_perm [1, 0]
    c_fn_name []
    c_steps
    c_call [0] () (fun _ hh =>
      let ⟨sz, hb'⟩ := arr_heapBlock (sep_emp_right.mp hh)
      .inr ⟨_, sz, rfl, hb'⟩)
    replace hS := hS.drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem back_body (n : Nat) :
    BodyValid prog cfg ext G n "back" st2TU_fn_back (backSpec prog.tags) := by
  c_intro
  obtain ⟨b, len⟩ := g
  obtain ⟨⟨nv, rfl, hn1, hn2⟩, hl⟩ := hpre
  have harr : FArr prog.tags F b (.const_ (.int .i8)) len := hro
  dsimp only at hn1 hn2
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

theorem cp_body (n : Nat) :
    BodyValid prog cfg ext G n "cp" st2TU_fn_cp (cpSpec prog.tags) := by
  c_intro
  obtain ⟨b, len⟩ := g
  obtain ⟨⟨rfl, hlen⟩, hl⟩ := hpre
  obtain ⟨blk, hF, harr⟩ : FArr prog.tags F b (.const_ (.int .u32)) len := hro
  dsimp only at hlen
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  -- `a[0]` is read after `i++`
  c_index_frame_mods hF harr
  · c_arith
  · c_arith
  intro v hcan
  obtain ⟨x, rfl⟩ := hcan.int_cases
  c_steps
  c_exit (fun _ hl => hl)

/-! ## The table -/

/-- **Every function of the unit is valid against its spec**, in any program that links it,
given what initialisation establishes about the two globals and an allocator that meets
its specs. -/
theorem selftest2_safety (hL : Linked prog) (hGl : Globals prog G bc)
    (hlibc : LibcAlloc prog cfg ext G) :
    ∀ n, TableValid prog cfg ext G (Γ prog.tags bc) n :=
  table_valid_ofList (specs prog.tags bc)
    ⟨.valid hlibc.malloc,
     .valid hlibc.free,
     .body _ hL.get_limit ⟨rfl, rfl, rfl⟩ (fun n _ => get_limit_body hGl n),
     .body _ hL.cell_addr ⟨rfl, rfl, rfl⟩ (fun n _ => cell_addr_body hGl n),
     .body _ hL.twice_limit ⟨rfl, rfl, rfl⟩ (fun n hΓ => twice_limit_body hL n hΓ),
     .body _ hL.put ⟨rfl, rfl, rfl⟩ (fun n _ => put_body n),
     .body _ hL.mid ⟨rfl, rfl, rfl⟩ (fun n hΓ => mid_body hL n hΓ),
     .body _ hL.first ⟨rfl, rfl, rfl⟩ (fun n _ => first_body n),
     .body _ hL.lend ⟨rfl, rfl, rfl⟩ (fun n hΓ => lend_body hL n hΓ),
     .body _ hL.lit0 ⟨rfl, rfl, rfl⟩ (fun n _ => lit0_body n),
     .body _ hL.use_lit ⟨rfl, rfl, rfl⟩ (fun n hΓ => use_lit_body hL n hΓ),
     .body _ hL.heap ⟨rfl, rfl, rfl⟩ (fun n hΓ => heap_body hL n hΓ),
     .body _ hL.back ⟨rfl, rfl, rfl⟩ (fun n _ => back_body n),
     .body _ hL.cp ⟨rfl, rfl, rfl⟩ (fun n _ => cp_body n),
     trivial⟩

end

/-- The program consisting of the unit alone links it; every fact is computed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env)
    (hst : ∀ f, f ∈ callers → st f = [])
    (hg : ∀ x, x ∈ callees → gEnv.lookup x = none) :
    Linked (mkProg [st2TU] gEnv st) where
  get_limit := rfl
  cell_addr := rfl
  twice_limit := rfl
  put := rfl
  mid := rfl
  first := rfl
  lend := rfl
  lit0 := rfl
  use_lit := rfl
  heap := rfl
  back := rfl
  cp := rfl
  proto_get_limit := rfl
  proto_put := rfl
  proto_first := rfl
  proto_lit0 := rfl
  proto_malloc := rfl
  proto_free := rfl
  no_enum := by
    intro x _
    show enumConst? [] x = none
    simp [enumConst?]
  unbound := by
    intro f x hf hx
    show List.lookup x (st f ++ gEnv) = none
    rw [hst f hf]
    exact hg x hx

end C99.Logic.SelfTest2
