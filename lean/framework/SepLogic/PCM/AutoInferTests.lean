import SepLogic.PCM.AutoInfer
import C99.DSL

/-!
# Tests for `SepLogic.PCM.AutoInfer`

A small translation unit, and for each of its functions the output of `pcm_infer_fn` pinned by
`#guard_msgs`, followed by that output pasted as source, which must check as it stands:

- `get_a`: a getter (one readable cell, one layout fact);
- `set_b`: a setter (a cell that is only written: `PointsToAny`);
- `incr_a`: a read-modify-write (a readable cell widened to `PointsToRW`);
- `swap_ab`: two pointer parameters;
- `deref_idx`: `*s` and `s[i]` with literal `i`, inside an `if`;
- `init_then_read`: a write followed by a read of the same field;
- `is_null`: a pointer parameter that is only compared;
- `sgn`: scalars only, early returns;
- `next_of`, `next_a`: a pointer read from memory and dereferenced (`p->next->next`), which makes
  the pointee of the cell `p->next` a node of the footprint;
- `guarded_next`: the same pointer tested against `NULL` first;
- `get_count`, `set_count`, `tab2`, `count_addr`: a global scalar read and written, a literal
  index into a global `const` table, the address of a global;
- `inner_y`, `set_inner_x`: a member of a struct member read and written (`p->in.y`,
  `p->in.x = v`), whose cell is at the sum of the two offsets;
- `is_on`, `set_on`, `both_on`, `flip`: `_Bool` objects (fields and the target of a
  `_Bool *`), owned as bytes that hold 0 or 1 where they are read;
- `bit_get`, `bit_set`, `bit_copy`, `bits_inner`: bit-field members within one byte, read,
  stored to, and reached through a struct member; the bit-fields of a byte are one cell;
- `chain2`, `chain3`: stores of one full expression (`p->a = p->b = 0`), which must not
  conflict with each other;

and functions the inference must give up on, with the position it gives up at: a call
(`call_ext`), a `_Bool` parameter (`flag_of`), a pointer merged at a join before it is
dereferenced (`pick_a`), an arithmetic step that may overflow (`bump_b`), and a bit-field
that is not within one byte (`wide_get`).
-/

set_option maxRecDepth 100000

namespace SepLogic.PCM.AutoInferTests

open C99

c_tu_begin testTU "infer_test.c"

c_struct pt_s {
  unsigned long a;
  int b;
  unsigned char c;
  struct pt_s * next;
};

c_struct in_s {
  int x;
  unsigned long y;
};

c_struct out_s {
  int tag;
  struct in_s in;
};

c_struct flag_s {
  int n;
  _Bool on;
  _Bool seen;
};

c_struct bits_s {
  unsigned int ready : 1;
  unsigned int mode : 3;
  unsigned int wide : 12;
  int n;
};

c_struct holder_s {
  int tag;
  struct bits_s bits;
};

c_proto int ext_fn(int x);

c_global static int g_count = 0;

c_global static const unsigned char g_tab[4] = {1, 2, 3, 4};

c_fn unsigned long get_a(const struct pt_s * p) {
  return p->a;
}

c_fn void set_b(struct pt_s * p, int v) {
  p->b = v;
}

c_fn void incr_a(struct pt_s * p) {
  p->a = p->a + 1;
}

c_fn void swap_ab(struct pt_s * p, struct pt_s * r) {
  unsigned long t = p->a;
  p->a = r->a;
  r->a = t;
}

c_fn unsigned int deref_idx(const unsigned char * s) {
  unsigned int x = *s;
  if (s[2] == 47) {
    x = x | s[1];
  }
  return x;
}

c_fn void init_then_read(struct pt_s * p, int v) {
  p->b = v;
  if (p->b > 3) {
    p->c = 1;
  }
}

c_fn int is_null(const struct pt_s * p) {
  return p == ((void *)0);
}

c_fn int sgn(int x) {
  if (x < 0) {
    return -1;
  }
  if (x == 0) {
    return 0;
  }
  return 1;
}

c_fn struct pt_s * next_of(const struct pt_s * p) {
  return p->next->next;
}

c_fn int call_ext(int x) {
  return ext_fn(x);
}

c_fn unsigned long next_a(const struct pt_s * p) {
  return p->next->a;
}

c_fn unsigned long guarded_next(const struct pt_s * p) {
  const struct pt_s * q = p->next;
  if (q == ((void *)0)) {
    return 0;
  }
  return q->a;
}

c_fn int get_count(void) {
  return g_count;
}

c_fn void set_count(int v) {
  g_count = v;
}

c_fn unsigned int tab2(void) {
  return g_tab[2];
}

c_fn int * count_addr(void) {
  return &g_count;
}

c_fn unsigned long inner_y(const struct out_s * p) {
  return p->in.y;
}

c_fn void set_inner_x(struct out_s * p, int v) {
  p->in.x = v;
}

c_fn int is_on(const struct flag_s * p) {
  return p->on;
}

c_fn void set_on(struct flag_s * p) {
  p->on = 1;
}

c_fn int both_on(const struct flag_s * p) {
  if (p->on && p->seen)
    return p->n;
  return 0;
}

c_fn void flip(_Bool * b) {
  *b = !*b;
}

c_fn unsigned int bit_get(const struct bits_s * p) {
  return p->mode;
}

c_fn void bit_set(struct bits_s * p) {
  p->ready = 1;
}

c_fn void bit_copy(struct bits_s * p, const struct bits_s * r) {
  if (r->ready)
    p->mode = r->mode;
}

c_fn int bits_inner(struct holder_s * h) {
  h->bits.ready = 0;
  return h->bits.mode;
}

c_fn unsigned int wide_get(const struct bits_s * p) {
  return p->wide;
}

c_fn void chain2(struct pt_s * p) {
  p->a = p->b = 0;
}

c_fn void chain3(struct pt_s * p, int v) {
  p->a = p->b = p->c = v;
}

c_fn int flag_of(_Bool f) {
  return f ? 1 : 0;
}

c_fn unsigned long pick_a(const struct pt_s * p, int c) {
  const struct pt_s * q = p;
  if (c) {
    q = p->next;
  }
  return q->a;
}

c_fn int bump_b(struct pt_s * p) {
  p->b = p->b + 1;
  return p->b;
}

c_tu_end testTU


/--
info: PCM_INFERRED fn=get_a atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def get_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get_a.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get_a.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem get_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "get_a" SepLogic.PCM.AutoInferTests.testTU_fn_get_a (get_a_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_get_a

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def get_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get_a.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get_a.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem get_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "get_a" SepLogic.PCM.AutoInferTests.testTU_fn_get_a (get_a_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.get_a_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms get_a_inferred

/--
info: PCM_INFERRED fn=set_b atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_b`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_b_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_b.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_b.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_b.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem set_b_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "set_b" SepLogic.PCM.AutoInferTests.testTU_fn_set_b (set_b_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_set_b

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_b`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_b_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_b.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_b.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_b.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem set_b_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "set_b" SepLogic.PCM.AutoInferTests.testTU_fn_set_b (set_b_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.set_b_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_b_inferred

/--
info: PCM_INFERRED fn=incr_a atoms=1 runs=4 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `incr_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def incr_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_incr_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_incr_a.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u64) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_incr_a.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64)

theorem incr_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "incr_a" SepLogic.PCM.AutoInferTests.testTU_fn_incr_a (incr_a_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_incr_a

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `incr_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def incr_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_incr_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_incr_a.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u64) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_incr_a.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64)

theorem incr_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "incr_a" SepLogic.PCM.AutoInferTests.testTU_fn_incr_a (incr_a_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.incr_a_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms incr_a_inferred

/--
info: PCM_INFERRED fn=swap_ab atoms=2 runs=6 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `swap_ab`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def swap_ab_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u64) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u64)

theorem swap_ab_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "swap_ab" SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab (swap_ab_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_swap_ab

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `swap_ab`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def swap_ab_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u64) (.int .u64 g.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u64)

theorem swap_ab_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "swap_ab" SepLogic.PCM.AutoInferTests.testTU_fn_swap_ab (swap_ab_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.swap_ab_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms swap_ab_inferred

/--
info: PCM_INFERRED fn=deref_idx atoms=3 runs=4 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `deref_idx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def deref_idx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem deref_idx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "deref_idx" SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx (deref_idx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_deref_idx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `deref_idx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def deref_idx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.const_ (.int .u8)) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem deref_idx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "deref_idx" SepLogic.PCM.AutoInferTests.testTU_fn_deref_idx (deref_idx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.deref_idx_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deref_idx_inferred

/--
info: PCM_INFERRED fn=init_then_read atoms=2 runs=5 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `init_then_read`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def init_then_read_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)

theorem init_then_read_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "c" = some (12, (.int .u8))) :
    PCMBodyValid prog cfg ext n "init_then_read" SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read (init_then_read_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_init_then_read

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `init_then_read`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def init_then_read_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)

theorem init_then_read_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "c" = some (12, (.int .u8))) :
    PCMBodyValid prog cfg ext n "init_then_read" SepLogic.PCM.AutoInferTests.testTU_fn_init_then_read (init_then_read_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.init_then_read_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms init_then_read_inferred

/--
info: PCM_INFERRED fn=is_null atoms=0 runs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_null`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def is_null_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_null.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_null.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_null.retTy rv⌝

theorem is_null_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_null" SepLogic.PCM.AutoInferTests.testTU_fn_is_null (is_null_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_is_null

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_null`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def is_null_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_null.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_null.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_null.retTy rv⌝

theorem is_null_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_null" SepLogic.PCM.AutoInferTests.testTU_fn_is_null (is_null_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.is_null_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms is_null_inferred

/--
info: PCM_INFERRED fn=sgn atoms=0 runs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sgn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def sgn_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_sgn.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_sgn.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_sgn.retTy rv⌝

theorem sgn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sgn" SepLogic.PCM.AutoInferTests.testTU_fn_sgn (sgn_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_sgn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `sgn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def sgn_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_sgn.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_sgn.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_sgn.retTy rv⌝

theorem sgn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "sgn" SepLogic.PCM.AutoInferTests.testTU_fn_sgn (sgn_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.sgn_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sgn_inferred

/--
info: PCM_INFERRED fn=next_of atoms=2 runs=5 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `next_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def next_of_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_next_of.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_next_of.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_next_of.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2

theorem next_of_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s")))) :
    PCMBodyValid prog cfg ext n "next_of" SepLogic.PCM.AutoInferTests.testTU_fn_next_of (next_of_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_next_of

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `next_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def next_of_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_next_of.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_next_of.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_next_of.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2

theorem next_of_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s")))) :
    PCMBodyValid prog cfg ext n "next_of" SepLogic.PCM.AutoInferTests.testTU_fn_next_of (next_of_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.next_of_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_of_inferred

/--
info: PCM_INFERRED fn=next_a atoms=2 runs=6 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `next_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def next_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_next_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_next_a.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_next_a.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)

theorem next_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "next_a" SepLogic.PCM.AutoInferTests.testTU_fn_next_a (next_a_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_next_a

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `next_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def next_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_next_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_next_a.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_next_a.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)

theorem next_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "next_a" SepLogic.PCM.AutoInferTests.testTU_fn_next_a (next_a_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.next_a_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_a_inferred

/--
info: PCM_INFERRED fn=guarded_next atoms=2 runs=6 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `guarded_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def guarded_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)

theorem guarded_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "guarded_next" SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next (guarded_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_guarded_next

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `guarded_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def guarded_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)

theorem guarded_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "guarded_next" SepLogic.PCM.AutoInferTests.testTU_fn_guarded_next (guarded_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.guarded_next_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms guarded_next_inferred

/--
info: PCM_INFERRED fn=get_count atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def get_count_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get_count.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get_count.retTy
  ghost := Frac × BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get_count.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i32) (.int .i32 g.2)

theorem get_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "get_count" ++ prog.globalEnv).lookup "g_count" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "get_count" SepLogic.PCM.AutoInferTests.testTU_fn_get_count (get_count_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_get_count

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def get_count_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get_count.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get_count.retTy
  ghost := Frac × BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i32) (.int .i32 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get_count.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.int .i32) (.int .i32 g.2)

theorem get_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "get_count" ++ prog.globalEnv).lookup "g_count" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "get_count" SepLogic.PCM.AutoInferTests.testTU_fn_get_count (get_count_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.get_count_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms get_count_inferred

/--
info: PCM_INFERRED fn=set_count atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_count_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_count.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_count.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝ ∗
    PointsToAny tags b1 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_count.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.int .i32)

theorem set_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "set_count" ++ prog.globalEnv).lookup "g_count" = some (b1, (.int .i32))) :
    PCMBodyValid prog cfg ext n "set_count" SepLogic.PCM.AutoInferTests.testTU_fn_set_count (set_count_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_set_count

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_count_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_count.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_count.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝ ∗
    PointsToAny tags b1 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_count.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.int .i32)

theorem set_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "set_count" ++ prog.globalEnv).lookup "g_count" = some (b1, (.int .i32))) :
    PCMBodyValid prog cfg ext n "set_count" SepLogic.PCM.AutoInferTests.testTU_fn_set_count (set_count_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.set_count_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_count_inferred

/--
info: PCM_INFERRED fn=tab2 atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tab2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def tab2_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_tab2.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_tab2.retTy
  ghost := Frac × BitVec 8
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 2 g.1 (.int .u8) (.int .u8 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_tab2.retTy rv⌝ ∗
    PointsTo tags b0 2 g.1 (.int .u8) (.int .u8 g.2)

theorem tab2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tab2" ++ prog.globalEnv).lookup "g_tab" = some (b0, (.array (.const_ (.int .u8)) (some 4)))) :
    PCMBodyValid prog cfg ext n "tab2" SepLogic.PCM.AutoInferTests.testTU_fn_tab2 (tab2_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_tab2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tab2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def tab2_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_tab2.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_tab2.retTy
  ghost := Frac × BitVec 8
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 2 g.1 (.int .u8) (.int .u8 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_tab2.retTy rv⌝ ∗
    PointsTo tags b0 2 g.1 (.int .u8) (.int .u8 g.2)

theorem tab2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "tab2" ++ prog.globalEnv).lookup "g_tab" = some (b0, (.array (.const_ (.int .u8)) (some 4)))) :
    PCMBodyValid prog cfg ext n "tab2" SepLogic.PCM.AutoInferTests.testTU_fn_tab2 (tab2_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.tab2_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tab2_inferred

/--
info: PCM_INFERRED fn=count_addr atoms=0 runs=2
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `count_addr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def count_addr_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_count_addr.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_count_addr.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_count_addr.retTy rv⌝

theorem count_addr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "count_addr" ++ prog.globalEnv).lookup "g_count" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "count_addr" SepLogic.PCM.AutoInferTests.testTU_fn_count_addr (count_addr_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_count_addr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `count_addr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def count_addr_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_count_addr.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_count_addr.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_count_addr.retTy rv⌝

theorem count_addr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "count_addr" ++ prog.globalEnv).lookup "g_count" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "count_addr" SepLogic.PCM.AutoInferTests.testTU_fn_count_addr (count_addr_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.count_addr_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_addr_inferred

/--
info: PCM_INFERRED fn=inner_y atoms=1 runs=4 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `inner_y`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def inner_y_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_inner_y.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_inner_y.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_inner_y.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem inner_y_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "out_s") "in" = some (8, (.structTy "in_s")))
    (hfl1 : fieldLayout? prog.tags (.structTy "in_s") "y" = some (8, (.int .u64))) :
    PCMBodyValid prog cfg ext n "inner_y" SepLogic.PCM.AutoInferTests.testTU_fn_inner_y (inner_y_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_inner_y

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `inner_y`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def inner_y_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_inner_y.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_inner_y.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_inner_y.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem inner_y_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "out_s") "in" = some (8, (.structTy "in_s")))
    (hfl1 : fieldLayout? prog.tags (.structTy "in_s") "y" = some (8, (.int .u64))) :
    PCMBodyValid prog cfg ext n "inner_y" SepLogic.PCM.AutoInferTests.testTU_fn_inner_y (inner_y_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.inner_y_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inner_y_inferred

/--
info: PCM_INFERRED fn=set_inner_x atoms=1 runs=5 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_inner_x`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_inner_x_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem set_inner_x_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "out_s") "in" = some (8, (.structTy "in_s")))
    (hfl1 : fieldLayout? prog.tags (.structTy "in_s") "x" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "set_inner_x" SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x (set_inner_x_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_set_inner_x

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_inner_x`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_inner_x_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem set_inner_x_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "out_s") "in" = some (8, (.structTy "in_s")))
    (hfl1 : fieldLayout? prog.tags (.structTy "in_s") "x" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "set_inner_x" SepLogic.PCM.AutoInferTests.testTU_fn_set_inner_x (set_inner_x_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.set_inner_x_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_inner_x_inferred

/--
info: PCM_INFERRED fn=is_on atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_on`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def is_on_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_on.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_on.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit ∧ g.2.2.2.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_on.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem is_on_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "flag_s") "on" = some (4, .bool)) :
    PCMBodyValid prog cfg ext n "is_on" SepLogic.PCM.AutoInferTests.testTU_fn_is_on (is_on_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_is_on

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_on`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def is_on_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_on.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_on.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit ∧ g.2.2.2.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_on.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem is_on_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "flag_s") "on" = some (4, .bool)) :
    PCMBodyValid prog cfg ext n "is_on" SepLogic.PCM.AutoInferTests.testTU_fn_is_on (is_on_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.is_on_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms is_on_inferred

/--
info: PCM_INFERRED fn=set_on atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_on`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_on_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_on.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_on.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_on.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8)

theorem set_on_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "flag_s") "on" = some (4, .bool)) :
    PCMBodyValid prog cfg ext n "set_on" SepLogic.PCM.AutoInferTests.testTU_fn_set_on (set_on_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_set_on

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_on`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def set_on_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_on.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_on.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 4 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_on.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 4) (.int .u8)

theorem set_on_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "flag_s") "on" = some (4, .bool)) :
    PCMBodyValid prog cfg ext n "set_on" SepLogic.PCM.AutoInferTests.testTU_fn_set_on (set_on_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.set_on_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_on_inferred

/--
info: PCM_INFERRED fn=both_on atoms=3 runs=7 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `both_on`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def both_on_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_both_on.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_both_on.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 5 < ptrDiffLimit ∧ g.2.2.2.2.1.toNat ≤ 1 ∧ g.2.2.2.2.2.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_both_on.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem both_on_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "flag_s") "on" = some (4, .bool))
    (hfl1 : fieldLayout? prog.tags (.structTy "flag_s") "seen" = some (5, .bool))
    (hfl2 : fieldLayout? prog.tags (.structTy "flag_s") "n" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "both_on" SepLogic.PCM.AutoInferTests.testTU_fn_both_on (both_on_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_both_on

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `both_on`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def both_on_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_both_on.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_both_on.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 5 < ptrDiffLimit ∧ g.2.2.2.2.1.toNat ≤ 1 ∧ g.2.2.2.2.2.toNat ≤ 1⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_both_on.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2)

theorem both_on_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "flag_s") "on" = some (4, .bool))
    (hfl1 : fieldLayout? prog.tags (.structTy "flag_s") "seen" = some (5, .bool))
    (hfl2 : fieldLayout? prog.tags (.structTy "flag_s") "n" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "both_on" SepLogic.PCM.AutoInferTests.testTU_fn_both_on (both_on_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.both_on_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms both_on_inferred

/--
info: PCM_INFERRED fn=flip atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `flip`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def flip_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_flip.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_flip.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.toNat ≤ 1⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_flip.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8)

theorem flip_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "flip" SepLogic.PCM.AutoInferTests.testTU_fn_flip (flip_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_flip

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `flip`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def flip_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_flip.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_flip.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.toNat ≤ 1⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_flip.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8)

theorem flip_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "flip" SepLogic.PCM.AutoInferTests.testTU_fn_flip (flip_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.flip_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flip_inferred

/--
info: PCM_INFERRED fn=bit_get atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bit_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bit_get.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bit_get.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bit_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem bit_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bits_s") "mode" = some (0, (.bitField (.int .u32) 3 1))) :
    PCMBodyValid prog cfg ext n "bit_get" SepLogic.PCM.AutoInferTests.testTU_fn_bit_get (bit_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_bit_get

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bit_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bit_get.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bit_get.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bit_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem bit_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bits_s") "mode" = some (0, (.bitField (.int .u32) 3 1))) :
    PCMBodyValid prog cfg ext n "bit_get" SepLogic.PCM.AutoInferTests.testTU_fn_bit_get (bit_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.bit_get_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bit_get_inferred

/--
info: PCM_INFERRED fn=bit_set atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bit_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bit_set.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bit_set.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bit_set.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8)

theorem bit_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bits_s") "ready" = some (0, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "bit_set" SepLogic.PCM.AutoInferTests.testTU_fn_bit_set (bit_set_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_bit_set

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bit_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bit_set.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bit_set.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bit_set.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8)

theorem bit_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bits_s") "ready" = some (0, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "bit_set" SepLogic.PCM.AutoInferTests.testTU_fn_bit_set (bit_set_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.bit_set_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bit_set_inferred

/--
info: PCM_INFERRED fn=bit_copy atoms=2 runs=5 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_copy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bit_copy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem bit_copy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bits_s") "ready" = some (0, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bits_s") "mode" = some (0, (.bitField (.int .u32) 3 1))) :
    PCMBodyValid prog cfg ext n "bit_copy" SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy (bit_copy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_bit_copy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bit_copy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bit_copy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u8) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem bit_copy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "bits_s") "ready" = some (0, (.bitField (.int .u32) 1 0)))
    (hfl1 : fieldLayout? prog.tags (.structTy "bits_s") "mode" = some (0, (.bitField (.int .u32) 3 1))) :
    PCMBodyValid prog cfg ext n "bit_copy" SepLogic.PCM.AutoInferTests.testTU_fn_bit_copy (bit_copy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.bit_copy_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bit_copy_inferred

/--
info: PCM_INFERRED fn=bits_inner atoms=1 runs=6 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bits_inner`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bits_inner_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 4) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .u8)

theorem bits_inner_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "holder_s") "bits" = some (4, (.structTy "bits_s")))
    (hfl1 : fieldLayout? prog.tags (.structTy "bits_s") "ready" = some (0, (.bitField (.int .u32) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "bits_s") "mode" = some (0, (.bitField (.int .u32) 3 1))) :
    PCMBodyValid prog cfg ext n "bits_inner" SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner (bits_inner_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_bits_inner

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bits_inner`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def bits_inner_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 4) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .u8)

theorem bits_inner_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "holder_s") "bits" = some (4, (.structTy "bits_s")))
    (hfl1 : fieldLayout? prog.tags (.structTy "bits_s") "ready" = some (0, (.bitField (.int .u32) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "bits_s") "mode" = some (0, (.bitField (.int .u32) 3 1))) :
    PCMBodyValid prog cfg ext n "bits_inner" SepLogic.PCM.AutoInferTests.testTU_fn_bits_inner (bits_inner_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.bits_inner_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bits_inner_inferred

/--
info: PCM_INFERRED fn=chain2 atoms=2 runs=5 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chain2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chain2_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_chain2.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_chain2.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_chain2.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)

theorem chain2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64)))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "chain2" SepLogic.PCM.AutoInferTests.testTU_fn_chain2 (chain2_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_chain2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chain2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chain2_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_chain2.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_chain2.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_chain2.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)

theorem chain2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64)))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "chain2" SepLogic.PCM.AutoInferTests.testTU_fn_chain2 (chain2_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.chain2_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain2_inferred

/--
info: PCM_INFERRED fn=chain3 atoms=3 runs=7 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chain3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chain3_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_chain3.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_chain3.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_chain3.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)

theorem chain3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64)))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "pt_s") "c" = some (12, (.int .u8))) :
    PCMBodyValid prog cfg ext n "chain3" SepLogic.PCM.AutoInferTests.testTU_fn_chain3 (chain3_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_chain3

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `chain3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def chain3_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_chain3.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_chain3.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 12 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_chain3.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u8)

theorem chain3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64)))
    (hfl1 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "pt_s") "c" = some (12, (.int .u8))) :
    PCMBodyValid prog cfg ext n "chain3" SepLogic.PCM.AutoInferTests.testTU_fn_chain3 (chain3_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.chain3_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain3_inferred

/--
info: PCM_INFER_FAILED fn=call_ext at=expr eval var under callFnF reason=call: Tactic `assumption` failed prog : C99.Prog cfg : C99.PointerConfig
-/
#guard_msgs in
pcm_infer_fn testTU_fn_call_ext

/--
info: PCM_INFERRED fn=flag_of atoms=0 runs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `flag_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def flag_of_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_flag_of.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_flag_of.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_flag_of.retTy rv⌝

theorem flag_of_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "flag_of" SepLogic.PCM.AutoInferTests.testTU_fn_flag_of (flag_of_inferred_spec prog.tags) := by
  pcm_enter_ext
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_flag_of

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `flag_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def flag_of_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_flag_of.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_flag_of.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_flag_of.retTy rv⌝

theorem flag_of_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "flag_of" SepLogic.PCM.AutoInferTests.testTU_fn_flag_of (flag_of_inferred_spec prog.tags) := by
  pcm_enter_ext
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.flag_of_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flag_of_inferred

/--
info: PCM_INFER_FAILED fn=pick_a at=expr ret under arrowF reason=dereferenced pointer is not in the footprint (computed, or merged at a join): _jv0
-/
#guard_msgs in
pcm_infer_fn testTU_fn_pick_a

/--
info: PCM_INFER_FAILED fn=bump_b at=expr ret under binRhsF reason=an arithmetic operation is not shown defined; need=-2147483648 ≤ v0.toInt + 1 ∧ v0.toInt + 1 ≤ 2147483647
-/
#guard_msgs in
pcm_infer_fn testTU_fn_bump_b

/--
info: PCM_INFER_FAILED fn=wide_get at=expr ret under arrowF reason=bit-field member (offset 0 of node 0): not within one byte
-/
#guard_msgs in
pcm_infer_fn testTU_fn_wide_get

end SepLogic.PCM.AutoInferTests
