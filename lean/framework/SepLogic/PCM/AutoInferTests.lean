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

- `flag_of`: a `_Bool` parameter, entered with `pcm_enter_ext`;
- `bump_b`, `addp`, `pct`, `inc1`: arithmetic that is not defined for every input, whose
  condition the precondition assumes: over the value of a cell (`p->b + 1`), over two integer
  arguments, under the guard of its path (`cur * 100` where `0 < total ≤ 10000`), and over
  a single ghost;

- `twice_a`, `set_b_two`, `next_get`, `get_then_set`: calls of functions inferred above, each
  under the hypothesis that the callee meets its inferred specification: a cell read by the
  callee twice, a cell the callee writes, a callee that dereferences a pointer it reads, and
  two callees;
- `same_next`, `is_tab`: two pointers compared for equality, one the value of a pointer cell
  (`p->next == r`), one a global array (`t != g_tab`); `has_next`: a pointer cell compared
  with `NULL` written as `0`;
- `bump_n`, `drop_ref`: a cell incremented and decremented in place (`++p->a`, unsigned;
  `p->b--`, signed, written `p->b.-`);
- `raw_lower`, `copy_base`, `get16`, `tbl_get`, `set_at`, `first_or`: an array indexed with a
  value is owned as a whole. `raw_lower`: a global byte table at a converted `char`, always
  within it; `copy_base`: a global table of 24 `unsigned int` at a 16-bit index, the bound a
  condition of the precondition; `get16`: a byte buffer at `index` and `index + 1`; `tbl_get`:
  the array a pointer cell points at, under the guard `key < tbl->nrows`; `set_at`: a store
  into a byte buffer; `first_or`: the same array read at a literal and at a value.
- `is_word`: a `switch` with 62 `case` labels (a list of cases that long is not printed in
  full);
- `in_bmp`, `low_half`: an unsigned value compared with a large numeral (`uc < 55296`,
  `p->a < 65536`) in `||`, `&&` and `if`;
- `call_ext`: a call of a function without a specification, which is handed a precondition
  (with the option `pcm.infer.handed` off, the inference gives up at the call);

and functions the inference must give up on, with the position it gives up at: a pointer
merged at a join before it is dereferenced (`pick_a`), a bit-field
that is not within one byte (`wide_get`), an arithmetic step that may overflow on a value
merged at a join (`merged_mul`), and an index before the pointer its array is owned from
(`prev1`: `s[-1]`, whose condition holds for no value).
-/

set_option maxRecDepth 100000
-- `is_word`: the 62 cases of a `switch` are each run to the end of the function
set_option maxHeartbeats 2000000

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

c_global static const unsigned char g_lower[256] = {0};

c_global static const unsigned int g_base[24] = {0};

c_struct tbl_s {
  unsigned int nrows;
  void * * rows;
};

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

c_fn int same_next(const struct pt_s * p, const struct pt_s * r) {
  return p->next == r;
}

c_fn int is_tab(const unsigned char * t) {
  if (t != g_tab)
    return 0;
  return 1;
}

c_fn unsigned long bump_n(struct pt_s * p) {
  ++p->a;
  return p->a;
}

c_fn void drop_ref(struct pt_s * p) {
  p->b.-;
}

c_fn int in_bmp(unsigned int uc, long n) {
  if (uc < 55296 || (uc >= 57344 && uc < 1114112)) {
    if (n > 0)
      return 1;
    else
      return -2;
  } else
    return -1;
}

c_fn unsigned int low_half(const struct pt_s * p) {
  if (p->a < 65536)
    return (unsigned int) p->a * 65536;
  return 0;
}

c_fn char raw_lower(char in) {
  return (char)g_lower[(unsigned char)in];
}

c_fn unsigned int copy_base(unsigned short code) {
  return g_base[code];
}

c_fn unsigned short get16(const unsigned char * doh, unsigned int index) {
  return (unsigned short)((doh[index] << 8) | doh[index + 1]);
}

c_fn void * tbl_get(struct tbl_s * tbl, unsigned int key) {
  return (key < tbl->nrows) ? tbl->rows[key] : ((void *)0);
}

c_fn void set_at(unsigned char * buf, unsigned long i, unsigned char v) {
  buf[i] = v;
}

c_fn int first_or(const int * a, unsigned int i) {
  if (a[0] != 0)
    return a[0];
  return a[i];
}

c_fn int is_word(int c) {
  switch (c) {
  case 48:
  case 49:
  case 50:
  case 51:
  case 52:
  case 53:
  case 54:
  case 55:
  case 56:
  case 57:
  case 97:
  case 98:
  case 99:
  case 100:
  case 101:
  case 102:
  case 103:
  case 104:
  case 105:
  case 106:
  case 107:
  case 108:
  case 109:
  case 110:
  case 111:
  case 112:
  case 113:
  case 114:
  case 115:
  case 116:
  case 117:
  case 118:
  case 119:
  case 120:
  case 121:
  case 122:
  case 65:
  case 66:
  case 67:
  case 68:
  case 69:
  case 70:
  case 71:
  case 72:
  case 73:
  case 74:
  case 75:
  case 76:
  case 77:
  case 78:
  case 79:
  case 80:
  case 81:
  case 82:
  case 83:
  case 84:
  case 85:
  case 86:
  case 87:
  case 88:
  case 89:
  case 90:
    return 1;
  default:
    return 0;
  }
}

c_fn int prev1(const unsigned char * s) {
  return s[-1];
}

c_fn int has_next(const struct pt_s * p) {
  return p->next != 0;
}

c_fn int addp(int a, int b) {
  return a + b;
}

c_fn long pct(long total, long cur) {
  if (total > 10000)
    return cur / (total / 100);
  else
    if (total > 0)
      return (cur * 100) / total;
  return 0;
}

c_fn int inc1(int a) {
  return a + 1;
}

c_fn int merged_mul(const struct pt_s * p, int c) {
  int t = 1;
  if (c) {
    t = p->b;
  }
  return t * 2;
}

c_fn unsigned long twice_a(const struct pt_s * p) {
  return get_a(p) | get_a(p);
}

c_fn void set_b_two(struct pt_s * p) {
  set_b(p, 2);
}

c_fn unsigned long next_get(const struct pt_s * p) {
  return next_a(p);
}

c_fn unsigned long get_then_set(struct pt_s * p) {
  unsigned long t = get_a(p);
  set_b(p, 0);
  return t;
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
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
info: PCM_INFERRED fn=flag_of atoms=0 runs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `flag_of`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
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
info: PCM_INFERRED fn=bump_b atoms=1 runs=5 needs=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bump_b`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bump_b_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bump_b.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bump_b.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.toInt + 1 ∧ g.2.2.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bump_b.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem bump_b_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "bump_b" SepLogic.PCM.AutoInferTests.testTU_fn_bump_b (bump_b_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_bump_b

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bump_b`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bump_b_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bump_b.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bump_b.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.toInt + 1 ∧ g.2.2.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bump_b.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem bump_b_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "bump_b" SepLogic.PCM.AutoInferTests.testTU_fn_bump_b (bump_b_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.bump_b_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bump_b_inferred

/--
info: PCM_INFERRED fn=addp atoms=0 runs=3 needs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `addp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def addp_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_addp.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_addp.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2] ∧ (-2147483648 ≤ g.1.toInt + g.2.toInt ∧ g.1.toInt + g.2.toInt ≤ 2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_addp.retTy rv⌝

theorem addp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "addp" SepLogic.PCM.AutoInferTests.testTU_fn_addp (addp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_addp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `addp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def addp_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_addp.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_addp.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2] ∧ (-2147483648 ≤ g.1.toInt + g.2.toInt ∧ g.1.toInt + g.2.toInt ≤ 2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_addp.retTy rv⌝

theorem addp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "addp" SepLogic.PCM.AutoInferTests.testTU_fn_addp (addp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.addp_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms addp_inferred

/--
info: PCM_INFERRED fn=pct atoms=0 runs=3 needs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pct`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pct_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_pct.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_pct.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2] ∧ (-9223372036854775808 ≤ g.2.toInt * 100 ∧ g.2.toInt * 100 ≤ 9223372036854775807)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_pct.retTy rv⌝

theorem pct_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pct" SepLogic.PCM.AutoInferTests.testTU_fn_pct (pct_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_pct

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pct`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pct_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_pct.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_pct.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2] ∧ (-9223372036854775808 ≤ g.2.toInt * 100 ∧ g.2.toInt * 100 ≤ 9223372036854775807)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_pct.retTy rv⌝

theorem pct_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pct" SepLogic.PCM.AutoInferTests.testTU_fn_pct (pct_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.pct_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pct_inferred

/--
info: PCM_INFERRED fn=inc1 atoms=0 runs=3 needs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `inc1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def inc1_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_inc1.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_inc1.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g] ∧ (-2147483648 ≤ (BitVec.toInt g).bmod 4294967296 + 1 ∧ (BitVec.toInt g).bmod 4294967296 + 1 ≤ 2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_inc1.retTy rv⌝

theorem inc1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "inc1" SepLogic.PCM.AutoInferTests.testTU_fn_inc1 (inc1_inferred_spec prog.tags) := by
  pcm_enter
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_inc1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `inc1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def inc1_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_inc1.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_inc1.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g] ∧ (-2147483648 ≤ (BitVec.toInt g).bmod 4294967296 + 1 ∧ (BitVec.toInt g).bmod 4294967296 + 1 ≤ 2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_inc1.retTy rv⌝

theorem inc1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "inc1" SepLogic.PCM.AutoInferTests.testTU_fn_inc1 (inc1_inferred_spec prog.tags) := by
  pcm_enter
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.inc1_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inc1_inferred

/--
info: PCM_INFERRED fn=same_next atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `same_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def same_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_same_next.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_same_next.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_same_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2

theorem same_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s")))) :
    PCMBodyValid prog cfg ext n "same_next" SepLogic.PCM.AutoInferTests.testTU_fn_same_next (same_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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
pcm_infer_fn testTU_fn_same_next

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `same_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def same_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_same_next.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_same_next.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_same_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2.2.2

theorem same_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s")))) :
    PCMBodyValid prog cfg ext n "same_next" SepLogic.PCM.AutoInferTests.testTU_fn_same_next (same_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.same_next_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_next_inferred

/--
info: PCM_INFERRED fn=is_tab atoms=0 runs=2
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_tab`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_tab_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_tab.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_tab.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_tab.retTy rv⌝

theorem is_tab_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "is_tab" ++ prog.globalEnv).lookup "g_tab" = some (b1, (.array (.const_ (.int .u8)) (some 4)))) :
    PCMBodyValid prog cfg ext n "is_tab" SepLogic.PCM.AutoInferTests.testTU_fn_is_tab (is_tab_inferred_spec prog.tags b1) := by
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
pcm_infer_fn testTU_fn_is_tab

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_tab`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_tab_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_tab.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_tab.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_tab.retTy rv⌝

theorem is_tab_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "is_tab" ++ prog.globalEnv).lookup "g_tab" = some (b1, (.array (.const_ (.int .u8)) (some 4)))) :
    PCMBodyValid prog cfg ext n "is_tab" SepLogic.PCM.AutoInferTests.testTU_fn_is_tab (is_tab_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.is_tab_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms is_tab_inferred

/--
info: PCM_INFERRED fn=bump_n atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bump_n`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bump_n_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bump_n.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bump_n.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u64) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bump_n.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64)

theorem bump_n_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "bump_n" SepLogic.PCM.AutoInferTests.testTU_fn_bump_n (bump_n_inferred_spec prog.tags) := by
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
pcm_infer_fn testTU_fn_bump_n

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bump_n`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bump_n_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_bump_n.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_bump_n.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .u64) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_bump_n.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u64)

theorem bump_n_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "bump_n" SepLogic.PCM.AutoInferTests.testTU_fn_bump_n (bump_n_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.bump_n_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bump_n_inferred

/--
info: PCM_INFERRED fn=drop_ref atoms=1 runs=4 needs=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `drop_ref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def drop_ref_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.toInt + -1 ∧ g.2.2.toInt + -1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem drop_ref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "drop_ref" SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref (drop_ref_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_drop_ref

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `drop_ref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def drop_ref_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.toInt + -1 ∧ g.2.2.toInt + -1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem drop_ref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "b" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "drop_ref" SepLogic.PCM.AutoInferTests.testTU_fn_drop_ref (drop_ref_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.drop_ref_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_ref_inferred

/--
info: PCM_INFERRED fn=in_bmp atoms=0 runs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `in_bmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def in_bmp_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp.retTy
  ghost := BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp.retTy rv⌝

theorem in_bmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "in_bmp" SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp (in_bmp_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_in_bmp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `in_bmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def in_bmp_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp.retTy
  ghost := BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .i64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp.retTy rv⌝

theorem in_bmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "in_bmp" SepLogic.PCM.AutoInferTests.testTU_fn_in_bmp (in_bmp_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.in_bmp_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms in_bmp_inferred

/--
info: PCM_INFERRED fn=low_half atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `low_half`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def low_half_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_low_half.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_low_half.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_low_half.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem low_half_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "low_half" SepLogic.PCM.AutoInferTests.testTU_fn_low_half (low_half_inferred_spec prog.tags) := by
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
pcm_infer_fn testTU_fn_low_half

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `low_half`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def low_half_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_low_half.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_low_half.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_low_half.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem low_half_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "a" = some (0, (.int .u64))) :
    PCMBodyValid prog cfg ext n "low_half" SepLogic.PCM.AutoInferTests.testTU_fn_low_half (low_half_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.low_half_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms low_half_inferred

/--
info: PCM_INFERRED fn=has_next atoms=1 runs=3 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `has_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def has_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_has_next.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_has_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_has_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2

theorem has_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s")))) :
    PCMBodyValid prog cfg ext n "has_next" SepLogic.PCM.AutoInferTests.testTU_fn_has_next (has_next_inferred_spec prog.tags) := by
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
pcm_infer_fn testTU_fn_has_next

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `has_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def has_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_has_next.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_has_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_has_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "pt_s")) g.2.2.2

theorem has_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pt_s") "next" = some (16, (.ptr (.structTy "pt_s")))) :
    PCMBodyValid prog cfg ext n "has_next" SepLogic.PCM.AutoInferTests.testTU_fn_has_next (has_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.has_next_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms has_next_inferred

/--
info: PCM_INFERRED fn=raw_lower atoms=1 runs=3 arrays=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `raw_lower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def raw_lower_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower.retTy
  ghost := BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem raw_lower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "raw_lower" ++ prog.globalEnv).lookup "g_lower" = some (b1, (.array (.const_ (.int .u8)) (some 256)))) :
    PCMBodyValid prog cfg ext n "raw_lower" SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower (raw_lower_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_raw_lower

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `raw_lower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def raw_lower_inferred_spec (_tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower.retTy
  ghost := BitVec 8 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .i8 g.1] ∧ g.2.2.2.length = 256⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower.retTy rv⌝ ∗
    BlockInfo b1 g.2.2.1 ∗
    BytesAt b1 0 g.2.1 g.2.2.2

theorem raw_lower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "raw_lower" ++ prog.globalEnv).lookup "g_lower" = some (b1, (.array (.const_ (.int .u8)) (some 256)))) :
    PCMBodyValid prog cfg ext n "raw_lower" SepLogic.PCM.AutoInferTests.testTU_fn_raw_lower (raw_lower_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.raw_lower_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms raw_lower_inferred

/--
info: PCM_INFERRED fn=copy_base atoms=1 runs=5 arrays=1 needs=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `copy_base`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def copy_base_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_copy_base.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_copy_base.retTy
  ghost := BitVec 16 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u16 g.1] ∧ g.2.2.length = 24 ∧ (g.1.toNat < g.2.2.length)⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_copy_base.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2

theorem copy_base_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "copy_base" ++ prog.globalEnv).lookup "g_base" = some (b1, (.array (.const_ (.int .u32)) (some 24)))) :
    PCMBodyValid prog cfg ext n "copy_base" SepLogic.PCM.AutoInferTests.testTU_fn_copy_base (copy_base_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_copy_base

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `copy_base`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def copy_base_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_copy_base.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_copy_base.retTy
  ghost := BitVec 16 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u16 g.1] ∧ g.2.2.length = 24 ∧ (g.1.toNat < g.2.2.length)⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_copy_base.retTy rv⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.int .u32) g.2.2

theorem copy_base_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "copy_base" ++ prog.globalEnv).lookup "g_base" = some (b1, (.array (.const_ (.int .u32)) (some 24)))) :
    PCMBodyValid prog cfg ext n "copy_base" SepLogic.PCM.AutoInferTests.testTU_fn_copy_base (copy_base_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.copy_base_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms copy_base_inferred

/--
info: PCM_INFERRED fn=get16 atoms=1 runs=5 arrays=1 needs=2 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get16.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get16.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length →  (((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) + (↑1 : Int)) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get16.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2

theorem get16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get16" SepLogic.PCM.AutoInferTests.testTU_fn_get16 (get16_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_get16

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get16.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get16.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length →  (((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) + (↑1 : Int)) % (↑4294967296 : Int)).toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get16.retTy rv⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2

theorem get16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "get16" SepLogic.PCM.AutoInferTests.testTU_fn_get16 (get16_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.get16_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms get16_inferred

/--
info: PCM_INFERRED fn=tbl_get atoms=3 runs=9 arrays=1 needs=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tbl_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tbl_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ ((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) < (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) →  g.2.2.1.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2

theorem tbl_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tbl_s") "nrows" = some (0, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "tbl_s") "rows" = some (8, (.ptr (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "tbl_get" SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get (tbl_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_tbl_get

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tbl_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tbl_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ ((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) < (↑((↑g.2.2.2.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) →  g.2.2.1.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.ptr .void)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2

theorem tbl_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tbl_s") "nrows" = some (0, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "tbl_s") "rows" = some (8, (.ptr (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "tbl_get" SepLogic.PCM.AutoInferTests.testTU_fn_tbl_get (tbl_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.tbl_get_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tbl_get_inferred

/--
info: PCM_INFERRED fn=set_at atoms=1 runs=5 arrays=1 needs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_at`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_at_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_at.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_at.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 8 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u8 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_at.retTy rv⌝

theorem set_at_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "set_at" SepLogic.PCM.AutoInferTests.testTU_fn_set_at (set_at_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_set_at

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_at`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_at_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_at.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_at.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 8 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u8 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (g.2.2.1.toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_at.retTy rv⌝

theorem set_at_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "set_at" SepLogic.PCM.AutoInferTests.testTU_fn_set_at (set_at_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.set_at_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_at_inferred

/--
info: PCM_INFERRED fn=first_or atoms=1 runs=6 arrays=1 needs=2 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `first_or`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def first_or_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_first_or.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_first_or.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (0 < g.2.2.2.2.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.length)⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.1 (.int .i32) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_first_or.retTy rv⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.1 (.int .i32) g.2.2.2.2

theorem first_or_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "first_or" SepLogic.PCM.AutoInferTests.testTU_fn_first_or (first_or_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_first_or

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `first_or`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def first_or_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_first_or.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_first_or.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (0 < g.2.2.2.2.length) ∧ (g.2.2.1.toNat < g.2.2.2.2.length)⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.1 (.int .i32) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_first_or.retTy rv⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.1 (.int .i32) g.2.2.2.2

theorem first_or_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "first_or" SepLogic.PCM.AutoInferTests.testTU_fn_first_or (first_or_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.first_or_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_or_inferred

/--
info: PCM_INFERRED fn=is_word atoms=0 runs=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_word_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_word.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_word.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_word.retTy rv⌝

theorem is_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_word" SepLogic.PCM.AutoInferTests.testTU_fn_is_word (is_word_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_is_word

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_word`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_word_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_is_word.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_is_word.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_is_word.retTy rv⌝

theorem is_word_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_word" SepLogic.PCM.AutoInferTests.testTU_fn_is_word (is_word_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.is_word_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms is_word_inferred

/--
info: PCM_INFER_FAILED fn=pick_a at=expr ret under arrowF reason=dereferenced pointer is not in the footprint (computed, or merged at a join): _jv0
-/
#guard_msgs in
pcm_infer_fn testTU_fn_pick_a

/--
info: PCM_INFER_FAILED fn=wide_get at=expr ret under arrowF reason=bit-field member (offset 0 of node 0): not within one byte
-/
#guard_msgs in
pcm_infer_fn testTU_fn_wide_get

/--
info: PCM_INFER_FAILED fn=merged_mul at=expr ret under binRhsF reason=an arithmetic operation is not shown defined; need=-2147483648 ≤ _jv0.toInt * 2 ∧ _jv0.toInt * 2 ≤ 2147483647
-/
#guard_msgs in
pcm_infer_fn testTU_fn_merged_mul

/--
info: PCM_INFER_FAILED fn=prev1 at=expr ret under indexIdxF reason=the body needs a condition that holds for no value (an index before the pointer its array is owned from, or an operation that is never defined); need=0 ≤   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits       (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else ↑(BitVec.ofInt IntKind.i32.bits 1).toNat)).toInt
-/
#guard_msgs in
pcm_infer_fn testTU_fn_prev1

/--
info: PCM_INFERRED fn=twice_a atoms=1 runs=3 calls=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `twice_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `get_a`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def twice_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_twice_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_twice_a.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_twice_a.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem twice_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "twice_a" ++ prog.globalEnv).lookup "get_a" = none)
    (hce0 : enumConst? prog.tags "get_a" = none)
    (hcp0 : prog.fnProtos "get_a" = some ((SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_a" (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "twice_a" SepLogic.PCM.AutoInferTests.testTU_fn_twice_a (twice_a_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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
pcm_infer_fn testTU_fn_twice_a

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `twice_a`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `get_a`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def twice_a_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_twice_a.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_twice_a.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_twice_a.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2)

theorem twice_a_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "twice_a" ++ prog.globalEnv).lookup "get_a" = none)
    (hce0 : enumConst? prog.tags "get_a" = none)
    (hcp0 : prog.fnProtos "get_a" = some ((SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_a" (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "twice_a" SepLogic.PCM.AutoInferTests.testTU_fn_twice_a (twice_a_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.twice_a_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twice_a_inferred

/--
info: PCM_INFERRED fn=set_b_two atoms=1 runs=3 calls=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_b_two`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `set_b`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def set_b_two_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)

theorem set_b_two_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "set_b_two" ++ prog.globalEnv).lookup "set_b" = none)
    (hce0 : enumConst? prog.tags "set_b" = none)
    (hcp0 : prog.fnProtos "set_b" = some ((SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "set_b" (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "set_b_two" SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two (set_b_two_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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
pcm_infer_fn testTU_fn_set_b_two

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_b_two`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `set_b`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def set_b_two_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .i32)

theorem set_b_two_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "set_b_two" ++ prog.globalEnv).lookup "set_b" = none)
    (hce0 : enumConst? prog.tags "set_b" = none)
    (hcp0 : prog.fnProtos "set_b" = some ((SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "set_b" (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "set_b_two" SepLogic.PCM.AutoInferTests.testTU_fn_set_b_two (set_b_two_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.set_b_two_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_b_two_inferred

/--
info: PCM_INFERRED fn=next_get atoms=2 runs=5 calls=1 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `next_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `next_a`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def next_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_next_get.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_next_get.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_next_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)

theorem next_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "next_get" ++ prog.globalEnv).lookup "next_a" = none)
    (hce0 : enumConst? prog.tags "next_a" = none)
    (hcp0 : prog.fnProtos "next_a" = some ((SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "next_a" (SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "next_get" SepLogic.PCM.AutoInferTests.testTU_fn_next_get (next_get_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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
pcm_infer_fn testTU_fn_next_get

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `next_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `next_a`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def next_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_next_get.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_next_get.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_next_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.structTy "pt_s")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2)

theorem next_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "next_get" ++ prog.globalEnv).lookup "next_a" = none)
    (hce0 : enumConst? prog.tags "next_a" = none)
    (hcp0 : prog.fnProtos "next_a" = some ((SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "next_a" (SepLogic.PCM.AutoInferTests.next_a_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "next_get" SepLogic.PCM.AutoInferTests.testTU_fn_next_get (next_get_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.next_get_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_get_inferred

/--
info: PCM_INFERRED fn=get_then_set atoms=2 runs=5 calls=2 post=footprint
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_then_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `get_a`, `set_b`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get_then_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem get_then_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "get_then_set" ++ prog.globalEnv).lookup "get_a" = none)
    (hce0 : enumConst? prog.tags "get_a" = none)
    (hcp0 : prog.fnProtos "get_a" = some ((SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_a" (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "get_then_set" ++ prog.globalEnv).lookup "set_b" = none)
    (hce1 : enumConst? prog.tags "set_b" = none)
    (hcp1 : prog.fnProtos "set_b" = some ((SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "set_b" (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "get_then_set" SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set (get_then_set_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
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
pcm_infer_fn testTU_fn_get_then_set

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_then_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `get_a`, `set_b`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get_then_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .u64) (.int .u64 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem get_then_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "get_then_set" ++ prog.globalEnv).lookup "get_a" = none)
    (hce0 : enumConst? prog.tags "get_a" = none)
    (hcp0 : prog.fnProtos "get_a" = some ((SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_a" (SepLogic.PCM.AutoInferTests.get_a_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "get_then_set" ++ prog.globalEnv).lookup "set_b" = none)
    (hce1 : enumConst? prog.tags "set_b" = none)
    (hcp1 : prog.fnProtos "set_b" = some ((SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).retTy, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).paramTys, (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "set_b" (SepLogic.PCM.AutoInferTests.set_b_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "get_then_set" SepLogic.PCM.AutoInferTests.testTU_fn_get_then_set (get_then_set_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.get_then_set_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms get_then_set_inferred

/--
info: PCM_INFERRED fn=call_ext atoms=0 runs=4 calls=1 handed=1
section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `call_ext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ext_fn`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def call_ext_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_call_ext.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_call_ext.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_call_ext.retTy rv⌝

theorem call_ext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "call_ext" ++ prog.globalEnv).lookup "ext_fn" = none)
    (hce0 : enumConst? prog.tags "ext_fn" = none)
    (hcp0 : prog.fnProtos "ext_fn" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ext_fn" (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "call_ext" SepLogic.PCM.AutoInferTests.testTU_fn_call_ext (call_ext_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end
-/
#guard_msgs in
pcm_infer_fn testTU_fn_call_ext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `call_ext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ext_fn`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def call_ext_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := SepLogic.PCM.AutoInferTests.testTU_fn_call_ext.params.map (·.ty)
  retTy := SepLogic.PCM.AutoInferTests.testTU_fn_call_ext.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon SepLogic.PCM.AutoInferTests.testTU_fn_call_ext.retTy rv⌝

theorem call_ext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "call_ext" ++ prog.globalEnv).lookup "ext_fn" = none)
    (hce0 : enumConst? prog.tags "ext_fn" = none)
    (hcp0 : prog.fnProtos "ext_fn" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ext_fn" (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "call_ext" SepLogic.PCM.AutoInferTests.testTU_fn_call_ext (call_ext_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

/-- info: 'SepLogic.PCM.AutoInferTests.call_ext_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms call_ext_inferred

/--
info: PCM_INFER_FAILED fn=call_ext at=expr eval var under callFnF reason=call: no inferred specification for ext_fn
-/
#guard_msgs in
set_option pcm.infer.handed false in
pcm_infer_fn testTU_fn_call_ext as call_ext_alone

end SepLogic.PCM.AutoInferTests
