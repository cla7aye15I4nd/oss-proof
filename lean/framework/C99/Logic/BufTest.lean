import C99.Logic
import C99.DSL

/-!
# Framework self-test: owned buffers behind a struct member (`C99.Logic.BufTest`)

A small translation unit written for the purpose (it is not upstream code): a circular
buffer whose address is kept in a member of a struct, as the sliding window of a
decompressor is.

* `unwrap` copies the two halves of the buffer out: `w->base + w->next` is a pointer
  into an owned buffer computed from a member (`SafeN.obuf_add`), `out + w->have -
  w->next` adds and subtracts on a pointer into another owned buffer (`SafeN.obuf_sub`),
  and both `memcpy` calls have an owned source.
* `refill` copies the last `n` bytes before `end` into the buffer: `end - n` is a pointer
  into a block of the caller's frame (`SafeN.bptr_sub`), and the source of `memcpy` is
  that block.
* `used` subtracts the address of an array member from a pointer into that member, kept
  in another member of the same object (`SafeN.sobj_ptr_diff`).

`memcpy` is not assumed: `buftest_safety_model` instantiates the theorem with the trusted
libc model through `memcpy_valid`.
-/

namespace C99.Logic.BufTest

open C99 C99.Sem C99.Logic C99.Proof

c_tu_begin btTU "buftest.c"

c_proto extern void * memcpy(void * dest, const void * src, unsigned long n);

c_struct win {
  unsigned char * base;
  unsigned int have;
  unsigned int next;
};

c_fn static void unwrap(struct win * w, unsigned char * out) {
  memcpy(out, w->base + w->next, w->have - w->next);
  memcpy(out + w->have - w->next, w->base, w->next);
}

c_fn static void refill(struct win * w, const unsigned char * end, unsigned int n) {
  memcpy(w->base, end - n, n);
  w->have = n;
  w->next = 0;
}

c_struct pool {
  unsigned short * next;
  unsigned short slots[8];
};

c_fn static long used(struct pool * p) {
  return p->next - p->slots;
}

c_tu_end btTU

/-- `struct win`: a pointer and two counters. -/
def winL : SLayout where
  size := 16
  align := 8
  cells := [("base", 0, .ptr (.int .u8)), ("have", 8, .int .u32), ("next", 12, .int .u32)]

/-- The parameter types of `memcpy` as the unit declares it. -/
abbrev memcpyS : FnSpec := memcpySpec (.ptr .void) (.ptr (.const_ .void)) (.int .u64)

/-- What `unwrap` is given: the struct, the buffer its `base` points to, and the output
buffer. -/
structure UnwrapG where
  b : BlockId
  kd : AllocKind
  /-- the circular buffer: block and size -/
  wb : BlockId
  wkd : AllocKind
  W : Nat
  /-- the output buffer -/
  ob : BlockId
  okd : AllocKind
  osz : Nat
  have_ : BitVec 32
  next : BitVec 32

/-- `unwrap(w, out)`: `next ≤ have ≤ W`, and `out` has room for `have` bytes. Everything
comes back. -/
def unwrapSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "win"), .ptr (.int .u8)]
  retTy := .void
  ghost := UnwrapG
  pre := fun g args h => args = [.ptr g.b 0, .ptr g.ob 0] ∧
    g.next.toNat ≤ g.have_.toNat ∧ g.have_.toNat ≤ g.W ∧ g.have_.toNat ≤ g.osz ∧
    sepList [sobj tags g.kd g.b winL (recOf [("base", .ptr g.wb 0), ("have", .int .u32 g.have_),
        ("next", .int .u32 g.next)]),
      buf g.wkd g.wb g.W, buf g.okd g.ob g.osz] h
  post := fun g _ _ h =>
    sepList [sobj tags g.kd g.b winL (recOf [("base", .ptr g.wb 0), ("have", .int .u32 g.have_),
        ("next", .int .u32 g.next)]),
      buf g.wkd g.wb g.W, buf g.okd g.ob g.osz] h

/-- What `refill` is given: the struct and its buffer; the source is in the frame. -/
structure RefillG where
  b : BlockId
  kd : AllocKind
  wb : BlockId
  wkd : AllocKind
  W : Nat
  /-- the source block, the offset of `end` in it, and its length -/
  eb : BlockId
  eo : Nat
  len : Nat
  vals : String → Option Val

/-- `refill(w, end, n)`: the `n` bytes before `end` are readable in the caller's frame,
and the buffer has room for them. -/
def refillSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "win"), .ptr (.const_ (.int .u8)), .int .u32]
  retTy := .void
  ghost := RefillG
  pre := fun g args h => (∃ n : BitVec 32, args = [.ptr g.b 0, .ptr g.eb (Int64.ofInt (g.eo : Int)),
      .int .u32 n] ∧ n.toNat ≤ g.eo ∧ n.toNat ≤ g.W) ∧ g.eo ≤ g.len ∧
    g.vals "base" = some (.ptr g.wb 0) ∧
    sepList [sobj tags g.kd g.b winL g.vals, buf g.wkd g.wb g.W] h
  ro := fun g _ F => FArr tags F g.eb (.int .u8) g.len
  post := fun g _ _ h => ∃ vals', sepList [sobj tags g.kd g.b winL vals', buf g.wkd g.wb g.W] h

/-- `struct pool` as member access sees it: a pointer and an array of eight `unsigned
short`. -/
def poolT : SLayout where
  size := 24
  align := 8
  cells := [("next", 0, .ptr (.int .u16)), ("slots", 8, .array (.int .u16) (some 8))]

/-- What a `struct pool` object owns that the logic follows: the pointer. -/
def poolL : SLayout where
  size := 24
  align := 8
  cells := [("next", 0, .ptr (.int .u16))]

/-- `used(p)`: `p->next` points to `p->slots[k]` (or one past the array): a pointer into an
array member of the object itself. The result is `k`. -/
def usedSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.structTy "pool")]
  retTy := .int .i64
  ghost := BlockId × AllocKind × Nat
  pre := fun g args h => args = [.ptr g.1 0] ∧ g.2.2 ≤ 8 ∧
    sobj tags g.2.1 g.1 poolL (recOf [("next", .ptr g.1 (Int64.ofInt (8 + 2 * (g.2.2 : Int))))]) h
  post := fun g _ rv h => (∃ r : BitVec 64, rv = .int .i64 r) ∧
    sobj tags g.2.1 g.1 poolL (recOf [("next", .ptr g.1 (Int64.ofInt (8 + 2 * (g.2.2 : Int))))]) h

def specs (tags : TypeEnv) : List (String × FnSpec) := [
  ("unwrap", unwrapSpec tags),
  ("refill", refillSpec tags),
  ("used", usedSpec tags)
]

def Γ (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs tags)

/-- `prog` links the unit and declares `memcpy`. -/
structure Linked (prog : Prog) : Prop where
  unwrap : prog.fns "unwrap" = some btTU_fn_unwrap
  refill : prog.fns "refill" = some btTU_fn_refill
  win_layout : HasLayout prog.tags (.structTy "win") winL
  used : prog.fns "used" = some btTU_fn_used
  pool_layout : HasLayout prog.tags (.structTy "pool") poolT
  memcpy_proto : prog.fnProtos "memcpy" =
    some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .int .u64], false)
  memcpy_enum : enumConst? prog.tags "memcpy" = none
  memcpy_unbound : ∀ f, (prog.fnStatics f ++ prog.globalEnv).lookup "memcpy" = none

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxHeartbeats 1000000 in
/-- `unwrap`: both sources are parts of the buffer `w->base` points to; the destination of
the second copy is `out` advanced by the length of the first. -/
theorem unwrap_body (hL : Linked prog)
    (hmem : LibcMem prog cfg ext G (.ptr .void) (.ptr (.const_ .void)) (.int .u64)) (n : Nat) :
    BodyValid prog cfg ext G n "unwrap" btTU_fn_unwrap (unwrapSpec prog.tags) := by
  have hwl := hL.win_layout
  have hproto := hL.memcpy_proto
  have henum := hL.memcpy_enum
  have hunbound := hL.memcpy_unbound "unwrap"
  c_intro
  obtain ⟨b, kd, wb, wkd, W, ob, okd, osz, hv, nx⟩ := g
  obtain ⟨rfl, hnh, hhW, hho, hheap⟩ := hpre
  dsimp only at hnh hhW hho hheap
  refine body_enter (atoms0 := [sobj prog.tags kd b winL (recOf [("base", .ptr wb 0),
      ("have", .int .u32 hv), ("next", .int .u32 nx)]), buf wkd wb W, buf okd ob osz])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  -- `memcpy(out, w->base + w->next, w->have - w->next)`
  c_memcpy (hmem.memcpy n) [4, 3]
    (⟨okd, ob, osz, 0, wb, nx.toNat, hv.toNat - nx.toNat, some (wkd, W)⟩ : MemcpyG)
  c_steps
  c_fn_name []
  c_steps
  -- `memcpy(out + w->have - w->next, w->base, w->next)`
  c_memcpy (hmem.memcpy n) [0, 1]
    (⟨okd, ob, osz, hv.toNat - nx.toNat, wb, 0, nx.toNat, some (wkd, W)⟩ : MemcpyG)
  c_steps
  c_exit (fun _ hl => sepList_pick_all hl (by c_pick_all))

set_option maxHeartbeats 1000000 in
/-- `refill`: the source of the copy is in the caller's frame, at `end - n`. -/
theorem refill_body (hL : Linked prog)
    (hmem : LibcMem prog cfg ext G (.ptr .void) (.ptr (.const_ .void)) (.int .u64)) (n : Nat) :
    BodyValid prog cfg ext G n "refill" btTU_fn_refill (refillSpec prog.tags) := by
  have hwl := hL.win_layout
  have hproto := hL.memcpy_proto
  have henum := hL.memcpy_enum
  have hunbound := hL.memcpy_unbound "refill"
  c_intro
  obtain ⟨b, kd, wb, wkd, W, eb, eo, len, vals⟩ := g
  obtain ⟨⟨cnt, rfl, hce, hcW⟩, hel, hbase, hheap⟩ := hpre
  have harr : FArr prog.tags F eb (.int .u8) len := hro
  dsimp only at hce hcW hel hbase hheap
  refine body_enter (atoms0 := [sobj prog.tags kd b winL vals, buf wkd wb W])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  -- `memcpy(w->base, end - n, n)`
  c_memcpy_frame (hmem.memcpy n) [4]
    (⟨wkd, wb, W, 0, eb, eo - cnt.toNat, cnt.toNat, none⟩ : MemcpyG)
    (fun _ hs => harr.readable ⟨rfl, rfl⟩ hs (by c_bound))
  c_steps
  c_exit (fun _ hl => ⟨_, sepList_pick_all hl (by c_pick_all)⟩)

/-- `used`: the difference of a pointer into an array member of the object and the
address of that member (`SafeN.sobj_ptr_diff`), in units of an element. -/
theorem used_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "used" btTU_fn_used (usedSpec prog.tags) := by
  have hpl := hL.pool_layout
  c_intro
  obtain ⟨b, kd, k⟩ := g
  obtain ⟨rfl, hk8, hobj⟩ := hpre
  dsimp only at hk8 hobj
  refine body_enter (atoms0 := [sobj prog.tags kd b poolL
      (recOf [("next", .ptr b (Int64.ofInt (8 + 2 * (k : Int))))])])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH (sep_emp_right.mpr hobj) ?_
  intro m1 hS
  c_steps
  c_steps
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, sep_emp_right.mp hl⟩)

/-- **The functions are valid against their specs**, in any program that links the unit
and whose `memcpy` meets its ownership spec. -/
theorem buftest_safety (hL : Linked prog)
    (hmem : LibcMem prog cfg ext G (.ptr .void) (.ptr (.const_ .void)) (.int .u64)) :
    ∀ n, TableValid prog cfg ext G (Γ prog.tags) n :=
  table_valid_ofList (specs prog.tags)
    ⟨.body _ hL.unwrap ⟨rfl, rfl, rfl⟩ (fun n _ => unwrap_body hL hmem n),
     .body _ hL.refill ⟨rfl, rfl, rfl⟩ (fun n _ => refill_body hL hmem n),
     .body _ hL.used ⟨rfl, rfl, rfl⟩ (fun n _ => used_body hL n),
     trivial⟩

end

/-- The program consisting of the unit alone links it, when `memcpy` is not shadowed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env)
    (hfree : ∀ f, (st f ++ gEnv).lookup "memcpy" = none) : Linked (mkProg [btTU] gEnv st) where
  unwrap := rfl
  refill := rfl
  win_layout := hasLayout_of_struct rfl ⟨_, rfl⟩
  used := rfl
  pool_layout := hasLayout_of_tags 4 rfl ⟨_, rfl⟩ rfl
  memcpy_proto := rfl
  memcpy_enum := by
    show enumConst? (progOfTUs [btTU]).tags "memcpy" = none
    rw [enumConst?_eq_C]; decide
  memcpy_unbound := hfree

/-- The unit alone, against the trusted libc model: nothing about `memcpy` is assumed. -/
theorem buftest_safety_model (gEnv : Env) (st : String → Env) (cfg : PointerConfig) (G : PMem)
    (hfree : ∀ f, (st f ++ gEnv).lookup "memcpy" = none) :
    ∀ n, TableValid (mkProg [btTU] gEnv st) cfg Libc.ExtStep G (Γ (mkProg [btTU] gEnv st).tags) n :=
  buftest_safety (linked_mkProg gEnv st hfree) (LibcMem.of_model rfl)

end C99.Logic.BufTest
