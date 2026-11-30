import C99.Logic
import C99.DSL

/-!
# Framework self-test: literals that are read, fresh objects (`C99.Logic.LitTest`)

A small translation unit written for the purpose (it is not upstream code), for the rules
of `C99.Logic.Alloc` and `C99.Logic.Lit`:

* `same_major` compares the first character of its argument with that of a string
  literal: the literal's block is kept (`SafeN.str_lit_own`), read (`SafeN.robytes_index`)
  and forgotten (`c_forget_lit`).
* `fresh` allocates `sizeof(struct cell)` bytes (`SafeN.size_of_ty`, `mallocASpec`), clears
  them with `memset` (`memsetSpec`), and from then on uses the block as a struct object
  (`mblock.sobj`).

`littest_safety_model` instantiates the theorem with the trusted libc model: `malloc` and
`memset` are not assumed.
-/

namespace C99.Logic.LitTest

open C99 C99.Sem C99.Logic C99.Proof

c_tu_begin ltTU "littest.c"

c_proto extern void * malloc(unsigned long n);

c_proto extern void * memset(void * s, int c, unsigned long n);

c_struct cell {
  unsigned int tag;
  unsigned int len;
};

c_fn static int same_major(const char * v) {
  if (v == 0 || v[0] != "1.4"[0])
    return 0;
  return 1;
}

c_fn static struct cell * fresh(void) {
  struct cell * c;
  c = (struct cell *)malloc(sizeof(struct cell));
  if (c == 0)
    return 0;
  memset(c, 0, sizeof(struct cell));
  c->tag = 7;
  return c;
}

c_tu_end ltTU

/-- `struct cell`: two `unsigned`. -/
def cellL : SLayout where
  size := 8
  align := 4
  cells := [("tag", 0, .int .u32), ("len", 4, .int .u32)]

/-- `same_major(v)`: `v` is null or a string of the caller's frame. Owns nothing. -/
def sameMajorSpec (tags : TypeEnv) : FnSpec where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .int .i32
  ghost := BlockId × Int × Nat
  pre := fun g args h => (args = [.null] ∨ args = [.ptr g.1 (Int64.ofInt g.2.1)]) ∧ h = PMem.empty
  ro := fun g args F => args = [.ptr g.1 (Int64.ofInt g.2.1)] → CStr tags F g.1 (.int .i8) g.2.1 g.2.2
  post := fun _ _ _ h => h = PMem.empty

/-- `fresh()`: null, or a new object on the heap whose `tag` is initialised. -/
def freshSpec (tags : TypeEnv) : FnSpec where
  paramTys := []
  retTy := .ptr (.structTy "cell")
  pre := fun _ args h => args = [] ∧ h = PMem.empty
  post := fun _ _ rv h => (rv = .null ∧ h = PMem.empty) ∨
    ∃ b vals, rv = .ptr b 0 ∧ sobj tags .heap b cellL vals h ∧ ∃ x, vals "tag" = some x

def specs (tags : TypeEnv) : List (String × FnSpec) := [
  ("malloc", mallocASpec),
  ("same_major", sameMajorSpec tags),
  ("fresh", freshSpec tags)
]

def Γ (tags : TypeEnv) : SpecTable := SpecTable.ofList (specs tags)

/-- `prog` links the unit and declares the two libc functions. -/
structure Linked (prog : Prog) : Prop where
  same_major : prog.fns "same_major" = some ltTU_fn_same_major
  fresh : prog.fns "fresh" = some ltTU_fn_fresh
  cell_layout : HasLayout prog.tags (.structTy "cell") cellL
  cell_size : sizeofTy prog.tags (.structTy "cell") = 8
  malloc_proto : prog.fnProtos "malloc" = some (.ptr .void, [.int .u64], false)
  memset_proto : prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, .int .u64], false)
  fn_enum : ∀ x, x ∈ ["malloc", "memset"] → enumConst? prog.tags x = none
  fn_unbound : ∀ f x, x ∈ ["malloc", "memset"] → (prog.fnStatics f ++ prog.globalEnv).lookup x = none

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxHeartbeats 1000000 in
/-- `same_major`: the literal is allocated, one byte of it is read, and its block is
forgotten at each exit. -/
theorem same_major_body (n : Nat) :
    BodyValid prog cfg ext G n "same_major" ltTU_fn_same_major (sameMajorSpec prog.tags) := by
  c_intro
  obtain ⟨vb, vo, vsn⟩ := g
  obtain ⟨hargs, rfl⟩ := hpre
  rcases hargs with rfl | rfl
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
    intro m1 hS
    c_run
    all_goals c_exit (fun _ hl => hl)
  · have hstr : CStr prog.tags F vb (.int .i8) vo vsn := hro rfl
    have ho := hstr.nonneg
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
    intro m1 hS
    c_run
    all_goals
      c_forget_lit
      c_exit (fun _ hl => hl)

set_option maxHeartbeats 1000000 in
/-- `fresh`: the block `malloc` returns has the size and alignment of the struct; after
`memset` it is the object. -/
theorem fresh_body (hL : Linked prog)
    (hms : LibcMemset prog cfg ext G (.ptr .void) (.int .i32) (.int .u64)) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "fresh" ltTU_fn_fresh (freshSpec prog.tags) := by
  have hcl := hL.cell_layout
  have hcs := hL.cell_size
  have hp1 := hL.malloc_proto
  have he1 := hL.fn_enum "malloc" (by simp)
  have hu1 := hL.fn_unbound "fresh" "malloc" (by simp)
  have hp2 := hL.memset_proto
  have he2 := hL.fn_enum "memset" (by simp)
  have hu2 := hL.fn_unbound "fresh" "memset" (by simp)
  c_intro
  obtain ⟨rfl, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH rfl ?_
  intro m1 hS
  repeat (first | c_step | c_fn_name [])
  c_call [] () (fun _ hh => ⟨⟨_, rfl⟩, hh⟩)
  obtain ⟨_, hpost, hre⟩ := hS.head_elim
  rcases hpost with ⟨rfl, rfl⟩ | ⟨nb, sz, harg, rfl, hblk⟩
  · replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  · have hsz : sz.toNat = 8 := by
      injection harg with h1 _
      rw [← Val.int_inj' h1]
      decide
    rw [hsz] at hblk
    replace hS := hre (mblock nb 8) hblk
    clear hre hblk
    repeat (first | c_step | c_fn_name [])
    c_call_with (hms.memset n) [0] (⟨.heap, nb, 8, 0, 8, true⟩ : MemsetG)
      (fun _ hh => ⟨⟨_, _, rfl, by c_count⟩, by c_bound, by c_bound, sep_emp_right.mp hh⟩)
    obtain ⟨_, ⟨rfl, hmsb⟩, hre⟩ := hS.head_elim
    replace hS := hre (sobj prog.tags .heap nb cellL (fun _ => none))
      ((show mblock nb 8 _ from hmsb).sobj (by decide) (by decide) (by decide))
    clear hre hmsb
    c_steps
    c_exit (fun _ hl => .inr ⟨nb, _, rfl, sep_emp_right.mp hl, _, rfl⟩)

/-- **Both functions are valid against their specs**, in any program that links the unit
and whose `malloc` and `memset` meet their ownership specs. -/
theorem littest_safety (hL : Linked prog)
    (hmalloc : ∀ n, FnValid prog cfg ext G n "malloc" mallocASpec)
    (hms : LibcMemset prog cfg ext G (.ptr .void) (.int .i32) (.int .u64)) :
    ∀ n, TableValid prog cfg ext G (Γ prog.tags) n :=
  table_valid_ofList (specs prog.tags)
    ⟨.valid hmalloc,
     .body _ hL.same_major ⟨rfl, rfl, rfl⟩ (fun n _ => same_major_body n),
     .body _ hL.fresh ⟨rfl, rfl, rfl⟩ (fun n hΓ => fresh_body hL hms n hΓ),
     trivial⟩

end

private theorem enum_free (x : String) (hx : x ∈ ["malloc", "memset"]) :
    enumConst? (progOfTUs [ltTU]).tags x = none := by
  rw [enumConst?_eq_C]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;> decide

/-- The program consisting of the unit alone links it, when the two names are not
shadowed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env)
    (hfree : ∀ f x, x ∈ ["malloc", "memset"] → (st f ++ gEnv).lookup x = none) :
    Linked (mkProg [ltTU] gEnv st) where
  same_major := rfl
  fresh := rfl
  cell_layout := hasLayout_of_struct rfl ⟨_, rfl⟩
  cell_size := (hasSize_of_struct (L := cellL) rfl rfl rfl rfl).size
  malloc_proto := rfl
  memset_proto := rfl
  fn_enum := enum_free
  fn_unbound := hfree

/-- The unit alone, against the trusted libc model: nothing is assumed about `malloc` or
`memset`. -/
theorem littest_safety_model (gEnv : Env) (st : String → Env) (cfg : PointerConfig) (G : PMem)
    (hfree : ∀ f x, x ∈ ["malloc", "memset"] → (st f ++ gEnv).lookup x = none) :
    ∀ n, TableValid (mkProg [ltTU] gEnv st) cfg Libc.ExtStep G (Γ (mkProg [ltTU] gEnv st).tags) n :=
  littest_safety (linked_mkProg gEnv st hfree) (mallocA_valid rfl) (LibcMemset.of_model rfl)

end C99.Logic.LitTest
