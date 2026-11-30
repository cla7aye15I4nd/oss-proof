import Zlib.Code.Zutil

/-!
# `zutil.c` (`Zlib.ZutilSafety`)

The upstream translation unit `zutil.c` (byte-identical to the pinned, patched zlib via
`make c-equal`) verified against ownership specs with the symbolic executor of
`C99.Logic`. Compare with `Zlib.ZutilProof`, the previous proof of the same file.

The theorem is about the library, not about one program: it holds for every `prog`
that links `zutil.c` (`Linked`), whose initialisation set up its global (`Globals`),
and every external-call handler under which the allocator meets its ownership specs
(`LibcAlloc`). All five functions are verified; nothing in the file is assumed. `linked_mkProg` shows that the
program built from the translation unit alone satisfies `Linked` by computation.
-/

namespace Zlib.ZutilSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Zutil C99.Policy

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem}

/-! ## Function bodies -/

#[proved]
theorem zcfree_body_of_imports (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (SpecTable.ofList [("free", freeSpec)]) n) :
    BodyValid prog strictC17 ext G n "zcfree" zutilTU_fn_zcfree zcfreeSpec := by
  have hproto := hL.free_proto
  have henum := hL.free_enum
  have hunbound := hL.free_unbound
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨op, ptr, rfl, hown⟩ := hpre
  rcases hown with ⟨rfl, rfl⟩ | ⟨b, sz, rfl, hown⟩
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
    intro m1 hS
    c_steps
    c_fn_name []
    c_steps
    c_call_emp () (.inl ⟨rfl, rfl⟩)
    replace hS := hS.drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => hl)
  · refine body_enter (atoms0 := [heapBlock b sz]) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH
      (sep_emp_right.mpr hown) ?_
    intro m1 hS
    c_steps
    c_fn_name []
    c_steps
    c_call_atom 2 () (fun _ hh => .inr ⟨_, _, rfl, hh⟩)
    replace hS := hS.drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => hl)

theorem zcfree_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G Γ n) :
    BodyValid prog strictC17 ext G n "zcfree" zutilTU_fn_zcfree zcfreeSpec :=
  zcfree_body_of_imports hL n (by c_imports [hΓ])

/-- The default deallocator for any caller that links this body and the modeled libc. -/
theorem zcfree_valid (hL : Linked prog) (hfree : prog.fns "free" = none) (n : Nat) :
    FnValid prog strictC17 Libc.ExtStep G n "zcfree" zcfreeSpec :=
  FnValid.ofBody hL.zcfree ⟨rfl, rfl, rfl⟩
    (fun i => zcfree_body_of_imports hL i (by c_imports [free_valid hfree i])) n

#[proved]
theorem zcalloc_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G Γ n) :
    BodyValid prog strictC17 ext G n "zcalloc" zutilTU_fn_zcalloc zcallocSpec := by
  have hproto := hL.malloc_proto
  have henum := hL.malloc_enum
  have hunbound := hL.malloc_unbound
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨⟨op, items, size, rfl⟩, rfl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call_emp () ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨h1, hpost, hre⟩ := hS.head_elim
  rcases hpost with ⟨rfl, rfl⟩ | ⟨b, n', harg, rfl, hblk⟩
  · replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  · -- the block has the size that was asked for: `items * size`, computed in `unsigned`
    have hn : n'.toNat = items.toNat * size.toNat % 4294967296 := by
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq, and_true,
        ofIntCast, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte] at harg
      rw [← eq_of_heq (Val.int.inj harg).2]
      exact u32_mul_as_size_toNat items size
    rw [hn] at hblk
    replace hS := hre (mblock b _) hblk
    c_steps
    c_exit (fun _ hl => .inr ⟨b, _, _, _, rfl, rfl, sep_emp_right.mp hl⟩)

#[proved]
theorem zlibCompileFlags_body (n : Nat) :
    BodyValid prog strictC17 ext G n "zlibCompileFlags" zutilTU_fn_zlibCompileFlags
      zlibCompileFlagsSpec := by
  c_leaf rfl

#[proved]
theorem zlibVersion_body (n : Nat) :
    BodyValid prog strictC17 ext G n "zlibVersion" zutilTU_fn_zlibVersion
      zlibVersionSpec := by
  c_leaf rfl

/-- `zError` indexes a read-only global with an index computed from its argument:
`z_errmsg[err < -6 || err > 2 ? 9 : 2 - err]`. The two arithmetic obligations — `2 - err`
does not overflow, and the index is within the table — are discharged by `omega` from
the path conditions. -/
#[proved]
theorem zError_body (hGl : Globals prog G) (n : Nat) :
    BodyValid prog strictC17 ext G n "zError" zutilTU_fn_zError zErrorSpec := by
  obtain ⟨bg, gblk, hlook, hGb, harr⟩ := hGl.errmsg
  intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk
  obtain ⟨⟨e, rfl⟩, rfl⟩ := hpre
  have hFb := hG bg gblk hGb
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH rfl ?_
  intro m1 hS
  c_steps
  · -- err < -6: index 9
    c_index_frame hFb harr
    · decide
    · decide
    intro v hcan
    obtain rfl | ⟨pb, po, rfl⟩ := hcan.ptr_cases <;> c_steps <;> c_exit (fun _ hl => hl)
  · c_steps
    · -- err > 2: index 9
      c_index_frame hFb harr
      · decide
      · decide
      intro v hcan
      obtain rfl | ⟨pb, po, rfl⟩ := hcan.ptr_cases <;> c_steps <;> c_exit (fun _ hl => hl)
    · -- -6 ≤ err ≤ 2: index 2 - err
      c_steps
      · c_index_frame hFb harr
        · c_norm
          rw [bmod32_of_range (by omega) (by omega)]
          omega
        · c_norm
          rw [bmod32_of_range (by omega) (by omega)]
          omega
        intro v hcan
        obtain rfl | ⟨pb, po, rfl⟩ := hcan.ptr_cases <;> c_steps <;> c_exit (fun _ hl => hl)
      · c_norm
        omega

/-! ## The library theorem -/

/-- **`zutil.c` is memory safe.** In every program that links it, under every
external-call handler whose allocator meets its specs, and given what initialisation
establishes about its one global, every function of the file is valid against its
spec — for any caller, with any frame. No function of the file is assumed. -/
theorem zutil_safety (hL : Linked prog) (hGl : Globals prog G)
    (hlibc : LibcAlloc prog strictC17 ext G)
    (hmalloc : ∀ n, FnValid prog strictC17 ext G n "malloc" mallocASpec) :
    ∀ n, TableValid prog strictC17 ext G Γ n :=
  table_valid_ofList specs
    ⟨.valid hmalloc,
     .valid hlibc.calloc,
     .valid hlibc.free,
     .body _ hL.zcfree ⟨rfl, rfl, rfl⟩ (fun n hΓ => zcfree_body hL n hΓ),
     .body _ hL.zcalloc ⟨rfl, rfl, rfl⟩ (fun n hΓ => zcalloc_body hL n hΓ),
     .body _ hL.zlibCompileFlags ⟨rfl, rfl, rfl⟩ (fun n _ => zlibCompileFlags_body n),
     .body _ hL.zlibVersion ⟨rfl, rfl, rfl⟩ (fun n _ => zlibVersion_body n),
     .body _ hL.zError ⟨rfl, rfl, rfl⟩ (fun n _ => zError_body hGl n),
     trivial⟩

end

/-! ## The translation unit on its own -/

/-- The program consisting of `zutil.c` alone links it; every fact is computed. -/
theorem linked_mkProg (gEnv : Env) (st : String → Env)
    (hst1 : st "zcfree" = []) (hst2 : st "zcalloc" = [])
    (hg1 : gEnv.lookup "free" = none) (hg2 : gEnv.lookup "malloc" = none) :
    Linked (mkProg [zutilTU] gEnv st) where
  zcfree := rfl
  zcalloc := rfl
  zlibCompileFlags := rfl
  zlibVersion := rfl
  zError := rfl
  free_proto := rfl
  malloc_proto := rfl
  free_enum := by show enumConst? [] "free" = none; simp [enumConst?]
  malloc_enum := by show enumConst? [] "malloc" = none; simp [enumConst?]
  free_unbound := by simp [mkProg, hst1, hg1]
  malloc_unbound := by simp [mkProg, hst2, hg2]

/-- `zutil.c` alone, against the trusted libc model. -/
theorem zutil_safety_standalone (gEnv : Env) (st : String → Env) (G : PMem)
    (hst1 : st "zcfree" = []) (hst2 : st "zcalloc" = [])
    (hg1 : gEnv.lookup "free" = none) (hg2 : gEnv.lookup "malloc" = none)
    (hGl : Globals (mkProg [zutilTU] gEnv st) G) :
    ∀ n, TableValid (mkProg [zutilTU] gEnv st) strictC17 Libc.ExtStep G Γ n :=
  zutil_safety (linked_mkProg gEnv st hst1 hst2 hg1 hg2) hGl (LibcAlloc.of_model rfl rfl rfl)
    (mallocA_valid rfl)

end Zlib.ZutilSafety
