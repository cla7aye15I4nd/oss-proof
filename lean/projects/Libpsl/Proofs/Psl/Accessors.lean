import Libpsl.Proofs.Psl.Domain

/-!
# `psl.c`: the accessors (`Libpsl.Proofs.Psl.Accessors`)

The functions of the public interface that only report something:

* `psl_builtin` returns the address of the global `builtin_psl`;
* `psl_suffix_count`, `psl_suffix_exception_count`, `psl_suffix_wildcard_count` compare
  their argument with that address and read a global counter, or read two members of the
  context their argument points to;
* `psl_builtin_file_time` reads a global; `psl_builtin_sha1sum`, `psl_builtin_filename`
  and `psl_dist_filename` return the address of a global array; `psl_get_version` returns
  the address of a string literal;
* `psl_free_string` frees its argument.

The globals are part of the persistent frame (`Globals`); what the counting accessors read
of a context is what `CtxReads` asks of the context invariant.
-/

namespace Libpsl.PslSafety

open C99 C99.Sem C99.Logic C99.Proof Libpsl.Code.src.Psl C99.Policy

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv}

#[proved]
theorem psl_builtin_body (hGl : Globals prog G I) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_builtin" pslTU_fn_psl_builtin
      (builtinSpec I) := by
  have hlook := hGl.builtin "psl_builtin" (by simp [builtinUsers])
  c_intro
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_global_lval
  c_steps
  c_exit (fun _ hl => ⟨rfl, hl⟩)

set_option hygiene false in
/-- The body of a counting accessor, after the facts about the layout, the binding of
`builtin_psl` and its global counter (`hcF`) are in scope. -/
local macro "count_body" : tactic =>
  `(tactic| (
    obtain ⟨pb, po⟩ := g
    obtain ⟨hargs, hl⟩ := hpre
    rcases hargs with rfl | rfl
    · -- `psl == NULL`
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_global_lval
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · obtain ⟨rfl, hcase⟩ := hR.read pb po F (hro (by simp))
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_global_lval
      by_cases hb : pb = I.builtin
      · -- the built-in context: the global counter
        subst hb
        c_steps
        c_read_global hcF
        c_steps
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · -- a loaded context: `-1` when it has a DAFSA, else its counter
        obtain ⟨vals, hobj, ⟨dv, hdv, hdc⟩, ⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩ :=
          hcase.resolve_left hb
        c_steps
        · exact absurd hc hb
        · rcases hdc.ptr_cases with rfl | ⟨db, dof, rfl⟩ <;>
          · c_steps
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)))

#[proved]
theorem psl_suffix_count_body (hL : Linked prog) (hGl : Globals prog G I)
    (hR : CtxReads I prog.tags) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_suffix_count" pslTU_fn_psl_suffix_count
      (countSpec I) := by
  have hfl := hL.ctx_layout
  have hlook := hGl.builtin "psl_suffix_count" (by simp [builtinUsers])
  obtain ⟨bc, xc, hclook, hcval⟩ := hGl.nsuffixes
  c_intro
  have hcF := hcval.mono hG
  count_body

#[proved]
theorem psl_suffix_exception_count_body (hL : Linked prog) (hGl : Globals prog G I)
    (hR : CtxReads I prog.tags) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_suffix_exception_count"
      pslTU_fn_psl_suffix_exception_count (countSpec I) := by
  have hfl := hL.ctx_layout
  have hlook := hGl.builtin "psl_suffix_exception_count" (by simp [builtinUsers])
  obtain ⟨bc, xc, hclook, hcval⟩ := hGl.nexceptions
  c_intro
  have hcF := hcval.mono hG
  count_body

#[proved]
theorem psl_suffix_wildcard_count_body (hL : Linked prog) (hGl : Globals prog G I)
    (hR : CtxReads I prog.tags) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_suffix_wildcard_count"
      pslTU_fn_psl_suffix_wildcard_count (countSpec I) := by
  have hfl := hL.ctx_layout
  have hlook := hGl.builtin "psl_suffix_wildcard_count" (by simp [builtinUsers])
  obtain ⟨bc, xc, hclook, hcval⟩ := hGl.nwildcards
  c_intro
  have hcF := hcval.mono hG
  count_body

#[proved]
theorem psl_builtin_file_time_body (hGl : Globals prog G I) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_builtin_file_time" pslTU_fn_psl_builtin_file_time
      fileTimeSpec := by
  obtain ⟨bc, xc, hclook, hcval⟩ := hGl.file_time
  c_intro
  have hcF := hcval.mono hG
  obtain ⟨rfl, hl⟩ := hpre
  refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
  intro m1 hS
  c_steps
  c_read_global hcF
  c_steps
  c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

set_option hygiene false in
/-- The body of an accessor that returns the address of a global array or of a string
literal. -/
local macro "str_accessor_body" : tactic =>
  `(tactic| (
    c_intro
    obtain ⟨rfl, hl⟩ := hpre
    refine body_enter (atoms0 := []) rfl rfl trivial hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)))

#[proved]
theorem psl_builtin_sha1sum_body (hGl : Globals prog G I) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_builtin_sha1sum" pslTU_fn_psl_builtin_sha1sum
      strAccessorSpec := by
  obtain ⟨bc, hclook⟩ := hGl.sha1
  str_accessor_body

#[proved]
theorem psl_builtin_filename_body (hGl : Globals prog G I) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_builtin_filename" pslTU_fn_psl_builtin_filename
      strAccessorSpec := by
  obtain ⟨bc, hclook⟩ := hGl.filename
  str_accessor_body

#[proved]
theorem psl_dist_filename_body (hGl : Globals prog G I) (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_dist_filename" pslTU_fn_psl_dist_filename
      strAccessorSpec := by
  obtain ⟨bc, hclook⟩ := hGl.dist_filename
  str_accessor_body

#[proved]
theorem psl_get_version_body (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_get_version" pslTU_fn_psl_get_version
      strAccessorSpec := by
  str_accessor_body

#[proved]
theorem psl_free_string_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_free_string" pslTU_fn_psl_free_string
      freeStringSpec := by
  have hp1 := hL.proto_free
  have he1 := hL.no_enum "free" (by simp [callees])
  have hu1 := hL.unbound "psl_free_string" "free" (by simp [callers]) (by simp [callees])
  c_intro
  rcases hpre with ⟨rfl, hl⟩ | ⟨b, sz, rfl, hl⟩
  · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => hl)
  · refine body_enter (atoms0 := [heapBlock b sz]) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_fn_name []
    c_steps
    c_call [1] () (fun _ hh => .inr ⟨_, _, rfl, sep_emp_right.mp hh⟩)
    replace hS := hS.drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => hl)

end

end Libpsl.PslSafety
