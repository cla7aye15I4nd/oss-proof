import C99.Logic.Unit
import Libpsl.Proofs.Psl.Domain

/-!
# `psl.c`: the entry points for one lookup, and the IDNA stubs (`Libpsl.Proofs.Psl.Lookup`)

`psl_is_public_suffix` and `psl_is_public_suffix2` return 1 when either argument is null
and otherwise call `is_public_suffix`. `psl_idna_open` and `psl_idna_close` are what is
left of the IDNA handle in a build without a run-time IDNA library: the first returns
null and the second does nothing.
-/

namespace Libpsl.PslSafety

open C99 C99.Sem C99.Logic C99.Proof Libpsl.Code.src.Psl C99.Policy

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv}

#[proved]
theorem psl_idna_open_body (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_idna_open" pslTU_fn_psl_idna_open
      idnaOpenSpec := by
  c_leaf rfl returning (fun _ hl => ⟨rfl, hl⟩)

#[proved]
theorem psl_idna_close_body (n : Nat) :
    BodyValid prog strictC17 ext G n "psl_idna_close" pslTU_fn_psl_idna_close
      idnaCloseSpec := by
  c_leaf ⟨v, rfl⟩

#[proved]
theorem psl_is_public_suffix_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_is_public_suffix" pslTU_fn_psl_is_public_suffix
      (publicSuffixSpec I prog.tags) := by
  have hp1 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_is_public_suffix" "is_public_suffix" (by simp [callers])
    (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ := g
  obtain ⟨⟨pv, dv, rfl, hpv, hdv⟩, hl⟩ := hpre
  dsimp only at hpv hdv
  rcases hpv with rfl | rfl
  · -- `psl == NULL`
    rcases hdv with rfl | rfl <;>
    · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · rcases hdv with rfl | rfl
    · -- `domain == NULL`
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · obtain ⟨hctx, hstr⟩ :
        I.ok pb po F ∧ CStr prog.tags F b (.int .i8) o sn := hro (by simp) (by simp)
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_fn_name []
      c_steps
      c_call [] (⟨pb, po, b, o, sn⟩ : PslG) (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        (fun _ hs => ⟨I.mono hctx hs, hstr.mono hs⟩)
      c_open ⟨⟨r, rfl⟩, hl⟩
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

#[proved]
theorem psl_is_public_suffix2_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_is_public_suffix2" pslTU_fn_psl_is_public_suffix2
      (publicSuffix2Spec I prog.tags) := by
  have hp1 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_is_public_suffix2" "is_public_suffix" (by simp [callers])
    (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ := g
  obtain ⟨⟨pv, dv, ty, rfl, hpv, hdv⟩, hl⟩ := hpre
  dsimp only at hpv hdv
  rcases hpv with rfl | rfl
  · -- `psl == NULL`
    rcases hdv with rfl | rfl <;>
    · refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · rcases hdv with rfl | rfl
    · -- `domain == NULL`
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · obtain ⟨hctx, hstr⟩ :
        I.ok pb po F ∧ CStr prog.tags F b (.int .i8) o sn := hro (by simp) (by simp)
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_fn_name []
      c_steps
      c_call [] (⟨pb, po, b, o, sn⟩ : PslG) (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        (fun _ hs => ⟨I.mono hctx hs, hstr.mono hs⟩)
      c_open ⟨⟨r, rfl⟩, hl⟩
      c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end

end Libpsl.PslSafety
