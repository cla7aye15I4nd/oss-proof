import Libpsl.Proof.Psl.Sep.Specs
import Libpsl.Proof.Psl.Sep.CallMacros

/-!
# `psl.c`: `is_public_suffix` (`Libpsl.Proofs.Psl.Suffix`)

`is_public_suffix`, the function behind every public entry point of the library. It
skips a leading dot, measures the domain with `strlen`, drops a trailing dot, searches
for a dot with `memchr`, and looks the domain up with `lookup_suffix`. A domain that is
not ASCII is converted with `psl_idna_toASCII`, which hands back a heap string through
`&punycode`; that string is measured, lent to `lookup_suffix`, and freed.

The domain is a string of the caller's frame and is only read. The context is passed on
to `lookup_suffix` untouched, so the proof is the same for every `CtxInv`.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- Where `domain` points after the leading dot was skipped: inside the string. -/
structure IpsD (o : Int) (sn : Nat) where
  od : Int
  hod : o ≤ od ∧ od ≤ o + sn

/-- The length after a trailing dot was dropped: at most the length of the string. -/
structure IpsL (lim : Nat) where
  dl : BitVec 64
  hdl : dl.toNat ≤ lim

/-- A character that compares equal to a non-zero constant is not the terminator. -/
theorem char_ne_zero {x : BitVec 8} {c : Int} (hc : x.toInt.bmod 4294967296 = c) (hne : c ≠ 0) :
    x.toNat ≠ 0 := by
  have h1 := toInt_range8 x
  rw [bmod_4294967296] at hc
  intro h
  have h2 := (toInt_eq_zero_iff8 x).mpr h
  omega

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 4000000 in
theorem is_public_suffix_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "is_public_suffix" pslTU_fn_is_public_suffix
      (isPublicSuffixSpec I eBlk? prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_memchr
  have hp3 := hL.proto_lookup_suffix
  have hp4 := hL.proto_str_is_ascii
  have hp5 := hL.proto_psl_idna_open
  have hp6 := hL.proto_psl_idna_toASCII
  have hp7 := hL.proto_free
  have hp8 := hL.proto_psl_idna_close
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "memchr" (by simp [callees])
  have he3 := hL.no_enum "lookup_suffix" (by simp [callees])
  have he4 := hL.no_enum "str_is_ascii" (by simp [callees])
  have he5 := hL.no_enum "psl_idna_open" (by simp [callees])
  have he6 := hL.no_enum "psl_idna_toASCII" (by simp [callees])
  have he7 := hL.no_enum "free" (by simp [callees])
  have he8 := hL.no_enum "psl_idna_close" (by simp [callees])
  have hu1 := hL.unbound "is_public_suffix" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "is_public_suffix" "memchr" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "is_public_suffix" "lookup_suffix" (by simp [callers]) (by simp [callees])
  have hu4 := hL.unbound "is_public_suffix" "str_is_ascii" (by simp [callers]) (by simp [callees])
  have hu5 := hL.unbound "is_public_suffix" "psl_idna_open" (by simp [callers]) (by simp [callees])
  have hu6 := hL.unbound "is_public_suffix" "psl_idna_toASCII" (by simp [callers])
    (by simp [callees])
  have hu7 := hL.unbound "is_public_suffix" "free" (by simp [callers]) (by simp [callees])
  have hu8 := hL.unbound "is_public_suffix" "psl_idna_close" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, b, o, sn⟩ := g
  obtain ⟨⟨ty, rfl⟩, hl⟩ := hpre
  obtain ⟨hctx, hstr, hNG⟩ : I.ok pb po F ∧ PslCStr prog.tags F b (.int .i8) o sn ∧ NoGlobalAt eBlk? F := hro
  have ho := hstr.nonneg
  have hbound := hstr.fstr.bound
  obtain ⟨L, hLen, harr⟩ := hstr.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_to_if
  c_join (fun (a : IpsD o sn) => [_, _, _, slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _])
    ⟨o, by omega⟩
  · -- after the leading dot: `domain` is at `od`
    obtain ⟨od, hod0, hod1⟩ := a
    dsimp only at hS
    have htail : PslCStr prog.tags F b (.int .i8) od (o + sn - od).toNat :=
      hstr.tail (by omega) (by omega)
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨b, od, (o + sn - od).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hs => htail.fstr.mono hs)
    c_open ⟨⟨r, rfl, hr⟩, hl⟩
    c_to_if
    rw [u64_arg'] at hS
    c_join (fun (a : IpsL (o + sn - od).toNat) => [_, slot _ _ _ _ (some (.int .u64 a.dl)), _, _, _])
      ⟨r, by omega⟩
    · -- after the trailing dot: `domain_len` is at most the length
      obtain ⟨dl, hdl⟩ := a
      dsimp only at hS
      c_to_if
      c_join (fun (_ : Unit) => [_, _, _, _, _]) ()
      · -- the lookups
        c_steps
        c_fn_name []
        c_steps
        c_call [] (⟨pb, po, b, od, L⟩ : LsG) (fun _ hl => ⟨⟨_, _, rfl, by dsimp only; omega, by c_arg_norm; omega⟩, hl⟩)
          (fun _ hs => ⟨I.mono hctx hs, (harr.shrink_lo (by omega)).mono hs⟩)
        c_open ⟨⟨r1, rfl⟩, hl⟩
        c_steps
        · -- found: `return 1`
          c_steps
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        c_steps
        c_fn_name []
        c_steps
        c_call [] (⟨b, od, (o + sn - od).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hs => htail.mono hs)
        c_open ⟨⟨r2, rfl⟩, hl⟩
        c_steps
        · -- not ASCII: convert and look the conversion up
          c_steps
          c_fn_name []
          c_steps
          c_call0 () (fun _ hl => ⟨rfl, hl⟩)
          c_open ⟨rfl, hl⟩
          c_steps
          c_fn_name []
          c_steps
          c_call_lend [0] (⟨b, od, (o + sn - od).toNat, _, _, none⟩ : ToAsciiG)
            (fun _ hl => ⟨⟨_, rfl⟩, by dsimp only; decide, hl⟩)
            (fun _ hl2 hs => ⟨htail.mono hs,
              noGlobalAt_of_sepList hl2
                (by repeat (first | exact True.intro |
                      (refine ⟨?_, ?_⟩; first | (apply slot_nonGlobal; decide) | (apply arr_nonGlobal; decide))))
                hNG⟩)
          obtain ⟨_, ⟨r3, rfl, hcase⟩, hre⟩ := hS.head_elim
          rcases hcase with ⟨rfl, hb, cap, vals, pn, hpn, ⟨hz, hnz⟩, hl⟩ | ⟨hne, sv', hl⟩
          · -- converted: `punycode` points to a heap string
            replace hS := St.flat_head (hre _ hl)
            clear hre hl
            simp only [List.cons_append, List.nil_append] at hS
            c_steps
            c_fn_name []
            c_steps
            c_call_lend_arr (⟨hb, 0, pn⟩ : StrG) ⟨rfl, rfl⟩
              (fun h2 F' hl2 hsub _ => (arr_cstr hl2 (i := 1) rfl ⟨rfl, rfl⟩ hpn hz hnz hsub).fstr)
            c_open ⟨⟨r4, rfl, hr4⟩, hl⟩
            c_to_if
            rw [u64_arg'] at hS
            have hinit : ∀ j, j < pn + 1 → ∃ x, vals j = some x := by
              intro j hj
              by_cases hjn : j = pn
              · subst hjn
                obtain ⟨x, hx, _⟩ := hz
                exact ⟨_, hx⟩
              · obtain ⟨x, hx, _⟩ := hnz j (by omega)
                exact ⟨_, hx⟩
            c_join (fun (a : IpsL pn) =>
              [slot _ _ _ _ (some (.int .u64 a.dl)), _, _, _, _, _, _, _, _]) ⟨r4, by omega⟩
            · -- the conversion is lent to `lookup_suffix`, then freed
              obtain ⟨pl, hpl⟩ := a
              dsimp only at hS
              c_steps
              c_fn_name []
              c_steps
              c_call_lend_arr (⟨pb, po, hb, 0, (0 : Int).toNat + pn + 1⟩ : LsG)
                ⟨⟨_, _, rfl, Int.le_refl 0, by c_arg_norm; omega⟩, rfl⟩
                (fun h2 F' hl2 hsub hF => ⟨I.mono hctx hF,
                  FSlice.of_fstr (arr_cstr hl2 (i := 2) rfl ⟨rfl, rfl⟩ hpn hz hnz hsub).fstr⟩)
              c_open ⟨⟨r5, rfl⟩, hl⟩
              c_steps
              c_fn_name []
              c_steps
              c_call [2] () (fun _ hh =>
                let ⟨sz, hb'⟩ := arr_heapBlock (sep_emp_right.mp hh)
                .inr ⟨_, sz, rfl, hb'⟩)
              replace hS := hS.drop_emp (fun _ hh => hh)
              c_steps
              c_fn_name []
              c_steps
              c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
              c_open hl
              c_steps
              c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            · -- a trailing dot of the conversion
              c_steps
              · c_arr_read_from hinit
                obtain ⟨bv, rfl⟩ := hcan.int_cases
                c_steps
                · c_steps
                  c_joined ⟨_, by rw [toNat_dec64 r4 (by omega)]; omega⟩
                · c_steps
                  c_joined ⟨r4, by omega⟩
              · c_steps
                c_joined ⟨r4, by omega⟩
          · -- not converted
            replace hS := St.flat_head (hre _ hl)
            clear hre hl
            simp only [List.cons_append, List.nil_append] at hS
            c_steps
            · exact absurd (BitVec.eq_of_toInt_eq (hc.trans (by decide))) hne
            c_steps
            c_fn_name []
            c_steps
            c_call [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
            c_open hl
            c_steps
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · -- ASCII: `return rc`
          c_steps
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · -- `memchr`: a domain without a dot is a public suffix unless the type says otherwise
        c_steps
        c_fn_name []
        c_steps
        c_call [] (⟨b, od, L, BitVec.ofInt 64 (dl.toNat : Int)⟩ : MemchrG)
          (fun _ hl => ⟨⟨_, rfl, by dsimp only; omega, by dsimp only; rw [u64_arg']; omega⟩, hl⟩)
          (fun _ hs => (harr.shrink_lo (by omega)).mono hs)
        c_open ⟨hrv, hl⟩
        rw [u64_arg'] at hrv
        rcases hrv with rfl | ⟨j, rfl, hj⟩
        · c_steps
          · c_steps
            c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
          · c_steps
            c_joined ()
        · c_steps
          c_joined ()
    · -- the trailing dot
      c_steps
      · c_steps
        c_joined ⟨_, by rw [toNat_dec64 r (by omega)]; omega⟩
      all_goals
        c_steps
        c_joined ⟨r, by omega⟩
  · -- the leading dot
    c_steps
    · c_steps
      have hne : o ≠ o + sn := fun h => char_ne_zero hc (by decide) (hx0.mpr h)
      c_joined ⟨o + 1, by omega⟩
    · c_steps
      c_joined ⟨o, by omega⟩

end

end Libpsl.PslSafety
