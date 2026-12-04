import Libpsl.Proof.Psl.Sep.Specs

/-!
# `psl.c`: `psl_strdup` and `psl_idna_toASCII` (`Libpsl.Proofs.Psl.Idna`)

`psl_strdup` measures its argument, allocates one byte more and copies the string with
`strcpy`: the block `malloc` returns becomes an owned array of `char`
(`heapBlock_arr_bytes`), which `strcpy` fills with a string.

`psl_idna_toASCII` (the variant of a build without a run-time IDNA library) converts into
a local array with `domain_to_punycode`, lends the array to `psl_strdup` as a string, and
stores the copy through `ascii`, a pointer to an object of the caller.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 1000000 in
theorem psl_strdup_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_strdup" pslTU_fn_psl_strdup
      (strdupSpec eBlk? prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_malloc
  have hp3 := hL.proto_strcpy
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "malloc" (by simp [callees])
  have he3 := hL.no_enum "strcpy" (by simp [callees])
  have hu1 := hL.unbound "psl_strdup" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_strdup" "malloc" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_strdup" "strcpy" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨b, o, sn⟩ := g
  obtain ⟨rfl, hl⟩ := hpre
  obtain ⟨hstr, hNG⟩ : PslCStr prog.tags F b (.int .i8) o sn ∧ NoGlobalAt eBlk? F := hro
  have ho := hstr.nonneg
  have hbound := hstr.fstr.bound
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_fn_name []
  c_steps
  c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.fstr.mono hs)
  c_open ⟨⟨r, rfl, hr⟩, hl⟩
  c_steps
  c_call_lend [] () (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    (fun _ hl2 _ => noGlobalAt_of_sepList hl2 (by c_nonglob) hNG)
  obtain ⟨h1, hpost, hre⟩ := hS.head_elim
  rcases hpost with ⟨rfl, rfl⟩ | ⟨hb, n', hargs, rfl, hblk⟩
  · replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
    c_steps
    c_exit (fun _ hl => .inl ⟨rfl, hl⟩)
  · replace hS := hre (arr prog.tags .heap hb (.int .i8) n'.toNat (fun _ => none))
      (heapBlock_arr_bytes ⟨rfl, rfl⟩ (Nat.le_refl _) hblk)
    have hn' : n'.toNat = sn + 1 := by
      dsimp only [IntKind.signed, IntKind.bits, ofIntCast] at hargs
      simp only [Bool.false_eq_true, ↓reduceIte, u64_arg', List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons.injEq, and_true] at hargs
      have h1 : (BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
      cases hargs
      rw [h1]
      show (BitVec.ofInt 64 ((r.toNat : Int) + 1)).toNat = sn + 1
      rw [BitVec.toNat_ofInt]
      simp only [Nat.reducePow]
      omega
    clear hargs hblk hre
    generalize n'.toNat = cap at hS hn'
    subst hn'
    c_steps
    c_fn_name []
    c_steps
    c_call [1] (⟨hb, .heap, sn + 1, fun _ => none, b, o, sn⟩ : StrcpyG)
      (fun _ hl => ⟨⟨rfl, Nat.lt_succ_self sn⟩, hl⟩) (fun _ hs => hstr.fstr.mono hs)
    c_open ⟨vals', ⟨rfl, hstr', _⟩, hl⟩
    c_steps
    c_exit (fun _ hl => .inr ⟨_, _, _, _, ⟨rfl, Nat.lt_succ_self sn, hstr'⟩, hl⟩)

set_option maxHeartbeats 2000000 in
theorem psl_idna_toASCII_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_idna_toASCII" pslTU_fn_psl_idna_toASCII
      (idnaToASCIISpec eBlk? prog.tags) := by
  have hp1 := hL.proto_domain_to_punycode
  have hp2 := hL.proto_psl_strdup
  have he1 := hL.no_enum "domain_to_punycode" (by simp [callees])
  have he2 := hL.no_enum "psl_strdup" (by simp [callees])
  have hu1 := hL.unbound "psl_idna_toASCII" "domain_to_punycode" (by simp [callers])
    (by simp [callees])
  have hu2 := hL.unbound "psl_idna_toASCII" "psl_strdup" (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨b, o, sn, sb, skd, sv⟩ := g
  obtain ⟨⟨iv, rfl⟩, hskd, hl⟩ := hpre
  obtain ⟨hstr, hNG⟩ : PslCStr prog.tags F b (.int .i8) o sn ∧ NoGlobalAt eBlk? F := hro
  refine body_enter (atoms0 := [slot prog.tags skd sb (.ptr (.int .i8)) sv]) rfl rfl
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  have hsz : sizeofTy prog.tags ((CTy.int IntKind.i8).array (some 128)) = 128 := by
    rw [sizeofTy_array, ByteTy.sizeof prog.tags ⟨rfl, rfl⟩]
  simp only [bindingFn?, Option.map_none, Option.getD_none, hsz]
  c_call [0] (⟨b, o, sn, _, .stack, 128, fun _ => none⟩ : PunyG)
    (fun _ hl => ⟨⟨_, rfl, by dsimp only [IntKind.signed, IntKind.bits]; decide, by
      have hb := hstr.fstr.bound
      have ho := hstr.nonneg
      show 128 + sn + 5 < 18446744073709551616
      omega⟩, hl⟩)
    (fun _ hs => hstr.mono hs)
  c_open ⟨r, vals', ⟨rfl, hok⟩, hl⟩
  c_steps
  · -- converted: the local array holds a string, which `psl_strdup` copies
    obtain ⟨n', hn', hz, hnz⟩ := hok (BitVec.eq_of_toInt_eq (hc.trans (by decide)))
    c_steps
    c_fn_name []
    c_steps
    c_call_lend [] (⟨_, 0, n'⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hl2 _ => ⟨⟨(arr_cstr hl2 (i := 0) rfl ⟨rfl, rfl⟩ hn' hz hnz
        (fun _ _ hb => PMem.union_some.mpr (.inl hb))).fstr⟩,
        noGlobalAt_of_sepList hl2 (by c_nonglob) hNG⟩)
    obtain ⟨_, hpost, hre⟩ := hS.head_elim
    rcases hpost with ⟨rfl, hl⟩ | ⟨hb, cap, hvals, pn, ⟨rfl, hpn, hstrv⟩, hl⟩
    · -- no memory: `*ascii` is null and the result is `-1`
      replace hS := St.flat_head (hre _ hl)
      clear hre hl
      simp only [List.nil_append] at hS
      c_steps
      c_exit (fun _ hl => ⟨_, rfl, .inr ⟨by decide, _, hl⟩⟩)
    · -- the copy is stored through `ascii`
      replace hS := St.flat_head (hre _ hl)
      clear hre hl
      simp only [List.cons_append, List.nil_append] at hS
      c_steps
      replace hS : St _ [slot prog.tags skd sb (.ptr (.int .i8)) (some (.ptr hb 0)),
          arr prog.tags .heap hb (.int .i8) cap hvals] F := St.pick_all hS (by c_pick_all)
      c_exit (fun _ hl => ⟨_, rfl, .inl ⟨rfl, hb, cap, hvals, pn, hpn, hstrv, hl⟩⟩)
  · -- not converted
    c_steps
    c_exit (fun _ hl => ⟨_, rfl, .inr ⟨by decide, _, hl⟩⟩)

end

end Libpsl.PslSafety
