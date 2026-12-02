import Libpsl.Proof.Psl.Sep.Specs

/-!
# `psl.c`: `psl_is_cookie_domain_acceptable` (`Libpsl.Proofs.Psl.Cookie`)

The cookie check: skip the leading dots of the cookie domain, compare it with the host
name, and when it is a proper suffix of the host name that starts after a dot, ask
`psl_unregistrable_domain` whether that suffix is longer than the public suffix.

Both strings are strings of the caller's frame and are only read. The pointer
`p = hostname + hostname_length - cookie_domain_length` lies inside the host name because
the cookie domain is the shorter of the two, and `p[-1]` because it is strictly shorter.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

/-- Where `cookie_domain` points while the leading dots are skipped: inside its string. -/
structure CkV (o : Int) (sn : Nat) where
  q : Int
  hq : o ≤ q ∧ q ≤ o + sn

/-- A character that compares equal to a non-zero constant is not the terminator. -/
theorem ck_char_ne_zero {x : BitVec 8} {c : Int} (hc : x.toInt.bmod 4294967296 = c) (hne : c ≠ 0) :
    x.toNat ≠ 0 := by
  have h1 := toInt_range8 x
  rw [bmod_4294967296] at hc
  intro h
  have h2 := (toInt_eq_zero_iff8 x).mpr h
  omega

set_option hygiene false in
/-- A call with a null argument: `return 0` at once. -/
local macro "cookie_null" : tactic =>
  `(tactic| (
    refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
    intro m1 hS
    c_steps
    c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)))

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

set_option maxHeartbeats 4000000 in
theorem psl_is_cookie_domain_acceptable_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_is_cookie_domain_acceptable"
      pslTU_fn_psl_is_cookie_domain_acceptable (cookieSpec I eBlk? prog.tags) := by
  have hp1 := hL.proto_strcmp
  have hp2 := hL.proto_isip
  have hp3 := hL.proto_strlen
  have hp4 := hL.proto_psl_unregistrable_domain
  have he1 := hL.no_enum "strcmp" (by simp [callees])
  have he2 := hL.no_enum "isip" (by simp [callees])
  have he3 := hL.no_enum "strlen" (by simp [callees])
  have he4 := hL.no_enum "psl_unregistrable_domain" (by simp [callees])
  have hu1 := hL.unbound "psl_is_cookie_domain_acceptable" "strcmp" (by simp [callers])
    (by simp [callees])
  have hu2 := hL.unbound "psl_is_cookie_domain_acceptable" "isip" (by simp [callers])
    (by simp [callees])
  have hu3 := hL.unbound "psl_is_cookie_domain_acceptable" "strlen" (by simp [callers])
    (by simp [callees])
  have hu4 := hL.unbound "psl_is_cookie_domain_acceptable" "psl_unregistrable_domain"
    (by simp [callers]) (by simp [callees])
  c_intro
  obtain ⟨pb, po, bh, oh, nh, bc, oc, nc⟩ := g
  obtain ⟨⟨pv, hv, cv, rfl, hpv, hhv, hcv⟩, hl⟩ := hpre
  dsimp only at hpv hhv hcv
  rcases hpv with rfl | rfl <;> rcases hhv with rfl | rfl <;> rcases hcv with rfl | rfl
  · cookie_null
  · cookie_null
  · cookie_null
  · cookie_null
  · cookie_null
  · cookie_null
  · cookie_null
  obtain ⟨hctx, hsh, hsc, hNG⟩ : I.ok pb po F ∧ PslCStr prog.tags F bh (.int .i8) oh nh ∧
      PslCStr prog.tags F bc (.int .i8) oc nc ∧ NoGlobalAt eBlk? F := hro (by simp) (by simp) (by simp)
  have hoh := hsh.nonneg
  have hoc := hsc.nonneg
  have hbh := hsh.fstr.bound
  have hbc := hsc.fstr.bound
  obtain ⟨Lh, hLh, harrh⟩ := hsh.farr
  obtain ⟨Lc, hLc, harrc⟩ := hsc.farr
  refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : CkV oc nc) =>
    [_, _, _, slot _ _ _ _ (some (.ptr bc (Int64.ofInt a.q))), _, _]) ⟨oc, by omega, by omega⟩
  obtain ⟨q, hq0, hq1⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · -- a leading dot
    have hne : q ≠ oc + nc := fun h => ck_char_ne_zero hc (by decide) (hx0.mpr h)
    c_continue ⟨q + 1, by omega, by omega⟩
  · -- the cookie domain without its leading dots
    have htc : PslCStr prog.tags F bc (.int .i8) q (oc + nc - q).toNat :=
      hsc.tail (by omega) (by omega)
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bh, oh, nh, bc, q, (oc + nc - q).toNat⟩ : StrCmpG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hs => ⟨hsh.fstr.mono hs, htc.fstr.mono hs⟩)
    c_open ⟨⟨r1, rfl⟩, hl⟩
    c_steps
    · -- the two are equal
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bh, oh, nh⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hsh.mono hs)
    c_open ⟨⟨r2, rfl⟩, hl⟩
    c_steps
    · -- an IP address
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bc, q, (oc + nc - q).toNat⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hs => htc.fstr.mono hs)
    c_open ⟨⟨lc, rfl, hlc⟩, hl⟩
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bh, oh, nh⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hsh.fstr.mono hs)
    c_open ⟨⟨lh, rfl, hlh⟩, hl⟩
    c_steps
    · -- the cookie domain is not shorter than the host name
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    simp only [u64_arg'] at hS
    have hlt : lc.toNat < lh.toNat := hc
    clear hc
    -- `p = hostname + hostname_length - cookie_domain_length`, inside the host name: the
    -- executor's rule for pointer minus integer (`SafeN.bptr_sub`)
    c_steps
    c_fn_name []
    c_steps
    c_call [] (⟨bh, oh + ↑lh.toNat - ↑lc.toNat, lc.toNat, bc, q, (oc + nc - q).toNat⟩ : StrCmpG)
      (fun _ hl => ⟨rfl, hl⟩)
      (fun _ hs => ⟨(hsh.fstr.tail (o' := oh + ↑lh.toNat - ↑lc.toNat) (n' := lc.toNat)
        (by omega) (by omega)).mono hs, htc.fstr.mono hs⟩)
    c_open ⟨⟨r3, rfl⟩, hl⟩
    c_steps
    · -- a suffix of the host name after a dot: compare with the public suffix
      c_fn_name []
      c_steps
      c_call_lend [] (⟨pb, po, bh, oh, nh⟩ : PslG) (fun _ hl => ⟨⟨_, _, rfl, .inr rfl, .inr rfl⟩, hl⟩)
        (fun _ hl2 hs _ _ => ⟨I.mono hctx hs, hsh.mono hs, noGlobalAt_of_sepList hl2 (by c_nonglob) hNG⟩)
      c_open ⟨hrv, hl⟩
      rcases hrv with rfl | ⟨j, rfl, hj⟩
      · c_steps
        c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
      · c_steps
        c_fn_name []
        c_steps
        c_call [] (⟨bh, oh + ↑j, nh - j⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩)
          (fun _ hs => (hsh.fstr.tail (o' := oh + ↑j) (n' := nh - j) (by omega) (by omega)).mono hs)
        c_open ⟨⟨r5, rfl, hr5⟩, hl⟩
        c_steps
        · c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
        · c_steps
          c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
    · c_steps
      c_exit (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end

end Libpsl.PslSafety
