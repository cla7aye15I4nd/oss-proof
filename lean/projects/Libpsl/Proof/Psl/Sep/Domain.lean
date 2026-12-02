import Libpsl.Proof.Psl.Sep.Specs

/-!
# `psl.c` (`Libpsl.PslSafety`)

The second source file of libpsl, in its automatic translation `Libpsl.Code.src.Psl`
(byte-identical object code, see `make translate-report`). This file has the specs of the
functions verified so far, the spec table, and the bodies of `psl_unregistrable_domain`
and `psl_registrable_domain`, which `patches/libpsl-strict.patch` changed so that the
backwards label scan no longer steps a pointer below the start of the string. The other
bodies are in `Libpsl.Proofs.Psl.Ascii`, `Libpsl.Proofs.Psl.Ipv6` and `Libpsl.Proofs.Psl.Utf8`, and the
theorem about the file is in `Libpsl.Proofs.Psl.Table`.

The domain is a NUL-terminated string in the caller's frame (`C99.Logic.CStr`); it is
only read, and the result points into it.
-/

namespace Libpsl.PslSafety

open Machine C99 C99.Sem C99.Logic C99.Proof Libpsl.Psl
open scoped SepLogic.Stepper

section
variable {prog : Prog} {ext : ExtHandler} {G : PMem} {I : CtxInv} {eBlk? : Option BlockId}

/-! ## Function bodies -/

set_option maxHeartbeats 1000000 in
theorem psl_unregistrable_domain_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_unregistrable_domain"
      pslTU_fn_psl_unregistrable_domain (unregistrableDomainSpec I eBlk? prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_strchr
  have hp3 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "strchr" (by simp [callees])
  have he3 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_unregistrable_domain" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_unregistrable_domain" "strchr" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_unregistrable_domain" "is_public_suffix" (by simp [callers])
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
      c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
  · rcases hdv with rfl | rfl
    · -- `domain == NULL`
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
    · obtain ⟨hctx, hstr, hNG⟩ :
        I.ok pb po F ∧ PslCStr prog.tags F b (.int .i8) o sn ∧ NoGlobalAt eBlk? F := hro (by simp) (by simp)
      have ho := hstr.nonneg
      obtain ⟨L, hLen, harr⟩ := hstr.farr
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_to_loop
      c_join (fun (a : DomV o sn) =>
        [slot _ _ _ _ a.vp, slot _ _ _ _ (some (.int .i32 a.nl)),
         slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _])
        ⟨o, none, _, by omega⟩
      · -- after the scan: the second loop
        obtain ⟨od, vp, nl, hod0, hod1⟩ := a
        dsimp only at hS
        c_steps
        c_loop (fun (a : DomV o sn) =>
          [slot _ _ _ _ a.vp, slot _ _ _ _ (some (.int .i32 a.nl)),
           slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _])
          ⟨od, vp, nl, hod0, hod1⟩
        obtain ⟨od, vp, nl, hod0, hod1⟩ := a
        dsimp only at hS
        c_step_core
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨pb, po, b, od, (o + sn - od).toNat⟩ : PslG) (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
          (fun _ hl2 hs => ⟨I.mono hctx hs,
            (hstr.tail (o' := od) (n' := (o + sn - od).toNat) (by omega) (by omega)).mono hs,
            noGlobalAt_of_sepList hl2 (by c_nonglob) hNG⟩)
        c_open ⟨⟨r, rfl⟩, hl⟩
        c_steps
        · -- not a public suffix: move to the next label
          c_fn_name []
          c_steps
          c_call [] (⟨b, od, (o + sn - od).toNat, 46⟩ : StrChrG) (fun _ hl => ⟨rfl, hl⟩)
            (fun _ hs =>
              (hstr.fstr.tail (o' := od) (n' := (o + sn - od).toNat) (by omega) (by omega)).mono hs)
          c_open ⟨hrv, hl⟩
          rcases hrv with rfl | ⟨j, rfl, hj, hj'⟩
          · -- no dot left: `domain` is null, `break`, and null is returned
            c_steps
            c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
          · -- `domain++` stays inside the string: the dot is not its terminator
            have hjn := hj' (by decide)
            clear hj'
            c_steps
            c_continue ⟨od + j + 1, vp, nl, by omega⟩
        · -- a public suffix: leave the loop and return `domain`
          have hret : ∃ j : Nat, Val.ptr b (Int64.ofInt od) = .ptr b (Int64.ofInt (o + j)) ∧ j ≤ sn :=
            ⟨(od - o).toNat, by rw [show o + ((od - o).toNat : Int) = od by omega], by omega⟩
          c_steps
          c_exit (fun _ hl => ⟨.inr hret, hl⟩)
      · -- the scan
        c_steps
        c_fn_name []
        c_steps
        c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.fstr.mono hs)
        c_open ⟨⟨r, rfl, hr⟩, hl⟩
        c_steps
        c_loop (fun (a : ScanV o sn) =>
          [slot _ _ _ _ (some (.ptr b (Int64.ofInt a.op))), slot _ _ _ _ (some (.int .i32 a.nl)), _, _])
          ⟨o + r.toNat, _, by omega, by decide⟩
        obtain ⟨op, nl, ⟨hop0, hop1⟩, hnl0, hnl1⟩ := a
        dsimp only at hS
        c_step_core
        c_steps
        · -- the ninth dot: `domain = p; break`
          c_joined ⟨op, _, _, by omega⟩
        · -- a dot, at most eight so far: `p--`
          c_steps
          refine ih ⟨op + -1, BitVec.ofInt 32 (nl.toInt + 1), ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
          · omega
          · rw [bmod32_of_range (by omega) (by omega)] at hc
            rw [ofInt32_toInt_of_range (by omega)]
            omega
        · -- not a dot: `p--`
          c_steps
          c_continue ⟨op + -1, nl, by omega, ⟨hnl0, hnl1⟩⟩
        · -- `p == domain`: the scan is over
          c_joined ⟨o, _, _, by omega⟩

set_option maxHeartbeats 1000000 in
theorem psl_registrable_domain_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog strictC17 ext G (Γ I eBlk? prog.tags) n) :
    BodyValid prog strictC17 ext G n "psl_registrable_domain"
      pslTU_fn_psl_registrable_domain (registrableDomainSpec I eBlk? prog.tags) := by
  have hp1 := hL.proto_strlen
  have hp2 := hL.proto_strchr
  have hp3 := hL.proto_is_public_suffix
  have he1 := hL.no_enum "strlen" (by simp [callees])
  have he2 := hL.no_enum "strchr" (by simp [callees])
  have he3 := hL.no_enum "is_public_suffix" (by simp [callees])
  have hu1 := hL.unbound "psl_registrable_domain" "strlen" (by simp [callers]) (by simp [callees])
  have hu2 := hL.unbound "psl_registrable_domain" "strchr" (by simp [callers]) (by simp [callees])
  have hu3 := hL.unbound "psl_registrable_domain" "is_public_suffix" (by simp [callers])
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
      c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
  · rcases hdv with rfl | rfl
    · -- `domain == NULL`
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
    · obtain ⟨hctx, hstr, hNG⟩ :
        I.ok pb po F ∧ PslCStr prog.tags F b (.int .i8) o sn ∧ NoGlobalAt eBlk? F := hro (by simp) (by simp)
      have ho := hstr.nonneg
      obtain ⟨L, hLen, harr⟩ := hstr.farr
      refine body_enter (atoms0 := []) rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hl ?_
      intro m1 hS
      c_steps
      · -- `*domain == '.'`
        c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
      c_to_loop
      c_join (fun (a : RegV b o sn) =>
        [slot _ _ _ _ (some (.int .i32 a.nl)), slot _ _ _ _ (some a.rd), slot _ _ _ _ a.vp,
         slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _])
        ⟨o, none, _, .null, by omega, .inl rfl⟩
      · -- after the scan: the second loop
        obtain ⟨od, vp, nl, rd, ⟨hod0, hod1⟩, hrd⟩ := a
        dsimp only at hS
        c_steps
        c_loop (fun (a : RegV b o sn) =>
          [slot _ _ _ _ (some (.int .i32 a.nl)), slot _ _ _ _ (some a.rd), slot _ _ _ _ a.vp,
           slot _ _ _ _ (some (.ptr b (Int64.ofInt a.od))), _])
          ⟨od, vp, nl, rd, ⟨hod0, hod1⟩, hrd⟩
        obtain ⟨od, vp, nl, rd, ⟨hod0, hod1⟩, hrd⟩ := a
        dsimp only at hS
        c_step_core
        c_steps
        c_fn_name []
        c_steps
        c_call_lend [] (⟨pb, po, b, od, (o + sn - od).toNat⟩ : PslG) (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
          (fun _ hl2 hs => ⟨I.mono hctx hs,
            (hstr.tail (o' := od) (n' := (o + sn - od).toNat) (by omega) (by omega)).mono hs,
            noGlobalAt_of_sepList hl2 (by c_nonglob) hNG⟩)
        c_open ⟨⟨r, rfl⟩, hl⟩
        c_steps
        · -- not a public suffix: move to the next label
          c_fn_name []
          c_steps
          c_call [] (⟨b, od, (o + sn - od).toNat, 46⟩ : StrChrG) (fun _ hl => ⟨rfl, hl⟩)
            (fun _ hs =>
              (hstr.fstr.tail (o' := od) (n' := (o + sn - od).toNat) (by omega) (by omega)).mono hs)
          c_open ⟨hrv, hl⟩
          rcases hrv with rfl | ⟨j, rfl, hj, hj'⟩
          · -- no dot left: `break`, and `regdom` is returned
            rcases hrd with rfl | ⟨i, rfl, hi⟩
            · c_steps
              c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
            · c_steps
              c_exit (fun _ hl => ⟨.inr ⟨i, rfl, hi⟩, hl⟩)
          · -- `domain = p + 1` stays inside the string: the dot is not its terminator
            have hjn := hj' (by decide)
            clear hj'
            c_steps
            c_continue ⟨od + j + 1, _, nl, .ptr b (Int64.ofInt od), by omega,
              .inr ⟨(od - o).toNat, by rw [show o + ((od - o).toNat : Int) = od by omega], by omega⟩⟩
        · -- a public suffix: leave the loop and return `regdom`
          rcases hrd with rfl | ⟨i, rfl, hi⟩
          · c_steps
            c_exit (fun _ hl => ⟨.inl rfl, hl⟩)
          · c_steps
            c_exit (fun _ hl => ⟨.inr ⟨i, rfl, hi⟩, hl⟩)
      · -- the scan
        c_steps
        c_fn_name []
        c_steps
        c_call [] (⟨b, o, sn⟩ : StrG) (fun _ hl => ⟨rfl, hl⟩) (fun _ hs => hstr.fstr.mono hs)
        c_open ⟨⟨r, rfl, hr⟩, hl⟩
        c_steps
        c_loop (fun (a : ScanV o sn) =>
          [slot _ _ _ _ (some (.int .i32 a.nl)), _, slot _ _ _ _ (some (.ptr b (Int64.ofInt a.op))), _, _])
          ⟨o + r.toNat, _, by omega, by decide⟩
        obtain ⟨op, nl, ⟨hop0, hop1⟩, hnl0, hnl1⟩ := a
        dsimp only at hS
        c_step_core
        c_steps
        · -- the ninth dot: `domain = p; break`
          c_joined ⟨op, _, _, .null, by omega, .inl rfl⟩
        · -- a dot, at most eight so far: `p--`
          c_steps
          refine ih ⟨op + -1, BitVec.ofInt 32 (nl.toInt + 1), ?_, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
          · omega
          · rw [bmod32_of_range (by omega) (by omega)] at hc
            rw [ofInt32_toInt_of_range (by omega)]
            omega
        · -- not a dot: `p--`
          c_steps
          c_continue ⟨op + -1, nl, by omega, ⟨hnl0, hnl1⟩⟩
        · -- `p == domain`: the scan is over
          c_joined ⟨o, _, _, .null, by omega, .inl rfl⟩

end

end Libpsl.PslSafety
