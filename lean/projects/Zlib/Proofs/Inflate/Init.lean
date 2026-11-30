import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateInit_` (`Zlib.Proofs.Inflate.Init`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateInit_`: a tail call of `inflateInit2_` with `windowBits = 15`; the version
string of the caller's frame is passed on. -/
#[proved]
theorem inflateInit_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateInit_" inflateTU_fn_inflateInit_
      (inflateInitSpec prog.tags) := by
  have hproto := hL.init2_proto
  have henum := hL.fn_enum "inflateInit2_" (by simp)
  have hunbound := hL.fn_unbound "inflateInit_" "inflateInit2_" (by simp)
  c_intro
  obtain ⟨b, kd, vals, vb, vo, vsn⟩ := g
  obtain ⟨ss, vv, rfl, hvv, hza, hzf, hopq, halloc, hfree, hheap⟩ := hpre
  dsimp only at hvv hza hzf hopq halloc hfree hheap
  refine body_enter (atoms0 := [sobj prog.tags kd b zstreamL vals])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  rcases hvv with rfl | rfl
  all_goals
    c_steps
    c_fn_name []
    c_steps
    c_call [3] (⟨b, kd, vals, vb, vo, vsn⟩ : InitG)
      (fun _ hh => ⟨_, _, _, rfl, by first | exact .inl rfl | exact .inr rfl, hza, hzf, hopq,
        halloc, hfree, hh⟩)
      (fun F' hs a b' c hargs => by
        first
          | exact (hro _ _ rfl).mono hs
          | (simp at hargs))
    obtain ⟨_, hpost, hre⟩ := hS.head_elim
    obtain ⟨⟨r, rfl⟩, hcase⟩ := hpost
    rcases hcase with ⟨hne, vals', hl, hst⟩ | ⟨heq, sb, vals', svals', wv', hl, hrest⟩
    · replace hS := St.flat_head (hre _ hl)
      clear hre hl
      simp only [List.cons_append, List.nil_append] at hS
      c_steps
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inl ⟨fun h => hne (by
        have h2 := Val.int_inj' h
        simp only [BitVec.ofInt_toInt] at h2
        rw [h2]), _, hl, hst⟩⟩)
    · replace hS := St.flat_head (hre _ hl)
      clear hre hl
      simp only [List.cons_append, List.nil_append] at hS
      have hr0 : r = 0 := Val.int_inj' heq
      subst hr0
      c_steps
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inr ⟨rfl, sb, vals', svals', wv', hl, hrest⟩⟩)

end

end Zlib.InflateSafety
