import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateUndermine` (`Zlib.Proofs.Inflate.Undermine`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateUndermine`: after the stream check, sets `sane`. -/
#[proved]
theorem inflateUndermine_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateUndermine" inflateTU_fn_inflateUndermine
      (inflateUndermineSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateUndermine" "inflateStateCheck" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨⟨sv, rfl⟩, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  inflate_check
  rcases hres with rfl | ⟨rfl, _⟩
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl, by c_stays, fun _ _ => rfl⟩)
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, hl, by c_stays,
      fun f h1 => by simp [setFld, h1]⟩)

end

end Zlib.InflateSafety
