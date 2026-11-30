import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateCodesUsed` (`Zlib.Proofs.Inflate.CodesUsed`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateCodesUsed`: after the stream check, the difference `state->next -
state->codes` of a pointer into the array member `codes` of the state object, kept in
its member `next`, and the address of that array: both lie in the object, 4·k bytes
apart, by `StateInv`. -/
#[proved]
theorem inflateCodesUsed_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateCodesUsed" inflateTU_fn_inflateCodesUsed
      (inflateCodesUsedSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateCodesUsed" "inflateStateCheck" (by simp)
  have hcs := hL.code_size
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hinv, hheap⟩ := hpre
  obtain ⟨k, hk1732, hnext⟩ := hinv.next
  dsimp only at hst hza hzf hsp hmd hnext hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  inflate_check
  rcases hres with rfl | ⟨rfl, _⟩
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end

end Zlib.InflateSafety
