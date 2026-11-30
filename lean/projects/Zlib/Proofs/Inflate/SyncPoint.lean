import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateSyncPoint` (`Zlib.Proofs.Inflate.SyncPoint`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateSyncPoint`: after the stream check, compares `mode` with the enumeration
constant `STORED` and `bits` with zero. -/
#[proved]
theorem inflateSyncPoint_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateSyncPoint" inflateTU_fn_inflateSyncPoint
      (inflateSyncPointSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateSyncPoint" "inflateStateCheck" (by simp)
  have hSTORED := hL.stored
  have hu1 := hL.fn_unbound "inflateSyncPoint" "STORED" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, ⟨bv, hbits⟩, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hbits hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  inflate_check
  rcases hres with rfl | ⟨rfl, _, harg, hvalid⟩
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)
  · -- the check passed: `mode` is an integer
    obtain ⟨_, _, _, _, _, mv, hmv, _, _⟩ := hvalid
    dsimp only at hmv
    subst hmv
    c_run
    all_goals exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, hl⟩)

end

end Zlib.InflateSafety
