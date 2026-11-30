import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateGetHeader` (`Zlib.Proofs.Inflate.GetHeader`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateGetHeader`: after the stream check and the test of `wrap`, stores the header
pointer in the state and writes `head->done`: members of three objects. -/
#[proved]
theorem inflateGetHeader_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateGetHeader" inflateTU_fn_inflateGetHeader
      (inflateGetHeaderSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateGetHeader" "inflateStateCheck" (by simp)
  have hgz := hL.gz_header
  c_intro
  obtain ⟨⟨b, sb, kd, vals, svals⟩, hb, hkd, hvals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, ⟨w, hw⟩, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hw hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals,
      sobj prog.tags hkd hb gzHeaderL hvals])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  inflate_check
  rcases hres with rfl | ⟨rfl, _⟩
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, hl, by c_stays, by c_stays,
      fun _ _ => rfl, fun _ _ => rfl, fun h => absurd h (by decide)⟩)
  · c_run
    · -- not a gzip stream
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, hl, by c_stays, by c_stays,
        fun _ _ => rfl, fun _ _ => rfl, fun h => absurd h (by decide)⟩)
    · exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, hl, by c_stays, by c_stays,
        fun f h1 => by simp [setFld, h1], fun f h1 => by simp [setFld, h1], fun _ => ⟨rfl, rfl⟩⟩)

end

end Zlib.InflateSafety
