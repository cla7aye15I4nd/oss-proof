import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateResetKeep` (`Zlib.Proofs.Inflate.ResetKeep`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateResetKeep`: lends both objects to the stream check, then resets members of
both (chained assignments within one object, the address of the array member `codes`). -/
#[proved]
theorem inflateResetKeep_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateResetKeep" inflateTU_fn_inflateResetKeep
      (inflateResetKeepSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateResetKeep" "inflateStateCheck" (by simp)
  have hHEAD := hL.head
  have hu1 := hL.fn_unbound "inflateResetKeep" "HEAD" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, ⟨w, hw⟩, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hw hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (⟨b, sb, za, zf, .ptr sb 0, sp, md⟩ : StreamG) (fun _ hh => ⟨⟨_, rfl⟩, hh⟩)
    (fun _ hl _ => ⟨_, rfl, Or.inr ⟨rfl,
      FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hst, hza, hzf, trivial⟩),
      Or.inr ⟨rfl, FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hsp, hmd, trivial⟩)⟩⟩⟩)
  obtain ⟨_, ⟨rfl, hres⟩, hre⟩ := hS.head_elim
  replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
  rcases hres with rfl | ⟨rfl, _⟩ <;> c_run
  -- the check failed: nothing was touched
  · exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, hl,
      ⟨by c_fld, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩⟩, rfl, rfl, rfl,
      by c_stays, by c_stays, fun h => h, fun h => absurd h (by decide), rfl⟩)
  -- reset: `bits` is zero and `next` is the start of `codes`
  all_goals
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, hl,
      ⟨by c_fld, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩⟩, rfl, rfl, rfl,
      by c_stays, by c_stays, fun _ => ⟨⟨0, rfl, by decide⟩, ⟨0, by decide, rfl⟩⟩,
      fun _ => ⟨⟨0, rfl, by decide⟩, ⟨0, by decide, rfl⟩⟩, rfl⟩)

end

end Zlib.InflateSafety
