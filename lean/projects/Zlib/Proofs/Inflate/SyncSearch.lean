import Zlib.Code.Inflate

/-!
# `inflate.c`: `syncsearch` (`Zlib.Proofs.Inflate.SyncSearch`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- `syncsearch`: reads and writes `state->have` through the pointer `have` (a pointer to
a member of an owned object), and walks `buf` with an index that the loop keeps at most
`len`. -/
#[proved]
theorem syncsearch_body (hL : Linked prog) (n : Nat) :
    BodyValid prog cfg ext G n "syncsearch" inflateTU_fn_syncsearch (syncsearchSpec prog.tags) := by
  have his := hL.inflate_state
  c_intro
  obtain ⟨sb, svals, bb, bo, blen⟩ := g
  obtain ⟨bufv, len, hv, rfl, hbuf, hhave, hheap⟩ := hpre
  dsimp only at hbuf hhave hheap
  refine body_enter (atoms0 := [sobj prog.tags .heap sb inflateStateL svals])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  c_steps
  c_loop (fun (a : SyncV len) =>
      [slot _ _ _ _ (some (.int .u32 a.nx)), slot _ _ _ _ (some (.int .u32 a.g)), _, _, _, _])
    ⟨_, _, by simp⟩
  obtain ⟨nx, g, hnx⟩ := a
  dsimp only at hS
  c_step_core
  c_steps
  · -- the body: `next < len`, so `buf` is the buffer and `buf[next]` is one of its bytes
    obtain ⟨rfl, hbo, hbl⟩ := hbuf (by omega)
    have harr : FArr prog.tags F bb (.int .u8) blen := hro _ _ rfl
    c_run
    all_goals
      -- back at the head: `next + 1 ≤ len`
      refine ih ⟨_, _, ?_⟩ _ _ (St.pick_all hS (by c_pick_all))
      rw [toNat_add_one32 _ (by omega)]
      omega
  -- the loop is left: `*have = got; return next;`
  all_goals
    c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl, fun a b' l hargs => by
        cases hargs
        simp only [BitVec.toNat_ofInt, Nat.reducePow]
        omega⟩, _, hl, by c_stays, ⟨_, rfl⟩, fun f h1 => by simp [setFld, h1]⟩)

end

end Zlib.InflateSafety
