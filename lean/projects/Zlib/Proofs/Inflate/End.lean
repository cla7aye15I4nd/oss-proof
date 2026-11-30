import C99.Logic.Unit
import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateEnd` (`Zlib.Proofs.Inflate.End`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

/-- Contracts used by the stream check and the deallocator callback. -/
def inflateEndImports (tags : TypeEnv) : List (String × FnSpec) :=
  [("inflateStateCheck", inflateStateCheckSpec tags), ("zcfree", ZutilSafety.zcfreeSpec)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateEnd`: after the stream check, frees the window (if any) and the state through
the function pointer `strm->zfree`, and clears `strm->state`. -/
#[proved]
theorem inflateEnd_body_of_imports (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (SpecTable.ofList (inflateEndImports prog.tags)) n) :
    BodyValid prog cfg ext G n "inflateEnd" inflateTU_fn_inflateEnd
      (inflateEndSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateEnd" "inflateStateCheck" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hfree, ⟨op, hopq⟩, wv, hwv, hheap⟩ :=
    hpre
  dsimp only at hst hza hzf hsp hmd hfree hopq hwv hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals,
      ownedOrNull wv])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  -- the pointers the calls pass are pointer values
  have hop : Canon .ptr op := (hS.sobj_in (i := 1) rfl).canon (o := 80) rfl hopq rfl
  have hwc : Canon .ptr wv := (hS.sobj_in (i := 2) rfl).canon (o := 88) rfl hwv rfl
  c_steps
  c_fn_name []
  c_steps
  c_call_lend [] (⟨b, sb, za, zf, .ptr sb 0, sp, md⟩ : StreamG) (fun _ hh => ⟨⟨_, rfl⟩, hh⟩)
    (fun _ hl _ => ⟨_, rfl, Or.inr ⟨rfl,
      FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hst, hza, hzf, trivial⟩),
      Or.inr ⟨rfl, FObj.of_rec (FObj.of_owned hl (by c_nth) _) (by exact ⟨hsp, hmd, trivial⟩)⟩⟩⟩)
  obtain ⟨_, ⟨rfl, hres⟩, hre⟩ := hS.head_elim
  replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
  rcases hres with rfl | ⟨rfl, _, harg, hvalid⟩
  · -- the check failed: nothing was touched
    c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inl ⟨_, hwv, hl⟩⟩)
  · -- the deallocator is a function, and it is `zcfree`
    obtain ⟨_, _, ⟨s2, hs2⟩, _⟩ := hvalid
    dsimp only at hs2
    subst hs2
    have hz := hfree s2 hzf
    subst hz
    rcases hwc.ptr_cases with rfl | ⟨wb, wo, rfl⟩
    · -- no window: one call, which frees the state object as a heap block
      c_steps
      c_call [3] () (fun _ hh =>
        let ⟨sz, hb⟩ := sobj_heapBlock (sep_emp_right.mp hh)
        ⟨_, _, rfl, Or.inr ⟨_, sz, rfl, hb⟩⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      replace hS := hS.drop_at (i := 1) rfl (fun _ hh => ownedOrNull_null hh)
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inr ⟨_, hl, by c_fld⟩⟩)
    · -- a window: it is freed first
      c_steps
      c_call [4] () (fun _ hh => ⟨_, _, rfl, sep_emp_right.mp hh⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      c_call [3] () (fun _ hh =>
        let ⟨sz, hb⟩ := sobj_heapBlock (sep_emp_right.mp hh)
        ⟨_, _, rfl, Or.inr ⟨_, sz, rfl, hb⟩⟩)
      replace hS := hS.drop_emp (fun _ hh => hh)
      c_steps
      exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inr ⟨_, hl, by c_fld⟩⟩)

theorem inflateEnd_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateEnd" inflateTU_fn_inflateEnd (inflateEndSpec prog.tags) :=
  inflateEnd_body_of_imports hL n (by c_imports [hΓ])

end

end Zlib.InflateSafety
