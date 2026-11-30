import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateReset` (`Zlib.Proofs.Inflate.Reset`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option hygiene false in
/-- The end of `inflateReset` on every path: `return inflateResetKeep(strm);`, handing over
the stream (atom `i`) and the state (atom `j`) and taking both back; `w` is the window
pointer at that point. -/
local macro "reset_tail" i:num j:num w:term:max : tactic =>
  `(tactic| (
    c_fn_name []
    c_steps
    c_call [$i, $j] (⟨b, sb, kd, _, _⟩ : OwnG) (fun _ hh =>
      ⟨rfl, ⟨by c_fld, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩⟩, ⟨_, by c_fld⟩, hh⟩)
    obtain ⟨_, ⟨⟨r, rfl⟩, vals', svals', hl, hck, hzf', hop', hwin', hst1, hst2, hinv, hinv0, hza'⟩,
      hre⟩ := hS.head_elim
    replace hS := St.flat_head (hre _ hl)
    clear hre hl
    simp only [List.cons_append, List.nil_append] at hS
    c_steps
    have hw2 : svals' "window" = some $w := hwin'.trans (by c_fld)
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, vals', svals', _, hl, hck, hw2, hzf', hop',
      by c_stays, by c_stays, fun h => hinv (h.of_eq (by rfl) (by rfl)),
      fun h => hinv0 (by simpa only [BitVec.ofInt_toInt] using h), hza',
      by first | exact .inl rfl | exact .inr hwv⟩)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateReset`: after the stream check, frees the window if the window size changes
(through `strm->zfree`), resets four members and tail-calls `inflateResetKeep`, which gets
both objects and gives them back. -/
#[proved]
theorem inflateReset_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateReset" inflateTU_fn_inflateReset
      (inflateResetSpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateReset" "inflateStateCheck" (by simp)
  have hproto2 := hL.resetKeep_proto
  have henum2 := hL.fn_enum "inflateResetKeep" (by simp)
  have hunbound2 := hL.fn_unbound "inflateReset" "inflateResetKeep" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hfree, ⟨op, hopq⟩,
    ⟨wbits, hwbits⟩, ⟨reqbits, hreqbits⟩, ⟨reqwrap, hreqwrap⟩, wv, hwv, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hfree hopq hwbits hreqbits hreqwrap hwv hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals,
      ownedOrNull wv])
    rfl rfl ⟨⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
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
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, _, hl,
      ⟨hst, ⟨_, hza⟩, ⟨_, hzf⟩, ⟨_, hsp⟩, ⟨_, hmd⟩⟩, hwv, rfl, rfl,
      by c_stays, by c_stays, fun h => h, fun h => absurd h (by decide), rfl, .inr hwv⟩)
  · obtain ⟨_, _, ⟨s2, hs2⟩, _⟩ := hvalid
    dsimp only at hs2
    subst hs2
    have hz := hfree s2 hzf
    subst hz
    rcases hwc.ptr_cases with rfl | ⟨wb, wo, rfl⟩
    · -- no window
      c_steps
      · reset_tail 2 3 Val.null
      · c_steps
        reset_tail 2 3 Val.null
    · -- a window: freed when the window size changes
      c_steps
      · c_call [4] () (fun _ hh => ⟨_, _, rfl, sep_emp_right.mp hh⟩)
        obtain ⟨_, hh, hre⟩ := hS.head_elim
        replace hS := hre (ownedOrNull .null) (.inl ⟨rfl, hh⟩)
        clear hre hh
        c_steps
        reset_tail 3 4 Val.null
      · c_steps
        reset_tail 2 3 (Val.ptr wb wo)

end

end Zlib.InflateSafety
