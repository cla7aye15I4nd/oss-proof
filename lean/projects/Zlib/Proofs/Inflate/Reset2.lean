import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateReset2` (`Zlib.Proofs.Inflate.Reset2`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option hygiene false in
/-- The end of `inflateReset2` on every path: `return inflateReset(strm);`, handing over
the stream (atom `i`), the state (atom `j`) and the window (atom `l`) and taking all three
back. -/
local macro "reset2_tail" i:num j:num l:num : tactic =>
  `(tactic| (
    c_fn_name []
    c_steps
    c_call [$i, $j, $l] (⟨b, sb, kd, _, _⟩ : OwnG) (fun _ hh =>
      ⟨rfl, ⟨by c_fld, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩⟩, hfree,
        ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, _, by c_fld, hh⟩)
    obtain ⟨_, ⟨⟨r, rfl⟩, vals', svals', wv', hl, hck, hwin', hzf', hop', hst1, hst2, hinv, hinv0,
      hza', hw'⟩, hre⟩ := hS.head_elim
    replace hS := St.flat_head (hre _ hl)
    clear hre hl
    simp only [List.cons_append, List.nil_append] at hS
    c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, vals', svals', wv', hl, hck, hwin', hzf', hop',
      by c_stays, by c_stays, fun h => hinv (h.of_eq (by rfl) (by rfl)),
      fun h => hinv0 (by simpa only [BitVec.ofInt_toInt] using h), hza',
      hw'.elim .inl (fun h => by
        first | exact .inr h | exact .inl (Option.some.inj h).symm)⟩)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- `inflateReset2`: after the stream check, reads the wrap request off `windowBits` (a
negation, which is defined because `windowBits` is at least -15 there), frees the window
when the window size changes, and tail-calls `inflateReset` with all three objects. The
paths through the first two `if` statements are joined, so the tail is verified three
times: no window, a window that is freed, a window that is kept. -/
#[proved]
theorem inflateReset2_body (hL : Linked prog) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateReset2" inflateTU_fn_inflateReset2
      (inflateReset2Spec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateReset2" "inflateStateCheck" (by simp)
  have hproto2 := hL.reset_proto
  have henum2 := hL.fn_enum "inflateReset" (by simp)
  have hunbound2 := hL.fn_unbound "inflateReset2" "inflateReset" (by simp)
  c_intro
  obtain ⟨b, sb, kd, vals, svals⟩ := g
  obtain ⟨⟨wb, rfl⟩, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hfree, ⟨op, hopq⟩,
    wv, hwv, hwb, hheap⟩ := hpre
  dsimp only at hst hza hzf hsp hmd hfree hopq hwb hwv hheap
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals,
      ownedOrNull wv])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  have hop : Canon .ptr op := (hS.sobj_in (i := 2) rfl).canon (o := 80) rfl hopq rfl
  have hwc : Canon .ptr wv := (hS.sobj_in (i := 3) rfl).canon (o := 88) rfl hwv rfl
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
    c_to_if
    -- the two ways of reading `windowBits` meet with `wrap` and `windowBits` assigned
    c_join_via (fun (c : Option Val × Option Val) =>
        [_, slot _ _ _ _ c.1, slot _ _ _ _ c.2, _, _, _, _])
      (none, some (.int .i32 wb))
      (fun (a : BitVec 32 × BitVec 32) => (some (.int .i32 a.1), some (.int .i32 a.2)))
    · obtain ⟨wr, w2⟩ := a
      dsimp only at hS
      c_to_if
      -- `windowBits` is zero or in 8 .. 15: nothing changed
      c_join (fun (_ : Unit) => _) ()
      · rcases hwc.ptr_cases with rfl | ⟨wb', wo, rfl⟩
        · -- no window
          c_steps
          reset2_tail 4 5 6
        · -- a window: freed when the window size changes
          obtain ⟨wbits, hwbits⟩ := hwb (by simp)
          c_steps
          · c_call [6] () (fun _ hh => ⟨_, _, rfl, sep_emp_right.mp hh⟩)
            obtain ⟨_, hh, hre⟩ := hS.head_elim
            replace hS := hre (ownedOrNull .null) (.inl ⟨rfl, hh⟩)
            clear hre hh
            c_steps
            reset2_tail 5 6 0
          · c_steps
            reset2_tail 4 5 6
      · c_run
        all_goals first
          | c_joined ()
          | exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, _, hl,
              ⟨hst, ⟨_, hza⟩, ⟨_, hzf⟩, ⟨_, hsp⟩, ⟨_, hmd⟩⟩, hwv, rfl, rfl,
              by c_stays, by c_stays, fun h => h, fun h => absurd h (by decide), rfl, .inr hwv⟩)
    · c_run
      all_goals first
        | c_joined (_, _)
        | exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, _, hl,
            ⟨hst, ⟨_, hza⟩, ⟨_, hzf⟩, ⟨_, hsp⟩, ⟨_, hmd⟩⟩, hwv, rfl, rfl,
            by c_stays, by c_stays, fun h => h, fun h => absurd h (by decide), rfl, .inr hwv⟩)
        | -- `(windowBits >> 4) + 5` does not overflow
          (have hwb := toInt_range32 wb
           rw [ofInt32_toInt_of_range (by omega), ofInt32_toInt_of_range (by decide)]
           omega)

end

end Zlib.InflateSafety
