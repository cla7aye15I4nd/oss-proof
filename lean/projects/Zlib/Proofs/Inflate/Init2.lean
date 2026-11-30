import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateInit2_` (`Zlib.Proofs.Inflate.Init2`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- `inflateInit2_`: compares the first character of `version` with that of a string
literal and `stream_size` with `sizeof(z_stream)`, installs `zcalloc` / `zcfree` where the
stream has none, allocates the state through `strm->zalloc` (a block of
`sizeof(struct inflate_state)` bytes, which after `memset` becomes the state object),
links stream and state, and calls `inflateReset2`; if that fails the state is freed
again through `strm->zfree`. The four combinations of given and installed functions are
run separately, without info trees (`c_quiet`): with them the proof does not fit in the
memory cap. -/
#[proved]
theorem inflateInit2_body (hL : Linked prog)
    (hms : LibcMemset prog cfg ext G (.ptr .void) (.int .i32) size_t) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateInit2_" inflateTU_fn_inflateInit2_
      (inflateInit2Spec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hzsz := hL.z_stream_size
  have hssz := hL.state_size
  have hHEAD := hL.head
  have hu1 := hL.fn_unbound "inflateInit2_" "HEAD" (by simp)
  have hp1 := hL.zcalloc_proto
  have he1 := hL.fn_enum "zcalloc" (by simp)
  have hub1 := hL.fn_unbound "inflateInit2_" "zcalloc" (by simp)
  have hp2 := hL.zcfree_proto
  have he2 := hL.fn_enum "zcfree" (by simp)
  have hub2 := hL.fn_unbound "inflateInit2_" "zcfree" (by simp)
  have hp3 := hL.memset_proto
  have he3 := hL.fn_enum "memset" (by simp)
  have hub3 := hL.fn_unbound "inflateInit2_" "memset" (by simp)
  have hp4 := hL.reset2_proto
  have he4 := hL.fn_enum "inflateReset2" (by simp)
  have hub4 := hL.fn_unbound "inflateInit2_" "inflateReset2" (by simp)
  c_intro
  obtain ⟨b, kd, vals, vb, vo, vsn⟩ := g
  obtain ⟨wb, ss, vv, rfl, hvv, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨op, hopq⟩, halloc, hfree, hheap⟩ := hpre
  dsimp only at hvv hza hzf hopq halloc hfree hheap
  refine body_enter (atoms0 := [sobj prog.tags kd b zstreamL vals])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  have hzac : Canon .fn za := (hS.sobj_in (i := 4) rfl).canon (o := 64) rfl hza rfl
  have hzfc : Canon .fn zf := (hS.sobj_in (i := 4) rfl).canon (o := 72) rfl hzf rfl
  have hop : Canon .ptr op := (hS.sobj_in (i := 4) rfl).canon (o := 80) rfl hopq rfl
  rcases hvv with rfl | rfl
  · -- no version string
    c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inl ⟨by decide, _, hl, by c_stays⟩⟩)
  · have hstr : CStr prog.tags F vb (.int .i8) vo vsn := hro _ _ _ rfl
    have ho := hstr.nonneg
    c_quiet
      -- the stream's two functions: null (zlib's own are installed) or zlib's own already
      rcases hzac.fn_cases with rfl | ⟨s1, rfl⟩ <;> rcases hzfc.fn_cases with rfl | ⟨s2, rfl⟩
      all_goals (try (have hs1 := halloc _ hza; subst hs1))
      all_goals (try (have hs2 := hfree _ hzf; subst hs2))
      all_goals (repeat (any_goals (first | c_step | c_fn_name [])))
      all_goals first
        | (c_forget_lit
           exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inl ⟨by decide, _, hl, by c_stays⟩⟩))
        | skip
      all_goals c_forget_lit
      all_goals c_call [] () (fun _ hh => ⟨⟨_, _, _, rfl⟩, hh⟩)
      all_goals obtain ⟨_, hpost, hre⟩ := hS.head_elim
      all_goals rcases hpost with ⟨rfl, rfl⟩ | ⟨nb, op', it, sz', harg, rfl, hblk⟩
      all_goals first
        | -- no memory
          (replace hS := (hre emp rfl).drop_emp (fun _ hh => hh)
           c_steps
           exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inl ⟨by decide, _, hl, by c_stays⟩⟩))
        | skip
      all_goals
        -- the block has the size of the state object
        have hsz : it.toNat * sz'.toNat % 4294967296 = 8328 := by
          obtain ⟨-, h1, h2⟩ := args3_inj harg
          have e1 := Val.int_inj' h1
          have e2 := Val.int_inj' h2
          subst e1 e2
          decide
        rw [hsz] at hblk
        replace hS := hre (mblock nb 8328) hblk
        clear hre hblk hsz harg
        repeat (first | c_step | c_fn_name [])
        c_call_with (hms.memset n) [0] (⟨.heap, nb, 8328, 0, 8328, true⟩ : MemsetG)
          (fun _ hh => ⟨⟨_, _, rfl, by c_count⟩, by c_bound, by c_bound, sep_emp_right.mp hh⟩)
        obtain ⟨_, ⟨rfl, hmsb⟩, hre⟩ := hS.head_elim
        -- the zeroed block is the state object; what it holds is not tracked
        replace hS := hre (sobj prog.tags .heap nb inflateStateL (fun _ => none))
          ((show mblock nb 8328 _ from hmsb).sobj (by decide) (by decide) (by decide))
        clear hre hmsb
        repeat (first | c_step | c_fn_name [])
      all_goals
        -- `ret = inflateReset2(strm, windowBits)`: the stream, the new state, and no window
        have hstX := St.stays_at (vals0 := vals) hS (i := 7) rfl (by c_stays)
        replace hS := hS.cons_emp (A := ownedOrNull .null) (.inl ⟨rfl, rfl⟩)
        c_call [8, 1, 0] (⟨b, nb, kd, _, _⟩ : OwnG) (fun _ hh =>
          ⟨⟨_, rfl⟩, ⟨by c_fld, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩, ⟨_, by c_fld⟩⟩,
            FreeIs.of_eq (by c_fld), ⟨_, by c_fld⟩, _, by c_fld, fun h => absurd rfl h, hh⟩)
        obtain ⟨_, ⟨⟨r, rfl⟩, vals', svals', wv', hl, hck, hwin', hzf', hop', hst1, hst2, hinv, hinv0,
          hza', hw'⟩, hre⟩ := hS.head_elim
        replace hS := St.flat_head (hre _ hl)
        clear hre hl
        simp only [List.cons_append, List.nil_append] at hS
        -- there is still no window
        have hwn : wv' = .null := hw'.elim id (fun h => (Option.some.inj h).symm)
        subst hwn
        have hzf2 : vals' "zfree" = some (.fnPtr "zcfree") := hzf'.trans (by c_fld)
        have hza2 : vals' "zalloc" = some (.fnPtr "zcalloc") := hza'.trans (by c_fld)
        have hop2 := hop'.trans (show _ = some _ from by c_fld)
        have hst3 : StaysInit vals vals' := StaysInit.trans hstX hst1
        clear hzf' hza' hop' hst1 hstX hw'
        c_steps
        · -- the reset failed: the state is freed and the stream has none
          c_call [1] () (fun _ hh =>
            let ⟨sz, hb⟩ := sobj_heapBlock (sep_emp_right.mp hh)
            ⟨_, _, rfl, Or.inr ⟨_, sz, rfl, hb⟩⟩)
          replace hS := hS.drop_emp (fun _ hh => hh)
          c_steps
          replace hS := hS.drop_at (i := 1) rfl (fun _ hh => ownedOrNull_null hh)
          exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inl ⟨fun h => hc (by
            have h2 := Val.int_inj' h
            simp only [BitVec.ofInt_toInt] at h2
            rw [h2]; rfl), _, hl, by c_stays⟩⟩)
        · -- `Z_OK`: the caller has a stream with a fresh state
          have hr0 : r = 0 := BitVec.eq_of_toInt_eq (by rw [‹r.toInt = 0›]; rfl)
          subst hr0
          c_steps
          exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, .inr ⟨rfl, nb, vals', svals', .null, hl, hck,
            hwin', hza2, hzf2, hinv0 rfl, hst3⟩⟩)

end

end Zlib.InflateSafety
