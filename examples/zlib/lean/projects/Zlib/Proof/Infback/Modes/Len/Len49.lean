import Zlib.Proof.Infback.Modes.Len.Len48

/-!
# `Zlib.Proof.InfbackModesLen49` — `[62..65]` at the `ModeW` level; `LenTailW` from `LenDist3W`
(`[66..68]`: "too far back" check, window copy loop, `break`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- Entry to `[66]` (`if (state->offset > state->wsize - ...)`). -/
def LenDist3Entry (ctx : IbCtx) (strict : Bool) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv cv, IbCore ctx strict rv sf sv s ∧ sf.mode = MODE_LEN ∧ (1 ≤ sf.length ∧ sf.length < 2 ^ 32) ∧ (1 ≤ sf.offset ∧ sf.offset < 2 ^ 32) ∧
    IbLenTables ctx s.mem sf ∧
    rv.bits ≤ 7 ∧ sv.here = some cv ∧
    (strict = true → infbackProgMeas s.os rv.have_ rv.bits + 1 < n)

/-- OPEN: `[66..68]`. -/
def LenDist3W (ctx : IbCtx) (strict : Bool) : Prop :=
  LenPartW ctx strict 66 66 (LenDist3Entry ctx strict) (fun _ _ => False)

theorem lenDist2W_of {ctx : IbCtx} {strict : Bool} (hrest : LenDist3W ctx strict) :
    LenDist2W ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk _
  obtain ⟨rv, sf, sv, cv, hc, hmo, hlen1, hlt, hb7, hhere, hme, hsl, hop0⟩ := hpre
  rw [ibSwitchList_len62 ctx strict (fun _ => cv.op.toNat &&& 15)]
  have hnaB : ¬ isActiveMode MODE_BAD := by decide
  -- `[62]` `if (here.op & 64) { strm->msg = "invalid distance code"; state->mode = BAD; break; }`
  refine wpMode_cons_stmt hm ctx.inSpecs ibDistInvA _ (fun s' => s' = s ∧ cv.op.toNat &&& 64 = 0)
    (fun _ _ _ _ => rfl) hk hr
    (vc_here_op_and 64 (by decide) hc hhere ?_ (fun h => ⟨rfl, h⟩)) ?_
  · rcases s with ⟨regs, stk, mm, os⟩
    have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc.stack_eq
    subst hregs0 hstk0
    rw [vcStmtGen_block_cons_mk]
    refine vcStmtList_bad_msg (by decide) hc (fun s' hc' hos hr hs => ?_)
    try dsimp only
    rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
    refine hbrk s' (fun hs' => ?_) ⟨rv, _, sv, hc', fun _ => rfl, fun h => absurd h hnaB,
      fun h => absurd h (by show ¬ (MODE_BAD = MODE_LEN); decide)⟩
    rw [hc'.ibMeas_eq]
    simp only [hnaB, ↓reduceIte]
    have := hme hs'; omega
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hs1, hop64⟩
  subst s1
  -- `[63]` `state->offset = (unsigned)here.val;`
  refine wpMode_cons_stmt hm ctx.inSpecs ibDistSetOffsetA _
    (fun s' => ∃ m3, s' = { s with mem := m3 } ∧ MemMutRange s.mem m3 ctx.ibw.stBid 112 116 ∧
      IbCore ctx strict rv { sf with offset := cv.val.toNat } sv { s with mem := m3 })
    (fun _ _ _ _ => rfl) hk hr1
    (vc_set_offset_here hc hhere (fun m3 hmut hc3 => ⟨m3, rfl, hmut, hc3⟩)) ?_
  rintro cur2 s2 env2 blks2 m2 hr2 ⟨m3, rfl, hmut3, hc3⟩
  have hlt3 : IbLenTables ctx m3 { sf with offset := cv.val.toNat } :=
    IbLenTables.of_st_memMut_below_codes (by decide) hc.frame hc3.frame hc.ibw_inv hc3.ibw_inv hmut3 hlt
  -- `[64]` `state->extra = (unsigned)(here.op) & 15;`
  refine wpMode_cons_stmt hm ctx.inSpecs ibLenExtraA _
    (fun s' => ∃ m4, s' = { s with mem := m4 } ∧ MemMutRange m3 m4 ctx.ibw.stBid 116 120 ∧
      IbCore ctx strict rv { sf with offset := cv.val.toNat, extra := cv.op.toNat &&& 15 } sv
        { s with mem := m4 })
    (fun _ _ _ _ => rfl) hk hr2
    (vc_len_extra hc3 hhere (fun m4 hmut hc4 => ⟨m4, rfl, hmut, hc4⟩)) ?_
  rintro cur3 s3 env3 blks3 m3' hr3 ⟨m4, rfl, hmut4, hc4⟩
  have hlt4 : IbLenTables ctx m4 { sf with offset := cv.val.toNat, extra := cv.op.toNat &&& 15 } :=
    IbLenTables.of_st_memMut_below_codes (by decide) hc3.frame hc4.frame hc3.ibw_inv hc4.ibw_inv hmut4 hlt3
  -- `[65]` distance extra bits
  refine wpMode_cons_stmt hm ctx.inSpecs (ibDistExtraIfA ctx strict (fun _ => cv.op.toNat &&& 15)) _
    (fun s' => DistExtPost ctx strict rv { sf with offset := cv.val.toNat, extra := cv.op.toNat &&& 15 }
      sv { s with mem := m4 } s')
    (fun _ _ _ _ => rfl) hk hr3
    (vc_dist_extra_if hc4 hb7 Nat.and_le_right hlt4 cv.val.isLt (fun _ => rfl) hg (fun s' h => h)) ?_
  rintro cur4 s4 env4 blks4 m5 hr4 ⟨rv', sf', sv', hc', hb', hh', hmo', _, _, _, _, _, hleq, hoffle, _, _, hlt', hpm'⟩
  have hv1 : 1 ≤ cv.val.toNat := hsl.1 (hsl.2 hop0 hop64)
  refine hrest hm hk hr4 ⟨rv', sf', sv', cv, hc', hmo'.trans hmo, by rw [hleq]; exact hlen1,
    ⟨Nat.le_trans hv1 hoffle.1, hoffle.2⟩, hlt', hb', hh'.trans hhere, fun hs => ?_⟩
    hg hbrk (fun _ _ _ _ _ _ h => h.elim)
  have h1 := hpm' hs
  have h2 := hme hs
  dsimp only at h1 h2
  omega

/-- `LenTailW` from the last distance part `LenDist3W`. -/
theorem lenTailW_of_dist3 {ctx : IbCtx} {strict : Bool} (hrest : LenDist3W ctx strict) :
    LenTailW ctx strict :=
  lenTailW_of_dist2 (lenDist2W_of hrest)

end Zlib.Proof.Infback
