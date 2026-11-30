import Zlib.Proof.Inffast.LoopFBCopyA

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inffast

theorem inffast_copy_triples_while_fb_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos lenv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos lenv)
    (hlen_u32 : lenv < 2 ^ 32)
    (hout_fit : outPos + lenv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hk_done : ∀ begPos0 outCap0 m' outPos' fromPos' lenv',
      begPos0 ≤ outPos →
      outPos' + lenv' ≤ outCap0 →
      lenv' ≤ 2 →
      lenv' ≤ lenv →
      outPos' + lenv' = outPos + lenv →
      fromPos' + lenv' = fromPos + lenv →
      CursorBuf m' ob begPos0 outPos' outCap0 →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos0 outPos' fbId fromPos' lenv' →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos') }
            with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      inffastCopyTriplesWhileFBAnn := by
  let s0 : SymState := { regs := rv.toEnv, stack := [], mem := m, os := os }
  let rvBase := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
    with fromPtr := .ptr fbId (Int64.ofNat fromPos) }
    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
  have hrvBase_eq : rvBase = rv := by
    cases rv; dsimp only [rvBase] at *; rw [hrv_out, hrv_from, hrv_len]
  have hmeas0 : inffastCopyTriplesMeas s0 = lenv := by
    dsimp only [inffastCopyTriplesMeas, s0]; rw [InffastRegs.lookup_len, hrv_len]
    simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hlen_u32]
  dsimp only [inffastCopyTriplesWhileFBAnn]
  rw [vcStmtGen_whileLoop_mk]
  refine ⟨?_, ?_⟩
  · rw [hmeas0]
    exact ⟨ob, begPos, outCap, rv, fbId, outPos, fromPos, lenv, rfl, hrv_out, hrv_from, hrv_len,
      hlen_u32, hout_fit, hcb, hsrc,
      rv, m, outPos, fromPos, rfl, Nat.le_refl _, (fun h => by cases h),
      rfl, rfl, hcb, MemMutRange.refl m ob outPos outPos, hsrc, hrvBase_eq.symm⟩
  · intro n s1 ⟨ob0, begPos0, outCap0, rv0, fbId0, outPos0, fromPos0, len0, hs0_eq,
      hrv0_out, hrv0_from, hrv0_len,
      hlen0_u32, hout0_fit, hcb0, hsrc0,
      rv', m', outPos', fromPos', hs1, hn_le, _, hout_sum, hfrom_sum,
      hcb', hmut', hsrc', hrv'_eq⟩
    have hrv0_eq : rv0 = rv := InffastRegs.toEnv_inj (congrArg SymState.regs hs0_eq).symm
    subst rv0
    have hob_out_eq : ob0 = ob ∧ outPos0 = outPos := by
      have hp : Val.ptr ob0 (Int64.ofNat outPos0) = Val.ptr ob (Int64.ofNat outPos) :=
        hrv0_out.symm.trans hrv_out
      injection hp with hob hoff
      refine ⟨hob, ?_⟩
      have hlt1 : outPos0 < 2 ^ 63 := by
        rcases hcb0 with ⟨blk0, _, _, _, _, hsz0, _⟩
        have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hlt2 : outPos < 2 ^ 63 := by
        rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
        have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      exact int64_ofNat_inj hlt1 hlt2 hoff
    rcases hob_out_eq with ⟨hob_eq, hout0_eq⟩
    subst ob0 outPos0
    have hbeg0_le : begPos0 ≤ outPos := by rcases hcb0 with ⟨_, _, _, h, _⟩; exact h
    have hfb_from_eq : fbId0 = fbId ∧ fromPos0 = fromPos := by
      have hp : Val.ptr fbId0 (Int64.ofNat fromPos0) = Val.ptr fbId (Int64.ofNat fromPos) :=
        hrv0_from.symm.trans hrv_from
      injection hp with hfb hoff
      refine ⟨hfb, ?_⟩
      have hlt1 : fromPos0 < 2 ^ 63 := by
        rcases hsrc0 with ⟨rfl, _, _⟩ | ⟨_, _, hro0, _, _⟩
        · rcases hcb0 with ⟨blk0, _, _, _, _, hsz0, _⟩
          have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
        · rcases hro0 with ⟨blk0, _, _, hsz0, _⟩
          have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hlt2 : fromPos < 2 ^ 63 := by
        rcases hsrc with ⟨rfl, _, _⟩ | ⟨_, _, hro, _, _⟩
        · rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
        · rcases hro with ⟨blk, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      exact int64_ofNat_inj hlt1 hlt2 hoff
    rcases hfb_from_eq with ⟨hfb_eq, hfrom_eq⟩
    subst fbId0 fromPos0
    have hlen0_eq : len0 = lenv := by
      have hp : Val.int .u32 (BitVec.ofNat IntKind.u32.bits len0) =
          Val.int .u32 (BitVec.ofNat IntKind.u32.bits lenv) := hrv0_len.symm.trans hrv_len
      injection hp with _ hbv
      exact bitVec32_ofNat_inj hlen0_u32 hlen_u32 hbv
    subst len0
    have hn_le' : n ≤ lenv := hmeas0 ▸ hn_le
    subst hs1
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_len]
    have hrv'_len : rv'.len = .int .u32 (BitVec.ofNat IntKind.u32.bits n) := by rw [hrv'_eq]
    rw [hrv'_len]
    dsimp only [vcVarCont_some]
    simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ofIntCast, ↓reduceDIte]
    have hgt_res := vcIntBinOp_gt_u32_i32_2 n (by omega)
    refine ⟨hgt_res.1, ?_⟩
    rw [hgt_res.2]
    by_cases hgt2 : n > 2
    · rw [decide_eq_true hgt2]; dsimp only [↓reduceIte, vcBranch_int]
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
      refine inffast_copy_triples_step_vc (by omega) hn_le' hout0_fit hlen_u32 hout_sum hfrom_sum
        hcb' hmut' hsrc' hrv'_eq ?_
      intro m3 hcb3 hmut3 hsrc3
      simp only [↓reduceIte]
      have hmeas3 : inffastCopyTriplesMeas
          { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) }.toEnv,
            stack := [], mem := m3, os := os } = n - 3 := by
        dsimp only [inffastCopyTriplesMeas]; rw [InffastRegs.lookup_len]
        simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : n - 3 < 2 ^ 32)]
      rw [hmeas3]
      refine ⟨by omega, ob, begPos0, outCap0, rv, fbId, outPos, fromPos, lenv,
        rfl, hrv_out, hrv_from, hrv_len,
        hlen_u32, hout0_fit, hcb0, hsrc0,
        _, m3, outPos' + 3, fromPos' + 3, rfl, by omega, (fun h => by cases h),
        by omega, by omega, hcb3, hmut3, hsrc3, rfl⟩
    · rw [decide_eq_false hgt2]; dsimp only [Bool.false_eq_true, ↓reduceIte, vcBranch_int]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      rw [hrv'_eq]
      exact hk_done begPos0 outCap0 m' outPos' fromPos' n hbeg0_le (by omega) (by omega) (hmeas0 ▸ hn_le)
        hout_sum hfrom_sum hcb' hmut' hsrc'

theorem inffast_copy_triples_do_fb_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos lenv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos lenv)
    (hlen_ge3 : 3 ≤ lenv) (hlen_u32 : lenv < 2 ^ 32)
    (hout_fit : outPos + lenv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hk_done : ∀ begPos0 outCap0 m' outPos' fromPos' lenv',
      begPos0 ≤ outPos →
      outPos' + lenv' ≤ outCap0 →
      lenv' ≤ 2 →
      lenv' ≤ lenv →
      outPos' + lenv' = outPos + lenv →
      fromPos' + lenv' = fromPos + lenv →
      CursorBuf m' ob begPos0 outPos' outCap0 →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos0 outPos' fbId fromPos' lenv' →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos') }
            with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      inffastCopyTriplesDoFBAnn := by
  let s0 : SymState := { regs := rv.toEnv, stack := [], mem := m, os := os }
  let rvBase := { { { rv with outPtr := .ptr ob (Int64.ofNat outPos) }
    with fromPtr := .ptr fbId (Int64.ofNat fromPos) }
    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
  have hrvBase_eq : rvBase = rv := by
    cases rv; dsimp only [rvBase] at *; rw [hrv_out, hrv_from, hrv_len]
  have hmeas0 : inffastCopyTriplesMeas s0 = lenv := by
    dsimp only [inffastCopyTriplesMeas, s0]; rw [InffastRegs.lookup_len, hrv_len]
    simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hlen_u32]
  dsimp only [inffastCopyTriplesDoFBAnn]
  refine vcStmtGen_doWhileLoop_intro ?_ ?_
  · rw [hmeas0]
    exact ⟨ob, begPos, outCap, rv, fbId, outPos, fromPos, lenv, rfl, hrv_out, hrv_from, hrv_len,
      hlen_u32, hout_fit, hcb, hsrc,
      rv, m, outPos, fromPos, rfl, Nat.le_refl _, (fun _ => hlen_ge3),
      rfl, rfl, hcb, MemMutRange.refl m ob outPos outPos, hsrc, hrvBase_eq.symm⟩
  · intro n s1 ⟨ob0, begPos0, outCap0, rv0, fbId0, outPos0, fromPos0, len0, hs0_eq,
      hrv0_out, hrv0_from, hrv0_len,
      hlen0_u32, hout0_fit, hcb0, hsrc0,
      rv', m', outPos', fromPos', hs1, hn_le, hn_ge3, hout_sum, hfrom_sum,
      hcb', hmut', hsrc', hrv'_eq⟩
    have hrv0_eq : rv0 = rv := InffastRegs.toEnv_inj (congrArg SymState.regs hs0_eq).symm
    subst rv0
    have hob_out_eq : ob0 = ob ∧ outPos0 = outPos := by
      have hp : Val.ptr ob0 (Int64.ofNat outPos0) = Val.ptr ob (Int64.ofNat outPos) :=
        hrv0_out.symm.trans hrv_out
      injection hp with hob hoff
      refine ⟨hob, ?_⟩
      have hlt1 : outPos0 < 2 ^ 63 := by
        rcases hcb0 with ⟨blk0, _, _, _, _, hsz0, _⟩
        have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hlt2 : outPos < 2 ^ 63 := by
        rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
        have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      exact int64_ofNat_inj hlt1 hlt2 hoff
    rcases hob_out_eq with ⟨hob_eq, hout0_eq⟩
    subst ob0 outPos0
    have hbeg0_le : begPos0 ≤ outPos := by rcases hcb0 with ⟨_, _, _, h, _⟩; exact h
    have hfb_from_eq : fbId0 = fbId ∧ fromPos0 = fromPos := by
      have hp : Val.ptr fbId0 (Int64.ofNat fromPos0) = Val.ptr fbId (Int64.ofNat fromPos) :=
        hrv0_from.symm.trans hrv_from
      injection hp with hfb hoff
      refine ⟨hfb, ?_⟩
      have hlt1 : fromPos0 < 2 ^ 63 := by
        rcases hsrc0 with ⟨rfl, _, _⟩ | ⟨_, _, hro0, _, _⟩
        · rcases hcb0 with ⟨blk0, _, _, _, _, hsz0, _⟩
          have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
        · rcases hro0 with ⟨blk0, _, _, hsz0, _⟩
          have := blk0.sizeLt; rw [ptrDiffLimit_val] at this; omega
      have hlt2 : fromPos < 2 ^ 63 := by
        rcases hsrc with ⟨rfl, _, _⟩ | ⟨_, _, hro, _, _⟩
        · rcases hcb with ⟨blk, _, _, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
        · rcases hro with ⟨blk, _, _, hsz, _⟩
          have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
      exact int64_ofNat_inj hlt1 hlt2 hoff
    rcases hfb_from_eq with ⟨hfb_eq, hfrom_eq⟩
    subst fbId0 fromPos0
    have hlen0_eq : len0 = lenv := by
      have hp : Val.int .u32 (BitVec.ofNat IntKind.u32.bits len0) =
          Val.int .u32 (BitVec.ofNat IntKind.u32.bits lenv) := hrv0_len.symm.trans hrv_len
      injection hp with _ hbv
      exact bitVec32_ofNat_inj hlen0_u32 hlen_u32 hbv
    subst len0
    have hn_le' : n ≤ lenv := hmeas0 ▸ hn_le
    subst hs1
    have hn3 : 3 ≤ n := hn_ge3 rfl
    refine inffast_copy_triples_step_vc hn3 hn_le' hout0_fit hlen_u32 hout_sum hfrom_sum
      hcb' hmut' hsrc' hrv'_eq ?_
    intro m3 hcb3 hmut3 hsrc3
    dsimp only
    rw [vcExprR_binary_mk, vcExprR_var_mk, InffastRegs.lookup_len]
    dsimp only [vcVarCont_some]
    simp only [val_int_ne_undef, List.not_mem_nil, not_false_eq_true, isScalarPlaceTy,
      CTy.unqual, true_and]
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.decay, CTy.intKind?, CTy.unqual, ofIntCast, ↓reduceDIte]
    have hgt_res := vcIntBinOp_gt_u32_i32_2 (n - 3) (by omega)
    refine ⟨hgt_res.1, ?_⟩
    rw [hgt_res.2]
    by_cases hgt2 : n - 3 > 2
    · rw [decide_eq_true hgt2]; dsimp only [↓reduceIte, vcBranch_int]
      refine ⟨fun _ => ?_, fun h0 => False.elim (h0 bv_32_one_ne_zero)⟩
      have hmeas3 : inffastCopyTriplesMeas
          { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos' + 3)) }
              with fromPtr := .ptr fbId (Int64.ofNat (fromPos' + 3)) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (n - 3)) }.toEnv,
            stack := [], mem := m3, os := os } = n - 3 := by
        dsimp only [inffastCopyTriplesMeas]; rw [InffastRegs.lookup_len]
        simp only [u32ValNat, BitVec.toNat_ofNat, show IntKind.u32.bits = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : n - 3 < 2 ^ 32)]
      rw [hmeas3]
      refine ⟨by omega, ob, begPos0, outCap0, rv, fbId, outPos, fromPos, lenv,
        rfl, hrv_out, hrv_from, hrv_len,
        hlen_u32, hout0_fit, hcb0, hsrc0,
        _, m3, outPos' + 3, fromPos' + 3, rfl, by omega, (fun _ => by omega),
        by omega, by omega, hcb3, hmut3, hsrc3, rfl⟩
    · rw [decide_eq_false hgt2]; dsimp only [Bool.false_eq_true, ↓reduceIte, vcBranch_int]
      refine ⟨fun hnz => False.elim (hnz rfl), fun _ => ?_⟩
      exact hk_done begPos0 outCap0 m3 (outPos' + 3) (fromPos' + 3) (n - 3) hbeg0_le
        (by omega) (by omega) (by omega) (by omega) (by omega)
        hcb3 hmut3 hsrc3

theorem inffast_copy_while_tail_fb_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob fbId : BlockId} {begPos outPos outCap fromPos lenv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hsrc : SrcBuf m ob begPos outPos fbId fromPos lenv)
    (hlen_u32 : lenv < 2 ^ 32)
    (hout_fit : outPos + lenv ≤ outCap)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr fbId (Int64.ofNat fromPos))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hk : ∀ m' len' fromPos',
      CursorBuf m' ob begPos (outPos + lenv) outCap →
      MemMutRange m m' ob outPos (outPos + lenv) →
      k.normal
        { regs := { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + lenv)) }
            with fromPtr := .ptr fbId (Int64.ofNat fromPos') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      [inffastCopyTriplesWhileFBAnn, AnnStmt.ofCStmt inffastCopyTailLt3Stmt] := by
  rw [vcStmtListGen_cons_mk]
  refine inffast_copy_triples_while_fb_vc hcb hsrc hlen_u32 hout_fit hrv_out hrv_from hrv_len ?_
  intro begPos0 outCap0 m1 outPos1 fromPos1 lenv1 hbeg0_le hout1_fit hlen1_le2 hlen1_le hout1_sum hfrom1_sum hcb1 hmut1 hsrc1
  dsimp only
  refine inffast_copy_tail_lt3_vc hcb1 hsrc1 hlen1_le2 hout1_fit rfl rfl rfl ?_
  intro m2 outPos2 fromPos2 hout2_eq hcb2 hmut2
  have hmut2' : MemMutRange m1 m2 ob outPos1 (outPos + lenv) := by
    rwa [show outPos2 = outPos + lenv by omega] at hmut2
  have hmut_tot : MemMutRange m m2 ob outPos (outPos + lenv) :=
    memMutRange_trans_step hmut1 hmut2' (by omega) (by omega)
  have hrv_eq :
      { { { { { rv with outPtr := .ptr ob (Int64.ofNat outPos1) }
              with fromPtr := .ptr fbId (Int64.ofNat fromPos1) }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv1) }
          with outPtr := .ptr ob (Int64.ofNat outPos2) }
        with fromPtr := .ptr fbId (Int64.ofNat fromPos2) } =
      { { { rv with outPtr := .ptr ob (Int64.ofNat (outPos + lenv)) }
          with fromPtr := .ptr fbId (Int64.ofNat fromPos2) }
        with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv1) } := by
    rw [show outPos2 = outPos + lenv by omega]
  rw [hrv_eq]
  rw [show outPos2 = outPos + lenv by omega] at hcb2
  have hcb2_re : CursorBuf m2 ob begPos (outPos + lenv) outCap :=
    cursorBuf_reanchor hcb hcb2 hmut_tot hbeg0_le (by omega) hout_fit
  exact hk m2 lenv1 fromPos2 hcb2_re hmut_tot

theorem inffast_set_from_sub_out_dist_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob : BlockId} {begPos outPos outCap distv : Nat}
    {stmtRest : List AnnStmt}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hdist_le : distv ≤ outPos) (hdist_u32 : distv < 2 ^ 32)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hk : vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := { rv with fromPtr := .ptr ob (Int64.ofNat (outPos - distv)) }.toEnv,
        stack := [], mem := m, os := os } stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) :: stmtRest) := by
  have hcb_c := hcb; rcases hcb_c with ⟨blk, hb, _, _, _, _, _⟩
  have hlt63 := blk.sizeLt; rw [ptrDiffLimit_val] at hlt63
  have houtPos_64 : (Int64.ofNat outPos).toInt = outPos := int64_ofNat_toInt (by omega)
  have hout_sub_64 : Int64.ofInt ((Int64.ofNat outPos).toInt - distv) = Int64.ofNat (outPos - distv) := by
    apply int64_eq_of_toInt_eq
    rw [houtPos_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
  rw [vcStmtListGen_expr_any]; vc_unfold
  rw [InffastRegs.lookup_from]; vc_unfold
  rw [InffastRegs.lookup_out, hrv_out]; vc_unfold
  rw [InffastRegs.lookup_dist, hrv_dist]; vc_unfold
  rw [InffastRegs.lookup_from]
  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
  rw [vcBinary_ptr_sub_u32 rfl rfl rfl hb (by rw [houtPos_64]; omega) (by rw [houtPos_64]; omega)
    (by rw [houtPos_64]; omega) hdist_u32]
  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, true_and]
  rw [hout_sub_64]
  refine ⟨Or.inr ⟨ob, _, rfl⟩, ?_⟩
  dsimp only [vcBindVal]
  intro off_s hoff_s; subst hoff_s
  rw [InffastRegs.set_from]
  exact hk

def inffastCopyWinFBAnn : AnnStmt :=
  .ifStmt (.binary .gt (.var "dist") (.var "op"))
    (.block [
      .expr (.assign .eq (.var "op") (.binary .sub (.var "dist") (.var "op"))),
      .ifStmt (.binary .gt (.var "op") (.var "whave"))
        (.block [
          .ifStmt (.arrow (.var "state") "sane")
            (.block [
              .expr (.assign .eq (.arrow (.var "strm") "msg")
                (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid distance too far back"))),
              .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
              .breakStmt ])
            none ])
        none,
      .expr (.assign .eq (.var "from") (.var "window")),
      .ifStmt (.binary .eq (.var "wnext") (.lit 0 .i32 .none .dec none))
        (.block [
          .expr (.assign .addEq (.var "from") (.binary .sub (.var "wsize") (.var "op"))),
          .ifStmt (.binary .lt (.var "op") (.var "len"))
            (.block [
              .expr (.assign .subEq (.var "len") (.var "op")),
              inffastDecOpFBAnn,
              .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
            none ])
        (some (.ifStmt (.binary .lt (.var "wnext") (.var "op"))
          (.block [
            .expr (.assign .addEq (.var "from")
              (.binary .sub (.binary .add (.var "wsize") (.var "wnext")) (.var "op"))),
            .expr (.assign .subEq (.var "op") (.var "wnext")),
            .ifStmt (.binary .lt (.var "op") (.var "len"))
              (.block [
                .expr (.assign .subEq (.var "len") (.var "op")),
                inffastDecOpFBAnn,
                .expr (.assign .eq (.var "from") (.var "window")),
                .ifStmt (.binary .lt (.var "wnext") (.var "len"))
                  (.block [
                    .expr (.assign .eq (.var "op") (.var "wnext")),
                    .expr (.assign .subEq (.var "len") (.var "op")),
                    inffastDecOpFBAnn,
                    .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
                  none ])
              none ])
          (some (.block [
            .expr (.assign .addEq (.var "from") (.binary .sub (.var "wnext") (.var "op"))),
            .ifStmt (.binary .lt (.var "op") (.var "len"))
              (.block [
                .expr (.assign .subEq (.var "len") (.var "op")),
                inffastDecOpFBAnn,
                .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
              none ])))),
      inffastCopyTriplesWhileFBAnn,
      AnnStmt.ofCStmt inffastCopyTailLt3Stmt ])
    (some (.block [
      .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))),
      inffastCopyTriplesDoFBAnn,
      AnnStmt.ofCStmt inffastCopyTailLt3Stmt ]))

theorem inffastCopyWinFBAnn_erase :
    inffastCopyWinFBAnn.erase = inffastCopyWinFBStmt := rfl

theorem inffast_copy_win_fb_wnext0_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob wb : BlockId} {begPos outPos outCap winOff wsize whave op1 lenv distv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hwb_ro : ROByteBuf m wb winOff (winOff + whave))
    (hwsize_u32 : wsize < 2 ^ 32) (hwsize_le : wsize ≤ 32768)
    (hwh_eq_ws : whave = wsize)
    (hop1_ge : 1 ≤ op1) (hop1_le : op1 ≤ distv) (hop1_wh : op1 ≤ whave)
    (hop1_eq : op1 = distv - (outPos - begPos))
    (hlen_ge : 1 ≤ lenv) (hlen_le : lenv ≤ 258)
    (hdist_ge : 1 ≤ distv) (hdist_le : distv ≤ 32768)
    (hout_fit : outPos + lenv ≤ outCap)
    (hwin_lt63 : winOff + wsize < 2 ^ 63)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr wb (Int64.ofNat winOff))
    (hrv_wsize : rv.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits wsize))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits op1))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hk : ∀ m' outPos' fbId' fromPos' op' len',
      outPos ≤ outPos' →
      outPos' + len' = outPos + lenv →
      1 ≤ len' →
      len' < 2 ^ 32 →
      CursorBuf m' ob begPos outPos' outCap →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos outPos' fbId' fromPos' len' →
      k.normal
        { regs := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with fromPtr := .ptr fbId' (Int64.ofNat fromPos') }
            with outPtr := .ptr ob (Int64.ofNat outPos') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      [AnnStmt.expr (.assign .addEq (.var "from") (.binary .sub (.var "wsize") (.var "op"))),
       .ifStmt (.binary .lt (.var "op") (.var "len"))
         (.block [
           .expr (.assign .subEq (.var "len") (.var "op")),
           inffastDecOpFBAnn,
           .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
         none] := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hwsize_nat : (BitVec.ofNat IntKind.u32.bits wsize).toNat = wsize := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hwsize_u32]
  have hop1_nat : (BitVec.ofNat IntKind.u32.bits op1).toNat = op1 := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenv).toNat = lenv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hwb_c := hwb_ro; rcases hwb_c with ⟨wblk_m, hwb_m, _, hwb_m_sz, _⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_from, hrv_from]; vc_unfold
  rw [InffastRegs.lookup_wsize, hrv_wsize]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  have hsub_ws : BitVec.ofNat IntKind.u32.bits wsize - BitVec.ofNat IntKind.u32.bits op1 =
      BitVec.ofNat IntKind.u32.bits (wsize - op1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hwsize_nat, hop1_nat, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt (by omega : wsize - op1 < 2 ^ 32),
      show 2 ^ 32 - op1 + wsize = 2 ^ 32 + (wsize - op1) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsub_ws, InffastRegs.lookup_from, hrv_from]
  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
  have hwinOff_64 : (Int64.ofNat winOff).toInt = winOff := int64_ofNat_toInt (by omega)
  rw [vcBinary_ptr_add_u32 (k := wsize - op1) rfl rfl rfl hwb_m (by rw [hwinOff_64]; omega)
    (by rw [hwinOff_64]; omega) (by omega)]
  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
  have hadd_64 : Int64.ofInt ((Int64.ofNat winOff).toInt + ↑(wsize - op1)) =
      Int64.ofNat (winOff + (wsize - op1)) := by
    apply int64_eq_of_toInt_eq
    rw [hwinOff_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
  rw [hadd_64]
  refine ⟨Or.inr ⟨wb, _, rfl⟩, ?_⟩
  dsimp only [vcBindVal]
  intro off_f hoff_f; subst hoff_f
  rw [InffastRegs.set_from]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
  let fromPos1 := winOff + (wsize - op1)
  by_cases hop_lt : op1 < lenv
  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits lenv).toNat := by
      rw [hop1_nat, hlen_nat]; omega
    simp only [hlt_i, decide_true, ↓reduceIte]
    constructor
    · intro _
      rw [vcStmtGen_block_cons_mk]
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_len]
      dsimp only [vcDiscardAssignVarCont]; vc_unfold
      rw [InffastRegs.lookup_op]; dsimp only [vcVarCont]; vc_unfold
      rw [InffastRegs.lookup_len]
      simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
      have hlen_sub : BitVec.ofNat IntKind.u32.bits lenv - BitVec.ofNat IntKind.u32.bits op1 =
          BitVec.ofNat IntKind.u32.bits (lenv - op1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hlen_nat, hop1_nat, BitVec.toNat_ofNat, hu32_bits,
          Nat.mod_eq_of_lt (by omega : lenv - op1 < 2 ^ 32),
          show 2 ^ 32 - op1 + lenv = 2 ^ 32 + (lenv - op1) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlen_sub]; vc_unfold
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      have hcb_c := hcb; rcases hcb_c with ⟨_, _, _, hbeg_le, _, _, _⟩
      rw [InffastRegs.set_len]
      dsimp only
      let rv1 : InffastRegs :=
        { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
            with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
          with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op1)) }
      change vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy _
        { regs := rv1.toEnv, stack := [], mem := m, os := os } inffastDecOpFBAnn
      refine inffast_decop_copy_fb_vc (rv := rv1)
        hcb hwb_ro (by dsimp [fromPos1]; omega)
        (by dsimp [fromPos1]; omega) hop1_ge (by omega) (by omega)
        (by dsimp only [rv1]; exact hrv_out) rfl rfl ?_
      intro m1 hcb1 hmut1 hwb_ro1
      refine inffast_set_from_sub_out_dist_vc hcb1 (by omega) (by omega) rfl hrv_dist ?_
      rw [vcStmtListGen_nil_mk]
      simp only [symState_exitBlock_mk,
        show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
        Nat.sub_self, List.drop_zero]
      have hrv_s_eq :
          { { { { { { rv with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op1)) }
                with outPtr := .ptr ob (Int64.ofNat (outPos + op1)) }
              with fromPtr := .ptr wb (Int64.ofNat (fromPos1 + op1)) }
            with op := .int .u32 0 }
          with fromPtr := .ptr ob (Int64.ofNat (outPos + op1 - distv)) } =
          { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op1)) }
            with fromPtr := .ptr ob (Int64.ofNat (outPos + op1 - distv)) }
          with outPtr := .ptr ob (Int64.ofNat (outPos + op1)) } := by
        cases rv; rfl
      dsimp only at hrv_s_eq ⊢
      rw [hrv_s_eq]
      exact hk m1 (outPos + op1) ob (outPos + op1 - distv) 0 (lenv - op1)
        (by omega) (by omega) (by omega) (by omega) hcb1 hmut1
        (Or.inl ⟨rfl, by omega, by omega⟩)
    · intro hbad; exfalso; exact hbad (by decide)
  · have hlt_i : ¬ (((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits lenv).toNat) := by
      rw [hop1_nat, hlen_nat]; omega
    simp only [hlt_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hbad; exfalso; exact hbad rfl
    · intro _
      have hrv_s_eq :
          { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
            with fromPtr := .ptr wb (Int64.ofNat (winOff + (wsize - op1))) } =
          { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
            with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
          with outPtr := .ptr ob (Int64.ofNat outPos) } := by
        dsimp only [fromPos1]
        cases rv
        simp only [InffastRegs.mk.injEq, and_self, true_and, and_true] at hrv_out ⊢
        exact hrv_out
      dsimp only at hrv_s_eq ⊢
      rw [hrv_s_eq]
      exact hk m outPos wb fromPos1 op1 lenv (Nat.le_refl _) rfl hlen_ge (by omega)
        hcb (MemMutRange.refl m ob outPos outPos)
        (Or.inr ⟨winOff, winOff + whave, hwb_ro, by dsimp [fromPos1]; omega,
          by dsimp [fromPos1]; omega⟩)

theorem inffast_copy_win_fb_wnext_lt_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob wb : BlockId} {begPos outPos outCap winOff wsize wnext whave op1 lenv distv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hwb_ro : ROByteBuf m wb winOff (winOff + whave))
    (hwsize_u32 : wsize < 2 ^ 32) (hwsize_le : wsize ≤ 32768)
    (hwnext_nz : wnext ≠ 0) (hwnext_lt_op : wnext < op1) (hwnext_le_wh : wnext ≤ whave)
    (hwh_eq_ws : whave = wsize)
    (hop1_le : op1 ≤ distv) (hop1_wh : op1 ≤ whave)
    (hop1_eq : op1 = distv - (outPos - begPos))
    (hlen_ge : 1 ≤ lenv) (hlen_le : lenv ≤ 258)
    (hdist_ge : 1 ≤ distv) (hdist_le : distv ≤ 32768)
    (hout_fit : outPos + lenv ≤ outCap)
    (hwin_lt63 : winOff + wsize < 2 ^ 63)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr wb (Int64.ofNat winOff))
    (hrv_win : rv.window = .ptr wb (Int64.ofNat winOff))
    (hrv_wsize : rv.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits wsize))
    (hrv_wnext : rv.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits wnext))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits op1))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hk : ∀ m' outPos' fbId' fromPos' op' len',
      outPos ≤ outPos' →
      outPos' + len' = outPos + lenv →
      1 ≤ len' →
      len' < 2 ^ 32 →
      CursorBuf m' ob begPos outPos' outCap →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos outPos' fbId' fromPos' len' →
      k.normal
        { regs := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with fromPtr := .ptr fbId' (Int64.ofNat fromPos') }
            with outPtr := .ptr ob (Int64.ofNat outPos') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      [AnnStmt.expr (.assign .addEq (.var "from")
          (.binary .sub (.binary .add (.var "wsize") (.var "wnext")) (.var "op"))),
       .expr (.assign .subEq (.var "op") (.var "wnext")),
       .ifStmt (.binary .lt (.var "op") (.var "len"))
         (.block [
           .expr (.assign .subEq (.var "len") (.var "op")),
           inffastDecOpFBAnn,
           .expr (.assign .eq (.var "from") (.var "window")),
           .ifStmt (.binary .lt (.var "wnext") (.var "len"))
             (.block [
               .expr (.assign .eq (.var "op") (.var "wnext")),
               .expr (.assign .subEq (.var "len") (.var "op")),
               inffastDecOpFBAnn,
               .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
             none ])
         none] := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hwsize_nat : (BitVec.ofNat IntKind.u32.bits wsize).toNat = wsize := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hwsize_u32]
  have hwnext_nat : (BitVec.ofNat IntKind.u32.bits wnext).toNat = wnext := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hop1_nat : (BitVec.ofNat IntKind.u32.bits op1).toNat = op1 := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenv).toNat = lenv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hwb_c := hwb_ro; rcases hwb_c with ⟨wblk_m, hwb_m, _, hwb_m_sz, _⟩
  let delta := wsize + wnext - op1
  let fromPos1 := winOff + delta
  let op2 := op1 - wnext
  have hdelta_le : delta ≤ wsize := by dsimp [delta]; omega
  have hdelta_u32 : delta < 2 ^ 32 := by omega
  have hfrom1_end : fromPos1 + op2 = winOff + wsize := by dsimp [fromPos1, delta, op2]; omega
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_from, hrv_from]; vc_unfold
  rw [InffastRegs.lookup_wsize, hrv_wsize]; vc_unfold
  rw [InffastRegs.lookup_wnext, hrv_wnext]; vc_unfold
  have hadd_ws : BitVec.ofNat IntKind.u32.bits wsize + BitVec.ofNat IntKind.u32.bits wnext =
      BitVec.ofNat IntKind.u32.bits (wsize + wnext) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hwsize_nat, hwnext_nat, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt (by omega : wsize + wnext < 2 ^ 32)]
  rw [hadd_ws]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  have hsub_wsn : BitVec.ofNat IntKind.u32.bits (wsize + wnext) - BitVec.ofNat IntKind.u32.bits op1 =
      BitVec.ofNat IntKind.u32.bits delta := by
    apply BitVec.eq_of_toNat_eq
    have hwsum_nat : (BitVec.ofNat IntKind.u32.bits (wsize + wnext)).toNat = wsize + wnext := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub, hwsum_nat, hop1_nat, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt hdelta_u32,
      show 2 ^ 32 - op1 + (wsize + wnext) = 2 ^ 32 + delta by dsimp [delta]; omega,
      Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hdelta_u32
  rw [hsub_wsn, InffastRegs.lookup_from, hrv_from]
  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
  have hwinOff_64 : (Int64.ofNat winOff).toInt = winOff := int64_ofNat_toInt (by omega)
  rw [vcBinary_ptr_add_u32 (k := delta) rfl rfl rfl hwb_m (by rw [hwinOff_64]; omega)
    (by rw [hwinOff_64]; omega) hdelta_u32]
  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
  have hadd_64 : Int64.ofInt ((Int64.ofNat winOff).toInt + ↑delta) = Int64.ofNat fromPos1 := by
    apply int64_eq_of_toInt_eq
    rw [hwinOff_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
    dsimp only [fromPos1]; omega
  rw [hadd_64]
  refine ⟨Or.inr ⟨wb, _, rfl⟩, ?_⟩
  dsimp only [vcBindVal]
  intro off_f hoff_f; subst hoff_f
  rw [InffastRegs.set_from]
  -- op -= wnext
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_op]; dsimp only; rw [hrv_op]
  dsimp only [vcDiscardAssignVarCont]; vc_unfold
  rw [InffastRegs.lookup_wnext, hrv_wnext]; dsimp only [vcVarCont]; vc_unfold
  rw [InffastRegs.lookup_op]; dsimp only [vcVarCont]; vc_unfold
  vc_unfold
  have hop_sub : BitVec.ofNat IntKind.u32.bits op1 - BitVec.ofNat IntKind.u32.bits wnext =
      BitVec.ofNat IntKind.u32.bits op2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hop1_nat, hwnext_nat, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt (by omega : op2 < 2 ^ 32),
      show 2 ^ 32 - wnext + op1 = 2 ^ 32 + op2 by dsimp [op2]; omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hop_sub]; vc_unfold
  refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv_op2 rfl
  rw [InffastRegs.set_op]
  have hop2_nat : (BitVec.ofNat IntKind.u32.bits op2).toNat = op2 := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  -- if (op < len)
  rw [InffastRegs.lookup_op]; dsimp only [vcVarCont]; vc_unfold
  rw [InffastRegs.lookup_len, hrv_len]; dsimp only [vcVarCont]; vc_unfold
  by_cases hop2_lt : op2 < lenv
  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits op2).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits lenv).toNat := by
      rw [hop2_nat, hlen_nat]; omega
    simp only [hlt_i, decide_true, ↓reduceIte]
    constructor
    · intro _
      rw [InffastRegs.lookup_len]; dsimp only [vcDiscardAssignVarCont]; vc_unfold
      dsimp only [vcVarCont]; rw [InffastRegs.lookup_op]; vc_unfold
      rw [InffastRegs.lookup_len]; simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
      let len1 := lenv - op2
      have hlen1_sub : BitVec.ofNat IntKind.u32.bits lenv - BitVec.ofNat IntKind.u32.bits op2 =
          BitVec.ofNat IntKind.u32.bits len1 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hlen_nat, hop2_nat, BitVec.toNat_ofNat, hu32_bits,
          Nat.mod_eq_of_lt (by omega : len1 < 2 ^ 32),
          show 2 ^ 32 - op2 + lenv = 2 ^ 32 + len1 by dsimp [len1]; omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlen1_sub]; vc_unfold
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv_len1 rfl
      rw [InffastRegs.set_len]
      dsimp only
      -- inffastDecOpFBAnn
      refine inffast_decop_copy_fb_vc
        (rv := { { { { rv with wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits wnext) }
                     with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op2) }
                   with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
                 with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1) })
        hcb hwb_ro (by dsimp [fromPos1]; omega)
        (by omega) (by dsimp [op2]; omega) (by omega) (by omega)
        (by dsimp only; exact hrv_out) rfl rfl ?_
      intro m1 hcb1 hmut1 hwb_ro1
      dsimp only
      -- from = window
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_from]; dsimp only [vcDiscardAssignVarCont]; vc_unfold
      rw [InffastRegs.lookup_window, hrv_win]; dsimp only [vcVarCont]; vc_unfold
      rw [InffastRegs.lookup_from]
      dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
      refine ⟨rfl, Or.inr ⟨wb, _, rfl⟩, ?_⟩
      intro off_w hoff_w; subst hoff_w
      rw [InffastRegs.set_from]
      -- if (wnext < len)
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]; vc_unfold
      rw [InffastRegs.lookup_wnext]; vc_unfold
      rw [InffastRegs.lookup_len]; vc_unfold
      have hlen1_nat : (BitVec.ofNat IntKind.u32.bits len1).toNat = len1 := by
        rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
      by_cases hwn_lt_len1 : wnext < len1
      · have hlt_i2 : ((BitVec.ofNat IntKind.u32.bits wnext).toNat : Int) <
            (BitVec.ofNat IntKind.u32.bits len1).toNat := by
          rw [hwnext_nat, hlen1_nat]; omega
        simp only [hlt_i2, decide_true, ↓reduceIte]
        constructor
        · intro _
          rw [vcStmtGen_block_cons_mk]
          -- op = wnext
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
          rw [InffastRegs.lookup_op]; dsimp only [vcDiscardAssignVarCont]; vc_unfold
          rw [InffastRegs.lookup_wnext]; dsimp only [vcVarCont]; vc_unfold
          rw [InffastRegs.lookup_op]
          dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
          refine ⟨rfl, ⟨_, rfl⟩, ?_⟩
          intro bv_op3 hbv_op3
          have hbv_op3_eq : bv_op3 = BitVec.ofNat IntKind.u32.bits wnext := by
            rw [hbv_op3]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
            dsimp only [valIntNum, IntKind.signed]
            simp only [Bool.false_eq_true, ↓reduceIte, hwnext_nat]
            rw [hu32_bits, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
              Nat.mod_eq_of_lt (by omega)]
          rw [hbv_op3_eq, InffastRegs.set_op]
          -- len -= op
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
          rw [InffastRegs.lookup_len]; vc_unfold
          rw [InffastRegs.lookup_op]; vc_unfold
          rw [InffastRegs.lookup_len]
          simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
          let len2 := len1 - wnext
          have hlen2_sub : BitVec.ofNat IntKind.u32.bits len1 - BitVec.ofNat IntKind.u32.bits wnext =
              BitVec.ofNat IntKind.u32.bits len2 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, hlen1_nat, hwnext_nat, BitVec.toNat_ofNat, hu32_bits,
              Nat.mod_eq_of_lt (by omega : len2 < 2 ^ 32),
              show 2 ^ 32 - wnext + len1 = 2 ^ 32 + len2 by dsimp [len2]; omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hlen2_sub]; vc_unfold
          refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv_len2 rfl
          rw [InffastRegs.set_len]
          dsimp only
          -- inffastDecOpFBAnn
          refine inffast_decop_copy_fb_vc hcb1 hwb_ro1 (Nat.le_refl _) (by omega)
            (Nat.one_le_iff_ne_zero.mpr hwnext_nz) (by omega) (by omega) rfl rfl rfl ?_
          intro m2 hcb2 hmut2 hwb_ro2
          dsimp only
          -- from = out - dist
          have hcb_c := hcb; rcases hcb_c with ⟨_, _, _, hbeg_le, _, _, _⟩
          have hout2_eq : outPos + op2 + wnext = outPos + op1 := by dsimp [op2]; omega
          let rv2 : InffastRegs :=
            { { { { { { rv with wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits wnext) }
                        with window := .ptr wb (Int64.ofNat winOff) }
                      with outPtr := .ptr ob (Int64.ofNat (outPos + op2 + wnext)) }
                    with fromPtr := .ptr wb (Int64.ofNat (winOff + wnext)) }
                  with op := .int .u32 0 }
                with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len2) }
          change vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy _
            { regs := rv2.toEnv, stack := [], mem := m2, os := os } _
          refine inffast_set_from_sub_out_dist_vc (rv := rv2) (distv := distv) hcb2 (by omega) (by omega)
            rfl (by dsimp only [rv2]; exact hrv_dist) ?_
          rw [vcStmtListGen_nil_mk]
          simp only [symState_exitBlock_mk, List.length_nil, Nat.sub_self, List.drop_zero,
            List.take_zero, List.map_nil, freeStack_nil]
          have hmut_tot : MemMutRange m m2 ob outPos (outPos + op2 + wnext) :=
            memMutRange_trans_step hmut1 hmut2 (by omega) (by omega)
          have hlen2_eq : len2 = lenv - op1 := by dsimp [len2, len1, op2]; omega
          have hrv_s_eq :
              { rv2 with fromPtr := .ptr ob (Int64.ofNat (outPos + op2 + wnext - distv)) } =
              { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len2) }
                with fromPtr := .ptr ob (Int64.ofNat (outPos + op2 + wnext - distv)) }
              with outPtr := .ptr ob (Int64.ofNat (outPos + op2 + wnext)) } := by
            dsimp only [rv2]; rw [hrv_wnext, hrv_win]; cases rv; rfl
          dsimp only [rv2] at hrv_s_eq ⊢
          rw [hrv_s_eq]
          exact hk m2 (outPos + op2 + wnext) ob (outPos + op2 + wnext - distv) 0 len2
            (by omega) (by omega) (by omega) (by omega) hcb2 hmut_tot
            (Or.inl ⟨rfl, by omega, by omega⟩)
        · intro hbad; exfalso; exact hbad (by decide)
      · have hle_i2 : ¬ (((BitVec.ofNat IntKind.u32.bits wnext).toNat : Int) <
            (BitVec.ofNat IntKind.u32.bits len1).toNat) := by
          rw [hwnext_nat, hlen1_nat]; omega
        simp only [hle_i2, decide_false, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hbad; exfalso; exact hbad rfl
        · intro _
          simp only [symState_exitBlock_mk,
            show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
            Nat.sub_self, List.drop_zero]
          have hrv_s_eq :
              { { { { { { { { rv with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
                            with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op2) }
                          with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1) }
                        with outPtr := .ptr ob (Int64.ofNat (outPos + op2)) }
                      with fromPtr := .ptr wb (Int64.ofNat (fromPos1 + op2)) }
                    with op := .int .u32 0 }
                  with window := .ptr wb (Int64.ofNat winOff) }
                with fromPtr := .ptr wb (Int64.ofNat winOff) } =
              { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1) }
                with fromPtr := .ptr wb (Int64.ofNat winOff) }
              with outPtr := .ptr ob (Int64.ofNat (outPos + op2)) } := by
            rw [hrv_win]; cases rv; rfl
          rw [← hrv_wnext]
          dsimp only at hrv_s_eq ⊢
          rw [hrv_s_eq]
          exact hk m1 (outPos + op2) wb winOff 0 len1
            (by omega) (by dsimp [len1]; omega) (by dsimp [len1]; omega) (by omega) hcb1 hmut1
            (Or.inr ⟨winOff, winOff + whave, hwb_ro1, Nat.le_refl _, by omega⟩)
    · intro hbad; exfalso; exact hbad (by decide)
  · have hle_i : ¬ (((BitVec.ofNat IntKind.u32.bits op2).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits lenv).toNat) := by
      rw [hop2_nat, hlen_nat]; omega
    simp only [hle_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hbad; exfalso; exact hbad rfl
    · intro _
      have hrv_s_eq :
          { { rv with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
            with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op2) } =
          { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op2) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
            with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
          with outPtr := .ptr ob (Int64.ofNat outPos) } := by
        dsimp only [fromPos1]
        cases rv
        simp only [InffastRegs.mk.injEq, and_self, true_and, and_true] at hrv_out hrv_len ⊢
        exact ⟨hrv_out, hrv_len⟩
      rw [← hrv_wnext, ← hrv_len]
      dsimp only at hrv_s_eq ⊢
      rw [hrv_s_eq]
      exact hk m outPos wb fromPos1 op2 lenv (Nat.le_refl _) rfl hlen_ge (by omega)
        hcb (MemMutRange.refl m ob outPos outPos)
        (Or.inr ⟨winOff, winOff + whave, hwb_ro, by dsimp [fromPos1]; omega,
          by dsimp [fromPos1]; omega⟩)

theorem inffast_copy_win_fb_wnext_ge_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ob wb : BlockId} {begPos outPos outCap winOff wnext whave op1 lenv distv : Nat}
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hwb_ro : ROByteBuf m wb winOff (winOff + whave))
    (hwnext_u32 : wnext < 2 ^ 32)
    (hwnext_le_wh : wnext ≤ whave)
    (hop1_ge : 1 ≤ op1) (hop1_le_wn : op1 ≤ wnext) (hop1_le : op1 ≤ distv)
    (hop1_eq : op1 = distv - (outPos - begPos))
    (hlen_ge : 1 ≤ lenv) (hlen_le : lenv ≤ 258)
    (hdist_ge : 1 ≤ distv) (hdist_le : distv ≤ 32768)
    (hout_fit : outPos + lenv ≤ outCap)
    (hwin_lt63 : winOff + whave < 2 ^ 63)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_from : rv.fromPtr = .ptr wb (Int64.ofNat winOff))
    (hrv_wnext : rv.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits wnext))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits op1))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hk : ∀ m' outPos' fbId' fromPos' op' len',
      outPos ≤ outPos' →
      outPos' + len' = outPos + lenv →
      1 ≤ len' →
      len' < 2 ^ 32 →
      CursorBuf m' ob begPos outPos' outCap →
      MemMutRange m m' ob outPos outPos' →
      SrcBuf m' ob begPos outPos' fbId' fromPos' len' →
      k.normal
        { regs := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with fromPtr := .ptr fbId' (Int64.ofNat fromPos') }
            with outPtr := .ptr ob (Int64.ofNat outPos') }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      [AnnStmt.expr (.assign .addEq (.var "from") (.binary .sub (.var "wnext") (.var "op"))),
       .ifStmt (.binary .lt (.var "op") (.var "len"))
         (.block [
           .expr (.assign .subEq (.var "len") (.var "op")),
           inffastDecOpFBAnn,
           .expr (.assign .eq (.var "from") (.binary .sub (.var "out") (.var "dist"))) ])
         none] := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hwnext_nat : (BitVec.ofNat IntKind.u32.bits wnext).toNat = wnext := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hwnext_u32]
  have hop1_nat : (BitVec.ofNat IntKind.u32.bits op1).toNat = op1 := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hlen_nat : (BitVec.ofNat IntKind.u32.bits lenv).toNat = lenv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hwb_c := hwb_ro; rcases hwb_c with ⟨wblk_m, hwb_m, _, hwb_m_sz, _⟩
  let fromPos1 := winOff + (wnext - op1)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
  rw [InffastRegs.lookup_from, hrv_from]; vc_unfold
  rw [InffastRegs.lookup_wnext, hrv_wnext]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  have hsub_wn : BitVec.ofNat IntKind.u32.bits wnext - BitVec.ofNat IntKind.u32.bits op1 =
      BitVec.ofNat IntKind.u32.bits (wnext - op1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hwnext_nat, hop1_nat, BitVec.toNat_ofNat, hu32_bits,
      Nat.mod_eq_of_lt (by omega : wnext - op1 < 2 ^ 32),
      show 2 ^ 32 - op1 + wnext = 2 ^ 32 + (wnext - op1) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsub_wn, InffastRegs.lookup_from, hrv_from]
  dsimp only [vcDiscardAssignStepCont, Sem.assignOpToBin?]
  have hwinOff_64 : (Int64.ofNat winOff).toInt = winOff := int64_ofNat_toInt (by omega)
  rw [vcBinary_ptr_add_u32 (k := wnext - op1) rfl rfl rfl hwb_m (by rw [hwinOff_64]; omega)
    (by rw [hwinOff_64]; omega) (by omega)]
  simp only [vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped, val_ptr_ne_undef, true_and]
  have hadd_64 : Int64.ofInt ((Int64.ofNat winOff).toInt + ↑(wnext - op1)) =
      Int64.ofNat fromPos1 := by
    apply int64_eq_of_toInt_eq
    rw [hwinOff_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]
    dsimp only [fromPos1]; omega
  rw [hadd_64]
  refine ⟨Or.inr ⟨wb, _, rfl⟩, ?_⟩
  dsimp only [vcBindVal]
  intro off_f hoff_f; subst hoff_f
  rw [InffastRegs.set_from]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  rw [InffastRegs.lookup_len, hrv_len]; vc_unfold
  by_cases hop_lt : op1 < lenv
  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits lenv).toNat := by
      rw [hop1_nat, hlen_nat]; omega
    simp only [hlt_i, decide_true, ↓reduceIte]
    constructor
    · intro _
      rw [vcStmtGen_block_cons_mk]
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_len]
      dsimp only [vcDiscardAssignVarCont]; vc_unfold
      rw [InffastRegs.lookup_op]; dsimp only [vcVarCont]; vc_unfold
      rw [InffastRegs.lookup_len]
      simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
      have hlen_sub : BitVec.ofNat IntKind.u32.bits lenv - BitVec.ofNat IntKind.u32.bits op1 =
          BitVec.ofNat IntKind.u32.bits (lenv - op1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hlen_nat, hop1_nat, BitVec.toNat_ofNat, hu32_bits,
          Nat.mod_eq_of_lt (by omega : lenv - op1 < 2 ^ 32),
          show 2 ^ 32 - op1 + lenv = 2 ^ 32 + (lenv - op1) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlen_sub]; vc_unfold
      refine ⟨⟨_, rfl⟩, ?_⟩; rintro bv' rfl
      have hcb_c := hcb; rcases hcb_c with ⟨_, _, _, hbeg_le, _, _, _⟩
      rw [InffastRegs.set_len]
      dsimp only
      let rv1 : InffastRegs :=
        { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
            with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
          with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op1)) }
      change vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy _
        { regs := rv1.toEnv, stack := [], mem := m, os := os } inffastDecOpFBAnn
      refine inffast_decop_copy_fb_vc (rv := rv1)
        hcb hwb_ro (by dsimp [fromPos1]; omega)
        (by dsimp [fromPos1]; omega) hop1_ge (by omega) (by omega)
        (by dsimp only [rv1]; exact hrv_out) rfl rfl ?_
      intro m1 hcb1 hmut1 hwb_ro1
      refine inffast_set_from_sub_out_dist_vc hcb1 (by omega) (by omega) rfl hrv_dist ?_
      rw [vcStmtListGen_nil_mk]
      simp only [symState_exitBlock_mk,
        show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
        Nat.sub_self, List.drop_zero]
      have hrv_s_eq :
          { { { { { { rv with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op1)) }
                with outPtr := .ptr ob (Int64.ofNat (outPos + op1)) }
              with fromPtr := .ptr wb (Int64.ofNat (fromPos1 + op1)) }
            with op := .int .u32 0 }
          with fromPtr := .ptr ob (Int64.ofNat (outPos + op1 - distv)) } =
          { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits (lenv - op1)) }
            with fromPtr := .ptr ob (Int64.ofNat (outPos + op1 - distv)) }
          with outPtr := .ptr ob (Int64.ofNat (outPos + op1)) } := by
        cases rv; rfl
      dsimp only at hrv_s_eq ⊢
      rw [hrv_s_eq]
      exact hk m1 (outPos + op1) ob (outPos + op1 - distv) 0 (lenv - op1)
        (by omega) (by omega) (by omega) (by omega) hcb1 hmut1
        (Or.inl ⟨rfl, by omega, by omega⟩)
    · intro hbad; exfalso; exact hbad (by decide)
  · have hlt_i : ¬ (((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits lenv).toNat) := by
      rw [hop1_nat, hlen_nat]; omega
    simp only [hlt_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hbad; exfalso; exact hbad rfl
    · intro _
      have hrv_s_eq :
          { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
            with fromPtr := .ptr wb (Int64.ofNat (winOff + (wnext - op1))) } =
          { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenv) }
            with fromPtr := .ptr wb (Int64.ofNat fromPos1) }
          with outPtr := .ptr ob (Int64.ofNat outPos) } := by
        dsimp only [fromPos1]
        cases rv
        simp only [InffastRegs.mk.injEq, and_self, true_and, and_true] at hrv_out ⊢
        exact hrv_out
      dsimp only at hrv_s_eq ⊢
      rw [hrv_s_eq]
      exact hk m outPos wb fromPos1 op1 lenv (Nat.le_refl _) rfl hlen_ge (by omega)
        hcb (MemMutRange.refl m ob outPos outPos)
        (Or.inr ⟨winOff, winOff + whave, hwb_ro, by dsimp [fromPos1]; omega,
          by dsimp [fromPos1]; omega⟩)

theorem inflate_fast_copy_window_fb_vc {prog : Prog} {gEnv : Env} {m0_g : Mem} {os0_g : OSState}
    (h : InitLibzAllProps prog gEnv m0_g os0_g)
    {contracts : ContractEnv} {retTy : CTy} {k : ContPost}
    {m0 m : Mem} {os : OSState} {rv : InffastRegs}
    {sb stBid ob : BlockId} {soff outOff0 : Int64}
    {begPos outPos outCap wsize wnext whave op0 lenv distv : Nat}
    {strmVals stateVals : FieldVals}
    (hm_next : m0.nextBlock ≤ m.nextBlock)
    (hsb_lt : sb < m0.nextBlock) (hob_lt : ob < m0.nextBlock) (hst_lt : stBid < m0.nextBlock)
    (hsb_st : sb ≠ stBid) (hsb_ob : sb ≠ ob) (hst_ob : stBid ≠ ob)
    (hob0_some : (m0.blocks ob).isSome = true)
    (hmut_ob : MemMutRange m0 m ob outOff0.toInt.toNat outCap)
    (hcb : CursorBuf m ob begPos outPos outCap)
    (hwsize_u32 : wsize < 2 ^ 32) (hwsize_le : wsize ≤ 32768)
    (hwnext_le_wh : wnext ≤ whave)
    (hwh_le_ws : whave ≤ wsize)
    (hwh_eq_ws : wnext < whave → whave = wsize)
    (hop0_eq : op0 = outPos - begPos) (hop0_u32 : op0 < 2 ^ 32)
    (hlen_ge : 3 ≤ lenv) (hlen_le : lenv ≤ 258)
    (hdist_ge : 1 ≤ distv) (hdist_le : distv ≤ 32768)
    (hout_fit : outPos + lenv ≤ outCap)
    (hwin_case : whave = 0 ∨ ∃ wb winOff,
      ROByteBuf m wb winOff (winOff + whave) ∧
      rv.window = .ptr wb (Int64.ofNat winOff) ∧
      winOff + wsize < 2 ^ 63)
    (hstrm0 : StructAt prog.tags m0 sb soff zStreamSchema true strmVals)
    (hstrm_state : strmVals "state" = some (.ptr stBid 0))
    (hstate0 : StructAt prog.tags m0 stBid 0 inflateStateSchema true stateVals)
    (hstate_sane : stateVals "sane" = some (.int .i32 1))
    (hrv_strm : rv.strm = .ptr sb soff)
    (hrv_state : rv.state = .ptr stBid 0)
    (hrv_out : rv.outPtr = .ptr ob (Int64.ofNat outPos))
    (hrv_wsize : rv.wsize = .int .u32 (BitVec.ofNat IntKind.u32.bits wsize))
    (hrv_wnext : rv.wnext = .int .u32 (BitVec.ofNat IntKind.u32.bits wnext))
    (hrv_whave : rv.whave = .int .u32 (BitVec.ofNat IntKind.u32.bits whave))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits op0))
    (hrv_len : rv.len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenv))
    (hrv_dist : rv.dist = .int .u32 (BitVec.ofNat IntKind.u32.bits distv))
    (hk_norm : ∀ m' op' len' from',
      CursorBuf m' ob begPos (outPos + lenv) outCap →
      MemMutRange m m' ob outPos (outPos + lenv) →
      k.normal
        { regs := { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op') }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len') }
            with fromPtr := from' }
            with outPtr := .ptr ob (Int64.ofNat (outPos + lenv)) }.toEnv,
          stack := [], mem := m', os := os })
    (hk_bad : ∀ m' strmVals' stateVals',
      m0.nextBlock ≤ m'.nextBlock →
      LocalEffect m0 m' os os
        (inffastMutRanges sb soff ob outOff0 outCap stBid)
        (fun _ => False) (fun _ => False) (fun _ => False) →
      StructAt prog.tags m' sb soff zStreamSchema true strmVals' →
      strmVals' "state" = some (.ptr stBid 0) →
      StructAt prog.tags m' stBid 0 inflateStateSchema true stateVals' →
      stateVals' "mode" = some (.int .u32 (BitVec.ofNat 32 16209)) →
      stateVals' "sane" = some (.int .i32 1) →
      (∃ msg bmsg, strmVals' "msg" = some msg ∧ msg = .ptr bmsg 0 ∧
        bmsg ≠ ob ∧ bmsg ≠ sb ∧ bmsg ≠ stBid ∧ CString m' msg ∧
        ∃ blk, m'.blocks bmsg = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ m0.nextBlock ≤ bmsg) →
      CursorBuf m' ob begPos outPos outCap →
      (∀ x, x ≠ sb → x ≠ stBid → (m.blocks x).isSome = true → m'.blocks x = m.blocks x) →
      k.onBreak
        { regs := { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits (distv - op0)) }.toEnv,
          stack := [], mem := m', os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      inffastCopyWinFBAnn := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hdist_nat : (BitVec.ofNat IntKind.u32.bits distv).toNat = distv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hop0_nat : (BitVec.ofNat IntKind.u32.bits op0).toNat = op0 := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hop0_u32]
  have hwh_nat : (BitVec.ofNat IntKind.u32.bits whave).toNat = whave := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hwn_nat : (BitVec.ofNat IntKind.u32.bits wnext).toNat = wnext := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  dsimp only [inffastCopyWinFBAnn]
  rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
  rw [InffastRegs.lookup_dist, hrv_dist]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  by_cases hgt : distv > op0
  · have hgt_i : ((BitVec.ofNat IntKind.u32.bits distv).toNat : Int) >
        (BitVec.ofNat IntKind.u32.bits op0).toNat := by
      rw [hdist_nat, hop0_nat]; omega
    simp only [hgt_i, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
    rw [vcStmtGen_block_cons_mk]
    -- op = dist - op
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_op, hrv_op]; dsimp only [vcDiscardAssignVarCont]; vc_unfold
    rw [InffastRegs.lookup_dist, hrv_dist]; dsimp only [vcVarCont]; vc_unfold
    rw [InffastRegs.lookup_op, hrv_op]; dsimp only [vcVarCont]; vc_unfold
    rw [InffastRegs.lookup_op]
    simp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
    let op1 := distv - op0
    have hop1_sub : BitVec.ofNat IntKind.u32.bits distv - BitVec.ofNat IntKind.u32.bits op0 =
        BitVec.ofNat IntKind.u32.bits op1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hdist_nat, hop0_nat, BitVec.toNat_ofNat, hu32_bits,
        Nat.mod_eq_of_lt (by omega : op1 < 2 ^ 32),
        show 2 ^ 32 - op0 + distv = 2 ^ 32 + op1 by dsimp [op1]; omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨_, rfl⟩, ?_⟩; intro bv_op1 hbv_op1
    have hbv_op1_eq : bv_op1 = BitVec.ofNat IntKind.u32.bits op1 := by
      rw [hbv_op1, hop1_sub]
    rw [hbv_op1_eq, InffastRegs.set_op]
    have hop1_nat : (BitVec.ofNat IntKind.u32.bits op1).toNat = op1 := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    -- if (op > whave)
    rw [InffastRegs.lookup_op]; dsimp only [vcVarCont]; vc_unfold
    rw [InffastRegs.lookup_whave, hrv_whave]; vc_unfold
    by_cases hgt_wh : op1 > whave
    · have hgt_wh_i : ((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) >
          (BitVec.ofNat IntKind.u32.bits whave).toNat := by
        rw [hop1_nat, hwh_nat]; omega
      simp only [hgt_wh_i, decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
      rw [vcStmtGen_ifStmt_none_mk]
      vc_unfold_to_loop
      have hstate : StructAt prog.tags m stBid 0 inflateStateSchema true stateVals :=
        hstate0.of_memMut_ne hmut_ob hst_ob
      have hinf_ok : StructLayoutOK prog.tags inflateStateSchema := h.prog_tags_eq ▸ inflateStateLayoutOK
      rw [vcExprR_arrow_mk, vcExprR_var_mk, InffastRegs.lookup_state, hrv_state]
      dsimp only [vcVarCont_some]
      simp only [val_ptr_ne_undef, List.not_mem_nil, not_false_eq_true, true_and]
      refine ⟨by decide, ?_⟩
      dsimp only [infStatePtrTy, CTy.decay, CTy.unqual]
      rw [StructLayoutOK.fieldLayout?_some hinf_ok (sty := .structTy "inflate_state")
        (fd := ⟨"sane", 8312, .int .i32, 4, 4⟩) rfl rfl]
      dsimp only
      refine StructAt.vc_read_match_by_mem hstate (fd := ⟨"sane", 8312, .int .i32, 4, 4⟩)
        (by simp [inflateStateSchema]) rfl (by simp only [Int64.toInt_zero]) (by decide)
        (by intro _ h; cases h) hstate_sane ?_
      dsimp only [vcBranch]
      have h1_ne : (1 : BitVec IntKind.i32.bits) ≠ 0 := bv_i32_one_ne_zero
      refine ⟨fun _ => ?_, fun hbad => False.elim (hbad h1_ne)⟩
      rw [vcStmtGen_block_cons_mk]
      refine inffast_msg_bad_vc h (stmtRest := []) (str := "invalid distance too far back")
        (by decide) (by decide) hm_next hsb_lt hob_lt hst_lt hsb_st hsb_ob hst_ob hob0_some
        hmut_ob hcb hstrm0 hstrm_state hstate0 hstate_sane hrv_strm rfl ?_
      intro m' strmVals' stateVals' hm' heff hstrm' hst_s' hstate' hmode' hsane' hmsg' hcb' hpres'
      simp only [symState_exitBlock_mk,
        show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
        Nat.sub_self, List.drop_zero]
      rw [← hrv_whave, ← hrv_state]
      exact hk_bad m' strmVals' stateVals' hm' heff hstrm' hst_s' hstate' hmode' hsane' hmsg' hcb' hpres'
    · -- op1 ≤ whave
      have hgt_wh_i : ¬ (((BitVec.ofNat IntKind.u32.bits op1).toNat : Int) >
          (BitVec.ofNat IntKind.u32.bits whave).toNat) := by
        rw [hop1_nat, hwh_nat]; omega
      simp only [hgt_wh_i, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
      rcases hwin_case with hwh0 | ⟨wb, winOff, hwb_ro, hrv_win, hwin_lt63⟩
      · exfalso; omega
      -- from = window
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
      rw [InffastRegs.lookup_from]; dsimp only [vcDiscardAssignVarCont]; vc_unfold
      rw [InffastRegs.lookup_window, hrv_win]; dsimp only [vcVarCont]; vc_unfold
      rw [InffastRegs.lookup_from]
      dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
      refine ⟨rfl, Or.inr ⟨wb, _, rfl⟩, ?_⟩
      intro off_w hoff_w; subst hoff_w
      rw [InffastRegs.set_from]
      -- Define unified post-window-copy continuation
      let contAfterWin :
          ∀ m1 outPos1 fbId1 fromPos1 op1' len1',
            outPos ≤ outPos1 →
            outPos1 + len1' = outPos + lenv →
            1 ≤ len1' →
            len1' < 2 ^ 32 →
            CursorBuf m1 ob begPos outPos1 outCap →
            MemMutRange m m1 ob outPos outPos1 →
            SrcBuf m1 ob begPos outPos1 fbId1 fromPos1 len1' →
            vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy
              { k with
                normal := fun s' => k.normal (s'.exitBlock rv.toEnv.length 0)
                onBreak := fun s' => k.onBreak (s'.exitBlock rv.toEnv.length 0)
                onContinue := fun s' => k.onContinue (s'.exitBlock rv.toEnv.length 0)
                onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock rv.toEnv.length 0) }
              { regs := { { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                  with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                  with outPtr := .ptr ob (Int64.ofNat outPos1) }
                  with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }.toEnv,
                stack := [], mem := m1, os := os }
              [inffastCopyTriplesWhileFBAnn,
               AnnStmt.ofCStmt inffastCopyTailLt3Stmt] := by
        intro m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge hlen1_u32 hcb1 hmut1 hsrc1
        refine inffast_copy_while_tail_fb_vc hcb1 hsrc1 hlen1_u32 (by omega) rfl rfl rfl ?_
        intro m2 len2' fromPos2 hcb2 hmut2
        dsimp only
        rw [symState_exitBlock_mk]
        simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
          List.length_nil, Nat.sub_self, List.drop_zero]
        have hmut2' : MemMutRange m1 m2 ob outPos1 (outPos + lenv) := by
          rwa [show outPos1 + len1' = outPos + lenv by omega] at hmut2
        have hmut_tot : MemMutRange m m2 ob outPos (outPos + lenv) :=
          memMutRange_trans_step hmut1 hmut2' hle_out (by omega)
        have hrv_f_eq :
            { { { { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                          with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                        with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                      with outPtr := .ptr ob (Int64.ofNat outPos1) }
                  with outPtr := .ptr ob (Int64.ofNat (outPos1 + len1')) }
                with fromPtr := .ptr fbId1 (Int64.ofNat fromPos2) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len2') } =
            { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len2') }
              with fromPtr := .ptr fbId1 (Int64.ofNat fromPos2) }
            with outPtr := .ptr ob (Int64.ofNat (outPos + lenv)) } := by
          rw [show outPos1 + len1' = outPos + lenv by omega]
        rw [hrv_f_eq]
        rw [show outPos1 + len1' = outPos + lenv by omega] at hcb2
        exact hk_norm m2 op1' len2' (.ptr fbId1 (Int64.ofNat fromPos2)) hcb2 hmut_tot
      -- if (wnext == 0)
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_some_mk]; vc_unfold
      rw [InffastRegs.lookup_wnext, hrv_wnext]; vc_unfold
      by_cases hwn0 : wnext = 0
      · have hwn0_eq : ((BitVec.ofNat IntKind.u32.bits wnext).toNat : Int) =
            ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int) := by
          rw [hwn_nat, hwn0]; rfl
        simp only [beq_self_eq_true, hwn0_eq, decide_true, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
        rw [vcStmtGen_block_cons_mk]
        have hwh_eq0 : whave = wsize := hwh_eq_ws (by omega)
        -- Actually wait: if wnext = 0 and whave = 0? Here 1 ≤ op1 ≤ whave, so wnext < whave!
        refine inffast_copy_win_fb_wnext0_vc hcb hwb_ro hwsize_u32 hwsize_le hwh_eq0
          (by dsimp [op1]; omega) (by dsimp [op1]; omega) (by omega) (by dsimp [op1]; omega)
          (by omega) hlen_le hdist_ge hdist_le hout_fit hwin_lt63 hrv_out rfl hrv_wsize rfl
          hrv_len hrv_dist ?_
        intro m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge hlen1_u32 hcb1 hmut1 hsrc1
        dsimp only
        rw [symState_exitBlock_mk]
        simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
          List.length_nil, Nat.sub_self, List.drop_zero]
        have hcont := contAfterWin m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge
          hlen1_u32 hcb1 hmut1 hsrc1
        have hrv_c_eq :
            { { { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
                      with fromPtr := .ptr wb (Int64.ofNat winOff) }
                    with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
              with outPtr := .ptr ob (Int64.ofNat outPos1) } =
            { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                  with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
              with outPtr := .ptr ob (Int64.ofNat outPos1) } := by
          cases rv; rfl
        rw [← hrv_whave, ← hrv_wnext, ← hrv_win]
        dsimp only at hrv_c_eq
        rwa [hrv_c_eq]
      · have hwn0_ne : ((BitVec.ofNat IntKind.u32.bits wnext).toNat : Int) ≠
            ((BitVec.ofInt IntKind.u32.bits 0).toNat : Int) := by
          rw [hwn_nat]; simp; omega
        simp only [beq_iff_eq, hwn0_ne, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
        rw [vcStmtGen_ifStmt_some_mk]; vc_unfold
        rw [InffastRegs.lookup_wnext]; vc_unfold
        rw [InffastRegs.lookup_op]; vc_unfold
        by_cases hwn_lt : wnext < op1
        · have hwn_lt_i : ((BitVec.ofNat IntKind.u32.bits wnext).toNat : Int) <
              (BitVec.ofNat IntKind.u32.bits op1).toNat := by
            rw [hwn_nat, hop1_nat]; omega
          simp only [hwn_lt_i, decide_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
          rw [vcStmtGen_block_cons_mk]
          have hwh_eq_lt : whave = wsize := hwh_eq_ws (by omega)
          refine inffast_copy_win_fb_wnext_lt_vc hcb hwb_ro hwsize_u32 hwsize_le hwn0 hwn_lt
            hwnext_le_wh hwh_eq_lt (by dsimp [op1]; omega) (by omega) (by dsimp [op1]; omega)
            (by omega) hlen_le hdist_ge hdist_le hout_fit hwin_lt63 hrv_out rfl rfl
            hrv_wsize rfl rfl hrv_len hrv_dist ?_
          intro m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge hlen1_u32 hcb1 hmut1 hsrc1
          dsimp only
          rw [symState_exitBlock_mk]
          simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
            List.length_nil, Nat.sub_self, List.drop_zero]
          have hcont := contAfterWin m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge
            hlen1_u32 hcb1 hmut1 hsrc1
          have hrv_c_eq :
              { { { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
                        with fromPtr := .ptr wb (Int64.ofNat winOff) }
                      with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                  with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                with outPtr := .ptr ob (Int64.ofNat outPos1) } =
              { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                    with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                with outPtr := .ptr ob (Int64.ofNat outPos1) } := by
            cases rv; rfl
          rw [← hrv_whave, ← hrv_wnext, ← hrv_win]
          dsimp only at hrv_c_eq
          rwa [hrv_c_eq]
        · have hwn_ge_i : ¬ (((BitVec.ofNat IntKind.u32.bits wnext).toNat : Int) <
              (BitVec.ofNat IntKind.u32.bits op1).toNat) := by
            rw [hwn_nat, hop1_nat]; omega
          simp only [hwn_ge_i, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
          rw [vcStmtGen_block_cons_mk]
          refine inffast_copy_win_fb_wnext_ge_vc hcb hwb_ro (by omega) hwnext_le_wh
            (by dsimp [op1]; omega) (by omega) (by dsimp [op1]; omega) (by dsimp [op1]; omega)
            (by omega) hlen_le hdist_ge hdist_le hout_fit (by omega) hrv_out rfl rfl
            rfl hrv_len hrv_dist ?_
          intro m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge hlen1_u32 hcb1 hmut1 hsrc1
          dsimp only
          rw [symState_exitBlock_mk]
          simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
            List.length_nil, Nat.sub_self, List.drop_zero]
          have hcont := contAfterWin m1 outPos1 fbId1 fromPos1 op1' len1' hle_out hsum hlen1_ge
            hlen1_u32 hcb1 hmut1 hsrc1
          have hrv_c_eq :
              { { { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1) }
                        with fromPtr := .ptr wb (Int64.ofNat winOff) }
                      with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                    with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                  with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                with outPtr := .ptr ob (Int64.ofNat outPos1) } =
              { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op1') }
                    with fromPtr := .ptr fbId1 (Int64.ofNat fromPos1) }
                  with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
                with outPtr := .ptr ob (Int64.ofNat outPos1) } := by
            cases rv; rfl
          rw [← hrv_whave, ← hrv_wnext, ← hrv_win]
          dsimp only at hrv_c_eq
          rwa [hrv_c_eq]
  · -- distv ≤ op0
    have hgt_i : ¬ (((BitVec.ofNat IntKind.u32.bits distv).toNat : Int) >
        (BitVec.ofNat IntKind.u32.bits op0).toNat) := by
      rw [hdist_nat, hop0_nat]; omega
    simp only [hgt_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
    rw [vcStmtGen_block_cons_mk]
    refine inffast_set_from_sub_out_dist_vc hcb (by omega) (by omega) hrv_out hrv_dist ?_
    have hbeg_le_out : begPos ≤ outPos := by rcases hcb with ⟨_, _, _, h, _⟩; exact h
    have hsrc_ob : SrcBuf m ob begPos outPos ob (outPos - distv) lenv :=
      Or.inl ⟨rfl, by clear hwin_case hk_norm hk_bad; omega, by clear hwin_case hk_norm hk_bad; omega⟩
    rw [vcStmtListGen_cons_mk]
    refine inffast_copy_triples_do_fb_vc hcb hsrc_ob hlen_ge (by omega) hout_fit hrv_out rfl hrv_len ?_
    intro begPos0 outCap0 m1 outPos1 fromPos1 len1' hbeg0_le hout1_fit hlen1_le2 hlen1_le hout1_sum hfrom1_sum hcb1 hmut1 hsrc1
    dsimp only
    refine inffast_copy_tail_lt3_vc
      (rv := { { { { rv with fromPtr := .ptr ob (Int64.ofNat (outPos - distv)) }
                   with outPtr := .ptr ob (Int64.ofNat outPos1) }
                 with fromPtr := .ptr ob (Int64.ofNat fromPos1) }
               with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') })
      hcb1 hsrc1 hlen1_le2 hout1_fit rfl rfl rfl ?_
    intro m2 outPos2 fromPos2 hout2_eq hcb2 hmut2
    dsimp only
    simp only [symState_exitBlock_mk,
      show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero]
    have hmut2' : MemMutRange m1 m2 ob outPos1 (outPos + lenv) := by
      rwa [show outPos2 = outPos + lenv by omega] at hmut2
    have hmut_tot : MemMutRange m m2 ob outPos (outPos + lenv) :=
      memMutRange_trans_step hmut1 hmut2' (by omega) (by omega)
    have hrv_s_eq :
        { { { { { { rv with fromPtr := .ptr ob (Int64.ofNat (outPos - distv)) }
                  with outPtr := .ptr ob (Int64.ofNat outPos1) }
                with fromPtr := .ptr ob (Int64.ofNat fromPos1) }
              with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
            with outPtr := .ptr ob (Int64.ofNat outPos2) }
          with fromPtr := .ptr ob (Int64.ofNat fromPos2) } =
        { { { { rv with op := .int .u32 (BitVec.ofNat IntKind.u32.bits op0) }
            with len := .int .u32 (BitVec.ofNat IntKind.u32.bits len1') }
          with fromPtr := .ptr ob (Int64.ofNat fromPos2) }
        with outPtr := .ptr ob (Int64.ofNat (outPos + lenv)) } := by
      rw [show outPos2 = outPos + lenv by omega]
      cases rv
      simp only [InffastRegs.mk.injEq, and_self, true_and, and_true] at hrv_op ⊢
      exact hrv_op
    rw [hrv_s_eq]
    rw [show outPos2 = outPos + lenv by omega] at hcb2
    have hcb2_re : CursorBuf m2 ob begPos (outPos + lenv) outCap :=
      cursorBuf_reanchor hcb hcb2 hmut_tot hbeg0_le (by omega) hout_fit
    exact hk_norm m2 op0 len1' (.ptr ob (Int64.ofNat fromPos2)) hcb2_re hmut_tot

theorem vcBinary_shl_u64_u32 {cfg tags m} (bv1 : BitVec IntKind.u64.bits) (sh : Nat)
    (hsh : sh < 64) {t1 t2 : CTy} (ht1 : t1.unqual = .int .u64) (ht2 : t2.unqual = .int .u32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl
        (.int .u64 bv1) t1 (.int .u32 (BitVec.ofNat IntKind.u32.bits sh)) t2 K =
      K (.int .u64 (bv1 <<< sh)) (.int .u64) := by
  have hmk := vcBinary_int_mk (cfg := cfg) (tags := tags) (m := m) (op := .shl)
    (k1 := .u64) (k2 := .u32) (bv1 := bv1) (bv2 := BitVec.ofNat IntKind.u32.bits sh)
    (t1 := t1) (t2 := t2) (K := K)
  rw [intKind?_of_unqual_int ht1, intKind?_of_unqual_int ht2] at hmk
  dsimp only [vcBinaryIntCont] at hmk
  have hshl : (BinOp.shl == .shl || BinOp.shl == .shr) = true := rfl
  have hshl' : (BinOp.shl == .shl) = true := rfl
  have hprom : IntKind.u64.promote = .u64 := rfl
  rw [hshl, ite_bool_true, hprom,
    vcShiftBody_u64, hshl', ite_bool_true] at hmk
  have hu32 : IntKind.u32.bits = 32 := rfl
  have hv2 : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits sh) = sh := by
    simp [valIntNum, IntKind.signed, BitVec.toNat_ofNat, hu32, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
  have hbv1 : BitVec.ofInt IntKind.u64.bits (valIntNum .u64 bv1) = bv1 := bv_ofInt_valIntNum .u64 bv1
  rw [hv2, hbv1, Int.toNat_natCast] at hmk
  have h0sh : (0 : Int) ≤ sh ∧ (sh : Int) < 64 := by omega
  simp only [h0sh, true_and] at hmk
  exact hmk

theorem inffast_refill_byte_step_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ib : BlockId} {inLo inPos inCap bits : Nat} {holdv : BitVec 64}
    {stmtRest : List AnnStmt}
    (hro : ROByteBuf m ib inLo inCap)
    (hin_ge : inLo ≤ inPos) (hin_lt : inPos < inCap)
    (hbits_lt : bits < 64)
    (hrv_in : rv.inPtr = .ptr ib (Int64.ofNat inPos))
    (hrv_hold : rv.hold = .int .u64 holdv)
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hk : ∀ holdv' : BitVec 64,
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { { { rv with inPtr := .ptr ib (Int64.ofNat (inPos + 1)) }
            with hold := .int .u64 holdv' }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits (bits + 8)) }.toEnv,
          stack := [], mem := m, os := os }
        stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.expr (.assign .addEq (.var "hold")
          (.binary .shl (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "in"))))) (.var "bits"))) ::
       AnnStmt.expr (.assign .addEq (.var "bits") (.lit 8 .i32 .none .dec none)) ::
       stmtRest) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hro_c := hro; rcases hro_c with ⟨blk_m, hb_m, hlo_m, hsz_m, _⟩
  have hlt63 := blk_m.sizeLt; rw [ptrDiffLimit_val] at hlt63
  have hin_64 : (Int64.ofNat inPos).toInt = inPos := int64_ofNat_toInt (by omega)
  have hadd_64 : Int64.ofInt ((Int64.ofNat inPos).toInt + 1) = Int64.ofNat (inPos + 1) := by
    apply int64_eq_of_toInt_eq
    rw [hin_64, int64_ofInt_toInt (by omega) (by omega), int64_ofNat_toInt (by omega)]; omega
  have hptr_add := hro.evalPtrAdd_nat (cfg := zlibPointerConfig) (tags := prog.tags)
    (el := (CTy.int .u8).const_) (k := 1) hin_64 (by omega) rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold_to_loop
  rw [InffastRegs.lookup_hold, hrv_hold]; vc_unfold_to_loop
  rw [InffastRegs.lookup_in, hrv_in]; vc_unfold_to_loop
  simp only [Sem.applyBinary, Sem.valAsInt?, IntKind.signed, CTy.isPtr, CTy.unqual,
    Bool.true_or, ↓reduceIte, show (BitVec.ofInt IntKind.i32.bits 1).toInt = (1 : Int) from rfl]
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, hptr_add]
  dsimp only [Option.map_some, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨ib, _, rfl⟩, ?_⟩
  intro off' hoff'; subst hoff'
  rw [show (↑(1 : Nat) : Int) = (1 : Int) from rfl, hadd_64, InffastRegs.set_in]
  vc_unfold_to_loop
  obtain ⟨u, hread_u⟩ := hro.readByte (tags := prog.tags) (el := (CTy.int .u8).const_) hin_64 hin_ge hin_lt rfl
  unfold vcReadDerefPlace
  rw [show ((CTy.int .u8).const_).unqual = .int .u8 from rfl, hread_u]
  refine ⟨rfl, ⟨blk_m, hb_m⟩, fun _ hp => False.elim (List.not_mem_nil hp), ?_⟩
  vc_unfold_to_loop
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold_to_loop
  have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
  have hsh_range : 0 ≤ ((BitVec.ofNat IntKind.u32.bits bits).toNat : Int) ∧
      ((BitVec.ofNat IntKind.u32.bits bits).toNat : Int) < 64 := by
    rw [hbits_nat]; omega
  refine ⟨by decide, hsh_range, by decide, ?_⟩
  dsimp only [vcDiscardAssignStepCont]
  rw [InffastRegs.lookup_hold, hrv_hold]
  dsimp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]
  refine ⟨rfl, of_eq_true val_int_ne_undef, ?_⟩
  let holdv_u64 : BitVec IntKind.u64.bits := holdv
  change vcBinary zlibPointerConfig prog.tags m BinOp.add (.int .u64 holdv_u64) (.int .u64) _ (.int .u64) _
  vc_unfold
  dsimp only [ValScalarTyped, vcCast, vcPureCast?, vcBindVal]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro bv' rfl
  rw [InffastRegs.set_hold]
  let holdv' : BitVec IntKind.u64.bits :=
    holdv_u64 +
      (BitVec.ofInt IntKind.u64.bits (u.toBitVec.toNat : Int) <<<
        (BitVec.ofNat IntKind.u32.bits bits).toNat)
  cases stmtRest with
  | nil =>
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_bits]; vc_unfold
    rw [InffastRegs.lookup_bits]
    dsimp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
    have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hadd_bits : BitVec.ofNat IntKind.u32.bits bits +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt =
        BitVec.ofNat IntKind.u32.bits (bits + 8) := by
      apply BitVec.eq_of_toNat_eq
      have h8 : (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 := rfl
      rw [h8, BitVec.toNat_add, hbits_nat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32_bits]
      rfl
    rw [hadd_bits]; vc_unfold
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro bv_b rfl
    rw [InffastRegs.set_bits]
    dsimp only
    have hhk := hk holdv'
    rw [vcStmtListGen_nil_mk] at hhk
    exact hhk
  | cons s_r rs =>
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]; vc_unfold
    rw [InffastRegs.lookup_bits]; vc_unfold
    rw [InffastRegs.lookup_bits]
    dsimp only [vcDiscardAssignStepCont_some, Sem.assignOpToBin?]; vc_unfold
    have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
      rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt (by omega)]
    have hadd_bits : BitVec.ofNat IntKind.u32.bits bits +
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt =
        BitVec.ofNat IntKind.u32.bits (bits + 8) := by
      apply BitVec.eq_of_toNat_eq
      have h8 : (BitVec.ofInt IntKind.i32.bits 8).toInt = 8 := rfl
      rw [h8, BitVec.toNat_add, hbits_nat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32_bits]
      rfl
    rw [hadd_bits]; vc_unfold
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro bv_b rfl
    rw [InffastRegs.set_bits]
    dsimp only
    exact hk holdv'

theorem inffast_refill_fb1_stmt_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ib : BlockId} {inLo inPos inCap bits opv : Nat} {holdv : BitVec 64}
    (hro : ROByteBuf m ib inLo inCap)
    (hin_ge : inLo ≤ inPos)
    (hbits_u32 : bits < 2 ^ 32) (hop_u32 : opv < 2 ^ 32)
    (hneed : bits < opv → inPos < inCap ∧ bits < 64)
    (hrv_in : rv.inPtr = .ptr ib (Int64.ofNat inPos))
    (hrv_hold : rv.hold = .int .u64 holdv)
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hk : ∀ holdv' : BitVec 64,
      let inPos' := if bits < opv then inPos + 1 else inPos
      let bits' := if bits < opv then bits + 8 else bits
      k.normal
        { regs := { { { rv with inPtr := .ptr ib (Int64.ofNat inPos') }
            with hold := .int .u64 holdv' }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmt inffastRefillFB1Stmt) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hbits_u32]
  have hop_nat : (BitVec.ofNat IntKind.u32.bits opv).toNat = opv := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hop_u32]
  dsimp only [inffastRefillFB1Stmt, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack]
  rw [vcStmtGen_ifStmt_none_mk]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  rw [InffastRegs.lookup_op, hrv_op]; vc_unfold
  by_cases hlt : bits < opv
  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits bits).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits opv).toNat := by
      rw [hbits_nat, hop_nat]; omega
    simp only [hlt_i, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
    rw [vcStmtGen_block_cons_mk]
    obtain ⟨hin_lt, hbits_64⟩ := hneed hlt
    refine inffast_refill_byte_step_vc hro hin_ge hin_lt hbits_64 hrv_in hrv_hold hrv_bits ?_
    intro holdv'
    rw [vcStmtListGen_nil_mk]
    dsimp only
    rw [symState_exitBlock_mk]
    simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero]
    have hcont := hk holdv'
    dsimp only at hcont
    simp only [eq_true hlt, ↓reduceIte] at hcont
    exact hcont
  · have hlt_i : ¬ (((BitVec.ofNat IntKind.u32.bits bits).toNat : Int) <
        (BitVec.ofNat IntKind.u32.bits opv).toNat) := by
      rw [hbits_nat, hop_nat]; omega
    simp only [hlt_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
    have hcont := hk holdv
    dsimp only at hcont
    simp only [eq_false hlt, ↓reduceIte] at hcont
    have hrv_id :
        { { { rv with inPtr := .ptr ib (Int64.ofNat inPos) }
            with hold := .int .u64 holdv }
          with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits) } = rv := by
      cases rv
      simp only [InffastRegs.mk.injEq, and_self, true_and, and_true] at hrv_in hrv_hold hrv_bits ⊢
      exact ⟨hrv_in.symm, hrv_hold.symm, hrv_bits.symm⟩
    rwa [hrv_id] at hcont

theorem inffast_refill_fb1_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ib : BlockId} {inLo inPos inCap bits opv : Nat} {holdv : BitVec 64}
    {stmtRest : List AnnStmt}
    (hro : ROByteBuf m ib inLo inCap)
    (hin_ge : inLo ≤ inPos)
    (hbits_u32 : bits < 2 ^ 32) (hop_u32 : opv < 2 ^ 32)
    (hneed : bits < opv → inPos < inCap ∧ bits < 64)
    (hrv_in : rv.inPtr = .ptr ib (Int64.ofNat inPos))
    (hrv_hold : rv.hold = .int .u64 holdv)
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hrv_op : rv.op = .int .u32 (BitVec.ofNat IntKind.u32.bits opv))
    (hk : ∀ holdv' : BitVec 64,
      let inPos' := if bits < opv then inPos + 1 else inPos
      let bits' := if bits < opv then bits + 8 else bits
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { { { rv with inPtr := .ptr ib (Int64.ofNat inPos') }
            with hold := .int .u64 holdv' }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m, os := os }
        stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmt inffastRefillFB1Stmt :: stmtRest) := by
  cases stmtRest with
  | nil =>
    rw [vcStmtListGen_singleton_mk]
    exact inffast_refill_fb1_stmt_vc hro hin_ge hbits_u32 hop_u32 hneed
      hrv_in hrv_hold hrv_bits hrv_op
      (fun holdv' => by have h := hk holdv'; rw [vcStmtListGen_nil_mk] at h; exact h)
  | cons s_r rs =>
    rw [vcStmtListGen_cons_mk]
    exact inffast_refill_fb1_stmt_vc hro hin_ge hbits_u32 hop_u32 hneed
      hrv_in hrv_hold hrv_bits hrv_op hk

theorem inffast_refill_fb2_stmt_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ib : BlockId} {inLo inPos inCap bits : Nat} {holdv : BitVec 64}
    (hro : ROByteBuf m ib inLo inCap)
    (hin_ge : inLo ≤ inPos)
    (hbits_u32 : bits < 2 ^ 32)
    (hneed : bits < 15 → inPos + 1 < inCap)
    (hrv_in : rv.inPtr = .ptr ib (Int64.ofNat inPos))
    (hrv_hold : rv.hold = .int .u64 holdv)
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hk : ∀ holdv' : BitVec 64,
      let inPos' := if bits < 15 then inPos + 2 else inPos
      let bits' := if bits < 15 then bits + 16 else bits
      k.normal
        { regs := { { { rv with inPtr := .ptr ib (Int64.ofNat inPos') }
            with hold := .int .u64 holdv' }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m, os := os }) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmt inffastRefillFB2Stmt) := by
  have hu32_bits : IntKind.u32.bits = 32 := rfl
  have hbits_nat : (BitVec.ofNat IntKind.u32.bits bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, hu32_bits, Nat.mod_eq_of_lt hbits_u32]
  have h15_nat : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat = 15 := rfl
  dsimp only [inffastRefillFB2Stmt, AnnStmt.ofCStmt, AnnStmt.ofCStmtWithStack,
    AnnStmt.ofCStmtListWithStack]
  rw [vcStmtGen_ifStmt_none_mk]; vc_unfold
  rw [InffastRegs.lookup_bits, hrv_bits]; vc_unfold
  by_cases hlt : bits < 15
  · have hlt_i : ((BitVec.ofNat IntKind.u32.bits bits).toNat : Int) <
        (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat := by
      rw [hbits_nat, h15_nat]; omega
    simp only [hlt_i, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
    rw [vcStmtGen_block_cons_mk]
    have hin_lt2 := hneed hlt
    refine inffast_refill_byte_step_vc hro hin_ge (by omega) (by omega) hrv_in hrv_hold hrv_bits ?_
    intro holdv1
    refine inffast_refill_byte_step_vc hro (by omega) hin_lt2 (by omega) rfl rfl rfl ?_
    intro holdv2
    rw [vcStmtListGen_nil_mk]
    dsimp only
    rw [symState_exitBlock_mk]
    simp only [show ∀ r : InffastRegs, List.length r.toEnv = 27 from fun _ => rfl,
      List.length_nil, Nat.sub_self, List.drop_zero]
    have hrv_s_eq :
        { { { { { { rv with inPtr := .ptr ib (Int64.ofNat (inPos + 1)) }
                  with hold := .int .u64 holdv1 }
                with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits (bits + 8)) }
              with inPtr := .ptr ib (Int64.ofNat (inPos + 1 + 1)) }
            with hold := .int .u64 holdv2 }
          with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits (bits + 8 + 8)) } =
        { { { rv with inPtr := .ptr ib (Int64.ofNat (inPos + 2)) }
            with hold := .int .u64 holdv2 }
          with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits (bits + 16)) } := by
      rw [show inPos + 1 + 1 = inPos + 2 by omega, show bits + 8 + 8 = bits + 16 by omega]
    rw [hrv_s_eq]
    have hcont := hk holdv2
    dsimp only at hcont
    simp only [eq_true hlt, ↓reduceIte] at hcont
    exact hcont
  · have hlt_i : ¬ (((BitVec.ofNat IntKind.u32.bits bits).toNat : Int) <
        (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 15).toInt).toNat) := by
      rw [hbits_nat, h15_nat]; omega
    simp only [hlt_i, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
    have hcont := hk holdv
    dsimp only at hcont
    simp only [eq_false hlt, ↓reduceIte] at hcont
    have hrv_id :
        { { { rv with inPtr := .ptr ib (Int64.ofNat inPos) }
            with hold := .int .u64 holdv }
          with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits) } = rv := by
      cases rv
      simp only [InffastRegs.mk.injEq, and_self, true_and, and_true] at hrv_in hrv_hold hrv_bits ⊢
      exact ⟨hrv_in.symm, hrv_hold.symm, hrv_bits.symm⟩
    rwa [hrv_id] at hcont

theorem inffast_refill_fb2_vc {prog : Prog} {contracts : ContractEnv}
    {retTy : CTy} {k : ContPost}
    {rv : InffastRegs} {m : Mem} {os : OSState}
    {ib : BlockId} {inLo inPos inCap bits : Nat} {holdv : BitVec 64}
    {stmtRest : List AnnStmt}
    (hro : ROByteBuf m ib inLo inCap)
    (hin_ge : inLo ≤ inPos)
    (hbits_u32 : bits < 2 ^ 32)
    (hneed : bits < 15 → inPos + 1 < inCap)
    (hrv_in : rv.inPtr = .ptr ib (Int64.ofNat inPos))
    (hrv_hold : rv.hold = .int .u64 holdv)
    (hrv_bits : rv.bits = .int .u32 (BitVec.ofNat IntKind.u32.bits bits))
    (hk : ∀ holdv' : BitVec 64,
      let inPos' := if bits < 15 then inPos + 2 else inPos
      let bits' := if bits < 15 then bits + 16 else bits
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := { { { rv with inPtr := .ptr ib (Int64.ofNat inPos') }
            with hold := .int .u64 holdv' }
            with bits := .int .u32 (BitVec.ofNat IntKind.u32.bits bits') }.toEnv,
          stack := [], mem := m, os := os }
        stmtRest) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := rv.toEnv, stack := [], mem := m, os := os }
      (AnnStmt.ofCStmt inffastRefillFB2Stmt :: stmtRest) := by
  cases stmtRest with
  | nil =>
    rw [vcStmtListGen_singleton_mk]
    exact inffast_refill_fb2_stmt_vc hro hin_ge hbits_u32 hneed hrv_in hrv_hold hrv_bits
      (fun holdv' => by have h := hk holdv'; rw [vcStmtListGen_nil_mk] at h; exact h)
  | cons s_r rs =>
    rw [vcStmtListGen_cons_mk]
    exact inffast_refill_fb2_stmt_vc hro hin_ge hbits_u32 hneed hrv_in hrv_hold hrv_bits hk

end Zlib.Proof
