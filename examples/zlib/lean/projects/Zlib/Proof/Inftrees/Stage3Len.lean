import Zlib.Proof.Inftrees.Stage3Sub

/-!
# `inflate_table` Stage 3 Loop 8 Completeness & Statement 11 (`Zlib.Proof.InftreesStage3Len`)
-/

namespace Zlib.Proof.InftreesStage3

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees

local macro "vc_split" : tactic => `(tactic| (
  try simp only [vcBranch_i32_one, vcBranch_i32_zero]
  try simp only [vcBranch_ite_decide, vcBranch_ite_bool, vcBranch_bool_not, vcBranch_ite_int,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    bv32_ite_decide_ne_zero, bv32_ite_decide_eq_zero,
    ite_one_zero_ne_zero, bv32_ne_zero_iff, beq_iff_eq, Int.ofNat_inj,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor))

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)


structure Stage3StepProps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (mn mx root matchV : Nat) (baseV extraV : Val)
    (m m1 : Mem) (n : Nat) (w : Loop7Wit) : Prop where
  hmn1 : 1 ≤ mn
  hmn_r : mn ≤ root
  hr_mx : root ≤ mx
  hmx15 : mx ≤ 15
  hr_r0 : root ≤ ctx.root0
  hr_clamp : root = clampRoot ctx.root0 mn mx
  hc0_s2 : ctx.typeCode.toNat = 0 → mx ≤ 7 ∧ 2 ^ root ≤ 128 ∧ matchV = 20
  hc1_s2 : ctx.typeCode.toNat = 1 → 2 ^ root ≤ 1332 ∧ matchV = 257 ∧ baseV = .ptr ctx.b_lb 0 ∧ extraV = .ptr ctx.b_le 0
  hc2_s2 : ctx.typeCode.toNat = 2 → 2 ^ root ≤ 400 ∧ matchV = 0 ∧ baseV = .ptr ctx.b_db 0 ∧ extraV = .ptr ctx.b_de 0
  hT_pos : 0 < Tc ctx.f ctx.codesVal.toNat 15
  hmx_eq : mx = mxl ctx.f ctx.codesVal.toNat
  hfits : Fits ctx.f ctx.codesVal.toNat
  hcase : Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1)
  hcodesB : 1 ≤ ctx.codesVal.toNat ∧ ctx.codesVal.toNat ≤ 286
  hT_le : Tc ctx.f ctx.codesVal.toNat 15 ≤ ctx.codesVal.toNat
  hpow_r_le : 2 ^ root ≤ 2 ^ 15
  hpow_r_pos : 1 ≤ 2 ^ root
  hmatch_lt : matchV < 2 ^ 32
  hf_m : lenFn prog.tags m ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f
  hwr15 : w.root ≤ 15
  hwmx15 : w.maxV ≤ 15
  hw_sym_lt : w.sym < Tc ctx.f ctx.codesVal.toNat 15
  hn_eq : n = 288 - w.sym
  hw_len_at : w.len = lenAt ctx.f ctx.codesVal.toNat w.sym
  hw_huff_eq : w.huff = rev w.len (Math.Inftrees.val ctx.f ctx.codesVal.toNat w.sym)
  hw_curr1 : 1 ≤ w.curr
  hw_dc_le : w.drop + w.curr ≤ mx
  hw_len_le : w.len ≤ w.drop + w.curr
  hw_no_used : w.nextOff + 2 ^ w.curr = w.used
  hw_2r_used : 2 ^ root ≤ w.used
  hw_c0 : ctx.typeCode.toNat = 0 → w.used ≤ 128 ∧ w.used ≤ 2 ^ root + w.subtables * 2 ^ (mx - root) ∧
    (w.drop = 0 → w.subtables = 0) ∧
    (w.drop = root → 1 ≤ w.subtables ∧ 2 * (w.subtables - 1) ≤ w.grpStart ∧
      w.grpStart ≤ w.sym ∧ w.grpStart + 1 < Tc ctx.f ctx.codesVal.toNat 15 ∧
      pre ctx.f ctx.codesVal.toNat root (w.grpStart + 1) = pre ctx.f ctx.codesVal.toNat root w.grpStart ∧
      pre ctx.f ctx.codesVal.toNat root w.sym = pre ctx.f ctx.codesVal.toNat root w.grpStart)
  hw_c1 : ctx.typeCode.toNat = 1 → w.used ≤ 1332
  hw_c2 : ctx.typeCode.toNat = 2 → w.used ≤ 400
  hw_drop_cases : (w.drop = 0 ∧ w.nextOff = 0 ∧ w.curr = root ∧ w.low = 2 ^ 32 - 1 ∧ w.len ≤ root ∧ w.used = 2 ^ root) ∨
    (w.drop = root ∧ 2 ^ root ≤ w.nextOff ∧ root < w.len ∧
     w.low = w.huff % 2 ^ root ∧ w.low = rev root (pre ctx.f ctx.codesVal.toNat root w.sym) ∧
     w.curr = currOf ctx.f ctx.codesVal.toNat root w.grpStart ∧ w.grpStart ≤ w.sym ∧
     pre ctx.f ctx.codesVal.toNat root w.sym = pre ctx.f ctx.codesVal.toNat root w.grpStart ∧
     root < lenAt ctx.f ctx.codesVal.toNat w.grpStart ∧
     Math.Inftrees.val ctx.f ctx.codesVal.toNat w.grpStart % 2 ^ (lenAt ctx.f ctx.codesVal.toNat w.grpStart - root) = 0)
  heff_l7 : LocalEffect m m1 os os
    [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
    (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False)
  hcnt_l7 : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m1 fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l)
  hhere_l7 : ∃ hereVals, StructAt prog.tags m1 fr.hereBid 0 codeCTySchema true hereVals
  hcomp_l7 : Complete ctx.f ctx.codesVal.toNat →
    (∀ idx < 2 ^ root,
      (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat w.sym ∨ (w.drop = root ∧ idx = w.low)) →
      SlotValid prog.tags m1 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
      SlotValid prog.tags m1 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (w.drop = root → ∀ offset < 2 ^ w.curr,
      (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
        2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat w.sym →
      SlotValid prog.tags m1 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) (w.nextOff + offset))
  hw_used_cap : w.used ≤ ctx.cap
  hw_used_1332 : w.used ≤ 1332
  hw_len_b : 1 ≤ w.len ∧ w.len ≤ 15
  hw_drop_cases' : w.drop = 0 ∨ w.drop = root
  hw_ld_pos : 1 ≤ w.len - w.drop
  hw_huff_lt : w.huff < 2 ^ w.len
  hw_huff_16 : w.huff < 2 ^ 16
  heff_m1 : fr.eff m1
  hwork_m1 : ∀ i < Tc ctx.f ctx.codesVal.toNat 15,
    let wv := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
    readU16At prog.tags m1 ctx.wb ctx.woff i wv ∧ wv < ctx.codesVal.toNat ∧
    ctx.f wv = lenAt ctx.f ctx.codesVal.toNat i
  htp_m1 : Sem.readVal prog.tags m1 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff)
  hbp_m1 : Sem.readVal prog.tags m1 ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0))
  hhere_ne_tb : fr.hereBid ≠ ctx.tb
  hhere_ne_wb : fr.hereBid ≠ ctx.wb
  hhere_ne_tp : fr.hereBid ≠ ctx.tpb
  hhere_ne_bp : fr.hereBid ≠ ctx.bpb
  hcnt_ne_tb : fr.countBid ≠ ctx.tb
  hcnt_ne_wb : fr.countBid ≠ ctx.wb
  hcnt_ne_tp : fr.countBid ≠ ctx.tpb
  hcnt_ne_bp : fr.countBid ≠ ctx.bpb

noncomputable def mkKLoop7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost) (m : Mem) (rv_s2 : TableRegVals) (n : Nat) : ContPost :=
  { normal := fun s2 =>
      288 - regNat s2 "sym" < n ∧
      loop7Inv prog
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s2,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (288 - regNat s2 "sym") s2
    onBreak := fun s2 =>
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s2
        ((inflateTableBodyList prog).drop 50)
    onContinue := fun s2 =>
      288 - regNat s2 "sym" < n ∧
      loop7Inv prog
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s2,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (288 - regNat s2 "sym") s2
    onReturn := k.onReturn
    onGoto := fun lbl s3 =>
      AnnStmt.annHasLabel lbl (.block (loop7BodyList prog)) = false ∧
      (AnnStmt.annHasLabelList lbl ((inflateTableBodyList prog).drop 50) = false ∧ k.onGoto lbl s3) }

noncomputable def mkKBlk7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost) (m : Mem) (rv_s2 : TableRegVals) (n : Nat) : ContPost :=
  let kLoop7 := mkKLoop7 userExt ctx fr k m rv_s2 n
  { normal := fun s2 => kLoop7.normal (s2.exitBlock 24 3)
    onBreak := fun s2 => kLoop7.onBreak (s2.exitBlock 24 3)
    onContinue := fun s2 => kLoop7.onContinue (s2.exitBlock 24 3)
    onReturn := kLoop7.onReturn
    onGoto := fun lbl s2 => kLoop7.onGoto lbl (s2.exitBlock 24 3) }

/-- Slot-validity advancement across Loop 8 when `Complete ctx.f ctx.codesVal.toNat`. -/
theorem stage3_hcomp_l8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    {mn mx root matchV : Nat} {baseV extraV : Val} {m m1 : Mem} {n : Nat} {w : Loop7Wit}
    (hst : Stage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {m_h m_l8 : Mem} (hmut_h : MemMutRange m1 m_h fr.hereBid 0 4)
    (hpres_l8 : ∀ idx root' used' isDist, idx < w.nextOff + 2 ^ w.curr →
      (∀ q < 2 ^ (w.curr - (w.len - w.drop)), idx ≠ w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))) →
      SlotValid prog.tags m_h ctx.tb ctx.toff root' used' isDist idx →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root' used' isDist idx)
    (hslot_written : ∀ q < 2 ^ (w.curr - (w.len - w.drop)),
      let idx := w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) :
    Complete ctx.f ctx.codesVal.toNat →
    (∀ idx < 2 ^ root,
      (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (w.drop = root → ∀ offset < 2 ^ w.curr,
      (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
        2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) (w.nextOff + offset)) := by
  rcases hst with ⟨_hmn1, _hmn_r, _hr_mx, _hmx15, _hr_r0, _hr_clamp, _hc0_s2, _hc1_s2,
    _hc2_s2, _hT_pos, _hmx_eq, _hfits, _hcase, _hcodesB, _hT_le, _hpow_r_le,
    _hpow_r_pos, _hmatch_lt, _hf_m, _hwr15, _hwmx15, hw_sym_lt, _hn_eq, hw_len_at,
    hw_huff_eq, _hw_curr1, _hw_dc_le, hw_len_le, _hw_no_used, _hw_2r_used, _hw_c0, _hw_c1,
    _hw_c2, hw_drop_cases, _heff_l7, _hcnt_l7, _hhere_l7, hcomp_l7, _hw_used_cap, _hw_used_1332,
    _hw_len_b, _hw_drop_cases', _hw_ld_pos, _hw_huff_lt, _hw_huff_16, _heff_m1, _hwork_m1, _htp_m1,
    _hbp_m1, hhere_ne_tb, _hhere_ne_wb, _hhere_ne_tp, _hhere_ne_bp, _hcnt_ne_tb, _hcnt_ne_wb, _hcnt_ne_tp,
    _hcnt_ne_bp⟩
  intro hcomp
  obtain ⟨hcr, hcp, hcs⟩ := hcomp_l7 hcomp
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx hcond
    rcases hw_drop_cases with ⟨hd0, hno0, hcr_eq, _, hlen_r, _⟩ | ⟨hdr, hno_ge, hlen_gt, _, hlow_rev, _, _, _, _, _⟩
    · by_cases hcov : ∃ q < 2 ^ (w.curr - (w.len - w.drop)),
          idx = w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))
      · rcases hcov with ⟨q, hq, rfl⟩; exact hslot_written q hq
      · have hlt_prev : rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat w.sym := by
          rcases hcond with h1 | ⟨h2, _⟩
          · by_contra hge
            have hlo : canK ctx.f ctx.codesVal.toNat w.sym ≤ rev root idx * 2 ^ (15 - root) := by omega
            obtain ⟨q, hq, hidx_eq⟩ := root_slot_covered_by_loop8 hcomp hw_sym_lt
              (by rw [← hw_len_at]; exact hlen_r) (by unfold MAXBITS; omega) hidx hlo h1
            apply hcov
            refine ⟨q, by rw [hcr_eq, hd0, Nat.sub_zero, hw_len_at]; exact hq, ?_⟩
            rw [hno0, hd0, Nat.zero_add, Nat.shiftRight_zero, Nat.sub_zero, hw_huff_eq, hw_len_at]
            exact hidx_eq
          · omega
        apply hpres_l8 idx root w.used (decide (ctx.typeCode.toNat = 2))
          (by rw [hno0, hcr_eq, Nat.zero_add]; exact hidx)
        · intro q hq heq; exact hcov ⟨q, hq, heq⟩
        · exact (hcr idx hidx (Or.inl hlt_prev)).of_memMut_ne hmut_h hhere_ne_tb.symm
    · -- `drop = root`: `nextOff ≥ 2 ^ root`, so `idx < 2 ^ root` is NOT written by Loop 8!
      have hcond_prev : rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat w.sym ∨
          (w.drop = root ∧ idx = w.low) := by
        rcases hcond with h1 | h2
        · have hdiv := canK_div_root (f := ctx.f) (n := ctx.codesVal.toNat) (R := root)
            hw_sym_lt (by rw [← hw_len_at]; omega)
          have hks := canK_succ hcomp hw_sym_lt
          change canK ctx.f ctx.codesVal.toNat w.sym / 2 ^ (15 - root) =
            pre ctx.f ctx.codesVal.toNat root w.sym at hdiv
          change canK ctx.f ctx.codesVal.toNat (w.sym + 1) =
            canK ctx.f ctx.codesVal.toNat w.sym + 2 ^ (15 - lenAt ctx.f ctx.codesVal.toNat w.sym) at hks
          have hpow_lt : 2 ^ (15 - w.len) < 2 ^ (15 - root) := Nat.pow_lt_pow_right (by omega) (by omega)
          have hdiv_lt : canK ctx.f ctx.codesVal.toNat w.sym <
              (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := by
            have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (15 - root))).mp
              (show canK ctx.f ctx.codesVal.toNat w.sym / 2 ^ (15 - root) <
                pre ctx.f ctx.codesVal.toNat root w.sym + 1 by rw [hdiv]; omega)
            exact this
          have hlt_pre1 : rev root idx ≤ pre ctx.f ctx.codesVal.toNat root w.sym := by
            by_contra hgt
            have hge1 : pre ctx.f ctx.codesVal.toNat root w.sym + 1 ≤ rev root idx := by omega
            have hm1 : (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) ≤
                rev root idx * 2 ^ (15 - root) := Nat.mul_le_mul_right _ hge1
            have hmod_le : canK ctx.f ctx.codesVal.toNat w.sym + 2 ^ (15 - w.len) ≤
                (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := by
              have hdvd : 2 ^ (15 - w.len) ∣ 2 ^ (15 - root) := Nat.pow_dvd_pow 2 (by omega)
              have hdvK : 2 ^ (15 - w.len) ∣ canK ctx.f ctx.codesVal.toNat w.sym := by
                rw [canK_lt_eq hw_sym_lt, ← hw_len_at]; exact Nat.dvd_mul_left _ _
              obtain ⟨a, ha⟩ := hdvK; obtain ⟨b, hb⟩ := hdvd
              have hlt_ab : a < (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b := by
                apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (15 - w.len))
                calc 2 ^ (15 - w.len) * a = canK ctx.f ctx.codesVal.toNat w.sym := ha.symm
                  _ < (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := hdiv_lt
                  _ = (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * (2 ^ (15 - w.len) * b) := by rw [hb]
                  _ = 2 ^ (15 - w.len) * ((pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (15 - w.len)), Nat.mul_assoc]
              have hle_ab : a + 1 ≤ (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b := hlt_ab
              calc canK ctx.f ctx.codesVal.toNat w.sym + 2 ^ (15 - w.len)
                  = 2 ^ (15 - w.len) * (a + 1) := by rw [ha, Nat.mul_add, Nat.mul_one]
                _ ≤ 2 ^ (15 - w.len) * ((pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b) :=
                  Nat.mul_le_mul_left _ hle_ab
                _ = (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (15 - w.len)), Nat.mul_assoc, ← hb]
            rw [hks, ← hw_len_at] at h1
            omega
          by_cases heq_pre : rev root idx = pre ctx.f ctx.codesVal.toNat root w.sym
          · right; refine ⟨hdr, ?_⟩
            rw [hlow_rev, ← heq_pre, rev_rev root idx, Nat.mod_eq_of_lt hidx]
          · left
            have h1' : (rev root idx + 1) * 2 ^ (15 - root) ≤ pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ (15 - root) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2' : pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ (15 - root) ≤ canK ctx.f ctx.codesVal.toNat w.sym := by
              rw [← hdiv, Nat.mul_comm]; exact Nat.mul_div_le _ _
            have hpos := Nat.two_pow_pos (15 - root)
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        · exact Or.inr h2
      apply hpres_l8 idx root w.used (decide (ctx.typeCode.toNat = 2))
        (Nat.lt_of_lt_of_le hidx (Nat.le_trans hno_ge (Nat.le_add_right _ _)))
      · intro _ _; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hidx (Nat.le_trans hno_ge (Nat.le_add_right _ _)))
      · exact (hcr idx hidx hcond_prev).of_memMut_ne hmut_h hhere_ne_tb.symm
  · intro idx h1 h2
    apply hpres_l8 idx root w.used (decide (ctx.typeCode.toNat = 2))
      (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
    · intro _ _; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
    · exact (hcp idx h1 h2).of_memMut_ne hmut_h hhere_ne_tb.symm
  · intro hdr offset hoff hcond
    rcases hw_drop_cases with h | ⟨_, hno_ge, hlen_gt, _, _, _, _, _, _, _⟩
    · omega
    · by_cases hcov : ∃ q < 2 ^ (w.curr - (w.len - w.drop)),
          offset = (w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop)
      · rcases hcov with ⟨q, hq, rfl⟩; exact hslot_written q hq
      · have hlt_prev : (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
            2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat w.sym := by
          by_contra hge
          have hlo : canK ctx.f ctx.codesVal.toNat w.sym ≤
              (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
                2 ^ (15 - (root + w.curr)) := by omega
          obtain ⟨q, hq, hoff_eq⟩ := sub_slot_covered_by_loop8 hcomp hw_sym_lt
            (by rw [← hw_len_at]; exact hlen_gt) (by rw [← hw_len_at, ← hdr]; exact hw_len_le)
            (by unfold MAXBITS; omega) hoff hlo hcond
          apply hcov
          refine ⟨q, by rw [hdr, hw_len_at]; exact hq, ?_⟩
          rw [hdr, Nat.shiftRight_eq_div_pow, hw_huff_eq, hw_len_at]
          exact hoff_eq
        apply hpres_l8 (w.nextOff + offset) root w.used (decide (ctx.typeCode.toNat = 2))
          (Nat.add_lt_add_left hoff w.nextOff)
        · intro q hq heq; apply hcov; exact ⟨q, hq, Nat.add_left_cancel heq⟩
        · exact (hcs hdr offset hoff hlt_prev).of_memMut_ne hmut_h hhere_ne_tb.symm


theorem loop7_drop11_eq (prog : Prog) :
    (loop7BodyList prog).drop 11 =
      [.ifStmt
        ((CExpr.binary .gt (.var "len") (.var "root")).logAnd
          (CExpr.binary .ne (CExpr.binary .bitAnd (.var "huff") (.var "mask")).paren (.var "low")))
        (.block (subtableBlockList prog)) none] := by
  rw [loop7BodyList_eq, subtableBlockList_eq]; rfl

set_option maxHeartbeats 2400000 in
/-- Statement `[11]` of Loop 7 (`if (len > root && (huff & mask) != low) { ... }`). -/
theorem stage3_after_len_upd {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val)
    (m m1 : Mem) (n : Nat) (w : Loop7Wit)
    (hst : Stage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {hv : FieldVals} {m_l8 m_c : Mem}
    (hcomp_l8 : Complete ctx.f ctx.codesVal.toNat →
      (∀ idx < 2 ^ root,
        (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) (w.nextOff + offset)))
    (hhuffNext_lt : (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) < 2 ^ 16)
    (hhuffNext_step : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
      (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) =
      rev (lenAt ctx.f ctx.codesVal.toNat (w.sym + 1)) (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)))
    (heff_mc : fr.eff m_c)
    (heff_l7_c : LocalEffect m m_c os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False))
    (hcnt_mc : ∀ l, 1 ≤ l → l ≤ 15 →
      readU16At prog.tags m_c fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l))
    (hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv)
    (htp_mc : Sem.readVal prog.tags m_c ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_mc : Sem.readVal prog.tags m_c ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hslot_mc : ∀ {idx r' u' isD},
      SlotValid prog.tags m_l8 ctx.tb ctx.toff r' u' isD idx →
      SlotValid prog.tags m_c ctx.tb ctx.toff r' u' isD idx) :
    let rv_s2 : TableRegVals :=
      { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
        v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal),
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root)),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff,
        v_base := baseV,
        v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    let rv_cur : TableRegVals :=
      { rv_s2 with
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym),
        v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits w.minV),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
        v_left := w.leftV,
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits w.huff),
        v_incr := w.incrV,
        v_fill := w.fillV,
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
    let rv_l8 : TableRegVals :=
      { rv_cur with
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - w.drop))),
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)) }
    let rv_l9 : TableRegVals :=
      { rv_l8 with
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - 1))) }
    let incr' := incrLoop w.huff (w.len - 1)
    let huffNext : Nat := if incr' ≠ 0 then (w.huff &&& (incr' - 1)) + incr' else 0
    let rv_h : TableRegVals :=
      { rv_l9 with
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext) }
    ∀ lenNext : Nat,
      w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
      lenNext = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
        (mkKBlk7 userExt ctx fr k m rv_s2 n)
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv_h with
            v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
            v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩
        ((loop7BodyList prog).drop 11) := by
  intro rv_s2 rv_cur rv_l8 rv_l9 incr' huffNext rv_h
  rcases hst with ⟨_hmn1, _hmn_r, _hr_mx, hmx15, _hr_r0, hr_clamp, hc0_s2, _hc1_s2,
    _hc2_s2, hT_pos, hmx_eq, hfits, hcase, hcodesB, hT_le, _hpow_r_le,
    _hpow_r_pos, hmatch_lt, hf_m, _hwr15, _hwmx15, hw_sym_lt, hn_eq, hw_len_at,
    _hw_huff_eq, hw_curr1, hw_dc_le, _hw_len_le, hw_no_used, hw_2r_used, hw_c0, hw_c1,
    hw_c2, hw_drop_cases, _heff_l7, _hcnt_l7, _hhere_l7, _hcomp_l7, hw_used_cap, hw_used_1332,
    _hw_len_b, hw_drop_cases', _hw_ld_pos, _hw_huff_lt, _hw_huff_16, _heff_m1, _hwork_m1, _htp_m1,
    _hbp_m1, hhere_ne_tb, _hhere_ne_wb, _hhere_ne_tp, _hhere_ne_bp, hcnt_ne_tb, _hcnt_ne_wb, _hcnt_ne_tp,
    _hcnt_ne_bp⟩
  have _hpow_c_le : 2 ^ w.curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have _hpow_c_pos : 1 ≤ 2 ^ w.curr := Nat.two_pow_pos w.curr
  have _hincr'_le : incr' ≤ 2 ^ (w.len - 1) := incrLoop_le (w.len - 1) w.huff
  have _hincr'_14 : incr' ≤ 2 ^ 14 := Nat.le_trans _hincr'_le (Nat.pow_le_pow_right (by omega) (by omega))
  change huffNext < 2 ^ 16 at hhuffNext_lt
  change w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
    huffNext = rev (lenAt ctx.f ctx.codesVal.toNat (w.sym + 1))
      (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)) at hhuffNext_step
  intro lenNext hsym1_lt hlenNext_at
  have hcomp : Complete ctx.f ctx.codesVal.toNat := by
    rcases hcase with hc | ⟨_, hmx1⟩
    · exact hc
    · by_contra hnc
      have ⟨hT1, _, _, _, _⟩ := single_code_of_incomplete hfits hnc hT_pos (hmx_eq.symm.trans hmx1)
      change Tc ctx.f ctx.codesVal.toNat 15 = 1 at hT1
      omega
  have hhuff1_eq : huffNext = rev lenNext (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)) := by
    rw [hlenNext_at]; exact hhuffNext_step hsym1_lt
  have hlenNext_b : 1 ≤ lenNext ∧ lenNext ≤ 15 := by
    rw [hlenNext_at]; exact lenAt_bounds (f := ctx.f) (n := ctx.codesVal.toNat) hsym1_lt
  have hlen_mono : w.len ≤ lenNext := by
    rw [hw_len_at, hlenNext_at]
    exact lenAt_mono (f := ctx.f) (n := ctx.codesVal.toNat) (show w.sym ≤ w.sym + 1 by omega) hsym1_lt
  have hlenNext_mx : lenNext ≤ mx := by
    rw [hlenNext_at, hmx_eq]; exact lenAt_le_mxl hsym1_lt
  have hmask_and := mask_and_mod_lt huffNext root
  have hlow_lt32 : w.low < 2 ^ 32 := by
    rcases hw_drop_cases with ⟨_, _, _, hlow_eq, _, _⟩ | ⟨_, _, _, hlow_eq, _, _, _, _, _, _⟩
    · omega
    · have := Nat.mod_lt w.huff (Nat.two_pow_pos root); omega
  let rv_len : TableRegVals :=
    { rv_h with
      v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
      v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext) }
  -- Helper for staying in the current table (when `!(lenNext > root && (huffNext & mask) != low)`)
  have stay_same : (lenNext ≤ root ∨ (root < lenNext ∧ huffNext % 2 ^ root = w.low)) →
      (mkKBlk7 userExt ctx fr k m rv_s2 n).normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_len,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩ := by
    intro hstay
    dsimp only [mkKBlk7, mkKLoop7]
    rw [exitBlock_table_24_3 _ rfl]
    have hmeas : 288 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_len,
        mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩ "sym" = 288 - (w.sym + 1) := by
      simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, rv_len,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show w.sym + 1 < 2 ^ 32 by omega)]
    refine ⟨?_, ?_⟩
    case refine_1 =>
      rw [hmeas, hn_eq]
      exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hsym1_lt)
        (Nat.le_trans hT_le (Nat.le_trans hcodesB.2 (by decide)))) (Nat.lt_succ_self _)
    refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv_s2, root, 2 ^ w.curr, mx, matchV, 2 ^ root - 1, w.sym + 1, lenNext, w.curr,
      w.drop, w.used, huffNext, w.low, w.nextOff, w.subtables, w.grpStart,
      w.leftV, .int .u32 (BitVec.ofNat IntKind.u32.bits incr'), .int .u32 (BitVec.ofNat IntKind.u32.bits 0)⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, hmx15, hmatch_lt, by dsimp only; omega,
      rfl, rfl, by dsimp only [rv_len, rv_h, rv_l9, rv_l8, rv_cur, rv_s2]; rfl, ?_⟩
    dsimp only; rw [hf_m]
    rcases hstay with hle_r | ⟨hgt_r, hmod_eq⟩
    · -- Still in root table (`drop = 0`)
      rcases hw_drop_cases with ⟨hd0, hno0, hcr_eq, hlow_eq, _, hu_eq⟩ | ⟨_, _, hlen_gt, _, _, _, _, _, _, _⟩
      · refine ⟨hsym1_lt, hmeas, hlenNext_at, hhuff1_eq, hw_curr1, hw_dc_le, by omega,
          hw_no_used, hw_2r_used,
          fun h0 => by
            obtain ⟨a, b, c, _⟩ := hw_c0 h0
            exact ⟨a, b, c, fun h => by omega⟩,
          hw_c1, hw_c2, Or.inl ⟨hd0, hno0, hcr_eq, hlow_eq, hle_r, hu_eq⟩,
          heff_l7_c, hcnt_mc, ⟨hv, hh_mc⟩,
          fun _ => ⟨fun idx hi hc => hslot_mc ((hcomp_l8 hcomp).1 idx hi hc),
            fun idx h1 h2 => hslot_mc ((hcomp_l8 hcomp).2.1 idx h1 h2),
            fun h => by omega⟩⟩
      · omega
    · -- Still in same subtable (`drop = root`, `pre (w.sym + 1) = pre w.sym = pre w.grpStart`)
      rcases hw_drop_cases with ⟨_, _, _, hlow_eq, _, _⟩ |
          ⟨hdr, hno_ge, hlen_gt, _, hlow_rev, hcurr_of, hgrp_le, hpre_eq, hgrp_gt, hgrp_al⟩
      · have := hmask_and.2; omega
      · have hlow1 : huffNext % 2 ^ root = rev root (pre ctx.f ctx.codesVal.toNat root (w.sym + 1)) := by
          rw [hhuff1_eq, hlenNext_at]; exact huff_low (by rw [← hlenNext_at]; omega)
        have hpre1_eq : pre ctx.f ctx.codesVal.toNat root (w.sym + 1) = pre ctx.f ctx.codesVal.toNat root w.sym :=
          rev_inj_lt (pre_lt hfits hsym1_lt (by rw [← hlenNext_at]; omega))
            (pre_lt hfits hw_sym_lt (by rw [← hw_len_at]; omega)) (by rw [← hlow1, hmod_eq, hlow_rev])
        have hbb := block_bound (f := ctx.f) (n := ctx.codesVal.toNat) (R := root) (i0 := w.grpStart)
          (by unfold MAXBITS; omega) hgrp_gt hgrp_al
        have hlen1_le : lenNext ≤ w.drop + w.curr := by
          rw [hdr, hcurr_of, hlenNext_at]
          exact hbb.2.2.2 (w.sym + 1) hsym1_lt (by rw [← hlenNext_at]; exact hgt_r) (hpre1_eq.trans hpre_eq)
        refine ⟨hsym1_lt, hmeas, hlenNext_at, hhuff1_eq, hw_curr1, hw_dc_le, hlen1_le,
          hw_no_used, hw_2r_used,
          fun h0 => by
            obtain ⟨a, b, c, d⟩ := hw_c0 h0
            obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d hdr
            exact ⟨a, b, c, fun _ => ⟨d1, d2, by omega, d4, d5, hpre1_eq.trans d6⟩⟩,
          hw_c1, hw_c2,
          Or.inr ⟨hdr, hno_ge, hgt_r, hmod_eq.symm, hmod_eq.symm.trans hlow1, hcurr_of,
            by omega, hpre1_eq.trans hpre_eq, hgrp_gt, hgrp_al⟩,
          heff_l7_c, hcnt_mc, ⟨hv, hh_mc⟩,
          fun _ => ⟨fun idx hi hc => hslot_mc ((hcomp_l8 hcomp).1 idx hi hc),
            fun idx h1 h2 => hslot_mc ((hcomp_l8 hcomp).2.1 idx h1 h2),
            fun hd offset ho hcond => by
              rw [hpre1_eq] at hcond
              exact hslot_mc ((hcomp_l8 hcomp).2.2 hd offset ho hcond)⟩⟩
  -- Evaluate `[11] if (len > root && (huff & mask) != low) { ... }`
  rw [loop7_drop11_eq prog]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, rv_h, rv_l9, rv_l8, rv_cur, rv_s2,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    vcBinary_u32_gt_u32 (show lenNext < 2 ^ 32 by omega) (show root < 2 ^ 32 by omega)]
  vc_split
  · intro hgt_r
    simp only [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk, vcVarCont_some,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      vcBinary_u32_bitAnd_u32 (show huffNext < 2 ^ 32 by omega) (show 2 ^ root - 1 < 2 ^ 32 by omega),
      hmask_and.1, vcBinary_u32_ne_u32 (show huffNext % 2 ^ root < 2 ^ 32 by omega) hlow_lt32]
    vc_split
    · intro hne_low
      -- OPEN NEW SUBTABLE via `stage3_subtable_switch`!
      have hlow1_rev : huffNext % 2 ^ root = rev root (pre ctx.f ctx.codesVal.toNat root (w.sym + 1)) := by
        rw [hhuff1_eq, hlenNext_at]; exact huff_low (by rw [← hlenNext_at]; omega)
      have hnew_grp : w.len ≤ root ∨
          (root < w.len ∧ pre ctx.f ctx.codesVal.toNat root (w.sym + 1) ≠ pre ctx.f ctx.codesVal.toNat root w.sym) := by
        rcases hw_drop_cases with ⟨_, _, _, _, hlr, _⟩ | ⟨_, _, hlg, _, hlow_rev, _, _, _, _, _⟩
        · exact Or.inl hlr
        · refine Or.inr ⟨hlg, fun heq => hne_low (by rw [hlow1_rev, heq, hlow_rev])⟩
      have halign1 : Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1) % 2 ^ (lenNext - root) = 0 := by
        rw [hlenNext_at]
        exact align_succ hsym1_lt (by rw [← hlenNext_at]; exact hgt_r)
          (by rw [← hw_len_at]; exact hnew_grp)
      have hbb1 := block_bound (f := ctx.f) (n := ctx.codesVal.toNat) (R := root) (i0 := w.sym + 1)
        hsym1_lt (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hlenNext_at]; exact halign1)
      have hss_same := subtable_start_next_same_group hcomp hsym1_lt
        (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hlenNext_at]; exact halign1)
      have hsub_codes : ctx.typeCode.toNat = 0 →
          w.used + 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤ 128 ∧
          w.used + 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤
            2 ^ root + (w.subtables + 1) * 2 ^ (mx - root) ∧
          2 * w.subtables ≤ w.sym + 1 := by
        intro htc0
        obtain ⟨_, hu_sub, hd0_sub, hdr_sub⟩ := hw_c0 htc0
        have hmx7 := (hc0_s2 htc0).1
        have hr4 : 4 ≤ root := by
          have hr0_4 := ctx.hr0_0 htc0
          unfold clampRoot at hr_clamp; dsimp only at hr_clamp
          split at hr_clamp <;> split at hr_clamp <;> omega
        have h2sub : 2 * w.subtables ≤ w.sym + 1 := by
          rcases hw_drop_cases with ⟨hd0, _⟩ | ⟨hdr, _, _, _, hlow_rev, _, _, hpre_eq, _, _⟩
          · rw [hd0_sub hd0]; omega
          · obtain ⟨hs1, h2s, hgle, hg1, hpg1, hps⟩ := hdr_sub hdr
            have hlt_gs : w.grpStart < w.sym := by
              by_contra hge
              have heq_gs : w.grpStart = w.sym := by omega
              have hpre_s1 : pre ctx.f ctx.codesVal.toNat root (w.sym + 1) = pre ctx.f ctx.codesVal.toNat root w.sym := by
                rw [← heq_gs, hpg1]
              exact hne_low (by rw [hlow1_rev, hpre_s1, hlow_rev])
            omega
        have hcodes19 := (ctx.hcodes0 htc0).2
        have hsub9 : w.subtables + 1 ≤ 9 := by
          have := hss_same.1; unfold MAXBITS at this; omega
        have hcurr_le : currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤ mx - root := by
          have := hbb1.2.1; rw [← hmx_eq] at this; omega
        have hpow_c : 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤ 2 ^ (mx - root) :=
          Nat.pow_le_pow_right (by omega) hcurr_le
        have hu_sub' : w.used + 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤
            2 ^ root + (w.subtables + 1) * 2 ^ (mx - root) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hpow7 : 2 ^ (mx - root) ≤ 2 ^ (7 - root) := Nat.pow_le_pow_right (by omega) (by omega)
        have hm7 : (w.subtables + 1) * 2 ^ (mx - root) ≤ (w.subtables + 1) * 2 ^ (7 - root) :=
          Nat.mul_le_mul_left _ hpow7
        have h128 := codes_used_le_128 hr4 (by omega) hsub9
        exact ⟨by omega, hu_sub', h2sub⟩
      let s_sw : SymState :=
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_len,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩
      let kSub : ContPost :=
        { normal := fun s' => (mkKBlk7 userExt ctx fr k m rv_s2 n).normal (s'.exitBlock s_sw.regs.length s_sw.stack.length)
          onBreak := fun s' => (mkKBlk7 userExt ctx fr k m rv_s2 n).onBreak (s'.exitBlock s_sw.regs.length s_sw.stack.length)
          onContinue := fun s' => (mkKBlk7 userExt ctx fr k m rv_s2 n).onContinue (s'.exitBlock s_sw.regs.length s_sw.stack.length)
          onReturn := (mkKBlk7 userExt ctx fr k m rv_s2 n).onReturn
          onGoto := fun lbl s' => (mkKBlk7 userExt ctx fr k m rv_s2 n).onGoto lbl (s'.exitBlock s_sw.regs.length s_sw.stack.length) }
      unfold vcStmtGen
      change vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kSub s_sw
        (subtableBlockList prog)
      apply stage3_subtable_switch userExt ctx fr kSub hk_ret (rv := rv_len)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl heff_mc hw_drop_cases'
        (by omega) hgt_r hlenNext_mx hmx15 (by omega) hw_no_used hw_2r_used
        hw_used_cap hw_used_1332 hsym1_lt hlenNext_at hmx_eq halign1 hhuffNext_lt
        hcnt_mc htp_mc hbp_mc (fun h0 => (hsub_codes h0).1)
      · intro leftOut m_sw currOut used' low' hu0' hu1' hu2' hmut_sw hslot_low'
        have _hpow_co_pos : 1 ≤ 2 ^ currOut := Nat.two_pow_pos currOut
        dsimp only [kSub, s_sw, mkKBlk7, mkKLoop7]
        rw [exitBlock_table_noop _ _ _ rfl rfl rfl, exitBlock_table_24_3 _ rfl]
        have hmeas : 288 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv_len with
                v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
                v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.used)),
                v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
                v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
                v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used'),
                v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits low') },
            mkTableStack fr.hereBid fr.countBid fr.offsBid, m_sw, os⟩ "sym" = 288 - (w.sym + 1) := by
          simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, rv_len,
            BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show w.sym + 1 < 2 ^ 32 by omega)]
        have htb_blk_mc : (m_c.blocks ctx.tb).isSome = true := by
          rcases (fr.arraySlice_tb heff_mc).blkProps with ⟨bk, hb, _⟩; simp [hb]
        have heff_l7_sw : LocalEffect m m_sw os os
            [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * used')]
            (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) := by
          have heff_w : LocalEffect m m_c os os
              [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * used')]
              (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) :=
            heff_l7_c.mono
              (fun b i ⟨r, hr, hrb, h1, h2⟩ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                exact ⟨_, List.mem_cons_self .., hrb, h1, by dsimp only [used'] at h2 ⊢; omega⟩)
              (fun b ⟨r, hr, hrb⟩ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                exact ⟨_, List.mem_cons_self .., hrb⟩)
              (fun _ h => h) (fun _ h => h)
          exact heff_w.step_memMutRange_gen hmut_sw htb_blk_mc
            (Or.inr ⟨⟨_, List.mem_cons_self .., rfl⟩,
              fun i h1 h2 => ⟨_, List.mem_cons_self .., rfl, by dsimp only [used', low'] at h1 ⊢; omega,
                by have := hmask_and.2; dsimp only [used', low'] at h2 ⊢; omega⟩⟩)
        have hcnt_sw : ∀ l, 1 ≤ l → l ≤ 15 →
            readU16At prog.tags m_sw fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l) :=
          fun l h1 h15 => by
            unfold readU16At
            rw [readVal_eq_of_blocks_eq prog.tags (hmut_sw.2.1 fr.countBid hcnt_ne_tb)]
            exact hcnt_mc l h1 h15
        have hh_sw : StructAt prog.tags m_sw fr.hereBid 0 codeCTySchema true hv :=
          hh_mc.of_blocks_eq (hmut_sw.2.1 fr.hereBid hhere_ne_tb)
        have hpres_sw : ∀ {idx}, idx < ctx.cap → idx ≠ low' →
            SlotValid prog.tags m_c ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx →
            SlotValid prog.tags m_sw ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) idx := by
          intro idx hidx_cap hne_l hs
          rcases (fr.arraySlice_tb heff_mc).blkProps with ⟨tbk, htbk, _, htin, _⟩
          rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
          exact (hs.of_memMut_slot_ne htbk htin hmut_sw hidx_cap hne_l).mono_used (by dsimp only [used']; omega)
        refine ⟨?_, ?_⟩
        case refine_1 =>
          rw [hmeas, hn_eq]
          exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hsym1_lt)
            (Nat.le_trans hT_le (Nat.le_trans hcodesB.2 (by decide)))) (Nat.lt_succ_self _)
        refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
          ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
          rv_s2, root, 2 ^ w.curr, mx, matchV, 2 ^ root - 1, w.sym + 1, lenNext, currOut,
          root, used', huffNext, low', w.used, w.subtables + 1, w.sym + 1,
          .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut), .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
          .int .u32 (BitVec.ofNat IntKind.u32.bits 0)⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, hmx15, hmatch_lt, by dsimp only; omega,
          rfl, rfl, by dsimp only [rv_len, rv_h, rv_l9, rv_l8, rv_cur, rv_s2]; rfl, ?_⟩
        dsimp only; rw [hf_m]
        have hco1 : 1 ≤ currOut := by dsimp only [currOut]; have := hbb1.1; rw [← hlenNext_at] at this; omega
        have hco_mx : root + currOut ≤ mx := by dsimp only [currOut]; have := hbb1.2.1; rw [← hmx_eq] at this; exact this
        refine ⟨hsym1_lt, hmeas, hlenNext_at, hhuff1_eq, hco1, hco_mx,
          by dsimp only [currOut]; have := hbb1.1; rw [← hlenNext_at] at this; exact this, rfl, by dsimp only [used']; omega,
          fun h0 => ⟨hu0' h0, (hsub_codes h0).2.1, fun h => by omega,
            fun _ => ⟨by omega, by simpa using (hsub_codes h0).2.2, Nat.le_refl _,
              hss_same.1, hss_same.2, rfl⟩⟩,
          hu1', hu2',
          Or.inr ⟨rfl, hw_2r_used, hgt_r, rfl, hlow1_rev, rfl, Nat.le_refl _, rfl,
            by rw [← hlenNext_at]; exact hgt_r, by rw [← hlenNext_at]; exact halign1⟩,
          heff_l7_sw, hcnt_sw, ⟨hv, hh_sw⟩,
          fun _ => ⟨?_, ?_, ?_⟩⟩
        · -- Root slots `< 2 ^ root`
          intro idx hidx hc
          by_cases hil : idx = low'
          · subst hil; exact hslot_low'
          · rcases hc with hlt_k | ⟨_, heq_l⟩
            · exact hpres_sw (by omega) hil (hslot_mc ((hcomp_l8 hcomp).1 idx hidx (Or.inl hlt_k)))
            · exact False.elim (hil heq_l)
        · -- Previous subtable slots `2 ^ root ≤ idx < w.used`
          intro idx h1 h2
          have hne_l : idx ≠ low' := by have := hmask_and.2; dsimp only [low']; omega
          by_cases hlt_no : idx < w.nextOff
          · exact hpres_sw (by omega) hne_l (hslot_mc ((hcomp_l8 hcomp).2.1 idx h1 hlt_no))
          · rcases hw_drop_cases with ⟨_, hno0, hcr_eq, _, _, hu_eq⟩ | ⟨hdr, _, hlen_gt, _, _, _, _, _, _, _⟩
            · omega
            · let offset := idx - w.nextOff
              have hpre_lt_s1 : pre ctx.f ctx.codesVal.toNat root w.sym <
                  pre ctx.f ctx.codesVal.toNat root (w.sym + 1) := by
                have hle := pre_le_succ (R := root) hsym1_lt (by rw [← hw_len_at]; omega)
                have hne : pre ctx.f ctx.codesVal.toNat root (w.sym + 1) ≠ pre ctx.f ctx.codesVal.toNat root w.sym := by
                  rcases hnew_grp with h | h; omega; exact h.2
                omega
              have hprev_cov := prev_subtable_complete_on_switch (curr := w.curr) hsym1_lt
                (by rw [← hlenNext_at]; omega) (by unfold MAXBITS; omega) hpre_lt_s1 offset (by omega)
              have hidx_eq : w.nextOff + offset = idx := by dsimp only [offset]; omega
              rw [← hidx_eq]
              exact hpres_sw (by omega) (by rw [hidx_eq]; exact hne_l)
                (hslot_mc ((hcomp_l8 hcomp).2.2 hdr offset (by omega) hprev_cov))
        · -- New subtable empty on switch
          intro _ offset hoff hlt_k
          exact False.elim (new_subtable_empty_on_switch hsym1_lt
            (by rw [← hlenNext_at]; exact hgt_r) (by unfold MAXBITS; omega)
            (by rw [← hlenNext_at]; exact halign1) offset hoff hlt_k)
    · intro heq_low
      exact stay_same (Or.inr ⟨hgt_r, Classical.not_not.mp heq_low⟩)
  · intro hle_r
    exact stay_same (Or.inl (by omega))


end Zlib.Proof.InftreesStage3
