import Zlib.Proof.Deflate.Main.Gz.Z9D

/-!
# `deflate()` EXTRA copy — `zmemcpy` into `pending_buf` helpers (`Zlib.Proof.DeflateMainGzCpy`)

`dmg_bs_addEq_pending_copy`: a copy of the (private) `TreesCore` step `s->pending += len` after a copy into
`pending_buf`, producing the `BitStreamHeap` for the extended pending range.
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_structAt_bs_set_pending {tags : TypeEnv} {m : Mem} {stBid pbufBid : BlockId}
    {pend pend' : Nat} {biBuf : BV16} {biValid : Nat}
    (hs : StructAt tags m stBid 0 internalStateSchema true
      (((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend')))) :
    StructAt tags m stBid 0 internalStateSchema true
      ((((FieldVals.empty.set "pending_buf" (.ptr pbufBid 0)).set
        "pending" (.int .u64 (BitVec.ofNat IntKind.u64.bits pend'))).set
        "bi_buf" (.int .u16 biBuf)).set
        "bi_valid" (.int .i32 (BitVec.ofInt IntKind.i32.bits (biValid : Int)))) :=
  hs.congr_vals (fun f v _ hv => by
    dsimp only [FieldVals.set] at hv ⊢
    by_cases h1 : f.name = "bi_valid"
    · simp only [beq_iff_eq, h1, ↓reduceIte] at hv ⊢; exact hv
    · by_cases h2 : f.name = "bi_buf"
      · simp only [beq_iff_eq, h2, ↓reduceIte] at hv ⊢; exact hv
      · by_cases h3 : f.name = "pending"
        · simp only [beq_iff_eq, h3, ↓reduceIte] at hv ⊢; exact hv
        · simp only [beq_iff_eq, h1, h2, h3, ↓reduceIte] at hv ⊢; exact hv)

/-- Step `s->pending += stored_len` after copying `storedLen` initialized bytes into `pbufBid[pend..pend+storedLen)`
(or a no-op when `storedLen = 0`). -/
theorem dmg_bs_addEq_pending_copy
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState}
    {mInit mPre mCur : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar lenVar : String} {storedLen : BV64}
    (sh : BitStreamHeap prog.tags mInit osInit mPre s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hlenVar : s.regs.lookup lenVar = some (.int .u64 storedLen, .typedef "ulg" (.int .u64)))
    (hmem : s.mem = mCur)
    (hfit : pend + storedLen.toNat ≤ pbsz)
    (heff_copy : LocalEffect mPre mCur s.os s.os
      (if storedLen.toNat = 0 then [] else [(pbufBid, pend, pend + storedLen.toNat)])
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hpbuf_copy : ∃ pb, mCur.blocks pbufBid = some pb ∧ pb.perm = .rw ∧ pbsz ≤ pb.size ∧
      (∀ i, pend ≤ i → i < pend + storedLen.toNat → ∃ u : UInt8, pb.bytes i = .byte u))
    (hk : ∀ m',
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 (pend + storedLen.toNat)
        biBuf biValid ("pending" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .addEq (.arrow (.var sVar) "pending") (.var lenVar))) := by
  subst hmem
  obtain ⟨sblkPre, hsblkPre⟩ := sh.sAt.blk_some
  have hst_eq : s.mem.blocks stBid = mPre.blocks stBid := by
    refine heff_copy.2.2.1 stBid (by simp [hsblkPre]) ?_ id id
    by_cases hz : storedLen.toNat = 0
    · simp only [hz, ↓reduceIte]; exact touchesBlock_nil stBid
    · simp only [hz, ↓reduceIte]; rintro ⟨r, hr, hrb⟩
      simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb.symm
  have hsAtCur := sh.sAt.of_blocks_eq hst_eq
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl hsAtCur
    fd_pending (by decide) ?_
  rw [vcExprR_var_mk, hlenVar, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine hsAtCur.vc_compound_write_match rfl fd_pending (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.isPtr, CTy.intKind?, CTy.decay, CTy.unqual]
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  dsimp only [valIntNum]
  simp only [show IntKind.u64.signed = false from rfl]
  refine ⟨(fun hc => by cases hc), ?_⟩
  have hlt_p : pend < 2 ^ 64 := by have := sh.pendLe; have := sh.pbszLt; omega
  have hlt_n : storedLen.toNat < 2 ^ 64 := by simpa [IntKind.bits] using storedLen.isLt
  have hlt_sum : pend + storedLen.toNat < 2 ^ 64 := by have := sh.pbszLt; omega
  have hsum_bv : Sem.ofIntCast .u64
      (valIntNum .u64
        (BitVec.ofInt IntKind.u64.bits (if false = true then (BitVec.ofNat IntKind.u64.bits pend).toInt else (BitVec.ofNat IntKind.u64.bits pend).toNat) +
         BitVec.ofInt IntKind.u64.bits (if false = true then storedLen.toInt else storedLen.toNat))) =
      .int .u64 (BitVec.ofNat IntKind.u64.bits (pend + storedLen.toNat)) := by
    dsimp only [Sem.ofIntCast, valIntNum]
    simp only [show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Val.int .u64)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (((pend % 2 ^ 64) % 2 ^ 64 + storedLen.toNat % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = (pend + storedLen.toNat) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_n,
      Nat.mod_eq_of_lt hlt_sum, Nat.mod_eq_of_lt hlt_sum]
  refine ⟨⟨BitVec.ofNat IntKind.u64.bits (pend + storedLen.toNat), by
      dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, valIntNum]
      exact hsum_bv⟩, fun m' _ hs' hmut' => ?_⟩
  rw [hsum_bv] at hs'
  have hmut_st : MemMutRange s.mem m' stBid 40 48 := by simpa [bv_toInt_zero] using hmut'
  have hpb_eq' : m'.blocks pbufBid = s.mem.blocks pbufBid := hmut_st.2.1 pbufBid sh.hne.symm
  have heff_all : LocalEffect mInit m' osInit s.os
      (if pend0 = pend + storedLen.toNat then [(stBid, 0, 5968)]
       else [(stBid, 0, 5968), (pbufBid, pend0, pend + storedLen.toNat)])
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have h12_0 := sh.eff.trans heff_copy
    have hf_eq : (fun b => False ∨ False ∧ (mInit.blocks b).isSome = true) = (fun _ => False) :=
      funext fun _ => propext ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h, False.elim⟩
    have h12 := hf_eq ▸ h12_0
    have h12_norm : LocalEffect mInit s.mem osInit s.os
        (if pend0 = pend + storedLen.toNat then [(stBid, 0, 5968)]
         else [(stBid, 0, 5968), (pbufBid, pend0, pend + storedLen.toNat)])
        (fun _ => False) (fun _ => False) (fun _ => False) := by
      have hp0 := sh.pendMono
      by_cases h0s : pend0 = pend + storedLen.toNat
      · have h0p : pend0 = pend := by omega
        have hz : storedLen.toNat = 0 := by omega
        simp only [h0p, hz, ↓reduceIte, List.append_nil] at h12
        simp only [h0s, ↓reduceIte]
        exact h12.mono (fun _ _ h => h) (fun _ h => h)
          (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
          (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
      · simp only [h0s, ↓reduceIte]
        refine h12.mono ?_ ?_
          (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
          (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
        · intro x i ⟨r, hr, hrb, ha, hb⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · by_cases h0p : pend0 = pend
            · simp only [h0p, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
              exact ⟨(stBid, 0, 5968), .head _, hrb, ha, hb⟩
            · simp only [h0p, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with rfl | rfl
              · exact ⟨(stBid, 0, 5968), .head _, hrb, ha, hb⟩
              · exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb, ha, by dsimp only at hb ⊢; omega⟩
          · by_cases hz : storedLen.toNat = 0
            · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr2
            · simp only [hz, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
              exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb, by dsimp only at ha ⊢; omega, hb⟩
        · intro x ⟨r, hr, hrb⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · by_cases h0p : pend0 = pend
            · simp only [h0p, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
              exact ⟨(stBid, 0, 5968), .head _, hrb⟩
            · simp only [h0p, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with rfl | rfl
              · exact ⟨(stBid, 0, 5968), .head _, hrb⟩
              · exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb⟩
          · by_cases hz : storedLen.toNat = 0
            · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr2
            · simp only [hz, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
              exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb⟩
    by_cases h0s : pend0 = pend + storedLen.toNat
    · simp only [h0s, ↓reduceIte] at h12_norm ⊢
      exact h12_norm.step_memMutRange_gen hmut_st (by rw [hst_eq, hsblkPre]; rfl)
        (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
          fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
    · simp only [h0s, ↓reduceIte] at h12_norm ⊢
      exact h12_norm.step_memMutRange_gen hmut_st (by rw [hst_eq, hsblkPre]; rfl)
        (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
          fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
  refine hk m' ⟨sh.hne, heff_all, dmg_structAt_bs_set_pending hs', ?_, ?_,
    by have := sh.pendMono; omega, hfit, sh.pbszLt, sh.bvLe⟩
  · intro s0 s1 h0 h1 off hout
    obtain ⟨sblk1, hs1b, _, hbytes1⟩ := hmut_st.2.2 sblkPre (hst_eq.trans hsblkPre)
    rw [hs1b] at h1; cases h1
    have hfd_mem : (⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩ : FieldDesc) ∈ internalStateSchema.fields :=
      (StructSchema.field?_mem (by trees_schema_field_tac : internalStateSchema.field? "pending" = some _)).1
    have hnot_p : ¬ (40 ≤ off ∧ off < 48) := hout _ hfd_mem (.head _)
    rw [hbytes1 off (by omega)]
    exact sh.stBytes s0 sblkPre h0 hsblkPre off (fun f hf hfw => hout f hf (.tail _ hfw))
  · rcases sh.pbufBlk with ⟨pbPre, hpbPre, _, _, hconPre⟩
    rcases hpbuf_copy with ⟨pbCur, hpbCur, hrwCur, hszCur, hconCur⟩
    refine ⟨pbCur, hpb_eq'.trans hpbCur, hrwCur, hszCur, fun i hi1 hi2 => ?_⟩
    by_cases hilt : i < pend
    · by_cases hz : storedLen.toNat = 0
      · simp only [hz, ↓reduceIte] at heff_copy
        have hpeq := heff_copy.2.2.1 pbufBid (by simp [hpbPre]) (touchesBlock_nil pbufBid) id id
        rw [hpbCur, hpbPre, Option.some.injEq] at hpeq; subst hpeq
        exact hconPre i hi1 hilt
      · simp only [hz, ↓reduceIte] at heff_copy
        obtain ⟨pb', hpb', _, hout⟩ := heff_copy.2.2.2.1 pbufBid pbPre hpbPre (Or.inl ⟨(pbufBid, pend, pend + storedLen.toNat), .head _, rfl⟩) id
        rw [hpbCur, Option.some.injEq] at hpb'; subst pb'
        have hnot : ¬ InMutRanges [(pbufBid, pend, pend + storedLen.toNat)] pbufBid i := by
          rintro ⟨r, hr, _, ha, _⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at ha; omega
        rw [hout id i hnot]; exact hconPre i hi1 hilt
    · exact hconCur i (by omega) hi2

theorem dmg_bs_assign_pending_pbsz
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState}
    {mInit mPre mCur : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {writtenSt : List String} {sVar : String} {storedLen : BV64}
    (sh : BitStreamHeap prog.tags mInit osInit mPre s.os stBid pbufBid pbsz pend0 pend biBuf biValid writtenSt)
    (hsVar : s.regs.lookup sVar = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hokS : StructLayoutOK prog.tags internalStateSchema)
    (hpsv : readField? prog.tags mCur (.ptr stBid 0) "internal_state" "pending_buf_size" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits (pend + storedLen.toNat))))
    (hmem : s.mem = mCur)
    (hfit : pend + storedLen.toNat ≤ pbsz)
    (heff_copy : LocalEffect mPre mCur s.os s.os
      (if storedLen.toNat = 0 then [] else [(pbufBid, pend, pend + storedLen.toNat)])
      (fun _ => False) (fun _ => False) (fun _ => False))
    (hpbuf_copy : ∃ pb, mCur.blocks pbufBid = some pb ∧ pb.perm = .rw ∧ pbsz ≤ pb.size ∧
      (∀ i, pend ≤ i → i < pend + storedLen.toNat → ∃ u : UInt8, pb.bytes i = .byte u))
    (hk : ∀ m',
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 (pend + storedLen.toNat)
        biBuf biValid ("pending" :: writtenSt) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .eq (.arrow (.var sVar) "pending") (.arrow (.var sVar) "pending_buf_size"))) := by
  subst hmem
  obtain ⟨sblkPre, hsblkPre⟩ := sh.sAt.blk_some
  have hst_eq : s.mem.blocks stBid = mPre.blocks stBid := by
    refine heff_copy.2.2.1 stBid (by simp [hsblkPre]) ?_ id id
    by_cases hz : storedLen.toNat = 0
    · simp only [hz, ↓reduceIte]; exact touchesBlock_nil stBid
    · simp only [hz, ↓reduceIte]; rintro ⟨r, hr, hrb⟩
      simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb.symm
  have hsAtCur := sh.sAt.of_blocks_eq hst_eq
  have hlt_sum : pend + storedLen.toNat < 2 ^ 64 := by have := sh.pbszLt; omega
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsAtCur hsVar (by decide) List.not_mem_nil rfl rfl fd_pending (by decide)
  refine vcExprR_arrow_readField?_schema hokS hsVar (by decide) List.not_mem_nil rfl rfl rfl
    fd_pending_buf_size (by decide) hpsv ?_
  refine StructAt.vc_write_match_at (fd := ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩) (fld := "pending")
    hsAtCur fd_pending rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .u64 (BitVec.ofNat IntKind.u64.bits (pend + storedLen.toNat)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
        <;> (congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega)) ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  have hmut_st : MemMutRange s.mem m' stBid 40 48 := by simpa [bv_toInt_zero] using hmut'
  have hpb_eq' : m'.blocks pbufBid = s.mem.blocks pbufBid := hmut_st.2.1 pbufBid sh.hne.symm
  have heff_all : LocalEffect mInit m' osInit s.os
      (if pend0 = pend + storedLen.toNat then [(stBid, 0, 5968)]
       else [(stBid, 0, 5968), (pbufBid, pend0, pend + storedLen.toNat)])
      (fun _ => False) (fun _ => False) (fun _ => False) := by
    have h12_0 := sh.eff.trans heff_copy
    have hf_eq : (fun b => False ∨ False ∧ (mInit.blocks b).isSome = true) = (fun _ => False) :=
      funext fun _ => propext ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> exact h, False.elim⟩
    have h12 := hf_eq ▸ h12_0
    have h12_norm : LocalEffect mInit s.mem osInit s.os
        (if pend0 = pend + storedLen.toNat then [(stBid, 0, 5968)]
         else [(stBid, 0, 5968), (pbufBid, pend0, pend + storedLen.toNat)])
        (fun _ => False) (fun _ => False) (fun _ => False) := by
      have hp0 := sh.pendMono
      by_cases h0s : pend0 = pend + storedLen.toNat
      · have h0p : pend0 = pend := by omega
        have hz : storedLen.toNat = 0 := by omega
        simp only [h0p, hz, ↓reduceIte, List.append_nil] at h12
        simp only [h0s, ↓reduceIte]
        exact h12.mono (fun _ _ h => h) (fun _ h => h)
          (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
          (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
      · simp only [h0s, ↓reduceIte]
        refine h12.mono ?_ ?_
          (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact False.elim h)
          (fun _ h => by rcases h with ⟨h, _⟩ | h <;> exact False.elim h)
        · intro x i ⟨r, hr, hrb, ha, hb⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · by_cases h0p : pend0 = pend
            · simp only [h0p, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
              exact ⟨(stBid, 0, 5968), .head _, hrb, ha, hb⟩
            · simp only [h0p, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with rfl | rfl
              · exact ⟨(stBid, 0, 5968), .head _, hrb, ha, hb⟩
              · exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb, ha, by dsimp only at hb ⊢; omega⟩
          · by_cases hz : storedLen.toNat = 0
            · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr2
            · simp only [hz, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
              exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb, by dsimp only at ha ⊢; omega, hb⟩
        · intro x ⟨r, hr, hrb⟩
          rcases List.mem_append.mp hr with hr1 | hr2
          · by_cases h0p : pend0 = pend
            · simp only [h0p, ↓reduceIte, List.mem_singleton] at hr1; subst hr1
              exact ⟨(stBid, 0, 5968), .head _, hrb⟩
            · simp only [h0p, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr1
              rcases hr1 with rfl | rfl
              · exact ⟨(stBid, 0, 5968), .head _, hrb⟩
              · exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb⟩
          · by_cases hz : storedLen.toNat = 0
            · simp only [hz, ↓reduceIte, List.not_mem_nil] at hr2
            · simp only [hz, ↓reduceIte, List.mem_singleton] at hr2; subst hr2
              exact ⟨(pbufBid, pend0, pend + storedLen.toNat), .tail _ (.head _), hrb⟩
    by_cases h0s : pend0 = pend + storedLen.toNat
    · simp only [h0s, ↓reduceIte] at h12_norm ⊢
      exact h12_norm.step_memMutRange_gen hmut_st (by rw [hst_eq, hsblkPre]; rfl)
        (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
          fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
    · simp only [h0s, ↓reduceIte] at h12_norm ⊢
      exact h12_norm.step_memMutRange_gen hmut_st (by rw [hst_eq, hsblkPre]; rfl)
        (Or.inr ⟨⟨(stBid, 0, 5968), .head _, rfl⟩,
          fun i h1 h2 => ⟨(stBid, 0, 5968), .head _, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
  refine hk m' ⟨sh.hne, heff_all, dmg_structAt_bs_set_pending hs', ?_, ?_,
    by have := sh.pendMono; omega, hfit, sh.pbszLt, sh.bvLe⟩
  · intro s0 s1 h0 h1 off hout
    obtain ⟨sblk1, hs1b, _, hbytes1⟩ := hmut_st.2.2 sblkPre (hst_eq.trans hsblkPre)
    rw [hs1b] at h1; cases h1
    have hfd_mem : (⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩ : FieldDesc) ∈ internalStateSchema.fields :=
      (StructSchema.field?_mem (by trees_schema_field_tac : internalStateSchema.field? "pending" = some _)).1
    have hnot_p : ¬ (40 ≤ off ∧ off < 48) := hout _ hfd_mem (.head _)
    rw [hbytes1 off (by omega)]
    exact sh.stBytes s0 sblkPre h0 hsblkPre off (fun f hf hfw => hout f hf (.tail _ hfw))
  · rcases sh.pbufBlk with ⟨pbPre, hpbPre, _, _, hconPre⟩
    rcases hpbuf_copy with ⟨pbCur, hpbCur, hrwCur, hszCur, hconCur⟩
    refine ⟨pbCur, hpb_eq'.trans hpbCur, hrwCur, hszCur, fun i hi1 hi2 => ?_⟩
    by_cases hilt : i < pend
    · by_cases hz : storedLen.toNat = 0
      · simp only [hz, ↓reduceIte] at heff_copy
        have hpeq := heff_copy.2.2.1 pbufBid (by simp [hpbPre]) (touchesBlock_nil pbufBid) id id
        rw [hpbCur, hpbPre, Option.some.injEq] at hpeq; subst hpeq
        exact hconPre i hi1 hilt
      · simp only [hz, ↓reduceIte] at heff_copy
        obtain ⟨pb', hpb', _, hout⟩ := heff_copy.2.2.2.1 pbufBid pbPre hpbPre (Or.inl ⟨(pbufBid, pend, pend + storedLen.toNat), .head _, rfl⟩) id
        rw [hpbCur, Option.some.injEq] at hpb'; subst pb'
        have hnot : ¬ InMutRanges [(pbufBid, pend, pend + storedLen.toNat)] pbufBid i := by
          rintro ⟨r, hr, _, ha, _⟩; simp only [List.mem_singleton] at hr; subst hr; dsimp only at ha; omega
        rw [hout id i hnot]; exact hconPre i hi1 hilt
    · exact hconCur i (by omega) hi2

theorem dmg_ctr_memcpy {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    (deflateMainSpecs h userExt B).toContracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).toCallContract := by
  have e1 : B.huff.spec.sym = "deflate_huff" := B.huff.sym_eq
  have e2 : B.rle.spec.sym = "deflate_rle" := B.rle.sym_eq
  have e3 : B.slow.spec.sym = "deflate_slow" := B.slow.sym_eq
  have e4 : B.fast.spec.sym = "deflate_fast" := B.fast.sym_eq
  have e5 : B.stored.spec.sym = "deflate_stored" := B.stored.sym_eq
  simp only [deflateMainSpecs, SpecEnv.toContracts_apply]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e1]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e2]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e3]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e4]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [e5]; decide)]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by show "memcpy" ≠ "memset"; decide)]
  change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _
    (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt))
    (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).sym) = _
  rw [Zlib.Proof.SpecEnv.insert_self]; rfl

theorem dmg_ptr_add_u64b {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {blk : Block}
    {idx : Nat} (hidx : idx < 2 ^ 64) (hb : m.blocks b = some blk) (h0 : 0 ≤ o.toInt + idx)
    (hle : o.toInt + idx ≤ blk.size) {t2 : CTy} {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofInt (o.toInt + idx))) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :
    vcBinary cfg tags m .add (.ptr b o) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
      (.int .u64 (BitVec.ofNat 64 idx)) t2 K := by
  have hadd : Sem.evalPtrAdd cfg tags m (.ptr b o) (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (idx : Int) =
      some (.ptr b (Int64.ofInt (o.toInt + idx))) :=
    Zlib.Proof.DeflateApi.evalPtrAdd_u8 (Zlib.Proof.DeflateApi.sizeofTy_bytef tags) hb h0 hle
  have hbin : Sem.applyBinary cfg tags m .add (.ptr b o) (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
      (.int .u64 (BitVec.ofNat 64 idx)) t2 =
      some (.ptr b (Int64.ofInt (o.toInt + idx)), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := by
    unfold Sem.applyBinary
    simp [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, Nat.mod_eq_of_lt hidx, hadd]
  have hne : (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false := rfl
  unfold vcBinary
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbin]
  exact hk

def dmgCpyCall (lenVar : String) : AnnStmt :=
  .expr ((CExpr.var "memcpy").call
    [CExpr.binary .add ((CExpr.var "s").arrow "pending_buf") ((CExpr.var "s").arrow "pending"),
     CExpr.binary .add (((CExpr.var "s").arrow "gzhead").arrow "extra") ((CExpr.var "s").arrow "gzindex"),
     CExpr.var lenVar])

/-- `zmemcpy(s->pending_buf + s->pending, s->gzhead->extra + s->gzindex, len);` -/
theorem dmg_cpy_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {Kc : ContPost} {r : RegEnv} {m : Mem} {os : OSState} {lenVar : String} {st pb hb eb : BlockId}
    {ho eo : Int64} {p g n : Nat} {vals : FieldVals} {pblk eblk : Block}
    (hsaG : StructAt prog.tags m st 0 internalStateSchema true vals) (hv : vals "gzhead" = some (.ptr hb ho))
    (hsr : r.lookup "s" = some (.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr))
    (hlen : r.lookup lenVar = some (.int .u64 (BitVec.ofNat 64 n), .typedef "ulg" (.int .u64)))
    (hmc : r.lookup "memcpy" = none)
    (hpbf : readField? prog.tags m (.ptr st 0) "internal_state" "pending_buf" = some (.ptr pb 0))
    (hp : readNatField? prog.tags m (.ptr st 0) "internal_state" "pending" = some p)
    (hgi : readNatField? prog.tags m (.ptr st 0) "internal_state" "gzindex" = some g) (hg64 : g < 2 ^ 64)
    (hbS : hb ≠ st) (hbk : ∃ blk, m.blocks hb = some blk)
    (hex : readField? prog.tags m (.ptr hb ho) "gz_header_s" "extra" = some (.ptr eb eo))
    (hebk : m.blocks eb = some eblk) (heo0 : 0 ≤ eo.toInt + g) (heosz : eo.toInt + g ≤ eblk.size)
    (hread : Readable m (.ptr eb (Int64.ofInt (eo.toInt + g))) n)
    (hpblk : m.blocks pb = some pblk) (hprw : pblk.perm = .rw) (hpsz : p + n ≤ pblk.size)
    (hne : eb ≠ pb)
    (hk : ∀ m2 pb2, MemMutRange m m2 pb p (p + n) → m2.blocks pb = some pb2 →
      (∀ i, p ≤ i → i < p + n → ∃ u : UInt8, pb2.bytes i = .byte u) →
      Kc.normal (SymState.mk r [] m2 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) Kc
      (SymState.mk r [] m os) (dmgCpyCall lenVar) := by
  have hok := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have rP := dm_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hp
  have rG := dm_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hgi
  have hpl := pblk.sizeLt; rw [ptrDiffLimit_val] at hpl
  have hel := eblk.sizeLt; rw [ptrDiffLimit_val] at hel
  have hpI : (Int64.ofInt (p : Int)).toInt = p := int64_ofInt_toInt (by omega) (by omega)
  have hwrit : Writable m (.ptr pb (Int64.ofInt (p : Int))) n :=
    ⟨pb, _, pblk, rfl, hpblk, hprw, inBounds_iff.mpr ⟨by rw [hpI]; omega, by rw [hpI]; omega⟩⟩
  have hnlt : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left n p) hpsz) (Nat.lt_trans hpl (by decide))
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnlt
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, hlenb, hconcr, hmc_pre⟩ :=
    memcpy_pre_of_readable_writable (os := os) hread (Nat.le_refl _) hwrit hne hn64
  have F3 := hok_h.fieldLayoutSome ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
    (StructSchema.field?_mem (fld := "extra") (by rfl)).1
  dsimp only at F3
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (st, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  unfold dmgCpyCall
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hmc rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [dmg_ctr_memcpy h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hpbf ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) rP ?_
  refine dmg_ptr_add_u64 (by omega) hpblk (by omega) ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine dmg_hfld M0 (s := SymState.mk r [] m os) hsaG hsr hv hbS hbk F3 (Or.inr ⟨_, rfl⟩) hex ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) rG ?_
  refine dmg_ptr_add_u64b hg64 hebk heo0 heosz ?_
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlen, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hco_mc : Sem.coerceCallArgs m fmemcpy.paramTys fmemcpy.variadic
      [(.ptr pb (Int64.ofInt (p : Int)), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.ptr eb (Int64.ofInt (eo.toInt + g)), .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       (.int .u64 (BitVec.ofNat 64 n), .int .u64)] =
      some [.ptr pb (Int64.ofInt (p : Int)), .ptr eb (Int64.ofInt (eo.toInt + g)), .int .u64 (BitVec.ofNat 64 n)] := by
    have hp_m : fmemcpy.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv_m : fmemcpy.variadic = false := rfl
    rw [hp_m, hv_m]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  rw [hco_mc]; dsimp only
  refine ⟨hmc_pre, fun rv m2 os2 hpost => ?_⟩
  rcases hpost with ⟨bd', bs', od', os_', n', hargs_mc, _, hos5_eq, hle_mc, hother_mc, hwr_mc'⟩
  rcases hos5_eq.symm with rfl
  injection hargs_mc with h0 h12; injection h0 with hbd_eq hod_eq
  injection h12 with h1 h23; injection h1 with hbs_eq hos_eq
  injection h23 with h2; injection h2 with _ hn_eq
  subst hbd_eq hod_eq hbs_eq hos_eq hn_eq
  obtain ⟨pblk5, hpblk5, hwa5⟩ := hwr_mc' bblk1 bytes hbb1 hrd_mc
  obtain ⟨hmut, hread2, _⟩ := memcpy_post_facts hlenb hconcr hbb1 hin_b1 hle_mc hother_mc hpblk5 hwa5
  rw [hpI, Int.toNat_natCast] at hmut
  refine hk m2 pblk5 hmut hpblk5 (fun i h1 h2 => ?_)
  rcases hread2 with ⟨b', o', blk', hp', hb', _, hby⟩
  injection hp' with e1 e2; subst e1 e2
  rw [hpblk5] at hb'; injection hb' with e; subst e
  have := hby (i - p) (by omega)
  rw [hpI, Int.toNat_natCast, show p + (i - p) = i by omega] at this
  exact this

end Zlib.Proof.DeflateMainGz
