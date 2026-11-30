import Zlib.Proof.Trees.Flush.Block.DynLens

/-!
# `_tr_flush_block`, dynamic arm: the code-length facts at the arm entry (`Zlib.Proof.TreesFlushBlockDynLens2`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesSend
  Zlib.Proof.TreesCompress Zlib.Proof.TreesScan Zlib.Proof.Math.Trees

theorem tfb_rs_le_mul {N c : Nat} {F G : Nat → Nat} (h : ∀ i < N, G i ≤ c * F i) : rs G N ≤ c * rs F N := by
  induction N with
  | zero => simp
  | succ N ih => rw [rs_succ, rs_succ, Nat.mul_add]; exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h N (by omega))

/-- Header size of the dynamic block (`send_all_trees`). -/
def tfbHdr (mbi maxL maxD : Nat) (lLen dLen blLen : Nat → Nat) : Nat :=
  14 + 3 * (mbi + 1) + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen

set_option maxHeartbeats 4000000 in
/-- The code-length facts of the dynamic trees at the arm entry `m4`. -/
theorem tfb_dyn_lens {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {bv : BV32}
    {litBuf n : Nat} {pblk : Block}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hst1 : m1.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags m1 dw litBuf n pblk)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os)
    (hpostD : BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os)
    (hpostBl : TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os) :
    ∃ (maxL maxD mbi : Nat) (lLen dLen blLen : Nat → Nat),
      256 ≤ maxL ∧ maxL < 286 ∧ 1 ≤ maxD ∧ maxD < 30 ∧ 3 ≤ mbi ∧ mbi ≤ 18 ∧
      bv = BitVec.ofInt IntKind.i32.bits (mbi : Int) ∧
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 2912) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxL : Int))) ∧
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 2936) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxD : Int))) ∧
      (∀ i < 286, lLen i ≤ 15) ∧ (∀ i < 30, dLen i ≤ 15) ∧
      (∀ i, maxL < i → i < 286 → lLen i = 0) ∧ (∀ i, maxD < i → i < 30 → dLen i = 0) ∧
      (∀ i ≤ maxL, Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i)))) ∧
      (∀ i ≤ maxD, Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i)))) ∧
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * (maxL + 1) + 2)) (.int .u16) =
        some (.int .u16 65535#16) ∧
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2504 + 4 * (maxD + 1) + 2)) (.int .u16) =
        some (.int .u16 65535#16) ∧
      (∀ b < 19, blLen b ≤ 7 ∧
        Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (blLen b)))) ∧
      (∀ b < 19, rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b ≠ 0 →
        1 ≤ blLen b ∧ ∃ c : Nat, c < 2 ^ blLen b ∧
          Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2748 + 4 * b)) (.int .u16) =
            some (.int .u16 (BitVec.ofNat 16 c))) ∧
      (∀ i ≤ maxL, lLen i ≠ 0 → ∃ c : Nat, c < 2 ^ lLen i ∧
        Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
      (∀ i ≤ maxD, dLen i ≠ 0 → ∃ c : Nat, c < 2 ^ dLen i ∧
        Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
      (∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15) ∧
      (∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15) ∧
      rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15 ∧
      rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15 ∧
      DynTreeNearOpt pblk litBuf n lLen dLen ∧
      Sem.readVal prog.tags m4 dw.stBid 5912 (.int .u64) =
        some (.int .u64 (BitVec.ofNat 64 (tfbHdr mbi maxL maxD lLen dLen blLen +
          (symCumBits lLen dLen pblk litBuf n + lLen 256)))) ∧
      tfbHdr mbi maxL maxD lLen dLen blLen + (symCumBits lLen dLen pblk litBuf n + lLen 256) < 2 ^ 40 := by
  rcases hinv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsymt⟩
  rcases hsymt with ⟨_, _, _, _, _, _, _, g3, _, _, e1, _⟩
  subst e1
  have hO1 : Sem.readVal prog.tags m1 dw.stBid 5912 (.int .u64) = some (.int .u64 (BitVec.ofNat 64 0)) :=
    (readVal_eq_of_blocks_eq prog.tags hst1 _ _).trans (tfb_rv_u64_field h fd_opt_len g3)
  obtain ⟨_, hlb2, hn, hdist, hL, hD, _⟩ := hsym
  have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  obtain ⟨maxL, lLen, _, hmL2, hmcL, hlenL, hzL, _, hcodeL, hoptL⟩ :=
    tfb_bt_full (F := symLtreeFreq pblk litBuf n) hpostL (fun i hi => ⟨by
      have h1 : symLtreeFreq pblk litBuf n i ≤ rs (symLtreeFreq pblk litBuf n) 286 := le_rs hi
      omega, hL i hi⟩) hO1
  obtain ⟨hbmL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨s1, hs1, _, _, _, _⟩ := tfb_stblk h hinv hst1
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have hrvL : ∀ off (ty : CTy),
      ((2504 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2912) ∨ (2916 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2976)) →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hr
    refine hbmL.readVal_nat_unchanged hs1 (by omega) (fun j hj => ?_)
    dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
    omega
  have hDf : ∀ i < 30, Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))) := fun i hi =>
    (hrvL _ (.int .u16) (Or.inl ⟨by omega, by rw [hsz16]; omega⟩)).trans (hD i hi)
  obtain ⟨maxD, dLen, hmD1, hmD2, hmcD, hlenD, hzD, _, hcodeD, hoptD⟩ :=
    tfb_bt_full (F := symDtreeFreq pblk litBuf n) hpostD (fun i hi => ⟨by
      have h1 : symDtreeFreq pblk litBuf n i ≤ rs (symDtreeFreq pblk litBuf n) 30 := le_rs hi
      omega, hDf i hi⟩) hoptL
  dsimp only [TreeKind.elems, TreeKind.descOff, TreeKind.treeOff, TreeKind.maxLen, TreeKind.extraFn]
    at hmL2 hmcL hlenL hzL hcodeL hoptL hmD2 hmcD hlenD hzD hcodeD hoptD
  obtain ⟨hl_act, hd_act, hl15, hd15, hkrL, hkrD, hnear⟩ := TreesNearOpt.dynCodeLens_of_buildTree hpostL hL
    (fun i hi => ⟨by have := (hlenL i hi).1; omega, (hlenL i hi).2⟩) hpostD hDf
    (fun i hi => ⟨by have := (hlenD i hi).1; omega, (hlenD i hi).2⟩) hn hlb2
  have hpos256 := TreesCompress.symLtreeFreq_pos_end pblk litBuf n
  have hmL1 : 256 ≤ maxL := by
    rcases Nat.lt_or_ge maxL 256 with hlt | hge
    · have := (hzL 256 hlt (by decide)).1; omega
    · exact hge
  obtain ⟨hbmD, _⟩ := tfb_btPost_facts hpostD
  obtain ⟨s2, hs2, _, _⟩ := hbmL.blkRel s1 hs1
  obtain ⟨s3, hs3, _, _⟩ := hbmD.blkRel s2 hs2
  have hrvD : ∀ off (ty : CTy),
      ((off + sizeofTy prog.tags ty ≤ 2504) ∨ (2748 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2936) ∨
        (2940 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2976)) →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hr
    refine hbmD.readVal_nat_unchanged hs2 (by omega) (fun j hj => ?_)
    dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
    omega
  rcases hpostBl with ⟨_, _, stB, maxLB, maxDB, mbi, lLenB, dLenB, blLen, optB, _, harg, hrv, hr3, hr18,
    hmcLB, hmcDB, hoptB, _, hlLenB, hdLenB, hbmBl, h65L, h65D, hblLen, hblCode, hoptB', _, _, ⟨_, hmL2B, hmD2B⟩, _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  have hbvE : bv = BitVec.ofInt IntKind.i32.bits (mbi : Int) := by injection hrv
  have hmc3L : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 2912) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxL : Int))) :=
    (hrvD 2912 (.int .i32) (Or.inr (Or.inl ⟨by decide, by rw [hsz32]; decide⟩))).trans hmcL
  have eL : maxLB = maxL := by
    have heq := hmcLB.symm.trans hmc3L
    injection heq with hv; injection hv with _ hbv
    have := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at this; omega
  subst maxLB
  have eD : maxDB = maxD := by
    have heq := hmcDB.symm.trans hmcD
    injection heq with hv; injection hv with _ hbv
    have := congrArg BitVec.toInt hbv
    rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at this; omega
  subst maxDB
  have hlL3 : ∀ i < 286, Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (lLen i))) := fun i hi =>
    (hrvD _ (.int .u16) (Or.inl (by rw [hsz16]; omega))).trans (hlenL i hi).2
  have hLB : ∀ i ≤ maxL, lLenB i = lLen i := by
    intro i hi
    have heq := (hlLenB i hi).2.symm.trans (hlL3 i (by omega))
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hlLenB i hi).1; omega),
      bv16_tn_ofNat (by have := (hlenL i (by omega)).1; omega)] at h1
    exact h1
  have hDB : ∀ i ≤ maxD, dLenB i = dLen i := by
    intro i hi
    have heq := (hdLenB i hi).2.symm.trans (hlenD i (by omega)).2
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (by have := (hdLenB i hi).1; omega),
      bv16_tn_ofNat (by have := (hlenD i (by omega)).1; omega)] at h1
    exact h1
  have hrleLf : ∀ b, rleTotalFreq lLenB maxL b = rleTotalFreq lLen maxL b :=
    fun b => (rleRun_congr hLB (maxL + 1) (Nat.le_refl _)).2 b
  have hrleDf : ∀ b, rleTotalFreq dLenB maxD b = rleTotalFreq dLen maxD b :=
    fun b => (rleRun_congr hDB (maxD + 1) (Nat.le_refl _)).2 b
  have hrleLb : rleTotalBits lLenB maxL blLen = rleTotalBits lLen maxL blLen := by
    unfold rleTotalBits
    exact rleBitsRun_congr hLB (fun _ _ => rfl) (fun i hi => (hlLenB i hi).1) (maxL + 1) (Nat.le_refl _)
  have hrleDb : rleTotalBits dLenB maxD blLen = rleTotalBits dLen maxD blLen := by
    unfold rleTotalBits
    exact rleBitsRun_congr hDB (fun _ _ => rfl) (fun i hi => (hdLenB i hi).1) (maxD + 1) (Nat.le_refl _)
  have hL' : maxL < 286 ∨ 1440 ≤ maxL := Or.inl hmL2B
  have hD' : maxD < 30 ∨ 1440 ≤ maxD := Or.inl hmD2B
  have hrvBl : ∀ off (ty : CTy), (∀ j < sizeofTy prog.tags ty, ¬ TreesBlTree.BuildBlTreeModByte maxL maxD (off + j)) →
      off < 2 ^ 63 →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hd hlt => hbmBl.readVal_nat_unchanged hs3 hlt hd
  -- opt_len
  have hoE : optB = (BitVec.ofNat 64 0 + rs64 (fun i => BitVec.ofNat 64 (symLtreeFreq pblk litBuf n i) *
      BitVec.ofNat 64 (lLen i + extraLbitsNat i)) 286) + rs64 (fun i => BitVec.ofNat 64 (symDtreeFreq pblk litBuf n i) *
      BitVec.ofNat 64 (dLen i + extraDbitsNat i)) 30 := by
    have heq := hoptB.symm.trans hoptD
    injection heq with hv; injection hv with _ hz
  rw [hoE, tfb_rs64_ofNat_mul, tfb_rs64_ofNat_mul, hrleLb, hrleDb] at hoptB'
  have hcum := symCumBits_eq_freq_sum lLen dLen pblk litBuf n hdist
  have hbL : rs (fun i => symLtreeFreq pblk litBuf n i * (lLen i + extraLbitsNat i)) 286 ≤
      20 * rs (symLtreeFreq pblk litBuf n) 286 :=
    tfb_rs_le_mul (fun i hi => by
      rw [Nat.mul_comm 20]; exact Nat.mul_le_mul_left _ (by have := hl15 i hi; have := extraLbitsNat_le i hi; omega))
  have hbD : rs (fun i => symDtreeFreq pblk litBuf n i * (dLen i + extraDbitsNat i)) 30 ≤
      28 * rs (symDtreeFreq pblk litBuf n) 30 :=
    tfb_rs_le_mul (fun i hi => by
      rw [Nat.mul_comm 28]; exact Nat.mul_le_mul_left _ (by have := hd15 i hi; have := extraDbitsNat_le i hi; omega))
  have hblL7 : ∀ b < 19, blLen b ≤ 7 := fun b hb => (hblLen b hb).1
  have hrL7 := rleTotalBits_le_7 (maxCode := maxL) (fun i hi => hl15 i (by omega)) hblL7
  have hrD7 := rleTotalBits_le_7 (maxCode := maxD) (fun i hi => hd15 i (by omega)) hblL7
  refine ⟨maxL, maxD, mbi, lLen, dLen, blLen, hmL1, hmL2, hmD1, hmD2, hr3, hr18, hbvE,
    (hrvBl 2912 (.int .i32) (fun j hj => tfb_bl_mc (Or.inl rfl) hL' hD' (by rw [hsz32] at hj; exact hj))
      (by decide)).trans hmc3L,
    (hrvBl 2936 (.int .i32) (fun j hj => tfb_bl_mc (Or.inr rfl) hL' hD' (by rw [hsz32] at hj; exact hj))
      (by decide)).trans hmcD,
    hl15, hd15, fun i h1 h2 => (hzL i h1 h2).2, fun i h1 h2 => (hzD i h1 h2).2,
    fun i hi => (hrvBl _ (.int .u16) (fun j hj => tfb_bl_dlL (by omega) (by omega) hD' (by rw [hsz16] at hj; exact hj))
      (by omega)).trans (hlL3 i (by omega)),
    fun i hi => (hrvBl _ (.int .u16) (fun j hj => tfb_bl_dlD (by omega) (by omega) hL' (by rw [hsz16] at hj; exact hj))
      (by omega)).trans (hlenD i (by omega)).2,
    h65L, h65D, hblLen,
    fun b hb hnz => hblCode b hb (by rw [hrleLf, hrleDf]; exact hnz),
    fun i hi hne => by
      obtain ⟨c, hc, hrd⟩ := hcodeL i hi hne
      exact ⟨c, hc, (hrvBl _ (.int .u16) (fun j hj => tfb_bl_fc (Or.inl rfl) (by omega) hL' hD'
        (by rw [hsz16] at hj; exact hj)) (by omega)).trans
        ((hrvD _ (.int .u16) (Or.inl (by rw [hsz16]; omega))).trans hrd)⟩,
    fun i hi hne => by
      obtain ⟨c, hc, hrd⟩ := hcodeD i hi hne
      exact ⟨c, hc, (hrvBl _ (.int .u16) (fun j hj => tfb_bl_fc (Or.inr rfl) (by omega) hL' hD'
        (by rw [hsz16] at hj; exact hj)) (by omega)).trans hrd⟩,
    hl_act, hd_act, hkrL, hkrD, hnear, ?_, ?_⟩
  · rw [hoptB']
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 3
    unfold tfbHdr; omega
  · unfold tfbHdr; omega

end Zlib.Proof.TreesFlushBlock
