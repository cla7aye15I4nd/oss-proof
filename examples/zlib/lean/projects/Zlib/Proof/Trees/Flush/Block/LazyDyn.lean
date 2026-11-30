import Zlib.Proof.Trees.Flush.Block.LazyStored

/-!
# `_tr_flush_block` under the Lazy invariant: dynamic-tree semantics (`Zlib.Proof.TreesFlushBlockLazyDyn`)

Copies over the Lazy invariant of `tf_dyn_lens_fib` / `tf_dynSem` (`TreesFibFlush`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesSend
  Zlib.Proof.TreesCompress Zlib.Proof.TreesScan Zlib.Proof.Math.Trees
  Zlib.Proof.TreesHdrSmall Zlib.Proof.TreesHdrSmallFinal Zlib.Proof.TreesHdrSmallPrefix Zlib.Proof.HdrSmall
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

set_option maxHeartbeats 4000000 in
/-- `tfb_dyn_lens` plus the named tree facts of both trees (for `litBuf ≤ 2582`). -/
theorem tf_dyn_lens_fib {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {bv : BV32}
    {litBuf n : Nat} {pblk : Block}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hst1 : m1.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags m1 dw litBuf n pblk)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os)
    (hpostD : BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os)
    (hpostBl : TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os) :
    ∃ (maxL maxD mbi : Nat) (lLen dLen blLen : Nat → Nat),
      (256 ≤ maxL ∧ maxL < 286 ∧ 1 ≤ maxD ∧ maxD < 30 ∧ 3 ≤ mbi ∧ mbi ≤ 18 ∧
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
      tfbHdr mbi maxL maxD lLen dLen blLen + (symCumBits lLen dLen pblk litBuf n + lLen 256) < 2 ^ 40) ∧
      (litBuf ≤ 2582 →
        DummyOnly (symLtreeFreq pblk litBuf n) lLen 286 ∧ DummyOnly (symDtreeFreq pblk litBuf n) dLen 30 ∧
        FibDepth (symLtreeFreq pblk litBuf n) lLen 286 ∧ FibDepth (symDtreeFreq pblk litBuf n) dLen 30 ∧
        FibWeight (symLtreeFreq pblk litBuf n) lLen 286 ∧ FibWeight (symDtreeFreq pblk litBuf n) dLen 30 ∧
        DummyShape (symLtreeFreq pblk litBuf n) lLen 286 ∧ DummyShape (symDtreeFreq pblk litBuf n) dLen 30 ∧
        DistNonempty dLen) ∧
      (∃ f : Nat → Nat, (∀ b < 19, f b = blFreq lLen dLen maxL maxD b) ∧
        Zlib.Proof.Math.HuffFib.HfLimModel 7 19 f blLen) := by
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
    hmcLB, hmcDB, hoptB, _, hlLenB, hdLenB, hbmBl, h65L, h65D, hblLen, hblCode, hoptB', _, _, ⟨_, hmL2B, hmD2B⟩, hlimB⟩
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
  have hfacts : litBuf ≤ 2582 →
      DummyOnly (symLtreeFreq pblk litBuf n) lLen 286 ∧ DummyOnly (symDtreeFreq pblk litBuf n) dLen 30 ∧
      FibDepth (symLtreeFreq pblk litBuf n) lLen 286 ∧ FibDepth (symDtreeFreq pblk litBuf n) dLen 30 ∧
      FibWeight (symLtreeFreq pblk litBuf n) lLen 286 ∧ FibWeight (symDtreeFreq pblk litBuf n) dLen 30 ∧
      DummyShape (symLtreeFreq pblk litBuf n) lLen 286 ∧ DummyShape (symDtreeFreq pblk litBuf n) dLen 30 ∧
      DistNonempty dLen := by
    intro hsm
    obtain ⟨a1, a2, a3, a4, _⟩ := tf_facts_of_buildTreePost (tk := .lit) (F := symLtreeFreq pblk litBuf n) (L := lLen)
      hpostL rfl (fun i (hi : i < 286) => ⟨by have := le_rs (F := symLtreeFreq pblk litBuf n) hi; omega, hL i hi⟩)
      (fun i hi => ⟨by have := (hlenL i hi).1; omega, (hlenL i hi).2⟩)
      (show rs (symLtreeFreq pblk litBuf n) 286 < 2584 by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := tf_facts_of_buildTreePost (tk := .dist) (F := symDtreeFreq pblk litBuf n) (L := dLen)
      hpostD rfl (fun i (hi : i < 30) => ⟨by have := le_rs (F := symDtreeFreq pblk litBuf n) hi; omega, hDf i hi⟩)
      (fun i hi => ⟨by have := (hlenD i hi).1; omega, (hlenD i hi).2⟩)
      (show rs (symDtreeFreq pblk litBuf n) 30 < 2584 by omega)
    exact ⟨a1, b1, a2, b2, a3, b3, a4, b4, b5⟩
  refine ⟨maxL, maxD, mbi, lLen, dLen, blLen, ⟨hmL1, hmL2, hmD1, hmD2, hr3, hr18, hbvE,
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
    hl_act, hd_act, hkrL, hkrD, hnear, ?_, ?_⟩, hfacts, ?_⟩
  rotate_left 2
  · obtain ⟨f, hf, hmod⟩ := hlimB
    exact ⟨f, fun b hb => by rw [hf b hb, hrleLf, hrleDf]; rfl, hmod⟩
  · rw [hoptB']
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 3
    unfold tfbHdr; omega
  · unfold tfbHdr; omega

/-- `tfb_dynSem` without `HdrSmallObl` and without further hypotheses: all tree facts are exported
by `build_tree` / `build_bl_tree`. -/
theorem tf_dynSem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : TfbDynSemObl h := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb pbszO bv0O m5 biBuf5
    hpre hW hc hneq hpbszO hbvO sh1
  have hshape := tfb_blShape_of_posW h hW
  obtain ⟨hst, hinv, heff, _, hpostL, hpostD, hpostBl, hol, hsl, _, _, h2, _, hlvP⟩ := hW
  rcases hpre with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, pend, bv0, pbsz,
    hargs, hlast, hsp, hstrm, hinv', htc, _, hlvl, _, hsb_own, hpo, hpend, hbv, hpbsz, _, _, hlvlpos, _⟩
  subst hsp hstrm
  injection hargs with e1 t1; injection e1 with e1'
  injection t1 with e2 t2; subst e2
  injection t2 with e3 t3; injection e3 with _ e3'; subst e3'
  injection t3 with e4 _; injection e4 with _ e4'; subst e4'
  have hst' : dw'.stBid = dwI.stBid := e1'.symm.trans hst.symm
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv hst'
  subst ed
  injection es with es1 es2; subst es1 es2
  rw [← hst] at hpostL hpostD hpostBl hshape hlvP hol hsl
  obtain ⟨lv, hlv, hlvpos⟩ := hlvP
  have hlvE : lvl = lv := Option.some.inj (hlvl.symm.trans hlv)
  subst hlvE
  have hp0 : pend = 0 := hlvlpos hlvpos
  subst hp0
  obtain ⟨_, _, _, _, _, _, _, hsb_st, hsb_pb⟩ := tfb_distinct hinv' hsb_own
  have heff' := heff
  obtain ⟨⟨_, hbm1, _⟩, _⟩ := heff'
  have hst1 : m1.blocks dw'.stBid = m.blocks dw'.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨litB, nB, pblkB, hsymB, hpbB, hlbR, hsnR⟩ := tfb_symFacts hinv' hst1
  have hsymB0 := hsymB
  obtain ⟨hlb1, hlb2, hnB, hdistB, _⟩ := hsymB
  obtain ⟨harm, hrfS, hoth⟩ := tfb_armPre_pos h hinv' hsb_own htc heff hpostL hpostD hpostBl hshape
  have harm' := harm
  rcases harm' with ⟨hlib4, ⟨s0, s4, hs0, hs4, hmeta4, _, hp4, hsz4, hba4⟩, _, _, _, _, _, _, _, _, _, _, hpbuf4, _⟩
  rcases hpbuf4 with ⟨lb4, pbsz4, pOut4, pend4, symN4, _, _, _, _, biBuf4, biValid4, biUsed4, pblk4,
    f1, f2, f3, _, f5, f6, f7, _, _, _, _, f12, _, f14,
    _, _, d3, _, _, _, _, _, _, _, _, _, hpblk4, _, hpp4, hpsz4, _, _, hby4⟩
  have hrn : ∀ fld, fld ∉ tfbStModNames →
      readNatField? prog.tags m4 (.ptr dw'.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw'.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrfS fld hn]
  have hlbE : lb4 = litB := Option.some.inj (f1.symm.trans ((hrn _ (by decide)).trans hlbR))
  subst lb4
  have hpendE : pend4 = 0 := Option.some.inj (f5.symm.trans ((hrn _ (by decide)).trans hpend))
  subst pend4
  have hpbszE : pbsz4 = pbsz := Option.some.inj (f2.symm.trans ((hrn _ (by decide)).trans hpbsz))
  have d3' : pbsz = 4 * litB := by rw [← hpbszE]; exact d3
  subst pbsz4
  have hsnE : symN4 = 3 * nB := Option.some.inj (f7.symm.trans ((hrn _ (by decide)).trans hsnR))
  subst symN4
  have hpbE : m4.blocks dw'.pbufBid = m.blocks dw'.pbufBid := by
    have hne0 := DeflateStateInvCoreLazy.stBid_ne_pbufBid hinv'.1
    exact hoth _ (fun e => hne0 e.symm) (fun e => hsb_pb e.symm)
  have hpbk : pblk4 = pblkB := Option.some.inj (hpblk4.symm.trans (hpbE.trans hpbB))
  subst hpbk
  have hpbsz4 := (hrn _ (by decide)).trans hpbsz
  obtain ⟨_, _, hne, _, _, _, _, _, _, _, _, _, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv'.1 hpend hbv hpbsz
  have hE1 : pbszO = pbsz := Option.some.inj (hpbszO.symm.trans hpbsz)
  subst pbszO
  have hE2 : bv0O = bv0 := Option.some.inj (hbvO.symm.trans hbv)
  subst bv0O
  have hcomp := internalStateSchemaComplete_of_init h
  have hok := internalStateLayoutOK_of_init h
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  -- code lengths
  obtain ⟨maxL, maxD, mbi, lLen, dLen, blLen, ⟨hmL1, hmL2, hmD1, hmD2, hb3, hb18, hbvx, hmcL4, hmcD4, hl15, hd15,
    hzL, hzD, hlL4, hdL4, h65L4, h65D4, hbl4, hblC4, hcL4, hcD4, hl_act, hd_act, hkrL, hkrD, hnear, hopt4, hXlt⟩,
    hfacts, hblmod⟩ := tf_dyn_lens_fib h hinv' hst1 hsymB0 hpostL hpostD hpostBl
  -- arm choice
  have hslv := tfb_static_value h hinv' hst1 hsymB0 hpostL hpostD hpostBl hsl
  have hol4 : Sem.readVal prog.tags m4 dw'.stBid 5912 (.int .u64) = some (.int .u64 ol) := by
    have := readVal_of_readField?_schema hok rfl fd_opt_len hol
    have hoff : Int64.ofInt ((0 : Int64).toInt + ((5912 : Nat) : Int)) = 5912 := rfl
    rw [hoff] at this; unfold Sem.readVal at this ⊢; exact this
  have holv : ol.toNat = tfbHdr mbi maxL maxD lLen dLen blLen + (symCumBits lLen dLen pblk4 litB nB + lLen 256) := by
    have heq := hol4.symm.trans hopt4
    injection heq with hv; injection hv with _ hz
    rw [hz]
    first
      | (dsimp only [IntKind.bits]; exact bv64_tn_ofNat (by omega))
      | (simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
  have hS31 := static_symCumBits_le_31 nB hdistB
  have hcond : ¬ ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) := fun c => hneq (h2 c).symm
  have hopt_lt : tfbHdr mbi maxL maxD lLen dLen blLen + (symCumBits lLen dLen pblk4 litB nB + lLen 256) <
      symCumBits staticLtreeLen staticDtreeLen pblk4 litB nB + staticLtreeLen 256 := by
    have h256 : staticLtreeLen 256 = 7 := by decide
    have e1 := tfb_lenb_toNat (x := sl) (by omega)
    have e2 := tfb_lenb_toNat (x := ol) (by omega)
    have : ¬ (tfbLenb sl).toNat ≤ (tfbLenb ol).toNat := fun hh => hcond (Or.inl hh)
    rw [h256]; omega
  have hbnd := tf_dyn_bounds (bv0 := bv0) hlb1 hlb2 hnB hbv16 hmL1 hmL2 hmD2 hb18 hdistB hl_act hd_act
    hl15 hd15 (fun b hb => (hbl4 b hb).1) hkrL hkrD hnear
    (fun hsm => hfacts (by omega))
    (tf_blNear hmL2 hmD2 (fun i _ => hl15 i (by omega)) (fun i _ => hd15 i (by omega)) hblmod).1
    (tf_blNear hmL2 hmD2 (fun i _ => hl15 i (by omega)) (fun i _ => hd15 i (by omega)) hblmod).2
    hopt_lt
  have hcum0 : symCumBits lLen dLen pblk4 litB 0 = 0 := rfl
  have hb0 := hbnd.2
  -- the header
  have har : 8 * (if 16 - 3 < bv0 then 0 + 2 else 0) + (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) = bv0 + 3 ∧
      (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) ≤ 16 := by
    by_cases hcc : 16 - 3 < bv0 <;> simp only [hcc, ↓reduceIte] <;> omega
  generalize (if 16 - 3 < bv0 then 0 + 2 else 0) = pend1 at sh1 har
  generalize (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) = bv1 at sh1 har
  have hw3 : ∀ nm ∈ (["bi_valid", "bi_buf", "pending"] : List String),
      nm ∈ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) := by decide
  obtain ⟨s5, hs5, hsz5e, _, hperm5, _, hba5e⟩ := sh1.stBlk_meta hs4
  obtain ⟨pblk5, hp5, hprw5, hpsz5, _⟩ := sh1.pbufBlk
  have hpb5 : Sem.readVal prog.tags m5 dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw'.pbufBid 0) := by simpa [bv_toInt_zero] using sh1.sAt.readField fd_pending_buf (by vc_field_vals_tac)
  have hpe5 : Sem.readVal prog.tags m5 dw'.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend1)) := by
    simpa [bv_toInt_zero] using sh1.sAt.readField fd_pending (by vc_field_vals_tac)
  have hbb5 : Sem.readVal prog.tags m5 dw'.stBid 5936 (.typedef "ush" (.int .u16)) = some (.int .u16 biBuf5) := by
    simpa [bv_toInt_zero] using sh1.sAt.readField fd_bi_buf (by vc_field_vals_tac)
  have hbv5 : Sem.readVal prog.tags m5 dw'.stBid 5940 (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv1 : Int))) := by
    simpa [bv_toInt_zero] using sh1.sAt.readField fd_bi_valid (by vc_field_vals_tac)
  have hl5 : ∀ i ≤ maxL, Sem.readVal prog.tags m5 dw'.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (lLen i))) := fun i hi =>
    tfb_bs_rv sh1 hw3 hs4 (by omega) (by rw [hsz16]; omega) (hlL4 i hi)
  have hd5 : ∀ i ≤ maxD, Sem.readVal prog.tags m5 dw'.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (dLen i))) := fun i hi =>
    tfb_bs_rv sh1 hw3 hs4 (by omega) (by rw [hsz16]; omega) (hdL4 i hi)
  have hbl5 : ∀ b < 19, Sem.readVal prog.tags m5 dw'.stBid (Int64.ofNat (2748 + 4 * b + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (blLen b))) := fun b hb =>
    tfb_bs_rv sh1 hw3 hs4 (by omega) (by rw [hsz16]; omega) (hbl4 b hb).2
  refine ⟨maxL, maxD, mbi, s5, hbvx, hs5,
    tfb_bs_rv sh1 hw3 hs4 (by decide) (by rw [hsz32]; decide) hmcL4,
    tfb_bs_rv sh1 hw3 hs4 (by decide) (by rw [hsz32]; decide) hmcD4,
    by omega, by omega, by omega, ?_, fun m6 hpostS => ?_⟩
  · refine ⟨sh1.libGlobalsOk hlib4, dw'.stBid, dw'.pbufBid, s5, maxL + 1, maxD + 1, mbi + 1, pbsz, pend1, bv1,
      biBuf5, lLen, dLen, blLen, by rw [show ((maxL + 1 : Nat) : Int) = (maxL : Int) + 1 by omega,
        show ((maxD + 1 : Nat) : Int) = (maxD : Int) + 1 by omega, show ((mbi + 1 : Nat) : Int) = (mbi : Int) + 1 by omega],
      sh1.hne, hs5,
      by rw [hperm5]; exact hp4, by rw [hsz5e]; exact hsz4, by rw [hba5e]; exact hba4,
      sh1.sAt.congr_vals (fun _ _ _ h => by cases h), hpb5, hpe5, hbb5, hbv5,
      ⟨pblk5, hp5, hprw5, hpsz5⟩, sh1.bvLe, by omega, by omega, by omega, by omega, by omega, by omega,
      fun i hi => ⟨hl15 i (by omega), hl5 i (by omega)⟩,
      tfb_bs_rv sh1 hw3 hs4 (by omega) (by rw [hsz16]; omega) h65L4,
      fun i hi => ⟨hd15 i (by omega), hd5 i (by omega)⟩,
      tfb_bs_rv sh1 hw3 hs4 (by omega) (by rw [hsz16]; omega) h65D4,
      fun b hb => ⟨(hbl4 b hb).1, hbl5 b hb⟩,
      fun b hb hnz => by
        simp only [Nat.add_sub_cancel] at hnz
        obtain ⟨h1, c, hc, hrd⟩ := hblC4 b hb hnz
        exact ⟨h1, c, hc, tfb_bs_rv sh1 hw3 hs4 (by omega) (by rw [hsz16]; omega) hrd⟩,
      by simp only [Nat.add_sub_cancel]; have := hbnd.1; unfold tfbHdr at this; omega⟩
  · rcases hpostS with ⟨_, _, _, stS, pbS, lcS, dcS, blcS, pbszS, pend0S, pendS, bv0S, bvS, biBuf0S, biBufS,
      lLS, dLS, blLS, hargS, _, hlc2, _, hdc2, _, hbc2, hpbS, hpendS0, _, hbvS0, hbv0S16, _, hlLS, hdLS, hblLS,
      hbitsS, shS⟩
    injection hargS with a1 t1; injection a1 with hstS _; subst hstS
    injection t1 with a2 t2; injection a2 with _ hlcE
    injection t2 with a3 t3; injection a3 with _ hdcE
    injection t3 with a4 _; injection a4 with _ hbcE
    have elc : lcS = maxL + 1 := by
      have := congrArg BitVec.toInt hlcE
      simp only [IntKind.bits, BitVec.toInt_ofInt] at this
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at this; omega
    have edc : dcS = maxD + 1 := by
      have := congrArg BitVec.toInt hdcE
      simp only [IntKind.bits, BitVec.toInt_ofInt] at this
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at this; omega
    have ebc : blcS = mbi + 1 := by
      have := congrArg BitVec.toInt hbcE
      simp only [IntKind.bits, BitVec.toInt_ofInt] at this
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at this; omega
    subst elc edc ebc
    have hpbE : pbS = dw'.pbufBid := by
      have e := hpbS.symm.trans hpb5; simp only [Option.some.injEq, Val.ptr.injEq] at e; exact e.1
    subst hpbE
    have ep0 : pend0S = pend1 := by
      have heq := hpendS0.symm.trans hpe5
      injection heq with hv; injection hv with _ hbv'
      have h1 := congrArg BitVec.toNat hbv'
      have := shS.pendMono; have := shS.pendLe; have := shS.pbszLt; have := sh1.pendLe; have := sh1.pbszLt
      simp only [IntKind.bits, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    subst ep0
    have eb0 : bv0S = bv1 := by
      have heq := hbvS0.symm.trans hbv5
      injection heq with hv; injection hv with _ hbv'
      have h1 := congrArg BitVec.toInt hbv'
      rw [bv32_ti_ofNat (by omega), bv32_ti_ofNat (by omega)] at h1; omega
    subst eb0
    have hLS : ∀ i ≤ maxL, lLS i = lLen i := by
      intro i hi
      have heq := (hlLS i (by omega)).2.symm.trans (hl5 i hi)
      injection heq with hv; injection hv with _ hbv'
      have h1 := congrArg BitVec.toNat hbv'
      rw [bv16_tn_ofNat (by have := (hlLS i (by omega)).1; omega), bv16_tn_ofNat (by have := hl15 i (by omega); omega)] at h1
      exact h1
    have hDS : ∀ i ≤ maxD, dLS i = dLen i := by
      intro i hi
      have heq := (hdLS i (by omega)).2.symm.trans (hd5 i hi)
      injection heq with hv; injection hv with _ hbv'
      have h1 := congrArg BitVec.toNat hbv'
      rw [bv16_tn_ofNat (by have := (hdLS i (by omega)).1; omega), bv16_tn_ofNat (by have := hd15 i (by omega); omega)] at h1
      exact h1
    have hBS : ∀ b < 19, blLS b = blLen b := by
      intro b hb
      have heq := (hblLS b hb).2.symm.trans (hbl5 b hb)
      injection heq with hv; injection hv with _ hbv'
      have h1 := congrArg BitVec.toNat hbv'
      rw [bv16_tn_ofNat (by have := (hblLS b hb).1; omega), bv16_tn_ofNat (by have := (hbl4 b hb).1; omega)] at h1
      exact h1
    have hrlL : rleTotalBits lLS maxL blLS = rleTotalBits lLen maxL blLen := by
      unfold rleTotalBits
      exact rleBitsRun_congr hLS hBS (fun i hi => (hlLS i (by omega)).1) (maxL + 1) (Nat.le_refl _)
    have hrlD : rleTotalBits dLS maxD blLS = rleTotalBits dLen maxD blLen := by
      unfold rleTotalBits
      exact rleBitsRun_congr hDS hBS (fun i hi => (hdLS i (by omega)).1) (maxD + 1) (Nat.le_refl _)
    simp only [Nat.add_sub_cancel] at hbitsS
    rw [hrlL, hrlD] at hbitsS
    have hbits : 8 * pendS + bvS = bv0 + 3 + tfbHdr mbi maxL maxD lLen dLen blLen := by
      unfold tfbHdr; omega
    have shS' := shS.with_pbsz (pbsz' := pbsz) hp5 (by have := hbnd.1; unfold tfbHdr at this hbits; omega)
      hpsz5 sh1.pbszLt
    have sh46 := sh1.trans shS'
    have hw6 : ∀ nm ∈ (["bi_valid", "bi_buf", "pending"] ++ ["bi_buf", "bi_valid", "pending"] : List String),
        nm ∈ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) := by decide
    obtain ⟨s6, hs6, hsz6e, _, _, _, _⟩ := sh46.stBlk_meta hs4
    obtain ⟨pblk6, hp6, hmeta6, hsz6p, _, hold6⟩ := sh46.pbuf_post_facts hpblk4
    have hprw6 : pblk6.perm = .rw := by rw [hmeta6.2.2.1]; exact hpp4
    have hby6 : ∀ j < 3 * nB, pblk6.bytes (litB + j) = pblk4.bytes (litB + j) := fun j hj =>
      hold6 _ (by have := hb0 0 (by omega); omega)
    have hpb6 : readField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "pending_buf" =
        some (.ptr dw'.pbufBid 0) := sh46.sAt.readField?_eq rfl fd_pending_buf (by vc_field_vals_tac)
    have hpbsz6 : readNatField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "pending_buf_size" = some pbsz := by
      unfold readNatField? at hpbsz4 ⊢; rw [sh46.readField?_unchanged hcomp hs4 (by decide)]; exact hpbsz4
    have hpend6 : readNatField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "pending" = some pendS := by
      unfold readNatField?; rw [sh46.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
      simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
      dsimp only [IntKind.bits]; exact bv64_tn_ofNat (by have := sh46.pbszLt; have := sh46.pendLe; omega)
    have hbv6 : readNatField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "bi_valid" = some bvS :=
      StructAt.readNatField?_i32_of_nonneg sh46.sAt rfl fd_bi_valid (by vc_field_vals_tac)
        (by rw [bv32_ti_ofNat (by have := sh46.bvLe; omega)]; omega)
        (by rw [bv32_ti_ofNat (by have := sh46.bvLe; omega)]; omega)
    have hbb6 := StructAt.readNatField?_u16 sh46.sAt rfl fd_bi_buf (by vc_field_vals_tac) rfl
    have hsb6 : readField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "sym_buf" =
        some (.ptr dw'.pbufBid (Int64.ofNat litB)) := (sh46.readField?_unchanged hcomp hs4 (by decide)).trans f6
    have hlb6 : readNatField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "lit_bufsize" = some litB := by
      unfold readNatField? at f1 ⊢; rw [sh46.readField?_unchanged hcomp hs4 (by decide)]; exact f1
    have hsn6 : readNatField? prog.tags m6 (.ptr dw'.stBid 0) "internal_state" "sym_next" = some (3 * nB) := by
      unfold readNatField? at f7 ⊢; rw [sh46.readField?_unchanged hcomp hs4 (by decide)]; exact f7
    have h3n : 3 * nB / 3 = nB := by omega
    have hfqL : ∀ i, symLtreeFreq pblk6 litB nB i = symLtreeFreq pblk4 litB nB i := tfb_symLtreeFreq_congr nB hby6
    have hfqD : ∀ i, symDtreeFreq pblk6 litB nB i = symDtreeFreq pblk4 litB nB i := tfb_symDtreeFreq_congr nB hby6
    have hP := tfb_symPrefixBits_congr (pblk := pblk4) (pblk' := pblk6) (litBuf := litB) lLen dLen
    refine ⟨s6, hs6, ⟨sh46.libGlobalsOk hlib4, dw'.stBid, dw'.pbufBid, dw'.stBid, dw'.stBid, 212, 2504, pbsz, litB,
      3 * nB, pendS, bvS, biBufS.toNat, pblk6, lLen, dLen, rfl, sh46.hne,
      sh46.sAt.congr_vals (fun _ _ _ h => by cases h),
      hpb6, hpbsz6, hpend6, hbb6, hbv6, hsb6, hlb6, hsn6, sh46.bvLe, by omega, by omega, sh46.pbszLt, by omega,
      hp6, hprw6, hsz6p, fun j hj => by rw [hby6 j hj]; exact hby4 j hj,
      fun k hk => by
        rw [tfb_symDistAt_congr (hby6 (3 * k) (by omega)) (by rw [Nat.add_assoc]; exact hby6 (3 * k + 1) (by omega))]
        exact hdistB k (by omega),
      ⟨hne, fun _ => ⟨by decide, by decide⟩, ⟨s6, hs6, by rw [hsz6e]; omega, by decide⟩, fun i hi ha => ?_⟩,
      ⟨hne, fun _ => ⟨by decide, by decide⟩, ⟨s6, hs6, by rw [hsz6e]; omega, by decide⟩, fun i hi ha => ?_⟩,
      fun k hk => ?_, ?_⟩, fun m7 hpost => ?_⟩
    · rw [h3n, hfqL i] at ha
      obtain ⟨hl1, hl15'⟩ := hl_act i hi (by omega)
      have hiL : i ≤ maxL := by
        rcases Nat.lt_or_ge maxL i with hlt | hge
        · have := hzL i hlt hi; omega
        · exact hge
      obtain ⟨c, hc, hrd⟩ := hcL4 i hiL (by omega)
      have hc15 : c < 2 ^ 15 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hl15')
      refine ⟨hl1, hl15', BitVec.ofNat 16 c, by
        first
          | (simp only [BitVec.toNat_ofNat]; omega)
          | (dsimp only [IntKind.bits]; rw [bv16_tn_ofNat (by omega)]; exact hc15),
        tfb_bs_rv sh46 hw6 hs4 (by omega) (by rw [hsz16]; omega) hrd, ?_⟩
      dsimp only [bvu16, IntKind.bits]
      exact tfb_bs_rv sh46 hw6 hs4 (by omega) (by rw [hsz16]; omega) (hlL4 i hiL)
    · rw [h3n, hfqD i] at ha
      obtain ⟨hl1, hl15'⟩ := hd_act i hi (by omega)
      have hiD : i ≤ maxD := by
        rcases Nat.lt_or_ge maxD i with hlt | hge
        · have := hzD i hlt hi; omega
        · exact hge
      obtain ⟨c, hc, hrd⟩ := hcD4 i hiD (by omega)
      have hc15 : c < 2 ^ 15 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hl15')
      refine ⟨hl1, hl15', BitVec.ofNat 16 c, by
        first
          | (simp only [BitVec.toNat_ofNat]; omega)
          | (dsimp only [IntKind.bits]; rw [bv16_tn_ofNat (by omega)]; exact hc15),
        tfb_bs_rv sh46 hw6 hs4 (by omega) (by rw [hsz16]; omega) hrd, ?_⟩
      dsimp only [bvu16, IntKind.bits]
      exact tfb_bs_rv sh46 hw6 hs4 (by omega) (by rw [hsz16]; omega) (hdL4 i hiD)
    · rw [hP k (fun j hj => hby6 j (by omega)), symPrefixBits_eq_symCumBits]
      have := hb0 k (by omega)
      unfold tfbHdr at this hbits; omega
    · rw [h3n, hP nB hby6, symPrefixBits_eq_symCumBits]
      have := hbnd.1
      unfold tfbHdr at this hbits; omega
    · rcases hpost with ⟨_, _, _, stB, pbB, ltB, dtB, ltO, dtO, pbszP, litP, symP, pend0P, bv0P, pend', bv',
        biBuf', pblk0P, pblk', LP, DP, harg, _, _, hpbP, hpbszP, hpend0P, _, _, _, _, _, _, shP, _, _, _, _, _, _, _,
        hcapP, _, _, _, _, hrfP, _⟩
      injection harg with a1 _; injection a1 with hstB _
      subst hstB
      have hpbE : pbB = dw'.pbufBid := by
        have e := hpbP.symm.trans hpb6; simp only [Option.some.injEq, Val.ptr.injEq] at e; exact e.1
      subst hpbE
      have e1 : pbszP = pbsz := Option.some.inj (hpbszP.symm.trans hpbsz6)
      subst e1
      have e2 : pend0P = pendS := Option.some.inj (hpend0P.symm.trans hpend6)
      subst e2
      refine ⟨pend', biBuf', bv', (sh46.trans shP).widen_written (by decide), ⟨biUsed4, ?_⟩, hcapP⟩
      unfold readIntField? at f14 ⊢
      rw [hrfP "bi_used" (by decide), sh46.readField?_unchanged hcomp hs4 (by decide)]; exact f14

end

end Zlib.Proof.TreesFlushBlockLazy
