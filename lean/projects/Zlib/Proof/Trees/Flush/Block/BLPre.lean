import Zlib.Proof.Trees.Flush.Block.BTCall

/-!
# `_tr_flush_block` stage (ii): `BuildBlTreePre` after the two `build_tree` calls
(`Zlib.Proof.TreesFlushBlockBLPre`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees

/-- The code-length part of a `BuildTreePost` on known frequencies `F`. -/
theorem tfb_btPost_lens {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val} {st : BlockId}
    {tk : TreeKind} {F : Nat → Nat}
    (hpost : BuildTreePost prog m os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)] rv m' os')
    (hF : ∀ i < tk.elems, F i < 65536 ∧
      Sem.readVal prog.tags m st (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (F i)))) :
    ∃ (maxCode : Nat) (len : Nat → Nat), 1 ≤ maxCode ∧ maxCode < tk.elems ∧
      Sem.readVal prog.tags m' st (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) ∧
      (∀ i < tk.elems, len i ≤ tk.maxLen ∧
        Sem.readVal prog.tags m' st (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (len i)))) ∧
      (∀ i, maxCode < i → i < tk.elems → F i = 0 ∧ len i = 0) ∧
      (∀ i < tk.elems, F i ≠ 0 → 1 ≤ len i) := by
  rcases hpost with ⟨_, _, st', tk', maxCode, _, freq0, len, _, _, harg, _, _, hfreq0, _, hmc1, hmc2, _, _, hmcR,
    _, _, hlen, hzero, hpos, _⟩
  injection harg with hp1 t1; injection hp1 with hst' _; subst hst'
  injection t1 with hp2 _; injection hp2 with _ htk
  have etk : tk' = tk := TreeKind.descOff_inj (by
    have := congrArg Int64.toInt htk
    rw [@int64_ofNat_toInt tk'.descOff (by have := tk'.bounds; omega),
      @int64_ofNat_toInt tk.descOff (by have := tk.bounds; omega)] at this
    omega)
  subst etk
  have hFeq : ∀ i < tk'.elems, freq0 i = F i := by
    intro i hi
    have heq := (hfreq0 i hi).2.symm.trans (hF i hi).2
    injection heq with hv; injection hv with _ hbv
    have h1 := congrArg BitVec.toNat hbv
    rw [bv16_tn_ofNat (hfreq0 i hi).1, bv16_tn_ofNat (hF i hi).1] at h1
    exact h1
  refine ⟨maxCode, len, hmc1, hmc2, hmcR, hlen, fun i h1 h2 => ?_, fun i hi hne => hpos i hi (by rw [hFeq i hi]; exact hne)⟩
  obtain ⟨a, b⟩ := hzero i h1 h2
  exact ⟨(hFeq i h2) ▸ a, b⟩

theorem tfb_blPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m1 m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {litBuf n : Nat} {pblk : Block} {rvL rvD : Val}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hst : m1.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags m1 dw litBuf n pblk)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] rvL m2 os)
    (hpostD : BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] rvD m3 os) :
    TreesBlTree.BuildBlTreePre prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] := by
  obtain ⟨sblk, hb, hp, hsz, hba, hk⟩ := tfb_stblk h hinv hst
  obtain ⟨hbmL, _, _, hcapL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨hbmD, ⟨o, ho⟩, ⟨sl, hsl⟩, hcapD, hdepD⟩ := tfb_btPost_facts hpostD
  obtain ⟨sblk2, hb2, hmeta2, _⟩ := hbmL.blkRel sblk hb
  obtain ⟨sblk3, hb3, hmeta3, _⟩ := hbmD.blkRel sblk2 hb2
  have hlib2 := hbmL.libGlobalsOk hb hk hlib1
  have hlib3 := hbmD.libGlobalsOk hb2 (hmeta2.2.2.2.1.trans hk) hlib2
  have hc := hinv.1
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdesc, _, _, _, h39, _, _, _, _⟩
  rcases hdesc with ⟨b_sld, b_sdd, b_sbld, hsld, hsdd, hsbld, _, _, _, _, r5, r6⟩
  obtain ⟨_, hlb2, hn, _, hL, hD, hB⟩ := hsym
  have hrv1 : ∀ off ty, Sem.readVal prog.tags m1 dw.stBid off ty = Sem.readVal prog.tags m dw.stBid off ty :=
    fun off ty => readVal_eq_of_blocks_eq prog.tags hst off ty
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  -- unchanged by the literal `build_tree`
  have hrvL : ∀ off (ty : CTy), sizeofTy prog.tags ty ≤ 8 →
      ((2504 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2912) ∨ (2916 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2976)) →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty := by
    intro off ty _ hr
    refine hbmL.readVal_nat_unchanged hb (by omega) (fun j hj => ?_)
    dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
    omega
  -- unchanged by the distance `build_tree`
  have hrvD : ∀ off (ty : CTy), sizeofTy prog.tags ty ≤ 8 →
      ((off + sizeofTy prog.tags ty ≤ 2504) ∨ (2748 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2936) ∨
        (2940 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2976)) →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty := by
    intro off ty _ hr
    refine hbmD.readVal_nat_unchanged hb2 (by omega) (fun j hj => ?_)
    dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
    omega
  have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  obtain ⟨maxL, lLen, _, hmL2, hmcL, hlenL, hzL, hposL⟩ := tfb_btPost_lens (F := symLtreeFreq pblk litBuf n) hpostL
    (fun i hi => ⟨by
      have h1 : symLtreeFreq pblk litBuf n i ≤ rs (symLtreeFreq pblk litBuf n) 286 := le_rs hi
      omega, hL i hi⟩)
  obtain ⟨maxD, dLen, hmD1, hmD2, hmcD, hlenD, _, _⟩ := tfb_btPost_lens (F := symDtreeFreq pblk litBuf n) hpostD
    (fun i hi => ⟨by
      have h1 : symDtreeFreq pblk litBuf n i ≤ rs (symDtreeFreq pblk litBuf n) 30 := le_rs hi
      omega, (hrvL (2504 + 4 * i) (.int .u16) (by rw [hsz16]; decide)
        (Or.inl ⟨by omega, by dsimp only [TreeKind.elems] at hi; rw [hsz16]; omega⟩)).trans (hD i hi)⟩)
  dsimp only [TreeKind.elems, TreeKind.descOff, TreeKind.treeOff, TreeKind.maxLen] at hmL2 hmcL hlenL hzL hposL hmD2 hmcD hlenD
  have hpos256 := TreesCompress.symLtreeFreq_pos_end pblk litBuf n
  have hmL1 : 256 ≤ maxL := by
    rcases Nat.lt_or_ge maxL 256 with hlt | hge
    · have := (hzL 256 hlt (by decide)).1; omega
    · exact hge
  refine ⟨hlib3, dw.stBid, sblk3, maxL, maxD, lLen, dLen, o, sl, rfl, hb3,
    hmeta3.2.2.1.trans (hmeta2.2.2.1.trans hp), by rw [hmeta3.1, hmeta2.1]; exact hsz,
    by rw [hmeta3.2.2.2.2, hmeta2.2.2.2.2]; exact hba,
    treeDescMemOk_of_init .bl h hlib3 b_sld b_sdd b_sbld hsld hsdd hsbld (fun he => absurd he (by decide))
      (fun he => absurd he (by decide))
      (fun _ => ⟨(hrvD 2952 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8)
          (Or.inr (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩))).trans
          ((hrvL 2952 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩)).trans
            ((hrv1 _ _).trans r5)),
        (hrvD 2968 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8)
          (Or.inr (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩))).trans
          ((hrvL 2968 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩)).trans
            ((hrv1 _ _).trans r6))⟩),
    hmL1, hmL2, hmD1, hmD2, hposL 256 (by decide) (by omega),
    (hrvD 2912 _ (by rw [hsz32]; decide) (Or.inr (Or.inl ⟨by decide, by rw [hsz32]; decide⟩))).trans hmcL,
    hmcD, ho, hsl,
    fun i hi => ⟨(hlenL i (by omega)).1,
      (hrvD (212 + 4 * i + 2) _ (by rw [hsz16]; decide) (Or.inl (by rw [hsz16]; omega))).trans (hlenL i (by omega)).2⟩,
    by
      obtain ⟨fc, dl, a, b⟩ := hcapL (maxL + 1) (by dsimp only [TreeKind.treeCap, TreeKind.elems]; omega)
      exact ⟨fc, dl, (hrvD _ _ (by rw [hsz16]; decide) (Or.inl (by rw [hsz16]; omega))).trans a,
        (hrvD _ _ (by rw [hsz16]; decide) (Or.inl (by rw [hsz16]; omega))).trans b⟩,
    fun i hi => ⟨(hlenD i (by omega)).1, (hlenD i (by omega)).2⟩,
    by
      obtain ⟨fc, dl, a, b⟩ := hcapD (maxD + 1) (by dsimp only [TreeKind.treeCap, TreeKind.elems]; omega)
      exact ⟨fc, dl, a, b⟩,
    fun b hb' => (hrvD (2748 + 4 * b) (.int .u16) (by rw [hsz16]; decide) (Or.inr (Or.inl ⟨by omega, by rw [hsz16]; omega⟩))).trans
      ((hrvL (2748 + 4 * b) (.int .u16) (by rw [hsz16]; decide) (Or.inl ⟨by omega, by rw [hsz16]; omega⟩)).trans (hB b hb')),
    fun i hi => by
      obtain ⟨fc, dl, a, b⟩ := h39 i hi
      exact ⟨fc, dl,
        (hrvD (2748 + 4 * i) (.int .u16) (by rw [hsz16]; decide) (Or.inr (Or.inl ⟨by omega, by rw [hsz16]; omega⟩))).trans
          ((hrvL (2748 + 4 * i) (.int .u16) (by rw [hsz16]; decide) (Or.inl ⟨by omega, by rw [hsz16]; omega⟩)).trans
            ((hrv1 _ _).trans a)),
        (hrvD (2748 + 4 * i + 2) (.int .u16) (by rw [hsz16]; decide) (Or.inr (Or.inl ⟨by omega, by rw [hsz16]; omega⟩))).trans
          ((hrvL (2748 + 4 * i + 2) (.int .u16) (by rw [hsz16]; decide) (Or.inl ⟨by omega, by rw [hsz16]; omega⟩)).trans
            ((hrv1 _ _).trans b))⟩,
    hdepD⟩

end Zlib.Proof.TreesFlushBlock
