import Zlib.Proof.Trees.Flush.Block.ArmPre2

/-!
# `_tr_flush_block`: `TfbArmPre` at the `level > 0` arm entry (`Zlib.Proof.TreesFlushBlockArmPre3`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

theorem tfb_btPost_maxCode {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val} {st : BlockId}
    {tk : TreeKind}
    (hpost : BuildTreePost prog m os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)] rv m' os') :
    ∃ maxCode : Nat, maxCode < tk.elems ∧
      Sem.readVal prog.tags m' st (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) := by
  rcases hpost with ⟨_, _, st', tk', maxCode, _, _, _, _, _, harg, _, _, _, _, _, hmc2, _, _, hmcR, _⟩
  injection harg with hp1 t1; injection hp1 with hst' _; subst hst'
  injection t1 with hp2 _; injection hp2 with _ htk
  have etk : tk' = tk := TreeKind.descOff_inj (by
    have := congrArg Int64.toInt htk
    rw [@int64_ofNat_toInt tk'.descOff (by have := tk'.bounds; omega),
      @int64_ofNat_toInt tk.descOff (by have := tk.bounds; omega)] at this
    omega)
  subst etk
  exact ⟨maxCode, hmc2, hmcR⟩

theorem tfb_d_lit_fc {i j : Nat} (hi : i < 573) (hj : j < 2) : ¬ BuildTreeModByte .dist (212 + 4 * i + j) := by
  dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]; omega
theorem tfb_d_lit_dl {i j : Nat} (hi : i < 573) (hj : j < 2) : ¬ BuildTreeModByte .dist (212 + 4 * i + 2 + j) := by
  dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]; omega
theorem tfb_bl_fc {maxL maxD i j base : Nat} (hb : base = 212 ∨ base = 2504) (hi : base + 4 * i < 2748)
    (hL : maxL < 286 ∨ 1440 ≤ maxL) (hD : maxD < 30 ∨ 1440 ≤ maxD) (hj : j < 2) :
    ¬ TreesBlTree.BuildBlTreeModByte maxL maxD (base + 4 * i + j) := by
  dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap,
    TreeKind.elems, TreeKind.descOff]; omega
theorem tfb_bl_dlL {maxL maxD i j : Nat} (hi : i < 573) (hne : i ≠ maxL + 1)
    (hD : maxD < 30 ∨ 1440 ≤ maxD) (hj : j < 2) :
    ¬ TreesBlTree.BuildBlTreeModByte maxL maxD (212 + 4 * i + 2 + j) := by
  dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap,
    TreeKind.elems, TreeKind.descOff]; omega
theorem tfb_bl_dlD {maxL maxD i j : Nat} (hi : i < 61) (hne : i ≠ maxD + 1)
    (hL : maxL < 286 ∨ 1440 ≤ maxL) (hj : j < 2) :
    ¬ TreesBlTree.BuildBlTreeModByte maxL maxD (2504 + 4 * i + 2 + j) := by
  dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap,
    TreeKind.elems, TreeKind.descOff]; omega

theorem tfb_bl_mc {maxL maxD j off : Nat} (ho : off = 2912 ∨ off = 2936) (hL : maxL < 286 ∨ 1440 ≤ maxL)
    (hD : maxD < 30 ∨ 1440 ≤ maxD) (hj : j < 4) : ¬ TreesBlTree.BuildBlTreeModByte maxL maxD (off + j) := by
  dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap,
    TreeKind.elems, TreeKind.descOff]; omega

set_option maxHeartbeats 4000000 in
theorem tfb_armPre_pos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {bv : BV32}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) (hsb_own : sb ∉ dw.ownedList)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (heff : TfbDtEff prog.tags m m1 sb soff)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os)
    (hpostD : BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os)
    (hpostBl : TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os)
    (hshape : TfbBlShape prog.tags m4 dw.stBid) :
    TfbArmPre prog gEnv m0 os0 m os dw sb soff m4 ∧
    (∀ fld, fld ∉ tfbStModNames →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∀ b, b ≠ dw.stBid → b ≠ sb → m4.blocks b = m.blocks b) := by
  obtain ⟨hwin_st, hprev_st, hhead_st, hpb_st, _, _, _, hsb_st, hsb_pb⟩ := tfb_distinct hinv hsb_own
  have hsb_nw : sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb_own
    exact ⟨hsb_own.2.1, hsb_own.2.2.1, hsb_own.2.2.2.1⟩
  obtain ⟨⟨P, hbm1, hP⟩, hstrm1, ⟨dt1, hdt1⟩⟩ := heff
  have hst1 : m1.blocks dw.stBid = m.blocks dw.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨s0, hs0, hp0, hsz0, hba0, hk0⟩ := tfb_stblk h hinv (rfl : m.blocks dw.stBid = m.blocks dw.stBid)
  have hs1 : m1.blocks dw.stBid = some s0 := hst1.trans hs0
  obtain ⟨hbmL, _, _, hcapL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨hbmD, _, _, hcapD, _⟩ := tfb_btPost_facts hpostD
  obtain ⟨maxL, hmL2, hmcL⟩ := tfb_btPost_maxCode hpostL
  obtain ⟨maxD, hmD2, hmcD⟩ := tfb_btPost_maxCode hpostD
  dsimp only [TreeKind.elems, TreeKind.descOff, TreeKind.treeCap, TreeKind.treeOff] at hmL2 hmcL hmD2 hmcD hcapL hcapD
  rcases hpostBl with ⟨_, hlib4, stB, maxL', maxD', _, _, _, _, _, _, harg, _, _, _, hrdL, hrdD, _, _, _, _, hbmBl,
    h65L, h65D, _, _, hopt', hstat', _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbmL.blkRel s0 hs1
  obtain ⟨s3, hs3, hmeta3, _⟩ := hbmD.blkRel s2 hs2
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  -- `maxL'`, `maxD'` agree with the `build_tree` max codes, or are huge
  have hmcL3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 2912) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxL)) :=
    (hbmD.readVal_nat_unchanged hs2 (by decide) (fun j hj => by
      rw [hsz32] at hj
      dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
      omega)).trans hmcL
  have hL' : maxL' < 286 ∨ 1440 ≤ maxL' := by
    have heq := (hrdL.symm.trans hmcL3)
    injection heq with hv; injection hv with _ hbv
    rcases tfb_maxCode_eq (maxC := maxL) (by omega) hbv with h1 | h1 <;> omega
  have hD' : maxD' < 30 ∨ 1440 ≤ maxD' := by
    have heq := (hrdD.symm.trans hmcD)
    injection heq with hv; injection hv with _ hbv
    rcases tfb_maxCode_eq (maxC := maxD) (by omega) hbv with h1 | h1 <;> omega
  have hbmS : BlkMut m1 m4 dw.stBid TfbStMod :=
    ((hbmL.trans hbmD).trans hbmBl).mono (fun i hi => by
      rcases hi with (h1 | h2) | h3
      · exact tfb_btMod_stMod i .lit (Or.inl rfl) h1
      · exact tfb_btMod_stMod i .dist (Or.inr rfl) h2
      · exact tfb_blMod_stMod i hL' hD' h3)
  obtain ⟨s4, hs4, hmeta4, _⟩ := hbmS.blkRel s0 hs1
  have hrvS : ∀ off (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ TfbStMod (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => (hbmS.readVal_nat_unchanged hs1 hlt hd).trans (readVal_eq_of_blocks_eq prog.tags hst1 _ _)
  have hrfS : ∀ fld, fld ∉ tfbStModNames →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => (tfb_stMod_readField h hs1 hbmS hn).trans (readField?_congr_block prog.tags hst1)
  have hsbE : m4.blocks sb = m1.blocks sb := hbmS.otherEq _ hsb_st
  obtain ⟨_, _, sblk, hpeq, hsblk, _, hin, _⟩ := htc
  cases hpeq
  have hsoff := (inBounds_iff.mp hin).1
  have hbmLE := tfb_le_of_blkMut_range (os := os) hbm1 (lo := soff.toInt.toNat) (hi := soff.toInt.toNat + 112)
    (fun i hi => by have := hP i hi; omega) (by simp [hsblk])
  have hrnS : ∀ fld, fld ∉ tfbStModNames →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrfS fld hn]
  have hriS : ∀ fld, fld ∉ tfbStModNames →
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readIntField?; rw [hrfS fld hn]
  have hrnZ : ∀ fld ∈ tfbStrmFields,
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => by unfold readNatField?; rw [readField?_congr_block prog.tags hsbE, hstrm1 fld hf]
  have hrvBl : ∀ off (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ TreesBlTree.BuildBlTreeModByte maxL' maxD' (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbmBl.readVal_nat_unchanged hs3 hlt hd
  have hrvD : ∀ off (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ BuildTreeModByte .dist (off + j)) →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbmD.readVal_nat_unchanged hs2 hlt hd
  obtain ⟨⟨blmc, hblmc⟩, ⟨hl, hhl, hl0, hl1⟩, ⟨hm, hhm, hm0, hm1⟩, hbl39, hbl16, hdep⟩ := hshape
  have hc := hinv.1
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf, _⟩
  rcases hpbuf with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf,
    biValid, biUsed, pblk, f1, f2, f3, f4, f5, f6, f7, f8, _, _, f11, f12, f13, f14,
    d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hpblk, hpk, hpp, hpsz, hpal, hby, hsy⟩
  have hopt4 := tfb_readNat_of_readVal h "opt_len" _ .u64 _ fd_opt_len rfl rfl hopt'
  have hstat4 := tfb_readNat_of_readVal h "static_len" _ .u64 _ fd_static_len rfl rfl hstat'
  have hpb4 : m4.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    (hbmS.otherEq _ hpb_st).trans (hbm1.otherEq _ (fun e => hsb_pb e.symm))
  have hfp1 := hbm1.to_framePreserved
  have hspp1 : StackPostPreserved m m1 (fun b => b = sb) := ⟨hbm1.nextLe, fun b blk hb hk => by
    refine ⟨fun hne => (hbm1.otherEq b hne).trans hb, ?_⟩
    by_cases he : b = sb
    · subst he; obtain ⟨s1', hs1', hm', _⟩ := hbm1.blkRel blk hb; exact ⟨s1', hs1', hm'.2.2.2.1.trans hk⟩
    · exact ⟨blk, (hbm1.otherEq b he).trans hb, hk⟩⟩
  refine ⟨⟨hlib4,
    ⟨s0, s4, hs0, hs4, hmeta4, hmeta4.2.2.2.1.trans hk0, hmeta4.2.2.1.trans hp0, by rw [hmeta4.1]; exact hsz0,
      by rw [hmeta4.2.2.2.2]; exact hba0⟩,
    (hbmS.otherEq _ hwin_st).trans (hbm1.otherEq _ (fun e => hsb_nw.1 e.symm)),
    (hbmS.otherEq _ hprev_st).trans (hbm1.otherEq _ (fun e => hsb_nw.2.1 e.symm)),
    (hbmS.otherEq _ hhead_st).trans (hbm1.otherEq _ (fun e => hsb_nw.2.2 e.symm)),
    fun fld hf => (readField?_congr_block prog.tags hsbE).trans (hstrm1 fld hf),
    fun ⟨⟨tin, h1⟩, ⟨tout, h2⟩, ⟨ad, h3⟩, _⟩ =>
      ⟨⟨tin, (hrnZ _ (by simp [tfbStrmFields])).trans h1⟩, ⟨tout, (hrnZ _ (by simp [tfbStrmFields])).trans h2⟩,
        ⟨ad, (hrnZ _ (by simp [tfbStrmFields])).trans h3⟩, ⟨dt1, (readIntField?_congr_block prog.tags hsbE).trans hdt1⟩⟩,
    ⟨fun blk hb => by
        obtain ⟨s1', hs1', hm', _⟩ := hbm1.blkRel blk hb
        exact ⟨s1', hsbE.trans hs1', hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2⟩,
      fun blk hb => by
        obtain ⟨s1', hs1', _, hby'⟩ := hbm1.blkRel blk hb
        exact ⟨s1', hsbE.trans hs1', fun i hi => hby' i (fun hp => by have := hP i hp; omega)⟩⟩,
    fun fld hf => hrfS fld (tfb_post_not_stMod fld hf),
    fun fld hf => hrfS fld (tfb_core_not_stMod fld hf),
    fun off hoff el => by
      have hlo : off = 2904 ∨ off = 2920 ∨ off = 2928 ∨ off = 2944 ∨ off = 2952 ∨ off = 2968 := by
        simpa [tfbDescOffs] using hoff
      refine hrvS off _ (by omega) (fun j hj => ?_)
      rw [sizeofTy_ptr] at hj; unfold TfbStMod; omega,
    ⟨⟨_, _, blmc, hl, hm,
      (hrvBl 2912 _ (by decide) (fun j hj => tfb_bl_mc (Or.inl rfl) hL' hD' (by rw [hsz32] at hj; exact hj))).trans hmcL3,
      (hrvBl 2936 _ (by decide) (fun j hj => tfb_bl_mc (Or.inr rfl) hL' hD' (by rw [hsz32] at hj; exact hj))).trans hmcD,
      hblmc, hhl, hhm, hl0, hl1, hm0, hm1⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := hcapL i (by omega)
       have hfc := (hrvBl (212 + 4 * i) (.int .u16) (by omega) (fun j hj =>
         tfb_bl_fc (Or.inl rfl) (by omega) hL' hD' (by rw [hsz16] at hj; exact hj))).trans
         ((hrvD (212 + 4 * i) (.int .u16) (by omega) (fun j hj =>
           tfb_d_lit_fc hi (by rw [hsz16] at hj; exact hj))).trans a)
       by_cases hi' : i = maxL' + 1
       · subst hi'; exact ⟨fc, _, hfc, h65L⟩
       · exact ⟨fc, dl, hfc, (hrvBl (212 + 4 * i + 2) (.int .u16) (by omega) (fun j hj =>
           tfb_bl_dlL hi hi' hD' (by rw [hsz16] at hj; exact hj))).trans
           ((hrvD (212 + 4 * i + 2) (.int .u16) (by omega) (fun j hj =>
             tfb_d_lit_dl hi (by rw [hsz16] at hj; exact hj))).trans b)⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := hcapD i (by omega)
       have hfc := (hrvBl (2504 + 4 * i) (.int .u16) (by omega) (fun j hj =>
         tfb_bl_fc (Or.inr rfl) (by omega) hL' hD' (by rw [hsz16] at hj; exact hj))).trans a
       by_cases hi' : i = maxD' + 1
       · subst hi'; exact ⟨fc, _, hfc, h65D⟩
       · exact ⟨fc, dl, hfc, (hrvBl (2504 + 4 * i + 2) (.int .u16) (by omega) (fun j hj =>
           tfb_bl_dlD hi hi' hL' (by rw [hsz16] at hj; exact hj))).trans b⟩,
     hbl39, hbl16, hdep⟩,
    ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, _, _, matches_, biBuf, biValid, biUsed, pblk,
      (hrnS _ (by decide)).trans f1, (hrnS _ (by decide)).trans f2, (hrfS _ (by decide)).trans f3,
      (hrfS _ (by decide)).trans f4, (hrnS _ (by decide)).trans f5, (hrfS _ (by decide)).trans f6,
      (hrnS _ (by decide)).trans f7, (hrnS _ (by decide)).trans f8, hopt4, hstat4,
      (hrnS _ (by decide)).trans f11, (hrnS _ (by decide)).trans f12, (hriS _ (by decide)).trans f13,
      (hriS _ (by decide)).trans f14,
      d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hpb4.trans hpblk, hpk, hpp, hpsz, hpal, hby, hsy⟩,
    tfb_fp_trans (S1 := fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid)
      ⟨fun b hs hn => hfp1.1 b hs (fun e => hn (Or.inl e)), fun b blk hn hs hna => hfp1.2 b blk hn hs (fun e => hna (Or.inl e))⟩
      hbmS.to_framePreserved (fun b hb => Or.inr (Or.inl hb)),
    (hspp1.trans (hbmS.to_stackPostPreserved hs1 hk0)).mono (fun b hb => hb.elim id False.elim),
    tfb_nhl_blkMut (tfb_nhl_blkMut (fun b blk hb _ => Or.inl (by simp [hb])) (by simp [hsblk]) hbm1)
      (by simp [hs0]) hbmS,
    tfb_le_trans_noAlloc hbmLE (hbmS.to_localEffect hs1) (fun _ _ x => x) (fun b i x => absurd x (inMutRanges_nil b i))
      (fun _ x => x) (fun b x => absurd x (touchesBlock_nil b)) (fun _ x => x.elim) (fun b hb => Or.inl hb)⟩,
    hrfS, fun b h1 h2 => (hbmS.otherEq b h1).trans (hbm1.otherEq b h2)⟩

end Zlib.Proof.TreesFlushBlock
