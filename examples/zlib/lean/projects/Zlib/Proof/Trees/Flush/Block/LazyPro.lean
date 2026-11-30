import Zlib.Proof.Trees.Flush.Block.LazyArm

/-!
# `_tr_flush_block` under the Lazy invariant: positive-level prologue (`Zlib.Proof.TreesFlushBlockLazyPro`)

Copies over the Lazy invariant of `TfbProPosRestObl` / `tfb_proPos_of_rest` (`TreesFlushBlockProPos`),
`tfb_symFacts` / `tfb_stblk` / `tfb_btPre_lit` (`TreesFlushBlockBTPre`), `tfb_btPre_dist`
(`TreesFlushBlockBTCall`), `tfb_blPre` (`TreesFlushBlockBLPre`), `TfbProPosTailObl` /
`tfb_proPosRest_of_tail` (`TreesFlushBlockBLCall`) and `TfbJ0pos` / `tfb_proPosTail` (`TreesFlushBlockOptGlue`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- Remaining stage (ii) obligation: statements 2-7 of the `level > 0` block. -/
def TfbProPosRestObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last m1,
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) →
    (∃ sb soff dwI, dwI.stBid = dw.stBid ∧ DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dwI ∧
      TfbDtEff prog.tags m m1 sb soff) →
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbBlkK (J0pos m os dw bufPtr storedLen last))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m1, os := os } tfbPosRest

theorem tfb_proPos_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (hrest : TfbProPosRestObl h userExt J0pos) : TfbProPosObl h userExt J0pos := by
  intro m os dw bufPtr storedLen last hpre hpos
  have hpre' := hpre
  rcases hpre' with ⟨hlib, sPtr, bufPtr', storedLen', last', strmPtr, sb, soff, dw', lvl, _, _, _,
    hargs, _, hsp, hstrm, hinv, htc, _, hlvl, hdt, _⟩
  subst hsp hstrm
  have hst' : dw'.stBid = dw.stBid := tfb_args_head hargs.symm
  obtain ⟨lv, hlv, hlv0⟩ := hpos
  have hlvE : lvl = lv := Option.some.inj (hlvl.symm.trans (hst' ▸ hlv))
  subst hlvE
  obtain ⟨dt, hdt⟩ := hdt.resolve_left (by omega)
  obtain ⟨a, b, l, hrl⟩ := tfbPosRest_eq
  rw [tfbThen0_eq, vcStmtGen_block_cons_mk, hrl, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  rw [← hst']
  refine tfb_dt_vc h userExt _ (tfb_strm_of_inv hinv) htc hdt
    (Zlib.Proof.TreesFlushBlockLazy.DetectDataTypePre.of_deflateStateInv hlib hinv) (fun m1 heff => ?_)
  have := hrest m os dw bufPtr storedLen last m1 hpre ⟨lvl, hlv, hlv0⟩ ⟨sb, soff, dw', hst', hinv, heff⟩
  rw [hrl, ← hst'] at this
  exact this

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.Math.Trees Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_symFacts {tags : TypeEnv} {gEnv : Env} {m mX : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (hinv : DeflateStateInvLazy tags gEnv m (.ptr sb soff) dw)
    (hst : mX.blocks dw.stBid = m.blocks dw.stBid) :
    ∃ litBuf n pblk, TfbSymFacts tags mX dw litBuf n pblk ∧
      m.blocks dw.pbufBid = some pblk ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some (3 * n) := by
  rcases hinv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf, _, _, _, _, _, _, _, _, hsymt⟩
  rcases hpbuf with ⟨litBuf, _, _, _, symNext, symEnd, _, _, _, _, _, _, pblk0,
    f1, _, _, _, _, _, f7, _, _, _, _, _, _, _, d1, d2, _, d4, d5, _⟩
  rcases hsymt with ⟨lb, sn, _, _, pblk, g1, g2, _, _, hpb, _, _, e3, hd, hL, hD, hB⟩
  have hlb : lb = litBuf := Option.some.inj (g1.symm.trans f1)
  have hsn : sn = symNext := Option.some.inj (g2.symm.trans f7)
  subst hlb hsn
  refine ⟨lb, sn / 3, pblk, ⟨d1, d2, by omega, hd,
    fun i hi => (readVal_eq_of_blocks_eq tags hst _ _).trans (hL i hi),
    fun i hi => (readVal_eq_of_blocks_eq tags hst _ _).trans (hD i hi),
    fun i hi => (readVal_eq_of_blocks_eq tags hst _ _).trans (hB i hi)⟩, hpb, g1, ?_⟩
  rw [g2]; congr 1; omega

/-- Block-level facts of the entry `deflate_state` block at `mX`. -/
theorem tfb_stblk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m mX : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hst : mX.blocks dw.stBid = m.blocks dw.stBid) :
    ∃ sblk, mX.blocks dw.stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧
      sblk.baseAddr.toNat % 8 = 0 ∧ sblk.kind = .heap := by
  obtain ⟨sblk, hb, hk, hp, hsz, _⟩ := hinv.1.2.1
  exact ⟨sblk, hst.trans hb, hp, hsz, tfb_base8 (DeflateStateInvCoreLazy.to_structAt_empty h hinv.1) sblk hb, hk⟩

theorem tfb_btPre_lit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m mX : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {litBuf n : Nat} {pblk : Block}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hlibX : LibGlobalsOk prog gEnv m0 os0 mX os)
    (hst : mX.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags mX dw litBuf n pblk) :
    BuildTreePre prog mX os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] := by
  obtain ⟨sblk, hb, hp, hsz, hba, _⟩ := tfb_stblk h hinv hst
  have hc := hinv.1
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf, hdesc, _, h573, _, _, _, h5308, _, hsymt⟩
  rcases hsymt with ⟨_, _, _, _, _, _, _, g3, g4, _, e1, e2, _⟩
  subst e1 e2
  rcases hdesc with ⟨b_sld, b_sdd, b_sbld, hsld, hsdd, hsbld, r1, r2, _, _, _, _⟩
  obtain ⟨hlb1, hlb2, hn, _, hL, _, _⟩ := hsym
  have hW := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  have hrv : ∀ off ty, Sem.readVal prog.tags mX dw.stBid off ty = Sem.readVal prog.tags m dw.stBid off ty :=
    fun off ty => readVal_eq_of_blocks_eq prog.tags hst off ty
  refine ⟨dw.stBid, sblk, .lit, symLtreeFreq pblk litBuf n, 0, 0, rfl, hb, hp, hsz, hba,
    treeDescMemOk_of_init .lit h hlibX b_sld b_sdd b_sbld hsld hsdd hsbld
      (fun _ => ⟨(hrv _ _).trans r1, (hrv _ _).trans r2⟩) (fun he => absurd he (by decide))
      (fun he => absurd he (by decide)),
    (hrv _ _).trans (tfb_rv_u64_field h fd_opt_len g3),
    (hrv _ _).trans (tfb_rv_u64_field h fd_static_len g4),
    fun i hi => ⟨by
      have h1 : symLtreeFreq pblk litBuf n i ≤ rs (symLtreeFreq pblk litBuf n) 286 := le_rs hi
      omega, hL i hi⟩,
    fun i hi => by
      obtain ⟨fc, dl, a, b⟩ := h573 i (by dsimp only [TreeKind.treeCap, TreeKind.elems] at hi; omega)
      exact ⟨fc, dl, (hrv _ _).trans a, (hrv _ _).trans b⟩,
    fun i hi => by obtain ⟨dv, a⟩ := h5308 i hi; exact ⟨dv, (hrv _ _).trans a⟩⟩

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_btPre_dist {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {litBuf n : Nat} {pblk : Block} {rv : Val}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hst : m1.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags m1 dw litBuf n pblk)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] rv m2 os) :
    LibGlobalsOk prog gEnv m0 os0 m2 os ∧
    BuildTreePre prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] := by
  obtain ⟨sblk, hb, hp, hsz, hba, hk⟩ := tfb_stblk h hinv hst
  obtain ⟨hbm, ⟨o, ho⟩, ⟨sl, hsl⟩, _, hdep⟩ := tfb_btPost_facts hpostL
  obtain ⟨sblk2, hb2, hmeta, _⟩ := hbm.blkRel sblk hb
  have hlib2 := hbm.libGlobalsOk hb hk hlib1
  have hc := hinv.1
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdesc, _, _, h61, _, _, _, _, _⟩
  rcases hdesc with ⟨b_sld, b_sdd, b_sbld, hsld, hsdd, hsbld, _, _, r3, r4, _, _⟩
  obtain ⟨_, hlb2, hn, _, _, hD, _⟩ := hsym
  have hW := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  have hrv1 : ∀ off ty, Sem.readVal prog.tags m1 dw.stBid off ty = Sem.readVal prog.tags m dw.stBid off ty :=
    fun off ty => readVal_eq_of_blocks_eq prog.tags hst off ty
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hrv2 : ∀ off (ty : CTy), sizeofTy prog.tags ty ≤ 8 → 2504 ≤ off →
      (off + sizeofTy prog.tags ty ≤ 2912 ∨ (2916 ≤ off ∧ off + sizeofTy prog.tags ty ≤ 2976)) →
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty := by
    intro off ty _ hlo hhi
    refine hbm.readVal_nat_unchanged hb (by omega) (fun j hj => ?_)
    dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
    omega
  refine ⟨hlib2, dw.stBid, sblk2, .dist, symDtreeFreq pblk litBuf n, o, sl, rfl, hb2,
    hmeta.2.2.1.trans hp, by rw [hmeta.1]; exact hsz, by rw [hmeta.2.2.2.2]; exact hba,
    treeDescMemOk_of_init .dist h hlib2 b_sld b_sdd b_sbld hsld hsdd hsbld (fun he => absurd he (by decide))
      (fun _ => ⟨(hrv2 2928 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) (by decide) (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩)).trans
          ((hrv1 _ _).trans r3),
        (hrv2 2944 _ (by rw [sizeofTy_ptr]; exact Nat.le_refl 8) (by decide) (Or.inr ⟨by decide, by rw [sizeofTy_ptr]; decide⟩)).trans ((hrv1 _ _).trans r4)⟩)
      (fun he => absurd he (by decide)),
    ho, hsl,
    fun i hi => ⟨by
      have h1 : symDtreeFreq pblk litBuf n i ≤ rs (symDtreeFreq pblk litBuf n) 30 := le_rs hi
      omega, (hrv2 (2504 + 4 * i) (.int .u16) (by rw [hsz16]; decide) (by omega) (Or.inl (by dsimp only [TreeKind.elems] at hi; rw [hsz16]; omega))).trans (hD i hi)⟩,
    fun i hi => by
      obtain ⟨fc, dl, a, b⟩ := h61 i (by dsimp only [TreeKind.treeCap, TreeKind.elems] at hi; omega)
      dsimp only [TreeKind.treeCap, TreeKind.elems] at hi
      exact ⟨fc, dl, (hrv2 (2504 + 4 * i) (.int .u16) (by rw [hsz16]; decide) (by omega) (Or.inl (by rw [hsz16]; omega))).trans ((hrv1 _ _).trans a),
        (hrv2 (2504 + 4 * i + 2) (.int .u16) (by rw [hsz16]; decide) (by omega) (Or.inl (by rw [hsz16]; omega))).trans ((hrv1 _ _).trans b)⟩,
    hdep⟩

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_blPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m1 m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {litBuf n : Nat} {pblk : Block} {rvL rvD : Val}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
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

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- Remaining stage (ii) obligation: `opt_lenb`, `static_lenb` and the `min` choice, from the facts
established by the three calls. -/
def TfbProPosTailObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last (sb : BlockId) (soff : Int64) (dwI : DeflateWitness)
    (m1 m2 m3 m4 : Mem) (bv : BV32) (litBuf n : Nat) (pblk : Block),
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) →
    dwI.stBid = dw.stBid → DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dwI →
    TfbDtEff prog.tags m m1 sb soff → TfbSymFacts prog.tags m1 dwI litBuf n pblk →
    BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os →
    BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os →
    TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os →
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbBlkK (J0pos m os dw bufPtr storedLen last))
      { regs := tfbRegsBl dw.stBid bufPtr storedLen last bv, stack := [], mem := m4, os := os } tfbPosTail

theorem tfb_proPosRest_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (htail : TfbProPosTailObl h userExt J0pos) : TfbProPosRestObl h userExt J0pos := by
  intro m os dw bufPtr storedLen last m1 hpre hlv ⟨sb, soff, dwI, hst, hinv, heff⟩
  have hlib := hpre.1
  have hpre' := hpre
  rcases hpre' with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', _, _, _, _,
    hargs, _, hsp, hstrm, hinv', htc, _, _, _, hsb_own, _⟩
  subst hsp hstrm
  have heff' := heff
  obtain ⟨⟨P, hbm, _⟩, _⟩ := heff'
  have hst' : dw'.stBid = dwI.stBid := (tfb_args_head hargs.symm).trans hst.symm
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv hst'
  injection es with e1 e2; subst e1 e2
  obtain ⟨_, _, sblk, hpeq, hsblk, hsp, _⟩ := htc
  cases hpeq
  have hlib1 := tfb_blkMut_libGlobalsOk_rw hsblk hsp hlib hbm
  obtain ⟨_, _, _, _, _, _, _, hsb_st, _⟩ := tfb_distinct hinv (ed ▸ hsb_own)
  have hst1 : m1.blocks dwI.stBid = m.blocks dwI.stBid := hbm.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨litBuf, n, pblk, hsym, _⟩ := tfb_symFacts hinv hst1
  obtain ⟨a, l, hal⟩ := tfbPosTail_cons
  rw [tfbPosRest_eq3, vcStmtListGen_cons_mk, ← hst]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  refine tfb_bt_vc h userExt _ rfl rfl fd_l_desc rfl (tfb_btPre_lit h hinv hlib1 hst1 hsym) (fun m2 hpostL => ?_)
  obtain ⟨hlib2, hpreD⟩ := tfb_btPre_dist h hinv hlib1 hst1 hsym hpostL
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  refine tfb_bt_vc h userExt _ rfl rfl fd_d_desc rfl hpreD (fun m3 hpostD => ?_)
  dsimp only
  rw [hal, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  refine tfb_blt_vc h userExt _ (tfb_blPre h hinv hlib1 hst1 hsym hpostL hpostD) (fun m4 bv hpostBl => ?_)
  dsimp only
  have := htail m os dw bufPtr storedLen last _ _ dwI m1 m2 m3 m4 bv litBuf n pblk hpre hlv hst hinv heff hsym
    (hst ▸ hpostL) (hst ▸ hpostD) (hst ▸ hpostBl)
  rw [hal, ← hst] at this
  exact this

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- Join after the `level > 0` prologue branch. -/
def TfbJ0pos (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : TfbJoin :=
  fun m os dw bufPtr storedLen last s =>
    ∃ (sb : BlockId) (soff : Int64) (dwI : DeflateWitness) (m1 m2 m3 m4 : Mem) (bv : BV32)
      (litBuf n : Nat) (pblk : Block) (ol sl : BV64) (stg : BV32) (olb : BV64),
      dwI.stBid = dw.stBid ∧ DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dwI ∧
      TfbDtEff prog.tags m m1 sb soff ∧ TfbSymFacts prog.tags m1 dwI litBuf n pblk ∧
      BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os ∧
      BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os ∧
      TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os ∧
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "opt_len" = some (.int .u64 ol) ∧
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "static_len" = some (.int .u64 sl) ∧
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strategy" = some (.int .i32 stg) ∧
      (olb = tfbLenb sl ∨ olb = tfbLenb ol) ∧
      ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4 → olb = tfbLenb sl) ∧
      (¬((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) → olb = tfbLenb ol) ∧
      (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) ∧
      s = { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }

theorem tfb_proPosTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    TfbProPosTailObl h userExt (TfbJ0pos prog gEnv m0 os0) := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk hpre hlv hst hinv heff hsym
    hpostL hpostD hpostBl
  have hpbl := hpostBl
  rcases hpbl with ⟨_, _, stB, _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, _, _, _, hbmBl, _, _, _, _,
    hopt', hstat', _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  have hol := tfb_readField_of_readVal h fd_opt_len rfl hopt'
  have hsl := tfb_readField_of_readVal h fd_static_len rfl hstat'
  -- `strategy` is unchanged since the entry
  obtain ⟨_, _, _, _, _, _, _, hsb_st, _⟩ := tfb_distinct hinv (by
    rcases hpre with ⟨_, _, _, _, _, _, sb', soff', dw', _, _, _, _, hargs, _, hsp, hstrm, hinv', _, _, _, _,
      hsb_own, _⟩
    subst hsp hstrm
    obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv ((tfb_args_head hargs.symm).trans hst.symm)
    injection es with e1 e2; subst e1 e2 ed; exact hsb_own)
  have heff' := heff
  obtain ⟨⟨P, hbm1, _⟩, _⟩ := heff'
  have hst1 : m1.blocks dwI.stBid = m.blocks dwI.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨sblk1, hsblk1, _, _, _, _⟩ := tfb_stblk h hinv hst1
  obtain ⟨hbmL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨hbmD, _⟩ := tfb_btPost_facts hpostD
  rw [← hst] at hbmL hbmD hbmBl
  obtain ⟨sblk2, hsblk2, _, _⟩ := hbmL.blkRel sblk1 hsblk1
  obtain ⟨sblk3, hsblk3, _, _⟩ := hbmD.blkRel sblk2 hsblk2
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, s0, _, _, _, _, _, _, _, h5, _, _⟩
  obtain ⟨_, _, hrv5⟩ := readVal_i32_of_readIntField?_schema (internalStateLayoutOK_of_init h) rfl fd_strategy rfl h5
  have hfl := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_strategy).1
  rw [show internalStateSchema.ty = .structTy "internal_state" from rfl] at hfl
  have hstg0 : readField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "strategy" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits s0)) := by
    unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv5
  have hge212L : ∀ i, BuildTreeModByte .lit i → 212 ≤ i := by
    intro i hi; dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.descOff, TreeKind.treeCap, TreeKind.elems] at hi
    omega
  have hge212D : ∀ i, BuildTreeModByte .dist i → 212 ≤ i := by
    intro i hi; dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.descOff, TreeKind.treeCap, TreeKind.elems] at hi
    omega
  have hstg : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strategy" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits s0)) := by
    rw [← hst]
    refine (tfb_strategy_unchanged h hsblk3 hbmBl (fun i hi => ?_)).trans
      ((tfb_strategy_unchanged h hsblk2 hbmD hge212D).trans
        ((tfb_strategy_unchanged h hsblk1 hbmL hge212L).trans
          ((readField?_congr_block prog.tags hst1).trans hstg0)))
    dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.descOff,
      TreeKind.treeCap, TreeKind.elems] at hi
    omega
  exact tfb_tail3_vc h userExt _ hol hsl hstg (fun olb h1 h2 h3 =>
    ⟨sb, soff, dwI, m1, m2, m3, m4, bv, litBuf, n, pblk, _, _, _, olb, hst, hinv, heff, hsym,
      hpostL, hpostD, hpostBl, hol, hsl, hstg, h1, h2, h3, hlv, rfl⟩)

end

end Zlib.Proof.TreesFlushBlockLazy
