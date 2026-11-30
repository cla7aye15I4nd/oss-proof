import Zlib.Proof.Trees.Flush.Block.LazyArmPos

/-!
# `_tr_flush_block` under the Lazy invariant: stored / static / dynamic arms (`Zlib.Proof.TreesFlushBlockLazyStored`)

Copies over the Lazy invariant of `tfb_static_value` (`TreesFlushBlockStoredPos2`), `tfb_blShape_of_posW` /
`tfb_storedPos` (`TreesFlushBlockStoredPos3`), `tfb_staticPos` (`TreesFlushBlockStaticPos`),
`TfbDynPosObl` / `tfb_elsePos` (`TreesFlushBlockTopStatic`) and `TfbDynSemObl` / `tfb_dynPos`
(`TreesFlushBlockDynPos`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees
  Zlib.Proof.TreesSend
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- `static_len` at the arm entry equals the static-tree cost `symCumBits … + 7`. -/
theorem tfb_static_value {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {bv : BV32}
    {litBuf n : Nat} {pblk : Block} {sl : BV64}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hst1 : m1.blocks dw.stBid = m.blocks dw.stBid)
    (hsym : TfbSymFacts prog.tags m1 dw litBuf n pblk)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os)
    (hpostD : BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os)
    (hpostBl : TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os)
    (hsl : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "static_len" = some (.int .u64 sl)) :
    sl.toNat = symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + 7 := by
  rcases hinv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsymt⟩
  rcases hsymt with ⟨_, _, _, _, _, _, _, _, g4, _, _, e2, _⟩
  subst e2
  have hS0 : Sem.readVal prog.tags m1 dw.stBid 5920 (.int .u64) = some (.int .u64 (BitVec.ofNat 64 0)) :=
    (readVal_eq_of_blocks_eq prog.tags hst1 _ _).trans (tfb_rv_u64_field h fd_static_len g4)
  obtain ⟨hlb1, hlb2, hn, hdist, hL, hD, _⟩ := hsym
  have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  have hSL := tfb_btPost_static (F := symLtreeFreq pblk litBuf n) hpostL (fun i hi => ⟨by
      have h1 : symLtreeFreq pblk litBuf n i ≤ rs (symLtreeFreq pblk litBuf n) 286 := le_rs hi
      omega, hL i hi⟩) hS0
  obtain ⟨hbmL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨s0, hs0, _, _, _, _⟩ := tfb_stblk h hinv hst1
  have hDf : ∀ i < 30, Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))) := fun i hi =>
    (hbmL.readVal_nat_unchanged hs0 (by omega) (fun j hj => by
      rw [show sizeofTy prog.tags (.int .u16) = 2 by rw [sizeofTy_int]; rfl] at hj
      dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
      omega)).trans (hD i hi)
  have hSD := tfb_btPost_static (F := symDtreeFreq pblk litBuf n) hpostD (fun i hi => ⟨by
      have h1 : symDtreeFreq pblk litBuf n i ≤ rs (symDtreeFreq pblk litBuf n) 30 := le_rs hi
      omega, hDf i hi⟩) hSL
  rcases hpostBl with ⟨_, _, stB, _, _, _, _, _, _, _, staticLen0, harg, _, _, _, _, _, _, hrds, _, _, _, _, _, _, _,
    _, hstat', _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  have heq0 := hrds.symm.trans hSD
  injection heq0 with hv0; injection hv0 with _ hz
  subst hz
  have hrv4 := readVal_of_readField?_schema (internalStateLayoutOK_of_init h) rfl fd_static_len hsl
  have hrv4' : Sem.readVal prog.tags m4 dw.stBid 5920 (.int .u64) = some (.int .u64 sl) := by
    have hoff : Int64.ofInt ((0 : Int64).toInt + ((5920 : Nat) : Int)) = 5920 := rfl
    rw [hoff] at hrv4; unfold Sem.readVal at hrv4 ⊢; exact hrv4
  have heq := hrv4'.symm.trans hstat'
  injection heq with hv; injection hv with _ hslv
  subst hslv
  dsimp only [TreeKind.hasStatic, TreeKind.staticLenFn, TreeKind.extraFn, TreeKind.elems, ↓reduceIte]
  rw [tfb_rs64_ofNat_mul, tfb_rs64_ofNat_mul]
  have hcum := symCumBits_eq_freq_sum staticLtreeLen staticDtreeLen pblk litBuf n hdist
  have hle := static_symCumBits_le_31 n hdist
  have h256 : staticLtreeLen 256 = 7 := by decide
  have hcumL : rs (fun i => symLtreeFreq pblk litBuf n i * ((staticLtreeVals[i]!).2 + extraLbitsNat i)) 286 +
      rs (fun i => symDtreeFreq pblk litBuf n i * (5 + extraDbitsNat i)) 30 =
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + 7 := by
    rw [← h256]; exact hcum.symm
  show (0#64 + BitVec.ofNat 64 (rs (fun i => symLtreeFreq pblk litBuf n i *
      ((staticLtreeVals[i]!).2 + extraLbitsNat i)) 286) +
    BitVec.ofNat 64 (rs (fun i => symDtreeFreq pblk litBuf n i * (5 + extraDbitsNat i)) 30)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : rs (fun i => symLtreeFreq pblk litBuf n i * ((staticLtreeVals[i]!).2 + extraLbitsNat i)) 286 < 2 ^ 64 := by
    omega
  have h2 : rs (fun i => symDtreeFreq pblk litBuf n i * (5 + extraDbitsNat i)) 30 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (by omega)]
  exact hcumL

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees
  Zlib.Proof.TreesSend
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- The tree-shape facts at the arm entry, from the `BuildBlTreeShape` conjunct of `BuildBlTreePost`. -/
theorem tfb_blShape_of_posW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {dwI : DeflateWitness}
    {m1 m2 m3 m4 : Mem} {bv : BV32} {litBuf n : Nat} {pblk : Block} {ol sl : BV64} {stg : BV32} {olb : BV64}
    (hW : TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb) :
    TfbBlShape prog.tags m4 dw.stBid := by
  obtain ⟨_, _, _, _, _, _, hpostBl, _⟩ := hW
  rcases hpostBl with ⟨_, _, stB, _, _, _, _, _, _, _, _, harg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hsh, _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  obtain ⟨⟨blmc, s1⟩, s2, ⟨hm, s3a, s3b, s3⟩, s4, s5, s6⟩ := hsh
  have r2 := tfb_readField_of_readVal h fd_heap_len rfl s2
  have r3 := tfb_readField_of_readVal h fd_heap_max rfl s3
  refine ⟨⟨blmc, s1⟩, ⟨1, ?_, by decide, by decide⟩, ⟨(hm : Int), ?_, by omega, by omega⟩, s4, s5, s6⟩
  · unfold readIntField?; rw [r2]; rfl
  · unfold readIntField?; rw [r3]; exact congrArg some (bv32_ti_ofNat (by omega))

set_option maxHeartbeats 4000000 in
theorem tfb_storedPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    TfbStoredPosObl h userExt := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb pb poff hpre hW hbp hle
  subst hbp
  have hshape := tfb_blShape_of_posW h hW
  obtain ⟨hst, hinv, heff, _, hpostL, hpostD, hpostBl, _, hsl, _, _, h2, h3, _⟩ := hW
  rcases hpre with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, pend, bv0, pbsz,
    hargs, hlast, hsp, hstrm, hinv', htc, _, _, _, hsb_own, hpo, hpend, hbv, hpbsz, hsl64, hlvl0, hlvlpos, hbuf⟩
  subst hsp hstrm
  injection hargs with e1 t1; injection e1 with e1'
  injection t1 with e2 t2; subst e2
  injection t2 with e3 t3; injection e3 with _ e3'; subst e3'
  injection t3 with e4 _; injection e4 with _ e4'; subst e4'
  have hst' : dw'.stBid = dwI.stBid := e1'.symm.trans hst.symm
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv hst'
  subst ed
  injection es with es1 es2; subst es1 es2
  rw [← hst] at hpostL hpostD hpostBl hsl hshape
  obtain ⟨_, _, _, _, _, _, _, hsb_st, _⟩ := tfb_distinct hinv' hsb_own
  have heff' := heff
  obtain ⟨⟨_, hbm1, _⟩, _⟩ := heff'
  have hst1 : m1.blocks dw'.stBid = m.blocks dw'.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨litB, nB, pblkB, hsymB, _, hlbR, _⟩ := tfb_symFacts hinv' hst1
  have hslv := tfb_static_value h hinv' hst1 hsymB hpostL hpostD hpostBl hsl
  obtain ⟨hlb1, hlb2, hnB, hdistB, _⟩ := hsymB
  obtain ⟨harm, hrfS, hoth⟩ := tfb_armPre_pos h hinv' hsb_own htc heff hpostL hpostD hpostBl hshape
  have harm' := harm
  rcases harm' with ⟨_, ⟨s0, s4, hs0, hs4, hmeta4, _, hp4, _, _⟩, _, _, _, _, _, _, _, _, _, _, hpbuf4, _⟩
  rcases hpbuf4 with ⟨lb4, pbsz4, pOut4, pend4, _, _, _, _, _, biBuf4, biValid4, _, pblk4,
    f1, f2, f3, _, f5, _, _, _, _, _, _, f12, _, _,
    _, _, d3, _, _, _, _, _, _, _, _, _, hpblk4, _, hpp4, hpsz4, _, _, _⟩
  have hrn : ∀ fld, fld ∉ tfbStModNames →
      readNatField? prog.tags m4 (.ptr dw'.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw'.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrfS fld hn]
  have hlbE : lb4 = litB := Option.some.inj (f1.symm.trans ((hrn _ (by decide)).trans hlbR))
  subst lb4
  have hpendE : pend4 = pend := Option.some.inj (f5.symm.trans ((hrn _ (by decide)).trans hpend))
  subst pend4
  have hpbszE : pbsz4 = pbsz := Option.some.inj (f2.symm.trans ((hrn _ (by decide)).trans hpbsz))
  subst pbsz4
  -- the room for the stored block
  obtain ⟨_, _, hne, hstAt0, _, _, _, _, _, _, _, _, hbv16, hpbszlt⟩ :=
    deflateCore_bitStream_setup h hinv'.1 hpend hbv hpbsz
  have hroom : pend + (bv0 + 10) / 8 + 4 + storedLen.toNat ≤ pbsz := by
    rcases Int.lt_or_le 0 lvl with hpos | hneg
    · have hp0 := hlvlpos hpos
      have hle31 := static_symCumBits_le_31 nB hdistB
      have h256 : staticLtreeLen 256 = 7 := by decide
      have hsmall : sl.toNat + 10 < 2 ^ 64 := by
        have : nB ≤ 32767 := by omega
        omega
      have hlenb := tfb_lenb_toNat hsmall
      have holb : olb.toNat ≤ (tfbLenb sl).toNat := by
        by_cases c : (tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4
        · rw [h2 c]; exact Nat.le_refl _
        · rw [h3 c]; have : ¬ (tfbLenb sl).toNat ≤ (tfbLenb ol).toNat := fun hh => c (Or.inl hh); omega
      have hsl4 := tfb_sl4_toNat hsl64
      have hr := tfb_stored_room (pblk := pblkB) (litBuf := litB) (n := nB) (bv := bv0) (storedLen := storedLen.toNat)
        (optLenb := olb.toNat) hlb1 hnB (by omega) hdistB (by rw [h256]; omega) (by omega)
      omega
    · exact (hlvl0 hneg).2.2
  have hok := internalStateLayoutOK_of_init h
  have hpbsz4 := (hrn _ (by decide)).trans hpbsz
  have hpend4 := (hrn _ (by decide)).trans hpend
  have hbv4 := (hrn _ (by decide)).trans hbv
  have hstAt4 : StructAt prog.tags m4 dw'.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨b0, hb0, _, hib0, hal0⟩ := hstAt0.cell
    rw [hs0] at hb0; cases hb0
    obtain ⟨e1, _, _, _, e5⟩ := hmeta4
    refine ⟨hstAt0.layoutOK, ⟨s4, hs4, fun _ => hp4, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
    · unfold Mem.inBounds at hib0 ⊢; rw [e1]; exact hib0
    · unfold Mem.isAligned at hal0 ⊢; rw [e5]; exact hal0
  have hpb_rv : Sem.readVal prog.tags m4 dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw'.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf f3
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m4 dw'.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hpend4
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl f12
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv4
  have hbuf4 : storedLen.toNat = 0 ∨ (Readable m4 (.ptr pb poff) storedLen.toNat ∧
      DisjointFrom (.ptr pb poff) (fun b => b = dw'.stBid ∨ b = dw'.pbufBid)) := by
    rcases hbuf with h0 | hn | ⟨hr, hd⟩
    · exact Or.inl h0
    · cases hn
    · have h1 := hd pb rfl
      exact Or.inr ⟨readable_congr_block (hoth pb (fun e => h1 (Or.inl e)) (fun e => h1 (Or.inr (Or.inr e)))) hr,
        fun b hp hb => hd b hp (hb.imp id Or.inl)⟩
  rw [← hst]
  refine tfb_stored_call (pbsz := pbsz) h userExt _ hlast hne hstAt4 hpb_rv hpend_rv (by simpa [bv_toInt_zero] using hbb_rv)
    (by simpa [bv_toInt_zero] using hbv_rv) hpblk4 hpp4 (by omega) hroom hbv16 hpbszlt hbuf4 ?_
  intro m' sh hbu
  exact ⟨rfl, rfl, ⟨_, _, _, by rw [hst]; rfl⟩, _, _, dw', hst, hinv',
    tfb_armDone_ext h hinv' hsb_own hpo harm hpbsz4 hpend4 sh hbu (by omega)⟩

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof.Math.Trees
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

set_option maxHeartbeats 4000000 in
/-- The static arm (`static_lenb == opt_lenb`) for `level > 0`. -/
theorem tfb_staticPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb,
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbStat4 := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb hpre hW
  have hshape := tfb_blShape_of_posW h hW
  obtain ⟨hst, hinv, heff, _, hpostL, hpostD, hpostBl, _, _, _, _, _, _, hlvP⟩ := hW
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
  rw [← hst] at hpostL hpostD hpostBl hshape hlvP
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
  obtain ⟨hlb1, hlb2, hnB, hdistB, _⟩ := hsymB
  obtain ⟨harm, hrfS, hoth⟩ := tfb_armPre_pos h hinv' hsb_own htc heff hpostL hpostD hpostBl hshape
  have harm' := harm
  rcases harm' with ⟨hlib4, ⟨s0, s4, hs0, hs4, hmeta4, _, hp4, _, _⟩, _, _, _, _, _, _, _, _, _, _, hpbuf4, _⟩
  rcases hpbuf4 with ⟨lb4, pbsz4, pOut4, pend4, symN4, _, _, _, _, biBuf4, biValid4, _, pblk4,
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
  have hok := internalStateLayoutOK_of_init h
  have hpbsz4 := (hrn _ (by decide)).trans hpbsz
  have hpend4 := (hrn _ (by decide)).trans hpend
  have hbv4 := (hrn _ (by decide)).trans hbv
  obtain ⟨_, _, hne, hstAt0, _, _, _, _, _, _, _, _, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv'.1 hpend hbv hpbsz
  have hstAt4 : StructAt prog.tags m4 dw'.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨b0, hb0, _, hib0, hal0⟩ := hstAt0.cell
    rw [hs0] at hb0; cases hb0
    obtain ⟨e1, _, _, _, e5⟩ := hmeta4
    refine ⟨hstAt0.layoutOK, ⟨s4, hs4, fun _ => hp4, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
    · unfold Mem.inBounds at hib0 ⊢; rw [e1]; exact hib0
    · unfold Mem.isAligned at hal0 ⊢; rw [e5]; exact hal0
  have hpb_rv : Sem.readVal prog.tags m4 dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw'.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf f3
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m4 dw'.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits 0)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hpend4
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl f12
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv4
  have sh0 := BitStreamHeap.init (os := os) (pbsz := pbsz) hne hstAt4 hpb_rv hpend_rv (by simpa [bv_toInt_zero] using hbb_rv)
    (by simpa [bv_toInt_zero] using hbv_rv) ⟨pblk4, hpblk4, hpp4, by omega⟩ (by omega) hbv16
  rw [← hst]
  refine tfb_static_send h userExt _ hlast sh0 (fun _ => by omega) (fun m5 biBuf5 sh1 => ?_)
  have har : 8 * (if 16 - 3 < bv0 then 0 + 2 else 0) + (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) = bv0 + 3 ∧
      (if 16 - 3 < bv0 then 0 + 2 else 0) ≤ 2 ∧ (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) ≤ 16 := by
    by_cases hc : 16 - 3 < bv0 <;> simp only [hc, ↓reduceIte] <;> omega
  refine tfb_static_cb h userExt _ sh1 hlib4 hs4 hp4 hpbsz4 f6 f1 ((hrn _ (by decide)).trans hsnR) hpblk4 hpp4
    hby4 hdistB hlb1 hlb2 hnB d3' har.1 hbv16 har.2.1 har.2.2 ⟨_, f14⟩ (fun m6 pend' biBuf' bv' sh hbu hcap => ?_)
  show TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last (SymState.exitBlock _ 7 0)
  rw [tfb_exit7 rfl]
  exact ⟨rfl, rfl, ⟨_, _, _, by rw [hst]; rfl⟩, _, _, dw', hst, hinv',
    tfb_armDone_ext h hinv' hsb_own hpo harm hpbsz4 hpend4 sh hbu hcap⟩

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- **Open obligation:** the dynamic arm for `level > 0`. -/
def TfbDynPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb,
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) → tfbLenb sl ≠ olb →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbDyn4

theorem tfb_elsePos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hD : TfbDynPosObl h userExt) : TfbElsePosObl h userExt := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb hpre hW hc
  exact tfb_else3_split h userExt _
    (fun _ => tfb_staticPos h userExt m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n
      pblk ol sl stg olb hpre hW)
    (fun hne => hD m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb
      hpre hW hc hne)

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof.Math.Trees
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- **Open obligation (dynamic arm, semantic part).** After the 3-bit `DYN_TREES` header (`sh1`),
`send_all_trees(s, l_desc.max_code + 1, d_desc.max_code + 1, max_blindex + 1)` and
`compress_block(s, dyn_ltree, dyn_dtree)` have their frozen preconditions, and the composed
bit stream fits. The VC plumbing (`tfb_dyn_send`, `tfb_sat_call`, `tfb_dyn_call`,
`tfb_armDone_ext`) is proved in `tfb_dynPos`. Discharge with `TreesNearOpt.dynCodeLens_of_buildTree`,
`dyn_compress_total_fit`, `dyn_compress_prefix_safe'` (and `HdrSmallObl` for `litBuf < 384`). -/
def TfbDynSemObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ m os (dw : DeflateWitness) bufPtr storedLen last sb soff (dwI : DeflateWitness) m1 m2 m3 m4 bv litBuf n pblk
    ol sl stg olb (pbsz bv0 : Nat) (m5 : Mem) (biBuf5 : BV16),
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) → tfbLenb sl ≠ olb →
    readNatField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "pending_buf_size" = some pbsz →
    readNatField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "bi_valid" = some bv0 →
    BitStreamHeap prog.tags m4 os m5 os dwI.stBid dwI.pbufBid pbsz 0
      (if 16 - 3 < bv0 then 0 + 2 else 0) biBuf5 (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3)
      ["bi_valid", "bi_buf", "pending"] →
    ∃ (maxL maxD mbi : Nat) (sblk : Block),
      bv = BitVec.ofInt IntKind.i32.bits (mbi : Int) ∧ m5.blocks dwI.stBid = some sblk ∧
      Sem.readVal prog.tags m5 dwI.stBid (Int64.ofNat 2912) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxL : Int))) ∧
      Sem.readVal prog.tags m5 dwI.stBid (Int64.ofNat 2936) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxD : Int))) ∧
      maxL < 2 ^ 30 ∧ maxD < 2 ^ 30 ∧ mbi < 2 ^ 30 ∧
      SendAllTreesPre prog gEnv m0 os0 m5 os
        [.ptr dwI.stBid 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))] ∧
      ∀ m6, SendAllTreesPost prog gEnv m0 os0 m5 os
        [.ptr dwI.stBid 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))] .void m6 os →
      ∃ sblk6, m6.blocks dwI.stBid = some sblk6 ∧
        CompressBlockPre prog gEnv m0 os0 m6 os
          [.ptr dwI.stBid 0, .ptr dwI.stBid (Int64.ofNat 212), .ptr dwI.stBid (Int64.ofNat 2504)] ∧
        ∀ m7, CompressBlockPost prog gEnv m0 os0 m6 os
          [.ptr dwI.stBid 0, .ptr dwI.stBid (Int64.ofNat 212), .ptr dwI.stBid (Int64.ofNat 2504)] .void m7 os →
        ∃ (pend' : Nat) (biBuf' : BV16) (bv' : Nat),
          BitStreamHeap prog.tags m4 os m7 os dwI.stBid dwI.pbufBid pbsz 0 pend' biBuf' bv' tfbBsNames ∧
          (∃ bu, readIntField? prog.tags m7 (.ptr dwI.stBid 0) "internal_state" "bi_used" = some bu) ∧
          8 * pend' + bv' ≤ 8 * pbsz

set_option maxHeartbeats 4000000 in
/-- The dynamic arm for `level > 0`, from `TfbDynSemObl`. -/
theorem tfb_dynPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hSem : TfbDynSemObl h) : TfbDynPosObl h userExt := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb hpre hW hc hneq
  have hpre0 := hpre
  have hW0 := hW
  have hshape := tfb_blShape_of_posW h hW
  obtain ⟨hst, hinv, heff, _, hpostL, hpostD, hpostBl, _, _, _, _, _, _, hlvP⟩ := hW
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
  rw [← hst] at hpostL hpostD hpostBl hshape hlvP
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
  obtain ⟨hlb1, _, _, _, _⟩ := hsymB
  obtain ⟨harm, hrfS, hoth⟩ := tfb_armPre_pos h hinv' hsb_own htc heff hpostL hpostD hpostBl hshape
  have harm' := harm
  rcases harm' with ⟨_, ⟨s0, s4, hs0, hs4, hmeta4, _, hp4, _, _⟩, _, _, _, _, _, _, _, _, _, _, hpbuf4, _⟩
  rcases hpbuf4 with ⟨lb4, pbsz4, pOut4, pend4, symN4, _, _, _, _, biBuf4, biValid4, _, pblk4,
    f1, f2, f3, _, f5, _, f7, _, _, _, _, f12, _, f14,
    _, _, d3, _, _, _, _, _, _, _, _, _, hpblk4, _, hpp4, hpsz4, _, _, _⟩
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
  have hok := internalStateLayoutOK_of_init h
  have hpbsz4 := (hrn _ (by decide)).trans hpbsz
  have hpend4 := (hrn _ (by decide)).trans hpend
  have hbv4 := (hrn _ (by decide)).trans hbv
  obtain ⟨_, _, hne, hstAt0, _, _, _, _, _, _, _, _, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv'.1 hpend hbv hpbsz
  have hstAt4 : StructAt prog.tags m4 dw'.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨b0, hb0, _, hib0, hal0⟩ := hstAt0.cell
    rw [hs0] at hb0; cases hb0
    obtain ⟨e1, _, _, _, e5⟩ := hmeta4
    refine ⟨hstAt0.layoutOK, ⟨s4, hs4, fun _ => hp4, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
    · unfold Mem.inBounds at hib0 ⊢; rw [e1]; exact hib0
    · unfold Mem.isAligned at hal0 ⊢; rw [e5]; exact hal0
  have hpb_rv : Sem.readVal prog.tags m4 dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw'.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf f3
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m4 dw'.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits 0)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hpend4
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl f12
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv4
  have sh0 := BitStreamHeap.init (os := os) (pbsz := pbsz) hne hstAt4 hpb_rv hpend_rv (by simpa [bv_toInt_zero] using hbb_rv)
    (by simpa [bv_toInt_zero] using hbv_rv) ⟨pblk4, hpblk4, hpp4, by omega⟩ (by omega) hbv16
  rw [← hst]
  refine tfb_dyn_send h userExt _ hlast sh0 (fun _ => by omega) (fun m5 biBuf5 sh1 => ?_)
  obtain ⟨maxL, maxD, mbi, sblk, hbvx, hsb5, hmL, hmD, hL, hD, hB, hpreS, hkS⟩ :=
    hSem m os dw bufPtr storedLen last _ _ _ m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb pbsz bv0 m5 biBuf5
      hpre0 hW0 hc hneq hpbsz hbv sh1
  refine tfb_sat_call h userExt _ hbvx hsb5 hmL hmD hL hD hB hpreS (fun m6 hpostS => ?_)
  obtain ⟨sblk6, hsb6, hpreC, hkC⟩ := hkS m6 hpostS
  refine ⟨rfl, rfl, tfb_dyn_call h userExt _ hsb6 hpreC (fun m7 hpostC => ?_)⟩
  obtain ⟨pend', biBuf', bv', sh, hbu, hcap⟩ := hkC m7 hpostC
  show TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last (SymState.exitBlock _ 7 0)
  rw [tfb_exit7 rfl]
  exact ⟨rfl, rfl, ⟨_, _, _, by rw [hst]; rfl⟩, _, _, dw', hst, hinv',
    tfb_armDone_ext h hinv' hsb_own hpo harm hpbsz4 hpend4 sh hbu hcap⟩

end

end Zlib.Proof.TreesFlushBlockLazy
