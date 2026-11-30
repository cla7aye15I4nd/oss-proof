import Zlib.Proof.Trees.Flush.Block.StoredPos2

/-!
# `_tr_flush_block` stage (iii), `level > 0`: `TfbStoredPosObl` (`Zlib.Proof.TreesFlushBlockStoredPos3`)

`tfb_storedPos`: the stored arm for `level > 0`, with the tree-shape facts
from the `BuildBlTreeShape` conjunct of `BuildBlTreePost`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees
  Zlib.Proof.TreesSend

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

theorem tfb_lenb_aux (x : BitVec 64) (hx : x.toNat + 10 < 2 ^ 64) :
    ((x + 3#64 + 7#64) >>> 3).toNat = (x.toNat + 3 + 7) / 8 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have h1 : (x.toNat + 3 % 2 ^ 64) % 2 ^ 64 = x.toNat + 3 := by omega
  rw [h1]
  have h2 : (x.toNat + 3 + 7 % 2 ^ 64) % 2 ^ 64 = x.toNat + 3 + 7 := by omega
  rw [h2]

theorem tfb_lenb_toNat {x : BV64} (hx : x.toNat + 10 < 2 ^ 64) : (tfbLenb x).toNat = (x.toNat + 3 + 7) / 8 :=
  tfb_lenb_aux x hx

theorem tfb_sl4_aux (s : BitVec 64) (hs : s.toNat + 4 < 2 ^ 64) : (s + 4#64).toNat = s.toNat + 4 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem tfb_sl4_toNat {s : BV64} (hs : s.toNat + 4 < 2 ^ 64) : (tfbSL4 s).toNat = s.toNat + 4 :=
  tfb_sl4_aux s hs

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

end Zlib.Proof.TreesFlushBlock
