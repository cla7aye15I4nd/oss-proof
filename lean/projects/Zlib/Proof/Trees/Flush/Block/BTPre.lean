import Zlib.Proof.Trees.Flush.Block.ProPos

/-!
# `_tr_flush_block` stage (ii): callee preconditions for `build_tree(&s->l_desc)`
(`Zlib.Proof.TreesFlushBlockBTPre`)

`tfb_symFacts`: the symbol-buffer facts of the entry invariant (frequencies of `dyn_ltree` /
`dyn_dtree` in terms of `symLtreeFreq` / `symDtreeFreq`), transported to any memory with the same
`deflate_state` block; `tfb_btPre_lit`: `BuildTreePre` for the literal tree.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.Math.Trees Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

/-- Symbol-buffer facts at a memory `mX` whose `deflate_state` block equals the entry one. -/
def TfbSymFacts (tags : TypeEnv) (mX : Mem) (dw : DeflateWitness) (litBuf n : Nat) (pblk : Block) : Prop :=
  128 ≤ litBuf ∧ litBuf ≤ 32768 ∧ n ≤ litBuf - 1 ∧
  (∀ k < n, symDistAt pblk litBuf k ≤ 32768) ∧
  (∀ i < 286, Sem.readVal tags mX dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk litBuf n i)))) ∧
  (∀ i < 30, Sem.readVal tags mX dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
    some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i)))) ∧
  (∀ i < 19, Sem.readVal tags mX dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
    some (.int .u16 0#16))

theorem tfb_symFacts {tags : TypeEnv} {gEnv : Env} {m mX : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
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

theorem tfb_rv_u64_field {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {st : BlockId} {fld : String} {off n : Nat}
    (hfd : internalStateSchema.field? fld = some ⟨fld, off, .typedef "ulg" (.int .u64), 8, 8⟩)
    (hrn : readNatField? prog.tags m (.ptr st 0) "internal_state" fld = some n) :
    Sem.readVal prog.tags m st (Int64.ofNat off) (.int .u64) = some (.int .u64 (BitVec.ofNat 64 n)) := by
  obtain ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema (internalStateLayoutOK_of_init h) rfl hfd rfl hrn
  have hoff : Int64.ofInt ((0 : Int64).toInt + (off : Int)) = Int64.ofNat off := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_natCast_b off
  rw [hoff] at hrv
  unfold Sem.readVal at hrv ⊢
  exact hrv

/-- Block-level facts of the entry `deflate_state` block at `mX`. -/
theorem tfb_stblk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m mX : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hst : mX.blocks dw.stBid = m.blocks dw.stBid) :
    ∃ sblk, mX.blocks dw.stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧
      sblk.baseAddr.toNat % 8 = 0 ∧ sblk.kind = .heap := by
  obtain ⟨sblk, hb, hk, hp, hsz, _⟩ := hinv.1.2.1
  exact ⟨sblk, hst.trans hb, hp, hsz, tfb_base8 (DeflateStateInvCore.to_structAt_empty h hinv.1) sblk hb, hk⟩

theorem tfb_btPre_lit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m mX : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {litBuf n : Nat} {pblk : Block}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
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

end Zlib.Proof.TreesFlushBlock
