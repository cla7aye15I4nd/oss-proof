import Zlib.Proof.Trees.Flush.Block.StoredPos

/-!
# `_tr_flush_block` stage (iii), `level > 0`: arithmetic and callee setup (`Zlib.Proof.TreesFlushBlockStoredPos2`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.Math.Trees
  Zlib.Proof.TreesSend

/-- `static_len` after a `build_tree` with known frequencies. -/
theorem tfb_btPost_static {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val} {st : BlockId}
    {tk : TreeKind} {F : Nat → Nat} {S0 : BitVec 64}
    (hpost : BuildTreePost prog m os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)] rv m' os')
    (hF : ∀ i < tk.elems, F i < 65536 ∧
      Sem.readVal prog.tags m st (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (F i))))
    (hS0 : Sem.readVal prog.tags m st 5920 (.int .u64) = some (.int .u64 S0)) :
    Sem.readVal prog.tags m' st 5920 (.int .u64) =
      some (.int .u64 (S0 + if tk.hasStatic then rs64 (fun i =>
        BitVec.ofNat 64 (F i) * BitVec.ofNat 64 (tk.staticLenFn i + tk.extraFn i)) tk.elems else 0#64)) := by
  rcases hpost with ⟨_, _, st', tk', _, _, freq0, _, _, staticLen0, harg, _, hst0, hfreq0, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hstat', _⟩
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
  have hS : staticLen0 = S0 := by
    have heq := hst0.symm.trans hS0; injection heq with hv; injection hv
  subst hS
  rw [hstat']
  congr 3
  split
  · exact rs64_congr (fun i hi => by rw [hFeq i hi])
  · rfl

theorem tfb_rs64_ofNat_mul (F G : Nat → Nat) (N : Nat) :
    rs64 (fun i => BitVec.ofNat 64 (F i) * BitVec.ofNat 64 (G i)) N = BitVec.ofNat 64 (rs (fun i => F i * G i) N) := by
  rw [← rs64_ofNat_eq]
  exact rs64_congr (fun i _ => (BitVec.ofNat_mul _ _).symm)

/-- `static_len` at the arm entry equals the static-tree cost `symCumBits … + 7`. -/
theorem tfb_static_value {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {bv : BV32}
    {litBuf n : Nat} {pblk : Block} {sl : BV64}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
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

end Zlib.Proof.TreesFlushBlock
