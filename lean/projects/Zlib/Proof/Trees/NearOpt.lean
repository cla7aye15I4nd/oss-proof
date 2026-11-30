import Zlib.Proof.Trees.BuildTreeSetup
import Zlib.Proof.Trees.Send

/-!
# `DynTreeNearOpt` from `build_tree` (`Zlib.Proof.TreesNearOpt`)

Bridges the Huffman-optimality conjunct of `BuildTreePost` (gap `0`, no `gen_bitlen` overflow when
the tree weight is `< 2584`) to the two conjuncts of `DynTreeNearOpt` (`Zlib.Proof.TreesSend`) for
`litBuf ≤ 2582`:

- `nearOpt_of_buildTreePost`: the conjunct for one `build_tree` call, stated on the frequencies `F`
  read before the call and the lengths `L` read after it.
- `symLtreeFreq_weight_le`, `symDtreeFreq_weight_le`: the symbol-buffer tree weights are `≤ n + 1`, `≤ n`.
- `dynTreeNearOpt_of_buildTree`: `DynTreeNearOpt` from the `build_tree(&s->l_desc)` and
  `build_tree(&s->d_desc)` postconditions when `n ≤ litBuf - 1` and `litBuf ≤ 2582`.
-/

namespace Zlib.Proof.TreesNearOpt

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesSend

/-- The Huffman-optimality conjunct of `BuildTreePost` for a `max_length = 15` tree, restated on the
frequencies `F` (read in the pre-state) and code lengths `L` (read in the post-state). -/
theorem nearOpt_of_buildTreePost {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val}
    {stBid : BlockId} {tk : TreeKind} {F L : Nat → Nat}
    (hpost : BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os')
    (hml : tk.maxLen = 15)
    (hF : ∀ i < tk.elems, F i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (F i))))
    (hL : ∀ i < tk.elems, L i < 65536 ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (L i))))
    (hW : rs F tk.elems < 2584) :
    ∀ alt : Nat → Nat, (∀ i < tk.elems, 1 ≤ alt i ∧ alt i ≤ 16) →
      rs (fun i => 2 ^ (16 - alt i)) tk.elems ≤ 2 ^ 16 →
      rs (fun i => F i * L i) tk.elems ≤ rs (fun i => F i * alt i) tk.elems := by
  obtain ⟨_, _, stBid', tk', _, _, freq0, lenFinal, _, _, harg, _, _, hfreq0,
    _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, hopt, _, _⟩ := hpost
  injection harg with h1 t1; injection t1 with h2 _
  injection h1 with hsb _; subst stBid'
  injection h2 with _ hd_eq
  have htk : tk' = tk := by
    have hti := congrArg Int64.toInt hd_eq
    have b' := tk'.bounds; have b := tk.bounds
    rw [TreesBuild.int64_ofNat_toInt tk'.descOff (by omega),
      TreesBuild.int64_ofNat_toInt tk.descOff (by omega)] at hti
    exact TreeKind.descOff_inj (by omega)
  subst tk'
  have hFeq : ∀ i < tk.elems, freq0 i = F i := by
    intro i hi
    have heq := (hfreq0 i hi).2.symm.trans (hF i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (hfreq0 i hi).1, Nat.mod_eq_of_lt (hF i hi).1] at htn; exact htn
  have hLeq : ∀ i < tk.elems, lenFinal i = L i := by
    intro i hi
    have hl15 := (hlen i hi).1
    have heq := (hlen i hi).2.symm.trans (hL i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (hL i hi).1] at htn; exact htn
  intro alt halt hk
  have := hopt hml (by rw [rs_congr hFeq]; exact hW) alt halt hk
  have e1 : rs (fun i => freq0 i * lenFinal i) tk.elems = rs (fun i => F i * L i) tk.elems :=
    rs_congr (fun i hi => by rw [hFeq i hi, hLeq i hi])
  have e2 : rs (fun i => freq0 i * alt i) tk.elems = rs (fun i => F i * alt i) tk.elems :=
    rs_congr (fun i hi => by rw [hFeq i hi])
  rw [← e1, ← e2]; exact this

/-- The general (length-limited) optimality conjunct of `BuildTreePost`: gap `2 * Σ F`. -/
theorem nearOpt2_of_buildTreePost {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val}
    {stBid : BlockId} {tk : TreeKind} {F L : Nat → Nat}
    (hpost : BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os')
    (hml : tk.maxLen = 15)
    (hF : ∀ i < tk.elems, F i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (F i))))
    (hL : ∀ i < tk.elems, L i < 65536 ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (L i))))
    (hW : rs F tk.elems < 65536) :
    ∀ alt : Nat → Nat, (∀ i < tk.elems, 1 ≤ alt i ∧ alt i ≤ 16) →
      rs (fun i => 2 ^ (16 - alt i)) tk.elems ≤ 2 ^ 16 →
      rs (fun i => F i * L i) tk.elems ≤ rs (fun i => F i * alt i) tk.elems + 2 * rs F tk.elems := by
  obtain ⟨_, _, stBid', tk', _, _, freq0, lenFinal, _, _, harg, _, _, hfreq0,
    _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, hopt, _⟩ := hpost
  injection harg with h1 t1; injection t1 with h2 _
  injection h1 with hsb _; subst stBid'
  injection h2 with _ hd_eq
  have htk : tk' = tk := by
    have hti := congrArg Int64.toInt hd_eq
    have b' := tk'.bounds; have b := tk.bounds
    rw [TreesBuild.int64_ofNat_toInt tk'.descOff (by omega),
      TreesBuild.int64_ofNat_toInt tk.descOff (by omega)] at hti
    exact TreeKind.descOff_inj (by omega)
  subst tk'
  have hFeq : ∀ i < tk.elems, freq0 i = F i := by
    intro i hi
    have heq := (hfreq0 i hi).2.symm.trans (hF i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (hfreq0 i hi).1, Nat.mod_eq_of_lt (hF i hi).1] at htn; exact htn
  have hLeq : ∀ i < tk.elems, lenFinal i = L i := by
    intro i hi
    have hl15 := (hlen i hi).1
    have heq := (hlen i hi).2.symm.trans (hL i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (hL i hi).1] at htn; exact htn
  intro alt halt hk
  have hrs : rs freq0 tk.elems = rs F tk.elems := rs_congr hFeq
  have := hopt hml (by rw [hrs]; exact hW) alt halt hk
  have e1 : rs (fun i => freq0 i * lenFinal i) tk.elems = rs (fun i => F i * L i) tk.elems :=
    rs_congr (fun i hi => by rw [hFeq i hi, hLeq i hi])
  have e2 : rs (fun i => freq0 i * alt i) tk.elems = rs (fun i => F i * alt i) tk.elems :=
    rs_congr (fun i hi => by rw [hFeq i hi])
  rw [← e1, ← e2, ← hrs]; exact this

private theorem rs_ind_le (c N : Nat) : rs (fun i => if c = i then 1 else 0) N ≤ 1 := by
  rw [rs_congr (G := fun i => if i = c then (fun _ => 1) i else 0) (fun i _ => by
    by_cases h : c = i
    · subst h; simp
    · simp [h, Ne.symm h])]
  rw [rs_single]; split <;> omega

/-- The literal/length tree weight after `k` symbols is at most `k + 1` (`END_BLOCK` included). -/
theorem symLtreeFreq_weight_le (pblk : Block) (litBuf : Nat) :
    ∀ k, rs (symLtreeFreq pblk litBuf k) 286 ≤ k + 1
  | 0 => by
    have := rs_ind_le 256 286
    exact Nat.le_trans (Nat.le_of_eq (rs_congr (fun i _ => by
      show (if i = 256 then 1 else 0) = (if 256 = i then 1 else 0)
      by_cases h : i = 256
      · subst h; rfl
      · simp [h, Ne.symm h]))) this
  | k + 1 => by
    have ih := symLtreeFreq_weight_le pblk litBuf k
    let C := if symDistAt pblk litBuf k == 0 then symLcAt pblk litBuf k
      else (Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf k]!).toNat + 257
    have hstep : ∀ i, symLtreeFreq pblk litBuf (k + 1) i =
        symLtreeFreq pblk litBuf k i + (if C = i then 1 else 0) := fun i => rfl
    have e : rs (symLtreeFreq pblk litBuf (k + 1)) 286 =
        rs (fun i => symLtreeFreq pblk litBuf k i + (if C = i then 1 else 0)) 286 := rs_congr (fun i _ => hstep i)
    rw [e, rs_add]
    have := rs_ind_le C 286
    omega

/-- The distance tree weight after `k` symbols is at most `k`. -/
theorem symDtreeFreq_weight_le (pblk : Block) (litBuf : Nat) :
    ∀ k, rs (symDtreeFreq pblk litBuf k) 30 ≤ k
  | 0 => Nat.le_of_eq (rs_eq_zero (fun _ _ => rfl))
  | k + 1 => by
    have ih := symDtreeFreq_weight_le pblk litBuf k
    let C := (Zlib.Tables.treesH_vals__dist_code[if symDistAt pblk litBuf k - 1 < 256 then
      symDistAt pblk litBuf k - 1 else 256 + (symDistAt pblk litBuf k - 1) / 128]!).toNat
    have hstep : ∀ i, symDtreeFreq pblk litBuf (k + 1) i ≤
        symDtreeFreq pblk litBuf k i + (if C = i then 1 else 0) := fun i => by
      show symDtreeFreq pblk litBuf k i + (if symDistAt pblk litBuf k ≠ 0 then
        (if C = i then 1 else 0) else 0) ≤ _
      split <;> omega
    have h1 : rs (symDtreeFreq pblk litBuf (k + 1)) 30 ≤
        rs (fun i => symDtreeFreq pblk litBuf k i + (if C = i then 1 else 0)) 30 := rs_le (fun i _ => hstep i)
    rw [rs_add] at h1
    have := rs_ind_le C 30
    omega

/-- **`DynTreeNearOpt` from `build_tree`.** If `build_tree(&s->l_desc)` ran on the symbol-buffer
literal/length frequencies and produced `lLen`, `build_tree(&s->d_desc)` ran on the distance
frequencies and produced `dLen`, and `n ≤ litBuf - 1 ≤ 2581`, then both trees are Huffman-optimal
(gap `0`), i.e. `DynTreeNearOpt` holds. -/
theorem dynTreeNearOpt_of_buildTree {prog : Prog} {mL mL' mD mD' : Mem} {osL osL' osD osD' : OSState}
    {rvL rvD : Val} {stL stD : BlockId} {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hpostL : BuildTreePost prog mL osL [.ptr stL 0, .ptr stL (Int64.ofNat TreeKind.lit.descOff)] rvL mL' osL')
    (hfreqL : ∀ i < 286, Sem.readVal prog.tags mL stL (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk litBuf n i))))
    (hlenL : ∀ i < 286, lLen i < 65536 ∧
      Sem.readVal prog.tags mL' stL (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i))))
    (hpostD : BuildTreePost prog mD osD [.ptr stD 0, .ptr stD (Int64.ofNat TreeKind.dist.descOff)] rvD mD' osD')
    (hfreqD : ∀ i < 30, Sem.readVal prog.tags mD stD (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))))
    (hlenD : ∀ i < 30, dLen i < 65536 ∧
      Sem.readVal prog.tags mD' stD (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i))))
    (hn : n ≤ litBuf - 1) (hsmall : litBuf ≤ 2582) :
    DynTreeNearOpt pblk litBuf n lLen dLen := by
  have hWL := symLtreeFreq_weight_le pblk litBuf n
  have hWD := symDtreeFreq_weight_le pblk litBuf n
  have hL := nearOpt_of_buildTreePost (tk := .lit) (F := symLtreeFreq pblk litBuf n) (L := lLen)
    hpostL rfl (fun i (hi : i < 286) => ⟨by have := le_rs (F := symLtreeFreq pblk litBuf n) hi; omega, hfreqL i hi⟩)
    hlenL (show rs (symLtreeFreq pblk litBuf n) 286 < 2584 by omega)
  have hD := nearOpt_of_buildTreePost (tk := .dist) (F := symDtreeFreq pblk litBuf n) (L := dLen)
    hpostD rfl (fun i (hi : i < 30) => ⟨by have := le_rs (F := symDtreeFreq pblk litBuf n) hi; omega, hfreqD i hi⟩)
    hlenD (show rs (symDtreeFreq pblk litBuf n) 30 < 2584 by omega)
  unfold DynTreeNearOpt
  simp only [ite_eq_left hsmall, Nat.add_zero]
  exact ⟨hL, hD⟩

/-- **`DynTreeNearOpt` from `build_tree`, large buffers.** As `dynTreeNearOpt_of_buildTree`, for
`2582 < litBuf ≤ 32768`: both trees are within the gap `2 * litBuf` (length-limited Huffman). -/
theorem dynTreeNearOpt_of_buildTree_large {prog : Prog} {mL mL' mD mD' : Mem} {osL osL' osD osD' : OSState}
    {rvL rvD : Val} {stL stD : BlockId} {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hpostL : BuildTreePost prog mL osL [.ptr stL 0, .ptr stL (Int64.ofNat TreeKind.lit.descOff)] rvL mL' osL')
    (hfreqL : ∀ i < 286, Sem.readVal prog.tags mL stL (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk litBuf n i))))
    (hlenL : ∀ i < 286, lLen i < 65536 ∧
      Sem.readVal prog.tags mL' stL (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i))))
    (hpostD : BuildTreePost prog mD osD [.ptr stD 0, .ptr stD (Int64.ofNat TreeKind.dist.descOff)] rvD mD' osD')
    (hfreqD : ∀ i < 30, Sem.readVal prog.tags mD stD (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))))
    (hlenD : ∀ i < 30, dLen i < 65536 ∧
      Sem.readVal prog.tags mD' stD (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i))))
    (hn : n ≤ litBuf - 1) (hlarge : 2582 < litBuf) (hlb2 : litBuf ≤ 32768) :
    DynTreeNearOpt pblk litBuf n lLen dLen := by
  have hWL := symLtreeFreq_weight_le pblk litBuf n
  have hWD := symDtreeFreq_weight_le pblk litBuf n
  have hL := nearOpt2_of_buildTreePost (tk := .lit) (F := symLtreeFreq pblk litBuf n) (L := lLen)
    hpostL rfl (fun i (hi : i < 286) => ⟨by have := le_rs (F := symLtreeFreq pblk litBuf n) hi; omega, hfreqL i hi⟩)
    hlenL (show rs (symLtreeFreq pblk litBuf n) 286 < 65536 by omega)
  have hD := nearOpt2_of_buildTreePost (tk := .dist) (F := symDtreeFreq pblk litBuf n) (L := dLen)
    hpostD rfl (fun i (hi : i < 30) => ⟨by have := le_rs (F := symDtreeFreq pblk litBuf n) hi; omega, hfreqD i hi⟩)
    hlenD (show rs (symDtreeFreq pblk litBuf n) 30 < 65536 by omega)
  unfold DynTreeNearOpt
  simp only [ite_eq_right (show ¬ litBuf ≤ 2582 by omega)]
  refine ⟨fun alt h1 h2 => ?_, fun alt h1 h2 => ?_⟩
  · have := hL alt h1 h2
    rw [show TreeKind.lit.elems = 286 from rfl] at this
    omega
  · have := hD alt h1 h2
    rw [show TreeKind.dist.elems = 30 from rfl] at this
    omega

/-- **`DynTreeNearOpt` from `build_tree`, any buffer size `litBuf ≤ 32768`.** -/
theorem dynTreeNearOpt_of_buildTree' {prog : Prog} {mL mL' mD mD' : Mem} {osL osL' osD osD' : OSState}
    {rvL rvD : Val} {stL stD : BlockId} {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hpostL : BuildTreePost prog mL osL [.ptr stL 0, .ptr stL (Int64.ofNat TreeKind.lit.descOff)] rvL mL' osL')
    (hfreqL : ∀ i < 286, Sem.readVal prog.tags mL stL (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk litBuf n i))))
    (hlenL : ∀ i < 286, lLen i < 65536 ∧
      Sem.readVal prog.tags mL' stL (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i))))
    (hpostD : BuildTreePost prog mD osD [.ptr stD 0, .ptr stD (Int64.ofNat TreeKind.dist.descOff)] rvD mD' osD')
    (hfreqD : ∀ i < 30, Sem.readVal prog.tags mD stD (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))))
    (hlenD : ∀ i < 30, dLen i < 65536 ∧
      Sem.readVal prog.tags mD' stD (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i))))
    (hn : n ≤ litBuf - 1) (hlb2 : litBuf ≤ 32768) :
    DynTreeNearOpt pblk litBuf n lLen dLen := by
  by_cases hsmall : litBuf ≤ 2582
  · exact dynTreeNearOpt_of_buildTree hpostL hfreqL hlenL hpostD hfreqD hlenD hn hsmall
  · exact dynTreeNearOpt_of_buildTree_large hpostL hfreqL hlenL hpostD hfreqD hlenD hn (by omega) hlb2

/-- Code-length facts of one `build_tree` call, on the frequencies `F` read before it and the
lengths `L` read after it: used symbols get lengths `1..max_length`, all lengths are
`≤ max_length`, and the nonzero lengths satisfy Kraft at scale `2 ^ 15`. -/
theorem codeLen_of_buildTreePost {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val}
    {stBid : BlockId} {tk : TreeKind} {F L : Nat → Nat}
    (hpost : BuildTreePost prog m os [.ptr stBid 0, .ptr stBid (Int64.ofNat tk.descOff)] rv m' os')
    (hF : ∀ i < tk.elems, F i < 65536 ∧
      Sem.readVal prog.tags m stBid (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (F i))))
    (hL : ∀ i < tk.elems, L i < 65536 ∧
      Sem.readVal prog.tags m' stBid (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (L i)))) :
    (∀ i < tk.elems, F i ≠ 0 → 1 ≤ L i ∧ L i ≤ tk.maxLen) ∧ (∀ i < tk.elems, L i ≤ tk.maxLen) ∧
      rs (fun i => if L i = 0 then 0 else 2 ^ (15 - L i)) tk.elems ≤ 2 ^ 15 := by
  obtain ⟨_, _, stBid', tk', _, _, freq0, lenFinal, _, _, harg, _, _, hfreq0,
    _, _, _, _, _, _, _, _, hlen, _, hpos, _, _, _, _, _, _, _, _, hkr, _⟩ := hpost
  injection harg with h1 t1; injection t1 with h2 _
  injection h1 with hsb _; subst stBid'
  injection h2 with _ hd_eq
  have htk : tk' = tk := by
    have hti := congrArg Int64.toInt hd_eq
    have b' := tk'.bounds; have b := tk.bounds
    rw [TreesBuild.int64_ofNat_toInt tk'.descOff (by omega),
      TreesBuild.int64_ofNat_toInt tk.descOff (by omega)] at hti
    exact TreeKind.descOff_inj (by omega)
  subst tk'
  have hFeq : ∀ i < tk.elems, freq0 i = F i := by
    intro i hi
    have heq := (hfreq0 i hi).2.symm.trans (hF i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (hfreq0 i hi).1, Nat.mod_eq_of_lt (hF i hi).1] at htn; exact htn
  have hLeq : ∀ i < tk.elems, lenFinal i = L i := by
    intro i hi
    have hl15 := (hlen i hi).1; have := tk.bounds
    have heq := (hlen i hi).2.symm.trans (hL i hi).2
    injection heq with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (hL i hi).1] at htn; exact htn
  refine ⟨fun i hi hnz => ?_, fun i hi => ?_, ?_⟩
  · rw [← hLeq i hi]; exact ⟨hpos i hi (by rw [hFeq i hi]; exact hnz), (hlen i hi).1⟩
  · rw [← hLeq i hi]; exact (hlen i hi).1
  · have e : rs (fun i => if lenFinal i = 0 then 0 else 2 ^ (15 - lenFinal i)) tk.elems =
        rs (fun i => if L i = 0 then 0 else 2 ^ (15 - L i)) tk.elems := rs_congr (fun i hi => by rw [hLeq i hi])
    rw [← e]; exact hkr

/-- **All code-length hypotheses of `dyn_compress_prefix_safe'`** from the `build_tree(&s->l_desc)`
and `build_tree(&s->d_desc)` postconditions, for any `litBuf ≤ 32768`. -/
theorem dynCodeLens_of_buildTree {prog : Prog} {mL mL' mD mD' : Mem} {osL osL' osD osD' : OSState}
    {rvL rvD : Val} {stL stD : BlockId} {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hpostL : BuildTreePost prog mL osL [.ptr stL 0, .ptr stL (Int64.ofNat TreeKind.lit.descOff)] rvL mL' osL')
    (hfreqL : ∀ i < 286, Sem.readVal prog.tags mL stL (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk litBuf n i))))
    (hlenL : ∀ i < 286, lLen i < 65536 ∧
      Sem.readVal prog.tags mL' stL (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i))))
    (hpostD : BuildTreePost prog mD osD [.ptr stD 0, .ptr stD (Int64.ofNat TreeKind.dist.descOff)] rvD mD' osD')
    (hfreqD : ∀ i < 30, Sem.readVal prog.tags mD stD (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))))
    (hlenD : ∀ i < 30, dLen i < 65536 ∧
      Sem.readVal prog.tags mD' stD (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i))))
    (hn : n ≤ litBuf - 1) (hlb2 : litBuf ≤ 32768) :
    (∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15) ∧
    (∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15) ∧
    (∀ i < 286, lLen i ≤ 15) ∧ (∀ i < 30, dLen i ≤ 15) ∧
    rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15 ∧
    rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15 ∧
    DynTreeNearOpt pblk litBuf n lLen dLen := by
  have hWL := symLtreeFreq_weight_le pblk litBuf n
  have hWD := symDtreeFreq_weight_le pblk litBuf n
  obtain ⟨a1, a2, a3⟩ := codeLen_of_buildTreePost (tk := .lit) (F := symLtreeFreq pblk litBuf n) (L := lLen)
    hpostL (fun i (hi : i < 286) => ⟨by have := le_rs (F := symLtreeFreq pblk litBuf n) hi; omega, hfreqL i hi⟩)
    hlenL
  obtain ⟨b1, b2, b3⟩ := codeLen_of_buildTreePost (tk := .dist) (F := symDtreeFreq pblk litBuf n) (L := dLen)
    hpostD (fun i (hi : i < 30) => ⟨by have := le_rs (F := symDtreeFreq pblk litBuf n) hi; omega, hfreqD i hi⟩)
    hlenD
  exact ⟨a1, b1, a2, b2, a3, b3,
    dynTreeNearOpt_of_buildTree' hpostL hfreqL hlenL hpostD hfreqD hlenD hn hlb2⟩

end Zlib.Proof.TreesNearOpt
