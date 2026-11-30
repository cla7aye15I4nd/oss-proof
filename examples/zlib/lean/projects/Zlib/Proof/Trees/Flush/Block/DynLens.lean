import Zlib.Proof.Trees.Flush.Block.TopDyn

/-!
# `_tr_flush_block`, dynamic arm: `build_tree` extraction and symbol-buffer congruences
(`Zlib.Proof.TreesFlushBlockDynLens`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesSend
  Zlib.Proof.TreesCompress Zlib.Proof.Math.Trees

theorem tfb_symDistAt_congr {pblk pblk' : Block} {litBuf k : Nat}
    (h0 : pblk'.bytes (litBuf + 3 * k) = pblk.bytes (litBuf + 3 * k))
    (h1 : pblk'.bytes (litBuf + 3 * k + 1) = pblk.bytes (litBuf + 3 * k + 1)) :
    symDistAt pblk' litBuf k = symDistAt pblk litBuf k := by
  unfold symDistAt; rw [h0, h1]

theorem tfb_symLcAt_congr {pblk pblk' : Block} {litBuf k : Nat}
    (h2 : pblk'.bytes (litBuf + 3 * k + 2) = pblk.bytes (litBuf + 3 * k + 2)) :
    symLcAt pblk' litBuf k = symLcAt pblk litBuf k := by
  unfold symLcAt; rw [h2]

theorem tfb_symLtreeFreq_congr {pblk pblk' : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j)) →
      ∀ i, symLtreeFreq pblk' litBuf n i = symLtreeFreq pblk litBuf n i
  | 0, _, _ => rfl
  | n + 1, h, i => by
    have ih := tfb_symLtreeFreq_congr n (fun j hj => h j (by omega)) i
    have hd := tfb_symDistAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (h (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact h (3 * n + 1) (by omega))
    have hl := tfb_symLcAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (by rw [Nat.add_assoc]; exact h (3 * n + 2) (by omega))
    simp only [symLtreeFreq, ih, hd, hl]

theorem tfb_symDtreeFreq_congr {pblk pblk' : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j)) →
      ∀ i, symDtreeFreq pblk' litBuf n i = symDtreeFreq pblk litBuf n i
  | 0, _, _ => rfl
  | n + 1, h, i => by
    have ih := tfb_symDtreeFreq_congr n (fun j hj => h j (by omega)) i
    have hd := tfb_symDistAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (h (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact h (3 * n + 1) (by omega))
    simp only [symDtreeFreq, ih, hd]

theorem tfb_symPrefixBits_congr {pblk pblk' : Block} {litBuf : Nat} (L D : Nat → Nat) :
    ∀ n, (∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j)) →
      symPrefixBits L D pblk' litBuf n = symPrefixBits L D pblk litBuf n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := tfb_symPrefixBits_congr L D n (fun j hj => h j (by omega))
    have hd := tfb_symDistAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (h (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact h (3 * n + 1) (by omega))
    have hl := tfb_symLcAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (by rw [Nat.add_assoc]; exact h (3 * n + 2) (by omega))
    simp only [symPrefixBits, ih, hd, hl]

/-- Everything the dynamic arm uses from one `build_tree` post. -/
theorem tfb_bt_full {prog : Prog} {m m' : Mem} {os os' : OSState} {rv : Val} {st : BlockId}
    {tk : TreeKind} {F : Nat → Nat} {o0 : BitVec 64}
    (hpost : BuildTreePost prog m os [.ptr st 0, .ptr st (Int64.ofNat tk.descOff)] rv m' os')
    (hF : ∀ i < tk.elems, F i < 65536 ∧
      Sem.readVal prog.tags m st (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (F i))))
    (hO : Sem.readVal prog.tags m st 5912 (.int .u64) = some (.int .u64 o0)) :
    ∃ (maxCode : Nat) (len : Nat → Nat), 1 ≤ maxCode ∧ maxCode < tk.elems ∧
      Sem.readVal prog.tags m' st (Int64.ofNat (tk.descOff + 8)) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxCode)) ∧
      (∀ i < tk.elems, len i ≤ tk.maxLen ∧
        Sem.readVal prog.tags m' st (Int64.ofNat (tk.treeOff + 4 * i + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (len i)))) ∧
      (∀ i, maxCode < i → i < tk.elems → F i = 0 ∧ len i = 0) ∧
      (∀ i < tk.elems, F i ≠ 0 → 1 ≤ len i) ∧
      (∀ i ≤ maxCode, len i ≠ 0 → ∃ c : Nat, c < 2 ^ len i ∧
        Sem.readVal prog.tags m' st (Int64.ofNat (tk.treeOff + 4 * i)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 c))) ∧
      Sem.readVal prog.tags m' st 5912 (.int .u64) =
        some (.int .u64 (o0 + rs64 (fun i => BitVec.ofNat 64 (F i) * BitVec.ofNat 64 (len i + tk.extraFn i)) tk.elems)) := by
  rcases hpost with ⟨_, _, st', tk', maxCode, _, freq0, len, optLen0, _, harg, hO0, _, hfreq0, _, hmc1, hmc2, _, _,
    hmcR, _, _, hlen, hzero, hpos, hcode, _, _, _, hopt', _⟩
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
  have hOe : optLen0 = o0 := by
    have heq := hO0.symm.trans hO; injection heq with hv; injection hv
  subst hOe
  refine ⟨maxCode, len, hmc1, hmc2, hmcR, hlen, fun i h1 h2 => ?_, fun i hi hne => hpos i hi (by rw [hFeq i hi]; exact hne),
    hcode, ?_⟩
  · obtain ⟨a, b⟩ := hzero i h1 h2
    exact ⟨(hFeq i h2) ▸ a, b⟩
  · rw [hopt']; congr 3; exact rs64_congr (fun i hi => by rw [hFeq i hi])

end Zlib.Proof.TreesFlushBlock
