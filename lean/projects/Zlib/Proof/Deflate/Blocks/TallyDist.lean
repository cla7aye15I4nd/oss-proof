import Zlib.Proof.Deflate.Blocks.Return

/-!
# Inline `_tr_tally_dist`: `DeflateSymTreeInv` re-establishment (`Zlib.Proof.DeflateBlocksTallyDist`)

`_tr_tally_dist(s, distance, length, flush)` appends `dist, dist >> 8, len` to `sym_buf` and bumps
`dyn_ltree[_length_code[len] + 257].Freq` and `dyn_dtree[d_code(dist - 1)].Freq` (used by `deflate_rle`
with `distance = 1`, and by `deflate_fast` / `deflate_slow`). The two bumped slots are given abstractly
(`lcode`, `dcode`) and tied to the frequency functions by the table expressions of `symLtreeFreq` /
`symDtreeFreq`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

theorem symDistAt_app {pblk' : Machine.Block} {litBuf n : Nat} {b0 b1 : UInt8}
    (h0 : pblk'.bytes (litBuf + 3 * n) = .byte b0) (h1 : pblk'.bytes (litBuf + 3 * n + 1) = .byte b1) :
    symDistAt pblk' litBuf n = b0.toNat + 256 * b1.toNat := by
  simp only [symDistAt, h0, h1]

theorem symLtreeFreq_app {pblk pblk' : Machine.Block} {litBuf n : Nat} {b0 b1 b2 : UInt8}
    (hpre : ∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j))
    (h0 : pblk'.bytes (litBuf + 3 * n) = .byte b0) (h1 : pblk'.bytes (litBuf + 3 * n + 1) = .byte b1)
    (h2 : pblk'.bytes (litBuf + 3 * n + 2) = .byte b2) (i : Nat) :
    symLtreeFreq pblk' litBuf (n + 1) i =
      symLtreeFreq pblk litBuf n i +
        (if (if (b0.toNat + 256 * b1.toNat == 0) then b2.toNat
             else Zlib.Tables.treesH_vals__length_code[b2.toNat]!.toNat + 257) = i then 1 else 0) := by
  simp only [symLtreeFreq, symDistAt, symLcAt, h0, h1, h2, symLtreeFreq_congr n hpre i]

theorem symDtreeFreq_app {pblk pblk' : Machine.Block} {litBuf n : Nat} {b0 b1 : UInt8}
    (hpre : ∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j))
    (h0 : pblk'.bytes (litBuf + 3 * n) = .byte b0) (h1 : pblk'.bytes (litBuf + 3 * n + 1) = .byte b1)
    (i : Nat) :
    symDtreeFreq pblk' litBuf (n + 1) i =
      symDtreeFreq pblk litBuf n i +
        (if b0.toNat + 256 * b1.toNat ≠ 0 then
          (if Zlib.Tables.treesH_vals__dist_code[if b0.toNat + 256 * b1.toNat - 1 < 256
              then b0.toNat + 256 * b1.toNat - 1
              else 256 + (b0.toNat + 256 * b1.toNat - 1) / 128]!.toNat = i then 1 else 0)
         else 0) := by
  simp only [symDtreeFreq, symDistAt, h0, h1, symDtreeFreq_congr n hpre i]

/-- `DeflateSymTreeInv` after an inline `_tr_tally_dist` with distance `d = b0 + 256 * b1 ≥ 1`. -/
theorem deflateSymTreeInv_tally_dist {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness}
    {litBuf symNext lcode dcode : Nat} {pblk pblk' : Machine.Block} {b0 b1 b2 : UInt8}
    (hinv : DeflateSymTreeInv tags m dw)
    (hlb : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf)
    (hsn : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext)
    (hpb : m.blocks dw.pbufBid = some pblk)
    (hlb' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf)
    (hsn' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some (symNext + 3))
    (hol' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "opt_len" = some 0)
    (hsl' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "static_len" = some 0)
    (hpb' : m'.blocks dw.pbufBid = some pblk')
    (hpre : ∀ j < symNext, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j))
    (h0 : pblk'.bytes (litBuf + symNext) = .byte b0)
    (h1 : pblk'.bytes (litBuf + symNext + 1) = .byte b1)
    (h2 : pblk'.bytes (litBuf + symNext + 2) = .byte b2)
    (hd1 : 1 ≤ b0.toNat + 256 * b1.toNat) (hd2 : b0.toNat + 256 * b1.toNat ≤ 32768)
    (hlcode : Zlib.Tables.treesH_vals__length_code[b2.toNat]!.toNat + 257 = lcode) (hlc : lcode < 286)
    (hdcode : Zlib.Tables.treesH_vals__dist_code[if b0.toNat + 256 * b1.toNat - 1 < 256
              then b0.toNat + 256 * b1.toNat - 1
              else 256 + (b0.toNat + 256 * b1.toNat - 1) / 128]!.toNat = dcode) (hdc : dcode < 30)
    (hlt : ∀ i < 286, i ≠ lcode →
      Sem.readVal tags m' dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hlv : ∀ v : BitVec 16,
      Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * lcode)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' dw.stBid (Int64.ofNat (212 + 4 * lcode)) (.int .u16) = some (.int .u16 (v + 1#16)))
    (hdt : ∀ i < 30, i ≠ dcode →
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
    (hdv : ∀ v : BitVec 16,
      Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * dcode)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2504 + 4 * dcode)) (.int .u16) = some (.int .u16 (v + 1#16)))
    (hbl : ∀ i < 19,
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
        Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16)) :
    DeflateSymTreeInv tags m' dw := by
  rcases hinv with ⟨lb0, sn0, ol0, sl0, pb0, r1, r2, _, _, r5, _, _, hmod, hdist, hlt0, hdt0, hbl0⟩
  have e1 : lb0 = litBuf := Option.some.inj (r1.symm.trans hlb)
  have e2 : sn0 = symNext := Option.some.inj (r2.symm.trans hsn)
  have e3 : pb0 = pblk := Option.some.inj (r5.symm.trans hpb)
  subst e1 e2 e3
  have hn : (sn0 + 3) / 3 = sn0 / 3 + 1 := by omega
  have h3n : 3 * (sn0 / 3) = sn0 := by omega
  have hpre' : ∀ j < 3 * (sn0 / 3), pblk'.bytes (lb0 + j) = pb0.bytes (lb0 + j) :=
    fun j hj => hpre j (by omega)
  have h0' : pblk'.bytes (lb0 + 3 * (sn0 / 3)) = .byte b0 := by rw [h3n]; exact h0
  have h1' : pblk'.bytes (lb0 + 3 * (sn0 / 3) + 1) = .byte b1 := by rw [h3n]; exact h1
  have h2' : pblk'.bytes (lb0 + 3 * (sn0 / 3) + 2) = .byte b2 := by rw [h3n]; exact h2
  have hd0 : (b0.toNat + 256 * b1.toNat == 0) = false := beq_false_of_ne (by omega)
  refine ⟨lb0, sn0 + 3, 0, 0, pblk', hlb', hsn', hol', hsl', hpb', rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hn] at hk
    by_cases hkn : k < sn0 / 3
    · rw [symDistAt_congr (hpre (3 * k) (by omega))
        (by rw [Nat.add_assoc]; exact hpre (3 * k + 1) (by omega))]
      exact hdist k hkn
    · have hk' : k = sn0 / 3 := by omega
      subst hk'
      rw [symDistAt_app h0' h1']; exact hd2
  · intro i hi
    rw [hn, symLtreeFreq_app hpre' h0' h1' h2' i, hd0]
    simp only [Bool.false_eq_true, ↓reduceIte, hlcode]
    by_cases hil : i = lcode
    · subst hil
      rw [hlv _ (hlt0 _ hi), bv16_ofNat_succ]
      simp
    · rw [hlt i hi hil, hlt0 i hi]
      simp [Ne.symm hil]
  · intro i hi
    rw [hn, symDtreeFreq_app hpre' h0' h1' i]
    have hne : b0.toNat + 256 * b1.toNat ≠ 0 := by omega
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, hdcode]
    by_cases hil : i = dcode
    · subst hil
      rw [hdv _ (hdt0 _ hi), bv16_ofNat_succ]
      simp
    · rw [hdt i hi hil, hdt0 i hi]
      simp [Ne.symm hil]
  · intro i hi
    rw [hbl i hi]; exact hbl0 i hi

end Zlib.Proof
