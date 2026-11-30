import Zlib.Code.«trees.c»
import Zlib.Proof.Trees.Core
import Zlib.Proof.Trees.Build

/-!
# `compress_block` Safety & Exact Bit-Stream Proof (`Zlib.Proof.TreesCompress`)

Proves `compressBlockSpec : FrozenCallSpec` for `compress_block` (`Zlib/Code/trees.c.lean:422-456`):
1. Pure bit-emission model (`symEmitBits`, `symPrefixBits`) and exact equivalence to the
   frequency-weighted bit sum (`symPrefixBits_eq_freq_sum`).
2. Unified `TreeTableOk` abstraction supporting both static RO trees (`static_ltree`,
   `static_dtree`) and dynamic embedded trees (`s->dyn_ltree`, `s->dyn_dtree`).
3. Modular, low-memory VCGen theorems for `s->sym_buf` triple decoding, literal emission,
   match length + extra-bits emission, `d_code` lookup, match distance + extra-bits emission,
   the `do { ... } while (sx < s->sym_next)` loop, and `END_BLOCK` termination.
-/

namespace Zlib.Proof.TreesCompress

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
open Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 4096

/-! ## 1. Pure Symbol Bit-Length Model & Table Bounds -/

def lengthCodeNat (lc : Nat) : Nat := (Zlib.Tables.treesH_vals__length_code[lc]!).toNat
def extraLbitsAt (lcode : Nat) : Nat := (Zlib.Trees.treesTU_vals_extra_lbits[lcode]!).toNat
def baseLengthAt (lcode : Nat) : Nat := (Zlib.Tables.treesH_vals_base_length[lcode]!).toNat
def distCodeOf (dm1 : Nat) : Nat :=
  (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat
def extraDbitsAt (dcode : Nat) : Nat := (Zlib.Trees.treesTU_vals_extra_dbits[dcode]!).toNat
def baseDistAt (dcode : Nat) : Nat := (Zlib.Tables.treesH_vals_base_dist[dcode]!).toNat

/-- Exact number of bits emitted by `compress_block` for one `(dist, lc)` triple. -/
def symEmitBits (ltreeLen dtreeLen : Nat → Nat) (dist lc : Nat) : Nat :=
  if dist = 0 then ltreeLen lc
  else
    let lcode := lengthCodeNat lc
    let dcode := distCodeOf (dist - 1)
    ltreeLen (lcode + 257) + extraLbitsAt lcode + dtreeLen dcode + extraDbitsAt dcode

/-- Exact total bits emitted by `compress_block` across the first `k` triples in `sym_buf`. -/
def symPrefixBits (ltreeLen dtreeLen : Nat → Nat) (pblk : Block) (litBuf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => symPrefixBits ltreeLen dtreeLen pblk litBuf k +
      symEmitBits ltreeLen dtreeLen (symDistAt pblk litBuf k) (symLcAt pblk litBuf k)

@[simp] theorem symPrefixBits_zero (ltreeLen dtreeLen : Nat → Nat) (pblk : Block) (litBuf : Nat) :
    symPrefixBits ltreeLen dtreeLen pblk litBuf 0 = 0 := rfl

theorem symPrefixBits_succ (ltreeLen dtreeLen : Nat → Nat) (pblk : Block) (litBuf k : Nat) :
    symPrefixBits ltreeLen dtreeLen pblk litBuf (k + 1) =
      symPrefixBits ltreeLen dtreeLen pblk litBuf k +
        symEmitBits ltreeLen dtreeLen (symDistAt pblk litBuf k) (symLcAt pblk litBuf k) := rfl

theorem symPrefixBits_mono {ltreeLen dtreeLen : Nat → Nat} {pblk : Block} {litBuf a b : Nat} (h : a ≤ b) :
    symPrefixBits ltreeLen dtreeLen pblk litBuf a ≤ symPrefixBits ltreeLen dtreeLen pblk litBuf b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [← Nat.add_assoc, symPrefixBits_succ]; have := ih (by omega); omega

theorem symPrefixBits_congr_bytes {ltreeLen dtreeLen : Nat → Nat} {pblk1 pblk2 : Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk1.bytes (litBuf + j) = pblk2.bytes (litBuf + j)) →
      symPrefixBits ltreeLen dtreeLen pblk1 litBuf n = symPrefixBits ltreeLen dtreeLen pblk2 litBuf n
  | 0, _ => rfl
  | n + 1, hby => by
    have hd : symDistAt pblk1 litBuf n = symDistAt pblk2 litBuf n := by
      unfold symDistAt
      rw [show litBuf + 3 * n + 1 = litBuf + (3 * n + 1) by omega, hby (3 * n) (by omega), hby (3 * n + 1) (by omega)]
    have hlc : symLcAt pblk1 litBuf n = symLcAt pblk2 litBuf n := by
      unfold symLcAt; rw [show litBuf + 3 * n + 2 = litBuf + (3 * n + 2) by omega, hby (3 * n + 2) (by omega)]
    rw [symPrefixBits_succ, symPrefixBits_succ, symPrefixBits_congr_bytes n (fun j hj => hby j (by omega)), hd, hlc]

theorem symLcAt_lt_256 (pblk : Block) (litBuf k : Nat) : symLcAt pblk litBuf k < 256 := by
  unfold symLcAt
  cases pblk.bytes (litBuf + 3 * k + 2) with
  | byte lc => exact lc.toBitVec.isLt
  | undef | ptrFrag _ _ _ | fnFrag _ _ => exact Nat.zero_lt_succ 255

private theorem length_table_check :
    (List.range 256).all (fun lc => let c := lengthCodeNat lc
      decide (c < 29 ∧ extraLbitsAt c ≤ 5 ∧ baseLengthAt c ≤ lc ∧ (extraLbitsAt c ≠ 0 → lc - baseLengthAt c < 32))) = true := by
  decide

theorem length_table_bounds {lc : Nat} (hlc : lc < 256) :
    lengthCodeNat lc < 29 ∧ extraLbitsAt (lengthCodeNat lc) ≤ 5 ∧ baseLengthAt (lengthCodeNat lc) ≤ lc ∧
    (extraLbitsAt (lengthCodeNat lc) ≠ 0 → lc - baseLengthAt (lengthCodeNat lc) < 32) :=
  of_decide_eq_true (List.all_eq_true.mp length_table_check lc (List.mem_range.mpr hlc))

private theorem dist_table_lo_check :
    (List.range 256).all (fun d => let c := (Zlib.Tables.treesH_vals__dist_code[d]!).toNat
      decide (c < 30 ∧ extraDbitsAt c ≤ 13 ∧ baseDistAt c ≤ d ∧ d - baseDistAt c < 8192)) = true := by decide

private theorem dist_table_hi_check :
    (List.range 256).all (fun q => decide (q < 2 ∨ (let c := (Zlib.Tables.treesH_vals__dist_code[256 + q]!).toNat
      c < 30 ∧ extraDbitsAt c ≤ 13 ∧ baseDistAt c ≤ 128 * q ∧ 128 * q + 127 - baseDistAt c < 8192))) = true := by decide

theorem dist_table_bounds {dm1 : Nat} (hdm1 : dm1 < 32768) :
    (if dm1 < 256 then dm1 else 256 + dm1 / 128) < 512 ∧ distCodeOf dm1 < 30 ∧
    extraDbitsAt (distCodeOf dm1) ≤ 13 ∧ baseDistAt (distCodeOf dm1) ≤ dm1 ∧
    dm1 - baseDistAt (distCodeOf dm1) < 8192 := by
  by_cases hlo : dm1 < 256
  · have hb := of_decide_eq_true (List.all_eq_true.mp dist_table_lo_check dm1 (List.mem_range.mpr hlo))
    simpa only [distCodeOf, hlo, ↓reduceIte, show dm1 < 512 by omega, true_and] using hb
  · have hb := of_decide_eq_true (List.all_eq_true.mp dist_table_hi_check (dm1 / 128) (List.mem_range.mpr (by omega)))
    rcases hb with hlt2 | ⟨hc, hed, hbd_lo, hbd_hi⟩
    · omega
    · simp only [distCodeOf, hlo, ↓reduceIte]; exact ⟨by omega, hc, hed, by omega, by omega⟩

theorem symLtreeFreq_mono {pblk : Block} {litBuf a b : Nat} (h : a ≤ b) (i : Nat) :
    symLtreeFreq pblk litBuf a i ≤ symLtreeFreq pblk litBuf b i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem symDtreeFreq_mono {pblk : Block} {litBuf a b : Nat} (h : a ≤ b) (i : Nat) :
    symDtreeFreq pblk litBuf a i ≤ symDtreeFreq pblk litBuf b i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem symLtreeFreq_pos_end (pblk : Block) (litBuf n : Nat) : 0 < symLtreeFreq pblk litBuf n 256 := by
  have h0 : symLtreeFreq pblk litBuf 0 256 = 1 := rfl
  have hle := symLtreeFreq_mono (Nat.zero_le n) 256 (pblk := pblk) (litBuf := litBuf); omega

theorem symLtreeFreq_pos_lit {pblk : Block} {litBuf k n : Nat} (hk : k < n) (hd0 : symDistAt pblk litBuf k = 0) :
    0 < symLtreeFreq pblk litBuf n (symLcAt pblk litBuf k) := by
  have hstep : 0 < symLtreeFreq pblk litBuf (k + 1) (symLcAt pblk litBuf k) := by simp [symLtreeFreq, hd0]
  have hle := symLtreeFreq_mono (pblk := pblk) (litBuf := litBuf) (a := k + 1) (b := n) hk (symLcAt pblk litBuf k); omega

theorem symLtreeFreq_pos_match {pblk : Block} {litBuf k n : Nat} (hk : k < n) (hd : symDistAt pblk litBuf k ≠ 0) :
    0 < symLtreeFreq pblk litBuf n (lengthCodeNat (symLcAt pblk litBuf k) + 257) := by
  have hstep : 0 < symLtreeFreq pblk litBuf (k + 1) (lengthCodeNat (symLcAt pblk litBuf k) + 257) := by
    simp [symLtreeFreq, beq_false_of_ne hd, lengthCodeNat]
  have hle := symLtreeFreq_mono (pblk := pblk) (litBuf := litBuf) (a := k + 1) (b := n)
    hk (lengthCodeNat (symLcAt pblk litBuf k) + 257); omega

theorem symDtreeFreq_pos_match {pblk : Block} {litBuf k n : Nat} (hk : k < n) (hd : symDistAt pblk litBuf k ≠ 0) :
    0 < symDtreeFreq pblk litBuf n (distCodeOf (symDistAt pblk litBuf k - 1)) := by
  have hstep : 0 < symDtreeFreq pblk litBuf (k + 1) (distCodeOf (symDistAt pblk litBuf k - 1)) := by
    simp [symDtreeFreq, hd, distCodeOf]
  have hle := symDtreeFreq_mono (pblk := pblk) (litBuf := litBuf) (a := k + 1) (b := n)
    hk (distCodeOf (symDistAt pblk litBuf k - 1)); omega

private theorem rs_freq_bump (f w : Nat → Nat) {N c : Nat} (hc : c < N) :
    rs (fun i => (f i + if c = i then 1 else 0) * w i) N = rs (fun i => f i * w i) N + w c := by
  rw [rs_congr (G := fun i => f i * w i + if i = c then w i else 0) (fun i _ => by
    by_cases h : c = i
    · rw [ite_eq_left h, ite_eq_left h.symm, Nat.add_mul, Nat.one_mul]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.add_zero, Nat.add_zero]), rs_add, rs_single, ite_eq_left hc]

/-- Exact identity relating `symPrefixBits + ltreeLen 256` to the frequency-weighted sums
computed by `gen_bitlen` (`opt_len` / `static_len`). -/
theorem symPrefixBits_eq_freq_sum (ltreeLen dtreeLen : Nat → Nat) (pblk : Block) (litBuf : Nat) :
    ∀ n, (∀ k < n, symDistAt pblk litBuf k ≤ 32768) →
      symPrefixBits ltreeLen dtreeLen pblk litBuf n + ltreeLen 256 =
        rs (fun i => symLtreeFreq pblk litBuf n i * (ltreeLen i + if i < 257 then 0 else extraLbitsAt (i - 257))) 286 +
          rs (fun i => symDtreeFreq pblk litBuf n i * (dtreeLen i + extraDbitsAt i)) 30
  | 0, _ => by
    have hl : rs (fun i => symLtreeFreq pblk litBuf 0 i * (ltreeLen i + if i < 257 then 0 else extraLbitsAt (i - 257))) 286 =
        ltreeLen 256 := by
      rw [rs_congr (G := fun i => if i = 256 then ltreeLen i + (if i < 257 then 0 else extraLbitsAt (i - 257)) else 0)
        (fun i _ => by simp only [symLtreeFreq]; split <;> simp), rs_single, ite_eq_left (by decide : 256 < 286)]; simp
    have hd : rs (fun i => symDtreeFreq pblk litBuf 0 i * (dtreeLen i + extraDbitsAt i)) 30 = 0 :=
      rs_eq_zero (fun _ _ => Nat.zero_mul _)
    rw [symPrefixBits_zero, Nat.zero_add, hl, hd, Nat.add_zero]
  | n + 1, hdist => by
    have ih := symPrefixBits_eq_freq_sum ltreeLen dtreeLen pblk litBuf n (fun k hk => hdist k (by omega))
    have hlc_lt := symLcAt_lt_256 pblk litBuf n; have hd_le := hdist n (by omega)
    let wL : Nat → Nat := fun i => ltreeLen i + if i < 257 then 0 else extraLbitsAt (i - 257)
    let wD : Nat → Nat := fun i => dtreeLen i + extraDbitsAt i
    by_cases hd0 : symDistAt pblk litBuf n = 0
    · have hl_step : rs (fun i => symLtreeFreq pblk litBuf (n + 1) i * wL i) 286 =
          rs (fun i => symLtreeFreq pblk litBuf n i * wL i) 286 + ltreeLen (symLcAt pblk litBuf n) := by
        rw [rs_congr (G := fun i => (symLtreeFreq pblk litBuf n i + if symLcAt pblk litBuf n = i then 1 else 0) * wL i)
          (fun i _ => by simp [symLtreeFreq, hd0]), rs_freq_bump _ wL (by omega)]
        simp only [wL, ite_eq_left (by omega : symLcAt pblk litBuf n < 257), Nat.add_zero]
      have hd_step : rs (fun i => symDtreeFreq pblk litBuf (n + 1) i * wD i) 30 =
          rs (fun i => symDtreeFreq pblk litBuf n i * wD i) 30 := rs_congr (fun i _ => by simp [symDtreeFreq, hd0])
      rw [symPrefixBits_succ, show symEmitBits ltreeLen dtreeLen (symDistAt pblk litBuf n) (symLcAt pblk litBuf n) =
        ltreeLen (symLcAt pblk litBuf n) by simp [symEmitBits, hd0]]; dsimp only [wL, wD] at hl_step hd_step
      rw [hl_step, hd_step]; omega
    · have hlc_b := length_table_bounds hlc_lt; have hdc_b := dist_table_bounds (dm1 := symDistAt pblk litBuf n - 1) (by omega)
      have hbeq : (symDistAt pblk litBuf n == 0) = false := beq_false_of_ne hd0
      have hl_step : rs (fun i => symLtreeFreq pblk litBuf (n + 1) i * wL i) 286 =
          rs (fun i => symLtreeFreq pblk litBuf n i * wL i) 286 +
            (ltreeLen (lengthCodeNat (symLcAt pblk litBuf n) + 257) + extraLbitsAt (lengthCodeNat (symLcAt pblk litBuf n))) := by
        rw [rs_congr (G := fun i => (symLtreeFreq pblk litBuf n i +
              if lengthCodeNat (symLcAt pblk litBuf n) + 257 = i then 1 else 0) * wL i)
            (fun i _ => by dsimp only [symLtreeFreq]; rw [hbeq]; rfl), rs_freq_bump _ wL (by have := hlc_b.1; omega)]
        simp only [wL, ite_eq_right (by omega : ¬ lengthCodeNat (symLcAt pblk litBuf n) + 257 < 257), Nat.add_sub_cancel]
      have hd_step : rs (fun i => symDtreeFreq pblk litBuf (n + 1) i * wD i) 30 =
          rs (fun i => symDtreeFreq pblk litBuf n i * wD i) 30 + wD (distCodeOf (symDistAt pblk litBuf n - 1)) := by
        rw [rs_congr (G := fun i => (symDtreeFreq pblk litBuf n i +
              if distCodeOf (symDistAt pblk litBuf n - 1) = i then 1 else 0) * wD i)
            (fun i _ => by dsimp only [symDtreeFreq]; rw [ite_eq_left hd0]; rfl), rs_freq_bump _ wD hdc_b.2.1]
      rw [symPrefixBits_succ, show symEmitBits ltreeLen dtreeLen (symDistAt pblk litBuf n) (symLcAt pblk litBuf n) =
        ltreeLen (lengthCodeNat (symLcAt pblk litBuf n) + 257) + extraLbitsAt (lengthCodeNat (symLcAt pblk litBuf n)) +
          dtreeLen (distCodeOf (symDistAt pblk litBuf n - 1)) + extraDbitsAt (distCodeOf (symDistAt pblk litBuf n - 1))
        by simp [symEmitBits, hd0]]; dsimp only [wL, wD] at hl_step hd_step; rw [hl_step, hd_step]; omega

/-! ## 2. Bit-Stream Arithmetic, Global RO Tables, `TreeTableOk`, & VC Combinators -/

abbrev bvu8 (n : Nat) : BV8 := BitVec.ofNat IntKind.u8.bits n
abbrev bvu16 (n : Nat) : BV16 := BitVec.ofNat IntKind.u16.bits n
abbrev bvi32 (z : Int) : BV32 := BitVec.ofInt IntKind.i32.bits z
abbrev bvu32 (n : Nat) : BVU32 := BitVec.ofNat IntKind.u32.bits n

private theorem bvu8_tn {n : Nat} (hn : n < 256) : (bvu8 n).toNat = n := by
  simp only [bvu8, IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
private theorem bvu16_tn {n : Nat} (hn : n < 65536) : (bvu16 n).toNat = n := by
  simp only [bvu16, IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
private theorem bvu32_tn {n : Nat} (hn : n < 2 ^ 32) : (bvu32 n).toNat = n := by
  simp only [bvu32, IntKind.bits, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
private theorem bvu32_ofInt_nat (n : Nat) : BitVec.ofInt IntKind.u32.bits (n : Int) = bvu32 n :=
  BitVec.ofInt_natCast IntKind.u32.bits n
private theorem bvu32_add (a b : Nat) : bvu32 a + bvu32 b = bvu32 (a + b) := by
  dsimp only [bvu32, IntKind.bits]; exact (BitVec.ofNat_add a b).symm
private theorem bvu32_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) : bvu32 a - bvu32 b = bvu32 (a - b) := by
  change BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b); bv_omega

private theorem bv_u32_valIntNum_id (x : BVU32) : BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) = x := by
  unfold valIntNum; simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  dsimp only [BVU32, IntKind.bits] at x ⊢; rw [BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt x.isLt))

theorem send_bits_step_inv {pend bv L pbsz : Nat} (hbv : bv ≤ 16) (hL1 : 1 ≤ L) (hL15 : L ≤ 15) :
    let pend' := if 16 - L < bv then pend + 2 else pend
    let bv' := if 16 - L < bv then bv + L - 16 else bv + L
    1 ≤ bv' ∧ bv' ≤ 16 ∧ 8 * pend' + bv' = 8 * pend + bv + L ∧
      (8 * pend + bv + L ≤ 8 * pbsz → 16 - L < bv → pend + 2 ≤ pbsz) := by
  dsimp only; split <;> refine ⟨by omega, by omega, by omega, fun _ _ => by omega⟩

def ROGlobalArr (tags : TypeEnv) (gEnv : Env) (m : Mem) (nm : String)
    (elTy rdTy : CTy) (elemSz N : Nat) (valAt : Nat → Val) : Prop :=
  ∃ b blk, gEnv.lookup nm = some (b, elTy.array (some N)) ∧
    m.blocks b = some blk ∧ blk.perm = .ro ∧ blk.size = elemSz * N ∧
    ∀ i < N, Sem.readVal tags m b (Int64.ofNat (elemSz * i)) rdTy = some (valAt i)

theorem ROGlobalArr.of_ro_eq {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {nm : String}
    {elTy rdTy : CTy} {elemSz N : Nat} {valAt : Nat → Val}
    (ha : ROGlobalArr tags gEnv m1 nm elTy rdTy elemSz N valAt)
    (heq : ∀ b blk, m1.blocks b = some blk → blk.perm = .ro → m2.blocks b = m1.blocks b) :
    ROGlobalArr tags gEnv m2 nm elTy rdTy elemSz N valAt := by
  rcases ha with ⟨b, blk, hlu, hmb, hro, hsz, hrd⟩; have hb := heq b blk hmb hro
  exact ⟨b, blk, hlu, hb.trans hmb, hro, hsz, fun i hi => (readVal_eq_of_blocks_eq tags hb _ _).trans (hrd i hi)⟩

/-- Bundled RO global table witness for all 6 lookup arrays accessed by `compress_block`. -/
structure CompressTablesOk (prog : Prog) (gEnv : Env) (m : Mem) : Prop where
  lcOk : ROGlobalArr prog.tags gEnv m "_length_code" (CTy.const_ (.typedef "uch" (.int .u8))) (.int .u8) 1 256
    (fun i => .int .u8 (bvu8 (lengthCodeNat i)))
  dcOk : ROGlobalArr prog.tags gEnv m "_dist_code" (CTy.const_ (.typedef "uch" (.int .u8))) (.int .u8) 1 512
    (fun i => .int .u8 (bvu8 (Zlib.Tables.treesH_vals__dist_code[i]!).toNat))
  elOk : ROGlobalArr prog.tags gEnv m "extra_lbits" (CTy.const_ (.int .i32)) (.int .i32) 4 29
    (fun i => .int .i32 (bvi32 (extraLbitsAt i : Int)))
  edOk : ROGlobalArr prog.tags gEnv m "extra_dbits" (CTy.const_ (.int .i32)) (.int .i32) 4 30
    (fun i => .int .i32 (bvi32 (extraDbitsAt i : Int)))
  blOk : ROGlobalArr prog.tags gEnv m "base_length" (CTy.const_ (.int .i32)) (.int .i32) 4 29
    (fun i => .int .i32 (bvi32 (baseLengthAt i : Int)))
  bdOk : ROGlobalArr prog.tags gEnv m "base_dist" (CTy.const_ (.int .i32)) (.int .i32) 4 30
    (fun i => .int .i32 (bvi32 (baseDistAt i : Int)))

private theorem ro_nonneg_lc : (List.range 256).all (fun i => decide (0 ≤ Zlib.Tables.treesH_vals__length_code[i]!)) = true := by decide
private theorem ro_nonneg_dc : (List.range 512).all (fun i => decide (0 ≤ Zlib.Tables.treesH_vals__dist_code[i]!)) = true := by decide
private theorem ro_nonneg_el : (List.range 29).all (fun i => decide (0 ≤ Zlib.Trees.treesTU_vals_extra_lbits[i]!)) = true := by decide
private theorem ro_nonneg_ed : (List.range 30).all (fun i => decide (0 ≤ Zlib.Trees.treesTU_vals_extra_dbits[i]!)) = true := by decide
private theorem ro_nonneg_bl : (List.range 29).all (fun i => decide (0 ≤ Zlib.Tables.treesH_vals_base_length[i]!)) = true := by decide
private theorem ro_nonneg_bd : (List.range 30).all (fun i => decide (0 ≤ Zlib.Tables.treesH_vals_base_dist[i]!)) = true := by decide

private theorem roArr_u8_of_init {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {nm : String} {N : Nat} {zAt : Nat → Int} {fNat : Nat → Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hnn : (List.range N).all (fun i => decide (0 ≤ zAt i)) = true) (hf : ∀ i, fNat i = (zAt i).toNat)
    (hp : ∃ b blk, gEnv.lookup nm = some (b, (CTy.const_ (.typedef "uch" (.int .u8))).array (some N)) ∧
      m0.blocks b = some blk ∧ blk.perm = .ro ∧ blk.size = 1 * N ∧ ∀ i < N, ∃ bv : BitVec 8,
        Sem.readVal prog.tags m0 b (Int64.ofNat i) (.int .u8) = some (.int .u8 bv) ∧ bv = BitVec.ofInt 8 (zAt i)) :
    ROGlobalArr prog.tags gEnv m nm (CTy.const_ (.typedef "uch" (.int .u8))) (.int .u8) 1 N (fun i => .int .u8 (bvu8 (fNat i))) := by
  obtain ⟨b, blk, hlu, hb0, hro, hsz, hrd⟩ := hp; have hbm := libGlobals_ro_block_eq h hlib hb0 hro
  refine ⟨b, blk, hlu, hbm, hro, hsz, fun i hi => ?_⟩; obtain ⟨bv, hrv, hbv⟩ := hrd i hi
  have hi_nn := of_decide_eq_true (List.all_eq_true.mp hnn i (List.mem_range.mpr hi))
  dsimp only; rw [Nat.one_mul, readVal_eq_of_blocks_eq prog.tags (hbm.trans hb0.symm) _ _]
  have heq : (bv : BV8) = bvu8 (fNat i) := by
    dsimp only [BV8, bvu8, IntKind.bits]; rw [hbv, hf i, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hi_nn]
  rw [← heq]; exact hrv

private theorem roArr_i32_of_init {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {nm : String} {N : Nat} {zAt : Nat → Int} {fNat : Nat → Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hnn : (List.range N).all (fun i => decide (0 ≤ zAt i)) = true) (hf : ∀ i, fNat i = (zAt i).toNat)
    (hp : ∃ b blk, gEnv.lookup nm = some (b, (CTy.const_ (.int .i32)).array (some N)) ∧
      m0.blocks b = some blk ∧ blk.perm = .ro ∧ blk.size = 4 * N ∧ ∀ i < N, ∃ bv : BitVec 32,
        Sem.readVal prog.tags m0 b (Int64.ofNat (4 * i)) (.int .i32) = some (.int .i32 bv) ∧ bv = BitVec.ofInt 32 (zAt i)) :
    ROGlobalArr prog.tags gEnv m nm (CTy.const_ (.int .i32)) (.int .i32) 4 N (fun i => .int .i32 (bvi32 (fNat i : Int))) := by
  obtain ⟨b, blk, hlu, hb0, hro, hsz, hrd⟩ := hp; have hbm := libGlobals_ro_block_eq h hlib hb0 hro
  refine ⟨b, blk, hlu, hbm, hro, hsz, fun i hi => ?_⟩; obtain ⟨bv, hrv, hbv⟩ := hrd i hi
  have hi_nn := of_decide_eq_true (List.all_eq_true.mp hnn i (List.mem_range.mpr hi))
  dsimp only; rw [readVal_eq_of_blocks_eq prog.tags (hbm.trans hb0.symm) _ _]
  have heq : (bv : BV32) = bvi32 (fNat i : Int) := by
    dsimp only [BV32, bvi32, IntKind.bits]; rw [hbv, hf i, Int.toNat_of_nonneg hi_nn]
  rw [← heq]; exact hrv

theorem compressTablesOk_of_libGlobalsOk {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os) :
    CompressTablesOk prog gEnv m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, blk, hlu, hb0, hro, _, hsz, _, _, hrd⟩ := h._length_code_prop
    exact roArr_u8_of_init h hlib ro_nonneg_lc (fun _ => rfl)
      ⟨b, blk, hlu, hb0, hro, hsz, fun i hi => by obtain ⟨bv, hr, he, _⟩ := hrd i hi; exact ⟨bv, hr, he⟩⟩
  · obtain ⟨b, blk, hlu, hb0, hro, _, hsz, _, _, hrd⟩ := h._dist_code_prop
    exact roArr_u8_of_init h hlib ro_nonneg_dc (fun _ => rfl)
      ⟨b, blk, hlu, hb0, hro, hsz, fun i hi => by obtain ⟨bv, hr, he, _⟩ := hrd i hi; exact ⟨bv, hr, he⟩⟩
  · obtain ⟨b, blk, hlu, hb0, hro, _, hsz, _, _, hrd⟩ := h.extra_lbits_prop
    exact roArr_i32_of_init h hlib ro_nonneg_el (fun _ => rfl)
      ⟨b, blk, hlu, hb0, hro, hsz, fun i hi => by obtain ⟨bv, hr, he, _⟩ := hrd i hi; exact ⟨bv, hr, he⟩⟩
  · obtain ⟨b, blk, hlu, hb0, hro, _, hsz, _, _, hrd⟩ := h.extra_dbits_prop
    exact roArr_i32_of_init h hlib ro_nonneg_ed (fun _ => rfl)
      ⟨b, blk, hlu, hb0, hro, hsz, fun i hi => by obtain ⟨bv, hr, he, _⟩ := hrd i hi; exact ⟨bv, hr, he⟩⟩
  · obtain ⟨b, blk, hlu, hb0, hro, _, hsz, _, _, hrd⟩ := h.base_length_prop
    exact roArr_i32_of_init h hlib ro_nonneg_bl (fun _ => rfl)
      ⟨b, blk, hlu, hb0, hro, hsz, fun i hi => by obtain ⟨bv, hr, he, _⟩ := hrd i hi; exact ⟨bv, hr, he⟩⟩
  · obtain ⟨b, blk, hlu, hb0, hro, _, hsz, _, _, hrd⟩ := h.base_dist_prop
    exact roArr_i32_of_init h hlib ro_nonneg_bd (fun _ => rfl)
      ⟨b, blk, hlu, hb0, hro, hsz, fun i hi => by obtain ⟨bv, hr, he, _⟩ := hrd i hi; exact ⟨bv, hr, he⟩⟩

theorem CompressTablesOk.transfer {prog : Prog} {gEnv : Env} {mInit mCur : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {bv : Nat}
    {writtenSt : List String} {sblk0 pblk0 : Block}
    (htbls : CompressTablesOk prog gEnv mInit)
    (hs0 : mInit.blocks stBid = some sblk0) (hsrw : sblk0.perm = .rw)
    (hp0 : mInit.blocks pbufBid = some pblk0) (hprw : pblk0.perm = .rw)
    (sh : BitStreamHeap prog.tags mInit osInit mCur os stBid pbufBid pbsz pend0 pend biBuf bv writtenSt) :
    CompressTablesOk prog gEnv mCur := by
  have hro_eq : ∀ b blk, mInit.blocks b = some blk → blk.perm = .ro → mCur.blocks b = mInit.blocks b := by
    intro b blk hb hro
    have hne1 : b ≠ stBid := fun he => by subst b; rw [hs0] at hb; cases hb; rw [hsrw] at hro; cases hro
    have hne2 : b ≠ pbufBid := fun he => by subst b; rw [hp0] at hb; cases hb; rw [hprw] at hro; cases hro
    exact sh.eff_blocks_both.2.2.1 b (by simp [hb]) (touchesBlock_nil b)
      (fun h => by rcases h with h1 | h2; exact hne1 h1; exact hne2 h2) id
  exact ⟨htbls.lcOk.of_ro_eq hro_eq, htbls.dcOk.of_ro_eq hro_eq, htbls.elOk.of_ro_eq hro_eq,
    htbls.edOk.of_ro_eq hro_eq, htbls.blOk.of_ro_eq hro_eq, htbls.bdOk.of_ro_eq hro_eq⟩

private theorem hw_bs_compress :
    ∀ nm ∈ (["bi_buf", "bi_valid", "pending"] : List String),
      nm ∈ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) := by
  intro nm hnm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm ⊢
  rcases hnm with rfl | rfl | rfl <;> simp

/-- Readable `ct_data` Huffman table (`static_*tree` or `s->dyn_*tree`) disjoint from bit-stream writes. -/
def TreeTableOk (tags : TypeEnv) (m : Mem) (stBid pbufBid tBid : BlockId)
    (tOff N : Nat) (active : Nat → Prop) (treeLen : Nat → Nat) : Prop :=
  tBid ≠ pbufBid ∧ (tBid = stBid → 48 ≤ tOff ∧ tOff + 4 * N ≤ 5936) ∧
  (∃ tblk, m.blocks tBid = some tblk ∧ tOff + 4 * N ≤ tblk.size ∧ tOff + 4 * N < 2 ^ 63) ∧
  ∀ i < N, active i → 1 ≤ treeLen i ∧ treeLen i ≤ 15 ∧
    ∃ fc : BV16, fc.toNat < 2 ^ 15 ∧
      Sem.readVal tags m tBid (Int64.ofNat (tOff + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
      Sem.readVal tags m tBid (Int64.ofNat (tOff + 4 * i + 2)) (.int .u16) = some (.int .u16 (bvu16 (treeLen i)))

theorem TreeTableOk.of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {stBid pbufBid tBid : BlockId}
    {tOff N : Nat} {active : Nat → Prop} {treeLen : Nat → Nat}
    (ht : TreeTableOk tags m1 stBid pbufBid tBid tOff N active treeLen) (heq : m2.blocks tBid = m1.blocks tBid) :
    TreeTableOk tags m2 stBid pbufBid tBid tOff N active treeLen := by
  rcases ht with ⟨hne_pb, hst_r, ⟨tblk, htb, htsz, htlim⟩, hent⟩
  refine ⟨hne_pb, hst_r, ⟨tblk, heq.trans htb, htsz, htlim⟩, fun i hi ha => ?_⟩
  obtain ⟨hl1, hl15, fc, hfc_lt, hfc_r, hdl_r⟩ := hent i hi ha
  exact ⟨hl1, hl15, fc, hfc_lt, (readVal_eq_of_blocks_eq tags heq _ _).trans hfc_r,
    (readVal_eq_of_blocks_eq tags heq _ _).trans hdl_r⟩

theorem TreeTableOk.transfer {tags : TypeEnv} {mInit mCur : Mem} {osInit os : OSState}
    {stBid pbufBid tBid : BlockId} {pbsz pend0 pend tOff N : Nat}
    {biBuf : BV16} {bv : Nat} {active : Nat → Prop} {treeLen : Nat → Nat} {sblk0 : Block}
    (ht : TreeTableOk tags mInit stBid pbufBid tBid tOff N active treeLen) (hs0 : mInit.blocks stBid = some sblk0)
    (sh : BitStreamHeap tags mInit osInit mCur os stBid pbufBid pbsz pend0 pend biBuf bv ["bi_buf", "bi_valid", "pending"]) :
    TreeTableOk tags mCur stBid pbufBid tBid tOff N active treeLen := by
  by_cases hteq : tBid = stBid
  · subst tBid; rcases ht with ⟨hne_pb, hst_range, ⟨tblk0, htb0, htsz0, htlim⟩, hent⟩
    obtain ⟨hlo, hhi⟩ := hst_range rfl; rw [hs0, Option.some.injEq] at htb0; subst tblk0
    obtain ⟨sblk1, hs1, hsz1, _, _, _, _⟩ := sh.stBlk_meta hs0
    have hrd_eq : ∀ off, 48 ≤ off → off + 2 ≤ 5936 →
        Sem.readVal tags mCur stBid (Int64.ofNat off) (.int .u16) = Sem.readVal tags mInit stBid (Int64.ofNat off) (.int .u16) := by
      intro off ho1 ho2; refine sh.readVal_st_unchanged_range hs0 (fun j hj => ?_)
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
      rw [TreesBuild.int64_ofNat_toInt off (by omega), Int.toNat_natCast]
      exact outsideStFields_of_bitStream hw_bs_compress (by omega) (by omega)
    refine ⟨hne_pb, hst_range, ⟨sblk1, hs1, hsz1 ▸ htsz0, htlim⟩, fun i hi ha => ?_⟩
    obtain ⟨hl1, hl15, fc, hfc_lt, hfc_r, hdl_r⟩ := hent i hi ha
    exact ⟨hl1, hl15, fc, hfc_lt, (hrd_eq (tOff + 4 * i) (by omega) (by omega)).trans hfc_r,
      (hrd_eq (tOff + 4 * i + 2) (by omega) (by omega)).trans hdl_r⟩
  · rcases ht with ⟨hne_pb, hst_r, ⟨tblk0, htb0, htsz0, htlim⟩, hent⟩
    exact TreeTableOk.of_blocks_eq ⟨hne_pb, hst_r, ⟨tblk0, htb0, htsz0, htlim⟩, hent⟩
      (sh.eff_blocks_both.2.2.1 tBid (by simp [htb0]) (touchesBlock_nil tBid)
        (fun h => by rcases h with h1 | h2; exact hteq h1; exact hne_pb h2) id)

theorem _root_.Zlib.Proof.TreesCore.BitStreamHeap.pbuf_post_facts
    {tags : TypeEnv} {mInit mCur : Mem} {osInit os : OSState} {stBid pbufBid : BlockId}
    {pbsz pend0 pend : Nat} {biBuf : BV16} {bv : Nat} {writtenSt : List String} {pblk0 : Block}
    (sh : BitStreamHeap tags mInit osInit mCur os stBid pbufBid pbsz pend0 pend biBuf bv writtenSt)
    (hp0 : mInit.blocks pbufBid = some pblk0) :
    ∃ pblkCur, mCur.blocks pbufBid = some pblkCur ∧ BlockMetaEq pblk0 pblkCur ∧ pbsz ≤ pblkCur.size ∧
      (∀ i, pend0 ≤ i → i < pend → ∃ u : UInt8, pblkCur.bytes i = .byte u) ∧
      (∀ off, ¬ (pend0 ≤ off ∧ off < pend) → pblkCur.bytes off = pblk0.bytes off) := by
  rcases sh.pbufBlk with ⟨pblkCur, hpCur, _, hpsz, hcon⟩
  by_cases hpeq : pend0 = pend
  · have he := sh.eff; simp only [hpeq, ↓reduceIte] at he
    have hbeq : mCur.blocks pbufBid = mInit.blocks pbufBid :=
      he.2.2.1 pbufBid (by simp [hp0])
        (fun ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact sh.hne hrb) id id
    rw [hpCur, hp0, Option.some.injEq] at hbeq; subst pblkCur
    exact ⟨pblk0, hpCur, BlockMetaEq.refl pblk0, hpsz, hcon, fun _ _ => rfl⟩
  · have he := sh.eff; simp only [hpeq, ↓reduceIte] at he
    obtain ⟨pb', hpb', hmeta, hout⟩ := he.2.2.2.1 pbufBid pblk0 hp0
      (Or.inl ⟨(pbufBid, pend0, pend), .tail _ (.head _), rfl⟩) id
    rw [hpCur, Option.some.injEq] at hpb'; subst pb'
    refine ⟨pblkCur, hpCur, hmeta, hpsz, hcon, fun off hnot => hout id off ?_⟩
    rintro ⟨r, hr, hrb, h1, h2⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact sh.hne hrb
    · exact hnot ⟨h1, h2⟩

theorem vcD_reg_assign {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {x : String} {rhs : CExpr} {oldV cv : Val} {lty : CTy}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (oldV, lty)) (hnc : lty.isConst = false) (htyp : ValScalarTyped lty cv)
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv _ s1 mv1 mh1 =>
      s1.stack = s.stack ∧ s1.mem = s.mem ∧ s1.os = s.os ∧ x ∉ mv1 ∧ mh1 = [] ∧ s1.regs.lookup x = some (oldV, lty) ∧
      (vcCast s.mem lty rv fun c _ => c = cv) ∧ K { s1 with regs := s1.regs.set x cv lty } (x :: mv1) []) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.var x) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩; rw [vcExprDiscard_assign_var_mk, hl, vcDiscardAssignVarCont_some]
  refine vcExprR_mono ?_ hrhs
  rintro rv _ ⟨r1, stk1, m1, os1⟩ mv1 mh1 ⟨hstk, hmem, hos, hx_nmv, rfl, hl1, hcast, hk⟩
  dsimp only at hstk hmem hos hl1; subst stk1 m1 os1
  refine ⟨hx_nmv, hnc, ?_⟩; rw [hl1, vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]; unfold vcCast at hcast ⊢
  cases hp : vcPureCast? lty rv with
  | some c =>
    rw [hp] at hcast; subst hcast; refine ⟨htyp, ?_⟩
    cases c <;> simp only [vcBindVal] <;> first | (intro _ he; subst he; exact hk) | exact hk
  | none =>
    rw [hp] at hcast; cases hc : Sem.castVal m lty rv with
    | none => rw [hc] at hcast; exact False.elim hcast
    | some c =>
      rw [hc] at hcast; subst hcast; refine ⟨htyp, ?_⟩
      cases c <;> simp only [vcBindVal] <;> first | (intro _ he; subst he; exact hk) | exact hk

theorem vcD_reg_addSub_u32 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {x : String} {op : AssignOp} {rhs : CExpr} {a b res : BVU32}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hop : (op = .addEq ∧ res = a + b) ∨ (op = .subEq ∧ res = a - b))
    (hl : s.regs.lookup x = some (.int .u32 a, .int .u32))
    (hrhs : vcExprR prog cfg contracts baseEnv s [] [] rhs fun rv rty s1 mv1 mh1 =>
      s1.stack = s.stack ∧ s1.mem = s.mem ∧ s1.os = s.os ∧ x ∉ mv1 ∧ mh1 = [] ∧
      s1.regs.lookup x = some (.int .u32 a, .int .u32) ∧ rty.intKind?.isSome = true ∧
      ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧ IntKind.usualArith .u32 ik = .u32 ∧
        BitVec.ofInt IntKind.u32.bits (valIntNum ik bv) = b ∧
        K { s1 with regs := s1.regs.set x (.int .u32 res) (.int .u32) } (x :: mv1) []) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign op (.var x) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩; rw [vcExprDiscard_assign_var_mk, hl, vcDiscardAssignVarCont_some]
  refine vcExprR_mono ?_ hrhs
  rintro rv rty ⟨r1, stk1, m1, os1⟩ mv1 mh1 ⟨hstk, hmem, hos, hx_nmv, rfl, hl1, hrty, ik, bv, rfl, hua, hvb, hk⟩
  dsimp only at hstk hmem hos hl1; subst stk1 m1 os1
  obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp hrty
  refine ⟨hx_nmv, rfl, ?_⟩; rw [hl1, vcDiscardAssignStepCont_some]; refine ⟨rfl, ?_⟩
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (dsimp only [Sem.assignOpToBin?]; refine ⟨Val.noConfusion, ?_⟩
     unfold vcBinary; rw [show (CTy.int .u32).intKind? = some .u32 from rfl, hk2]
     unfold vcIntBinOp; dsimp only; rw [hua]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
     rw [bv_u32_valIntNum_id a, hvb]
     refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ he => ?_⟩; subst he; rw [bv_u32_valIntNum_id]; exact hk)

theorem vcR_var_incDec_u32 {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {op : IncDecOp} {x : String} {a a' : Nat}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hl : s.regs.lookup x = some (.int .u32 (bvu32 a), .int .u32))
    (hx_nmv : x ∉ mv) (ha_lt : a < 2 ^ 32) (ha'_lt : a' < 2 ^ 32)
    (ha' : (op = .postInc ∧ a' = a + 1) ∨ (op = .postDec ∧ a = a' + 1))
    (hk : K (.int .u32 (bvu32 a)) (.int .u32)
      { s with regs := s.regs.set x (.int .u32 (bvu32 a')) (.int .u32) } (x :: mv) mh) :
    vcExprR prog cfg contracts baseEnv s mv mh (.incDec op (.var x)) K := by
  rcases s with ⟨r, stk, m, os⟩; let _ := ha_lt; let _ := ha'_lt
  rw [vcExprR_incDec_var_mk, hl, vcIncDecVarCont_some]; refine ⟨hx_nmv, Val.noConfusion, rfl, ?_⟩
  rcases ha' with ⟨rfl, rfl⟩ | ⟨rfl, hdec⟩
  · unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
    have h1 : BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1)) = bvu32 1 := rfl
    rw [bv_u32_valIntNum_id (bvu32 a), h1, bvu32_add]
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ he => ?_⟩; subst he; rw [bv_u32_valIntNum_id]; exact hk
  · unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.usualArith .u32 .i32 = .u32 from rfl]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
    have hsub : bvu32 a + BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (-1))) = bvu32 a' := by
      change BitVec.ofNat 32 a + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 a'; rw [hdec]; bv_omega
    rw [bv_u32_valIntNum_id (bvu32 a), hsub]
    refine vcCast_int_pure rfl ⟨⟨_, rfl⟩, fun _ he => ?_⟩; subst he; rw [bv_u32_valIntNum_id]; exact hk

theorem vcBin_u32_cmp {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy}
    {a b : Nat} {K : Val → CTy → Prop}
    (hop : op = .eq ∨ op = .ne ∨ op = .lt) (ht1 : t1.intKind?.isSome = true) (ht2 : t2.intKind?.isSome = true)
    (hua : IntKind.usualArith k1 k2 = .u32) (ha_lt : a < 2 ^ 32) (hb_lt : b < 2 ^ 32)
    (ha : BitVec.ofInt IntKind.u32.bits (valIntNum k1 bv1) = bvu32 a)
    (hb : BitVec.ofInt IntKind.u32.bits (valIntNum k2 bv2) = bvu32 b)
    (hk : K (.int .i32 (if Sem.cmpOrd op (a : Int) (b : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m op (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  obtain ⟨k1', hk1'⟩ := Option.isSome_iff_exists.mp ht1; obtain ⟨k2', hk2'⟩ := Option.isSome_iff_exists.mp ht2
  have ha_n := bvu32_tn ha_lt; have hb_n := bvu32_tn hb_lt
  unfold vcBinary; rw [hk1', hk2']; unfold vcIntBinOp
  rcases hop with rfl | rfl | rfl <;>
    (dsimp only; rw [hua, ha, hb]; unfold valIntNum
     simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, ha_n, hb_n]
     exact ⟨trivial, hk⟩)

theorem vcBin_u32_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {k1 k2 : IntKind} {bv1 : BitVec k1.bits} {bv2 : BitVec k2.bits} {t1 t2 : CTy} {a b : Nat} {K : Val → CTy → Prop}
    (ht1 : t1.intKind?.isSome = true) (ht2 : t2.intKind?.isSome = true) (hua : IntKind.usualArith k1 k2 = .u32)
    (ha : BitVec.ofInt IntKind.u32.bits (valIntNum k1 bv1) = bvu32 a)
    (hb : BitVec.ofInt IntKind.u32.bits (valIntNum k2 bv2) = bvu32 b)
    (hk : K (.int .u32 (bvu32 (a + b))) (.int .u32)) :
    vcBinary cfg tags m .add (.int k1 bv1) t1 (.int k2 bv2) t2 K := by
  obtain ⟨k1', hk1'⟩ := Option.isSome_iff_exists.mp ht1; obtain ⟨k2', hk2'⟩ := Option.isSome_iff_exists.mp ht2
  unfold vcBinary; rw [hk1', hk2']; unfold vcIntBinOp
  dsimp only; rw [hua]; refine ⟨fun hc => Bool.noConfusion hc, ?_⟩; rw [ha, hb, bvu32_add]; exact hk

private abbrev sendBitsAnn (valExpr lenExpr : CExpr) : AnnStmt :=
  .block [.decl ⟨"len", .int .i32, false, some (.expr lenExpr)⟩,
    .ifStmt (.binary .gt (.arrow (.var "s") "bi_valid")
        (.binary .sub (.cast (.int .i32) (.lit 16 .i32 .none .dec none)) (.var "len")))
      (.block [.decl ⟨"val", .int .i32, false, some (.expr (.cast (.int .i32) valExpr))⟩,
        .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
          (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.var "val")) (.arrow (.var "s") "bi_valid"))),
        .block [
          .block [.expr (.assign .eq (.index (.arrow (.var "s") "pending_buf") (.incDec .postInc (.arrow (.var "s") "pending")))
            (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (.paren (.paren (.cast (.typedef "uch" (.int .u8))
              (.paren (.binary .bitAnd (.paren (.arrow (.var "s") "bi_buf")) (.lit 255 .i32 .none .hex none))))))))],
          .block [.expr (.assign .eq (.index (.arrow (.var "s") "pending_buf") (.incDec .postInc (.arrow (.var "s") "pending")))
            (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (.paren (.paren (.cast (.typedef "uch" (.int .u8))
              (.paren (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.paren (.arrow (.var "s") "bi_buf")))
                (.lit 8 .i32 .none .dec none))))))))]],
        .expr (.assign .eq (.arrow (.var "s") "bi_buf")
          (.binary .shr (.cast (.typedef "ush" (.int .u16)) (.var "val"))
            (.paren (.binary .sub (.lit 16 .i32 .none .dec none) (.arrow (.var "s") "bi_valid"))))),
        .expr (.assign .addEq (.arrow (.var "s") "bi_valid") (.binary .sub (.var "len") (.lit 16 .i32 .none .dec none)))])
      (some (.block [
        .expr (.assign .orEq (.arrow (.var "s") "bi_buf")
          (.binary .shl (.cast (.typedef "ush" (.int .u16)) (.paren valExpr)) (.arrow (.var "s") "bi_valid"))),
        .expr (.assign .addEq (.arrow (.var "s") "bi_valid") (.var "len"))]))]

private abbrev sendCodeAnn (cExpr : CExpr) (treeVar : String) : AnnStmt :=
  sendBitsAnn (.member (.member (.index (.var treeVar) cExpr) "fc") "code")
    (.member (.member (.index (.var treeVar) cExpr) "dl") "len")

theorem vc_send_bits_tracked {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {biValid : Nat}
    {valExpr lenExpr : CExpr} {lenVal : Nat}
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid ["bi_buf", "bi_valid", "pending"])
    (hsVar : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hstk : s.stack = []) (hlen1 : 1 ≤ lenVal) (hlen15 : lenVal ≤ 15) (hbits_cap : 8 * pend + biValid + lenVal ≤ 8 * pbsz)
    (hlen : vcExprR prog cfg contracts baseEnv s [] [] lenExpr fun rv _ s2 _ _ =>
      s2 = s ∧ ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧ (if ik.signed then bv.toInt else (bv.toNat : Int)) = (lenVal : Int))
    (hval : vcExprR prog cfg contracts baseEnv
      { s with regs := ("len", .int .i32 (bvi32 (lenVal : Int)), .int .i32) :: s.regs } [] [] valExpr fun rv _ s2 mv2 mh2 =>
        s2 = { s with regs := ("len", .int .i32 (bvi32 (lenVal : Int)), .int .i32) :: s.regs } ∧ mv2 = [] ∧ mh2 = [] ∧
        ∃ (ik : IntKind) (bv : BitVec ik.bits), rv = .int ik bv ∧
          (BitVec.ofInt IntKind.u16.bits (if ik.signed then bv.toInt else (bv.toNat : Int))).toNat < 2 ^ 15)
    (hk : ∀ (m' : Mem) (pend' bv' : Nat) (biBuf' : BV16),
      1 ≤ bv' → bv' ≤ 16 → 8 * pend' + bv' = 8 * pend + biValid + lenVal →
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend' biBuf' bv' ["bi_buf", "bi_valid", "pending"] →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s (sendBitsAnn valExpr lenExpr) := by
  have hinv := send_bits_step_inv (pend := pend) (pbsz := pbsz) sh.bvLe hlen1 hlen15; dsimp only at hinv
  refine sh.vc_send_bits hsVar (by decide) (by decide) (by rw [hstk]; rfl) (by rw [hstk]; rfl)
    hlen1 hlen15 (hinv.2.2.2 hbits_cap) hlen hval (fun m' biBuf' sh' => ?_)
  exact hk m' _ _ biBuf' hinv.1 hinv.2.1 hinv.2.2.1 (sh'.widen_written (w2 := ["bi_buf", "bi_valid", "pending"])
    (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))

theorem vc_send_code_tracked {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {mInit : Mem} {osInit : OSState}
    {stBid pbufBid tBid : BlockId} {pbsz pend0 pend tOff N idx : Nat}
    {biBuf : BV16} {biValid : Nat} {active : Nat → Prop} {treeLen : Nat → Nat} {treeVar : String} {cExpr : CExpr}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (sh : BitStreamHeap prog.tags mInit osInit s.mem s.os stBid pbufBid pbsz pend0 pend biBuf biValid ["bi_buf", "bi_valid", "pending"])
    (htreeOk : TreeTableOk prog.tags s.mem stBid pbufBid tBid tOff N active treeLen)
    (hsVar : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (htVar : s.regs.lookup treeVar = some (.ptr tBid (Int64.ofNat tOff), .ptr ctDataConstTy))
    (htne_len : treeVar ≠ "len") (hstk : s.stack = []) (hidx_lt : idx < N) (hact : active idx)
    (hbits_cap : 8 * pend + biValid + treeLen idx ≤ 8 * pbsz)
    (hcExpr : ∀ r' : RegEnv, (∀ x, x ≠ "len" → r'.lookup x = s.regs.lookup x) →
      vcExprR prog cfg contracts baseEnv { s with regs := r' } [] [] cExpr fun iv _ s2 mv2 mh2 =>
        s2 = { s with regs := r' } ∧ mv2 = [] ∧ mh2 = [] ∧
        ∃ (ik : IntKind) (ibv : BitVec ik.bits), iv = .int ik ibv ∧ (if ik.signed then ibv.toInt else (ibv.toNat : Int)) = (idx : Int))
    (hk : ∀ (m' : Mem) (pend' bv' : Nat) (biBuf' : BV16),
      1 ≤ bv' → bv' ≤ 16 → 8 * pend' + bv' = 8 * pend + biValid + treeLen idx →
      BitStreamHeap prog.tags mInit osInit m' s.os stBid pbufBid pbsz pend0 pend' biBuf' bv' ["bi_buf", "bi_valid", "pending"] →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s (sendCodeAnn cExpr treeVar) := by
  rcases htreeOk with ⟨_, _, ⟨tblk, htb, htsz, htlim⟩, hent⟩
  obtain ⟨hl1, hl15, fc, hfc_lt, hfc_r, hdl_r⟩ := hent idx hidx_lt hact
  have hsz_ct : sizeofTy prog.tags ctDataConstTy = 4 := by rw [htags, ← C99.Proof.sizeofTy_unqual]; exact sizeofTy_ct_data_s
  have hlen_nat : (bvu16 (treeLen idx)).toNat = treeLen idx := bvu16_tn (by omega)
  refine vc_send_bits_tracked sh hsVar hstk hl1 hl15 hbits_cap ?hlen ?hval hk
  case hlen =>
    refine TreesBuild.vcExprR_ctData_read (el := ctDataConstTy) htags rfl hsz_ct htb (by omega) (by omega)
      (Or.inr ⟨rfl, Or.inl rfl, rfl⟩) (vcR_var htVar (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (hcExpr s.regs (fun _ _ => rfl)) hdl_r ⟨rfl, .u16, bvu16 (treeLen idx), rfl, ?_⟩
    simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hlen_nat]
  case hval =>
    let rL : RegEnv := ("len", .int .i32 (bvi32 (treeLen idx : Int)), .int .i32) :: s.regs
    have htVarL : rL.lookup treeVar = some (.ptr tBid (Int64.ofNat tOff), .ptr ctDataConstTy) := by
      simp only [rL, RegEnv.lookup]; rw [beq_false_of_ne htne_len.symm]; simp only [Bool.false_eq_true, ↓reduceIte]; exact htVar
    refine TreesBuild.vcExprR_ctData_read (s := { s with regs := rL }) (el := ctDataConstTy) htags rfl hsz_ct
      htb (by omega) (by omega) (Or.inl ⟨rfl, Or.inl rfl, rfl⟩)
      (vcR_var htVarL (by decide) Val.noConfusion ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (hcExpr rL (fun x hne => by simp only [rL, RegEnv.lookup]; rw [beq_false_of_ne hne.symm]; simp only [Bool.false_eq_true, ↓reduceIte]))
      hfc_r ⟨rfl, rfl, rfl, .u16, fc, rfl, ?_⟩
    simp only [show IntKind.u16.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
    dsimp only [BV16, IntKind.bits] at fc hfc_lt ⊢
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fc.isLt]; exact hfc_lt

/-! ## 3. Modular Loop-Body VC Theorems for `compress_block` -/

def compressRegs (stBid ltBid : BlockId) (ltOff : Nat) (dtBid : BlockId) (dtOff : Nat)
    (vExtra vCode vSx vLc vDist : Val) : RegEnv :=
  [("extra", vExtra, .int .i32), ("code", vCode, .int .u32), ("sx", vSx, .int .u32),
   ("lc", vLc, .int .i32), ("dist", vDist, .int .u32),
   ("dtree", .ptr dtBid (Int64.ofNat dtOff), .ptr ctDataConstTy),
   ("ltree", .ptr ltBid (Int64.ofNat ltOff), .ptr ctDataConstTy),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]

private theorem bvu8_bitAnd_255 (u : UInt8) :
    BitVec.ofInt IntKind.i32.bits (valIntNum .u8 (bvu8 u.toNat)) &&&
      BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 255)) =
    bvi32 (u.toNat : Int) := by
  have hu_lt : u.toNat < 256 := u.toBitVec.isLt
  unfold valIntNum
  simp only [show IntKind.u8.signed = false from rfl, show IntKind.i32.signed = true from rfl,
    Bool.false_eq_true, ↓reduceIte, bvu8_tn hu_lt, show (BitVec.ofInt IntKind.i32.bits 255).toInt = 255 from rfl]
  change BitVec.ofInt 32 (u.toNat : Int) &&& BitVec.ofInt 32 255 = BitVec.ofInt 32 (u.toNat : Int)
  rw [BitVec.ofInt_natCast, show BitVec.ofInt 32 255 = BitVec.ofNat 32 255 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), show 255 % 2 ^ 32 = 255 by decide]
  exact (Nat.and_two_pow_sub_one_eq_mod u.toNat 8).trans (Nat.mod_eq_of_lt hu_lt)

private theorem eval_sym_buf_byte {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pbufBid : BlockId} {sblk pblk : Block} {litBuf idx : Nat} {u : UInt8}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : r.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hsx_lu : r.lookup "sx" = some (.int .u32 (bvu32 idx), .int .u32)) (hsb : m.blocks stBid = some sblk)
    (hsbuf_rd : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hpb : m.blocks pbufBid = some pblk)
    (hbounds : litBuf + idx + 1 ≤ pblk.size) (hlim : litBuf + idx + 1 < 2 ^ 63) (hidx_lt32 : idx + 1 < 2 ^ 32)
    (hbyte : pblk.bytes (litBuf + idx) = .byte u)
    (hk : K (.int .u8 (bvu8 u.toNat)) (.int .u8)
      { regs := r.set "sx" (.int .u32 (bvu32 (idx + 1))) (.int .u32), stack := [], mem := m, os := os } ["sx"] []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.var "sx"))) K := by
  have h1slice : BufSlice m pbufBid (Int64.ofNat (litBuf + idx)) 1 := by
    have hti := TreesBuild.int64_ofNat_toInt (litBuf + idx) (by omega)
    refine ⟨pblk, hpb, ?_, fun j hj => ?_⟩
    · unfold Mem.inBounds; rw [hti, Int.toNat_natCast]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · have hj0 : j = 0 := by omega
      subst hj0; rw [hti, Int.toNat_natCast, Nat.add_zero]; exact ⟨u, hbyte⟩
  obtain ⟨pblk', hpblk', hfn1⟩ := BufSlice.read_byte_fn (cfg := cfg) (tags := prog.tags)
    (el := .typedef "uchf" (.typedef "uch" (.int .u8))) h1slice rfl
  rw [hpb, Option.some.injEq] at hpblk'; subst pblk'
  have hrd1 := (hfn1 0 (by decide)).2
  have hoff1 : Int64.ofInt ((Int64.ofNat (litBuf + idx)).toInt + (0 : Nat)) = Int64.ofNat (litBuf + idx) := by
    rw [TreesBuild.int64_ofNat_toInt (litBuf + idx) (by omega), show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero]
    exact int64_ofInt_natCast_b (litBuf + idx)
  have hbb1 : blockByteAt pblk (Int64.ofNat (litBuf + idx)) 0 = u.toBitVec := by
    unfold blockByteAt; rw [TreesBuild.int64_ofNat_toInt (litBuf + idx) (by omega), Int.toNat_natCast, Nat.add_zero, hbyte]
  have hu_bv : (u.toBitVec : BV8) = bvu8 u.toNat :=
    BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt u.toBitVec.isLt)).symm
  rw [hoff1, hbb1] at hrd1; rw [vcExprR_index_mk]
  refine vcExprR_stField_read htags hs_lu hsb fd_sym_buf (fun _ _ hc => by cases hc) (by decide) hsbuf_rd ?_
  refine vcR_var_incDec_u32 hsx_lu List.not_mem_nil (by omega) hidx_lt32 (Or.inl ⟨rfl, rfl⟩) ?_
  dsimp only [CTy.decay, CTy.unqual]
  have hvi : Sem.valAsInt? (.int .u32 (bvu32 idx)) = some (.u32, (idx : Int)) := by
    unfold Sem.valAsInt?; simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun n : Nat => some (IntKind.u32, (n : Int))) (bvu32_tn (n := idx) (by omega))
  rw [hvi]
  have hsz_u8 : sizeofTy prog.tags (.typedef "uchf" (.typedef "uch" (.int .u8))) = 1 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have hptrAdd : Sem.evalPtrAdd cfg prog.tags m (.ptr pbufBid (Int64.ofNat litBuf))
      (.typedef "uchf" (.typedef "uch" (.int .u8))) (idx : Int) = some (.ptr pbufBid (Int64.ofNat (litBuf + idx))) := by
    unfold Sem.evalPtrAdd
    by_cases hz : ((idx : Int) == 0 && cfg.allowAddZeroAny) = true
    · simp only [hz, ↓reduceIte]; have hi0 : idx = 0 := by simp at hz; omega
      subst hi0; simp
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte, hpb, hsz_u8, bind, Option.bind, guard, pure, Pure.pure]
      rw [TreesBuild.int64_ofNat_toInt litBuf (by omega), show max (1 : Int) ((1 : Nat) : Int) = 1 by decide, Int.mul_one,
        decide_eq_true (by omega : (0 : Int) ≤ (litBuf : Int) + (idx : Int)),
        decide_eq_true (by omega : (litBuf : Int) + (idx : Int) ≤ (pblk.size : Int))]
      simp only [Bool.and_self, ↓reduceIte]
      exact congrArg (some ∘ Val.ptr pbufBid)
        ((congrArg Int64.ofInt (by omega : (litBuf : Int) + (idx : Int) = ((litBuf + idx : Nat) : Int))).trans
          (int64_ofInt_natCast_b (litBuf + idx)))
  dsimp only; rw [hptrAdd]; unfold vcReadHeapPlace; dsimp only [CTy.unqual, CTy.decay]
  exact ⟨by decide, ⟨pblk, hpb⟩, (fun _ hp => by cases hp), by rw [hrd1, hu_bv]; exact hk⟩

private theorem eval_sym_buf_masked {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pbufBid : BlockId} {sblk pblk : Block} {litBuf idx : Nat} {u : UInt8}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs_lu : r.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hsx_lu : r.lookup "sx" = some (.int .u32 (bvu32 idx), .int .u32)) (hsb : m.blocks stBid = some sblk)
    (hsbuf_rd : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hpb : m.blocks pbufBid = some pblk)
    (hbounds : litBuf + idx + 1 ≤ pblk.size) (hlim : litBuf + idx + 1 < 2 ^ 63) (hidx_lt32 : idx + 1 < 2 ^ 32)
    (hbyte : pblk.bytes (litBuf + idx) = .byte u)
    (hk : K (.int .i32 (bvi32 (u.toNat : Int))) (.int .i32)
      { regs := r.set "sx" (.int .u32 (bvu32 (idx + 1))) (.int .u32), stack := [], mem := m, os := os } ["sx"] []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := [], mem := m, os := os } [] []
      (.binary .bitAnd (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.var "sx")))
        (.lit 255 .i32 .none .hex none)) K := by
  rw [vcExprR_binary_mk]
  refine eval_sym_buf_byte htags hs_lu hsx_lu hsb hsbuf_rd hpb hbounds hlim hidx_lt32 hbyte ?_
  rw [vcExprR_lit_mk]; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
  rw [show IntKind.usualArith .u8 .i32 = .i32 from rfl, bvu8_bitAnd_255 u]; exact ⟨trivial, hk⟩

private abbrev symTripleStmts (sNext : AnnStmt) : List AnnStmt :=
  [.expr (.assign .eq (.var "dist")
      (.binary .bitAnd (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.var "sx")))
        (.lit 255 .i32 .none .hex none))),
   .expr (.assign .addEq (.var "dist")
      (.binary .shl (.cast (.int .u32)
          (.paren (.binary .bitAnd (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.var "sx")))
            (.lit 255 .i32 .none .hex none))))
        (.lit 8 .i32 .none .dec none))),
   .expr (.assign .eq (.var "lc") (.index (.arrow (.var "s") "sym_buf") (.incDec .postInc (.var "sx")))),
   sNext]

theorem vc_read_sym_triple {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {kPost : ContPost} {m : Mem} {os : OSState}
    {stBid pbufBid ltBid dtBid : BlockId} {ltOff dtOff litBuf symNext k : Nat}
    {vExtra vCode vLc vDist : Val} {sblk pblk pblk0 : Block} {sNext : AnnStmt}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags) (hsb : m.blocks stBid = some sblk)
    (hsbuf_rd : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)))
    (hpb : m.blocks pbufBid = some pblk)
    (hby_eq : ∀ off, litBuf + 3 * k ≤ off → pblk.bytes off = pblk0.bytes off)
    (hsym_bytes : ∀ j < symNext, ∃ u : UInt8, pblk0.bytes (litBuf + j) = .byte u)
    (hk_3 : 3 * (k + 1) ≤ symNext) (hsym_sz : litBuf + symNext ≤ pblk.size)
    (hsym_lim : litBuf + symNext < 2 ^ 63) (hsym_lt31 : symNext < 2 ^ 31)
    (hnext : vcStmtGen true prog cfg contracts baseEnv retTy kPost
      { regs := compressRegs stBid ltBid ltOff dtBid dtOff vExtra vCode
          (.int .u32 (bvu32 (3 * (k + 1)))) (.int .i32 (bvi32 (symLcAt pblk0 litBuf k : Int)))
          (.int .u32 (bvu32 (symDistAt pblk0 litBuf k))),
        stack := [], mem := m, os := os } sNext) :
    vcStmtListGen true prog cfg contracts baseEnv retTy kPost
      { regs := compressRegs stBid ltBid ltOff dtBid dtOff vExtra vCode (.int .u32 (bvu32 (3 * k))) vLc vDist,
        stack := [], mem := m, os := os } (symTripleStmts sNext) := by
  obtain ⟨d0, hd0_0⟩ := hsym_bytes (3 * k) (by omega)
  obtain ⟨d1, hd1_0⟩ := hsym_bytes (3 * k + 1) (by omega)
  obtain ⟨lcB, hlc_0⟩ := hsym_bytes (3 * k + 2) (by omega)
  have hd0_cur := (hby_eq (litBuf + 3 * k) (by omega)).trans hd0_0
  have hd1_cur := (hby_eq (litBuf + (3 * k + 1)) (by omega)).trans hd1_0
  have hlc_cur := (hby_eq (litBuf + (3 * k + 2)) (by omega)).trans hlc_0
  have hd0_lt : d0.toNat < 256 := d0.toBitVec.isLt
  have hd1_lt : d1.toNat < 256 := d1.toBitVec.isLt
  have hlc_lt : lcB.toNat < 256 := lcB.toBitVec.isLt
  have hdist_val : symDistAt pblk0 litBuf k = d0.toNat + 256 * d1.toNat := by
    unfold symDistAt; rw [hd0_0, show litBuf + 3 * k + 1 = litBuf + (3 * k + 1) by omega, hd1_0]
  have hlc_val : symLcAt pblk0 litBuf k = lcB.toNat := by
    unfold symLcAt; rw [show litBuf + 3 * k + 2 = litBuf + (3 * k + 2) by omega, hlc_0]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_reg_assign (cv := .int .u32 (bvu32 d0.toNat)) rfl rfl ⟨_, rfl⟩ ?_
  refine eval_sym_buf_masked htags rfl rfl hsb hsbuf_rd hpb (by omega) (by omega) (by omega) hd0_cur ?_
  refine ⟨rfl, rfl, rfl, by decide, rfl, rfl, vcCast_int_pure rfl ?_, ?_⟩
  · unfold valIntNum; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := d0.toNat) (by omega)]
    exact congrArg (Val.int .u32) (bvu32_ofInt_nat d0.toNat)
  · simp only [compressRegs, RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_reg_addSub_u32 (a := bvu32 d0.toNat) (b := bvu32 (256 * d1.toNat))
      (res := bvu32 (symDistAt pblk0 litBuf k)) (Or.inl ⟨rfl, by rw [hdist_val, bvu32_add]⟩) rfl ?_
    rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
    refine eval_sym_buf_masked htags rfl rfl hsb hsbuf_rd hpb (by omega) (by omega) (by omega) hd1_cur ?_
    refine vcCast_int_pure rfl ?_; rw [vcExprR_lit_mk]
    have hd1_cast : BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (bvi32 (d1.toNat : Int))) = bvu32 d1.toNat := by
      unfold valIntNum; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, bv32_ti_ofNat (n := d1.toNat) (by omega)]
      exact bvu32_ofInt_nat d1.toNat
    rw [hd1_cast]; unfold vcBinary vcIntBinOp; dsimp only [CTy.intKind?, CTy.unqual, Sem.ofIntCast]
    rw [show IntKind.u32.promote = .u32 from rfl, show IntKind.u32.signed = false from rfl, ite_eq_right Bool.noConfusion]
    rw [bv_u32_valIntNum_id (bvu32 d1.toNat), show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 8) = 8 from rfl]
    refine ⟨⟨by decide, by decide⟩, rfl, rfl, rfl, by decide, rfl, rfl, rfl, .u32, _, rfl, rfl, ?_, ?_⟩
    · rw [bv_u32_valIntNum_id]; change BitVec.ofNat 32 d1.toNat <<< 8 = BitVec.ofNat 32 (256 * d1.toNat)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, show 2 ^ 8 = 256 by decide, Nat.mul_comm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
      refine vcD_reg_assign (cv := .int .i32 (bvi32 (symLcAt pblk0 litBuf k : Int))) rfl rfl ⟨_, rfl⟩ ?_
      refine eval_sym_buf_byte htags rfl rfl hsb hsbuf_rd hpb (by omega) (by omega) (by omega) hlc_cur ?_
      refine ⟨rfl, rfl, rfl, by decide, rfl, rfl, vcCast_int_pure rfl ?_, ?_⟩
      · unfold valIntNum; simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [bvu8_tn hlc_lt, ← hlc_val]
      · simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
        rw [show 3 * k + 1 + 1 + 1 = 3 * (k + 1) by omega, vcStmtListGen_singleton_mk]; exact hnext

private theorem vcR_ro_i32_at_code {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {arrNm : String} {N idx : Nat} {f : Nat → Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hro : ROGlobalArr prog.tags baseEnv s.mem arrNm (CTy.const_ (.int .i32)) (.int .i32) 4 N (fun i => .int .i32 (bvi32 (f i : Int))))
    (harr_reg : s.regs.lookup arrNm = none) (hstk : s.stack = [])
    (hcode : s.regs.lookup "code" = some (.int .u32 (bvu32 idx), .int .u32)) (hidx : idx < N) (hlim : N < 2 ^ 32)
    (hk : K (.int .i32 (bvi32 (f idx : Int))) (.int .i32) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] (.index (.var arrNm) (.var "code")) K := by
  rcases s with ⟨r, stk, m, os⟩; dsimp only at hro harr_reg hstk hcode; subst stk
  obtain ⟨b, blk, hlu, hmb, _, hsz, hrd⟩ := hro
  have hsz_ci32 : sizeofTy prog.tags (CTy.const_ (.int .i32)) = 4 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .i32
  have hidx_n : (bvu32 idx).toNat = idx := bvu32_tn (by omega)
  refine vcExprR_arr_elem (baseOff := 0) (el := CTy.const_ (.int .i32)) (elemSz := 4) (idx := idx)
    rfl hsz_ci32 (by decide) hmb (by omega) (by omega)
    (vcExprR_var_global_array harr_reg rfl hlu ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (vcR_var hcode (by decide) Val.noConfusion
      ⟨rfl, rfl, rfl, .u32, _, rfl, by simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hidx_n]⟩)
    (by rw [Nat.zero_add]; exact hrd idx hidx) hk

private abbrev dCodeExpr : CExpr :=
  .paren (.cond (.binary .lt (.paren (.var "dist")) (.lit 256 .i32 .none .dec none))
    (.index (.var "_dist_code") (.var "dist"))
    (.index (.var "_dist_code") (.binary .add (.lit 256 .i32 .none .dec none)
      (.paren (.binary .shr (.paren (.var "dist")) (.lit 7 .i32 .none .dec none))))))

private abbrev matchDistStmts : List AnnStmt :=
  [.expr (.incDec .postDec (.var "dist")),
   .expr (.assign .eq (.var "code") dCodeExpr),
   sendCodeAnn (.var "code") "dtree",
   .expr (.assign .eq (.var "extra") (.index (.var "extra_dbits") (.var "code"))),
   .ifStmt (.binary .ne (.var "extra") (.lit 0 .i32 .none .dec none))
     (.block [.expr (.assign .subEq (.var "dist") (.cast (.int .u32) (.index (.var "base_dist") (.var "code")))),
       sendBitsAnn (.paren (.cast (.int .i32) (.var "dist"))) (.var "extra")]) none]

private abbrev matchLenAndDistStmts : List AnnStmt :=
  .expr (.assign .eq (.var "code") (.index (.var "_length_code") (.var "lc"))) ::
  sendCodeAnn (.paren (.binary .add (.binary .add (.var "code") (.lit 256 .i32 .none .dec none))
    (.lit 1 .i32 .none .dec none))) "ltree" ::
  .expr (.assign .eq (.var "extra") (.index (.var "extra_lbits") (.var "code"))) ::
  .ifStmt (.binary .ne (.var "extra") (.lit 0 .i32 .none .dec none))
    (.block [.expr (.assign .subEq (.var "lc") (.index (.var "base_length") (.var "code"))),
      sendBitsAnn (.var "lc") (.var "extra")]) none ::
  matchDistStmts

theorem vc_emit_match_len {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {kPost : ContPost} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid ltBid dtBid : BlockId} {ltOff dtOff pbsz pend0 pend sxVal lcVal distVal : Nat}
    {biBuf : BV16} {bv : Nat} {vExtra vCode : Val} {sblk0 pblk0 : Block} {activeL : Nat → Prop} {ltreeLen : Nat → Nat}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs0 : mInit.blocks stBid = some sblk0) (hsrw0 : sblk0.perm = .rw)
    (hp0 : mInit.blocks pbufBid = some pblk0) (hprw0 : pblk0.perm = .rw)
    (htbls0 : CompressTablesOk prog baseEnv mInit)
    (hltOk0 : TreeTableOk prog.tags mInit stBid pbufBid ltBid ltOff 286 activeL ltreeLen)
    (sh : BitStreamHeap prog.tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf bv ["bi_buf", "bi_valid", "pending"])
    (hlc_lt : lcVal < 256) (hact_l : activeL (lengthCodeNat lcVal + 257))
    (hcap_l : 8 * pend + bv + ltreeLen (lengthCodeNat lcVal + 257) + extraLbitsAt (lengthCodeNat lcVal) ≤ 8 * pbsz)
    (hnext : ∀ (m2 : Mem) (pend2 bv2 : Nat) (biBuf2 : BV16) (vLc2 : Val),
      1 ≤ bv2 → bv2 ≤ 16 →
      8 * pend2 + bv2 = 8 * pend + bv + ltreeLen (lengthCodeNat lcVal + 257) + extraLbitsAt (lengthCodeNat lcVal) →
      BitStreamHeap prog.tags mInit osInit m2 os stBid pbufBid pbsz pend0 pend2 biBuf2 bv2 ["bi_buf", "bi_valid", "pending"] →
      vcStmtListGen true prog cfg contracts baseEnv retTy kPost
        { regs := compressRegs stBid ltBid ltOff dtBid dtOff
            (.int .i32 (bvi32 (extraLbitsAt (lengthCodeNat lcVal) : Int))) (.int .u32 (bvu32 (lengthCodeNat lcVal)))
            (.int .u32 (bvu32 sxVal)) vLc2 (.int .u32 (bvu32 distVal)),
          stack := [], mem := m2, os := os } matchDistStmts) :
    vcStmtListGen true prog cfg contracts baseEnv retTy kPost
      { regs := compressRegs stBid ltBid ltOff dtBid dtOff vExtra vCode
          (.int .u32 (bvu32 sxVal)) (.int .i32 (bvi32 (lcVal : Int))) (.int .u32 (bvu32 distVal)),
        stack := [], mem := m, os := os } matchLenAndDistStmts := by
  obtain ⟨hlcode_29, hel_le5, hbl_le, hrem_fn⟩ := length_table_bounds hlc_lt
  have htbls := htbls0.transfer hs0 hsrw0 hp0 hprw0 sh; have hltOk := hltOk0.transfer hs0 sh
  obtain ⟨b_lc, blk_lc, hlu_lc, hmb_lc, _, hsz_lc, hrd_lc⟩ := htbls.lcOk
  have hsz_cu8 : sizeofTy prog.tags (CTy.const_ (.typedef "uch" (.int .u8))) = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have hlc_ti : (bvi32 (lcVal : Int)).toInt = (lcVal : Int) := bv32_ti_ofNat (by omega)
  have hlcode_n8 : (bvu8 (lengthCodeNat lcVal)).toNat = lengthCodeNat lcVal := bvu8_tn (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .u32 (bvu32 (lengthCodeNat lcVal))) rfl rfl ⟨_, rfl⟩ ?_ ?_
  · refine vcExprR_arr_elem (baseOff := 0) (el := CTy.const_ (.typedef "uch" (.int .u8))) (elemSz := 1) (idx := lcVal)
      rfl hsz_cu8 (by decide) hmb_lc (by omega) (by omega)
      (vcExprR_var_global_array rfl rfl hlu_lc ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var rfl (by decide) Val.noConfusion
        ⟨rfl, rfl, rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hlc_ti]⟩)
      (by simpa using hrd_lc lcVal hlc_lt)
      ⟨rfl, rfl, rfl, vcCast_int_pure rfl (by
        unfold valIntNum; simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hlcode_n8]
        exact congrArg (Val.int .u32) (bvu32_ofInt_nat _))⟩
  simp only [compressRegs, RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcStmtListGen_cons_mk]
  refine vc_send_code_tracked (N := 286) (idx := lengthCodeNat lcVal + 257) htags sh hltOk
    rfl rfl (by decide) rfl (by omega) hact_l (by omega)
    (fun r' hr' => by
      rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk]
      refine vcR_var (hr' "code" (by decide)) (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
      refine vcBin_u32_add (a := lengthCodeNat lcVal) (b := 256) rfl rfl rfl
        (bv_u32_valIntNum_id (bvu32 (lengthCodeNat lcVal))) rfl ?_; rw [vcExprR_lit_mk]
      refine vcBin_u32_add (a := lengthCodeNat lcVal + 256) (b := 1) rfl rfl rfl
        (bv_u32_valIntNum_id (bvu32 (lengthCodeNat lcVal + 256))) rfl ⟨rfl, rfl, rfl, .u32, _, rfl, ?_⟩
      simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
        bvu32_tn (by omega : lengthCodeNat lcVal + 256 + 1 < 2 ^ 32)])
    (fun m1 pend1 bv1 biBuf1 hbv1_1 hbv1_16 hbits1 sh1 => ?_)
  dsimp only; have htbls1 := htbls0.transfer hs0 hsrw0 hp0 hprw0 sh1
  have hel_ti : (bvi32 (extraLbitsAt (lengthCodeNat lcVal) : Int)).toInt =
      (extraLbitsAt (lengthCodeNat lcVal) : Int) := bv32_ti_ofNat (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (bvi32 (extraLbitsAt (lengthCodeNat lcVal) : Int))) rfl rfl ⟨_, rfl⟩
    (vcR_ro_i32_at_code htbls1.elOk rfl rfl rfl hlcode_29 (by decide) ⟨rfl, rfl, rfl, by rw [vcCast_int_self]⟩) ?_
  simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := extraLbitsAt (lengthCodeNat lcVal)) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
    (by simp only [valIntNum, show IntKind.i32.signed = true from rfl, ↓reduceIte, hel_ti]) (by decide) (by omega) (by decide) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hel0 : extraLbitsAt (lengthCodeNat lcVal) = 0
  · rw [cmpOrd_ne_false (by omega : (extraLbitsAt (lengthCodeNat lcVal) : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    exact ⟨fun hc => False.elim (hc rfl), fun _ =>
      hnext m1 pend1 bv1 biBuf1 (.int .i32 (bvi32 (lcVal : Int))) hbv1_1 hbv1_16 (by omega) sh1⟩
  · rw [cmpOrd_ne_true (by omega : (extraLbitsAt (lengthCodeNat lcVal) : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hrem_lt32 := hrem_fn hel0
    have hbl_ti : (bvi32 (baseLengthAt (lengthCodeNat lcVal) : Int)).toInt =
        (baseLengthAt (lengthCodeNat lcVal) : Int) := bv32_ti_ofNat (by omega)
    have hrem_ti : (bvi32 ((lcVal - baseLengthAt (lengthCodeNat lcVal) : Nat) : Int)).toInt =
        ((lcVal - baseLengthAt (lengthCodeNat lcVal) : Nat) : Int) := bv32_ti_ofNat (by omega)
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_var_addSub_i32 (a := lcVal) (b := baseLengthAt (lengthCodeNat lcVal))
      (res := (lcVal - baseLengthAt (lengthCodeNat lcVal) : Nat)) (Or.inr ⟨rfl, by omega⟩) rfl (by omega) (by omega) (by omega)
      (vcR_ro_i32_at_code htbls1.blOk rfl rfl rfl hlcode_29 (by decide)
        ⟨rfl, rfl, rfl, rfl, .i32, _, rfl, rfl, by simp only [valIntNum, show IntKind.i32.signed = true from rfl, ↓reduceIte, hbl_ti]⟩) ?_
    simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcStmtListGen_singleton_mk]
    refine vc_send_bits_tracked (lenVal := extraLbitsAt (lengthCodeNat lcVal)) sh1 rfl rfl (by omega) (by omega) (by omega)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hel_ti]⟩)
      (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, rfl, rfl, .i32, _, rfl, by
        simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hrem_ti]
        dsimp only [IntKind.bits]; rw [BitVec.ofInt_natCast, bv16_tn_ofNat (by omega)]; omega⟩)
      (fun m2 pend2 bv2 biBuf2 hbv2_1 hbv2_16 hbits2 sh2 => ?_)
    dsimp only [SymState.exitBlock]
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hnext m2 pend2 bv2 biBuf2
      (.int .i32 (bvi32 ((lcVal - baseLengthAt (lengthCodeNat lcVal) : Nat) : Int))) hbv2_1 hbv2_16 (by omega) sh2

theorem vc_eval_d_code {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {dm1 : Nat} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (htbls : CompressTablesOk prog baseEnv s.mem)
    (hdist_lu : s.regs.lookup "dist" = some (.int .u32 (bvu32 dm1), .int .u32))
    (hdc_reg : s.regs.lookup "_dist_code" = none) (hstk : s.stack = []) (hdm1 : dm1 < 32768)
    (hk : K (.int .u8 (bvu8 (distCodeOf dm1))) (.int .u8) s [] []) :
    vcExprR prog cfg contracts baseEnv s [] [] dCodeExpr K := by
  rcases s with ⟨r, stk, m, os⟩; dsimp only at htbls hdist_lu hdc_reg hstk; subst stk
  obtain ⟨b_dc, blk_dc, hlu_dc, hmb_dc, _, hsz_dc, hrd_dc⟩ := htbls.dcOk
  have hsz_cu8 : sizeofTy prog.tags (CTy.const_ (.typedef "uch" (.int .u8))) = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  have hdm1_n : (bvu32 dm1).toNat = dm1 := bvu32_tn (by omega)
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcR_var hdist_lu (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
  refine vcBin_u32_cmp (a := dm1) (b := 256) (Or.inr (Or.inr rfl)) rfl rfl rfl (by omega) (by decide)
    (bv_u32_valIntNum_id (bvu32 dm1)) rfl ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hlt256 : dm1 < 256
  · rw [cmpOrd_lt_true (b := ((256 : Nat) : Int)) (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine vcExprR_arr_elem (baseOff := 0) (el := CTy.const_ (.typedef "uch" (.int .u8))) (elemSz := 1) (idx := dm1)
      rfl hsz_cu8 (by decide) hmb_dc (by omega) (by omega)
      (vcExprR_var_global_array hdc_reg rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (vcR_var hdist_lu (by decide) Val.noConfusion
        ⟨rfl, rfl, rfl, .u32, _, rfl, by simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hdm1_n]⟩)
      (by simpa [distCodeOf, hlt256] using hrd_dc dm1 (by omega)) hk
  · rw [cmpOrd_lt_false (b := ((256 : Nat) : Int)) (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hidx_lt : 256 + dm1 / 128 < 512 := by omega
    refine vcExprR_arr_elem (baseOff := 0) (el := CTy.const_ (.typedef "uch" (.int .u8)))
      (elemSz := 1) (idx := 256 + dm1 / 128) rfl hsz_cu8 (by decide) hmb_dc (by omega) (by omega)
      (vcExprR_var_global_array hdc_reg rfl hlu_dc ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (by
        rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk]
        refine vcR_var hdist_lu (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
        unfold vcBinary vcIntBinOp; dsimp only [CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast]
        rw [show IntKind.u32.promote = .u32 from rfl, show IntKind.u32.signed = false from rfl, ite_eq_right Bool.noConfusion]
        rw [bv_u32_valIntNum_id (bvu32 dm1), show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 7) = 7 from rfl]
        refine ⟨⟨by decide, by decide⟩, ?_⟩
        have hshr : bvu32 dm1 >>> (7 : Int).toNat = bvu32 (dm1 / 128) := by
          change BitVec.ofNat 32 dm1 >>> 7 = BitVec.ofNat 32 (dm1 / 128)
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 by decide, Nat.mod_eq_of_lt (by omega)]
        rw [hshr]; dsimp only [CTy.unqual]; rw [show IntKind.usualArith .i32 .u32 = .u32 from rfl]
        refine ⟨fun hc => Bool.noConfusion hc, ?_⟩
        rw [show BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 256)) = bvu32 256 from rfl,
          bv_u32_valIntNum_id (bvu32 (dm1 / 128)), bvu32_add]
        exact ⟨rfl, rfl, rfl, .u32, _, rfl,
          by simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte,
            bvu32_tn (by omega : 256 + dm1 / 128 < 2 ^ 32)]⟩)
      (by simpa [distCodeOf, hlt256] using hrd_dc (256 + dm1 / 128) hidx_lt) hk

theorem vc_emit_match_dist {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {kPost : ContPost} {mInit m : Mem} {osInit os : OSState}
    {stBid pbufBid ltBid dtBid : BlockId} {ltOff dtOff pbsz pend0 pend sxVal distVal : Nat}
    {biBuf : BV16} {bv : Nat} {vExtra vCode vLc : Val} {sblk0 pblk0 : Block} {activeD : Nat → Prop} {dtreeLen : Nat → Nat}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hs0 : mInit.blocks stBid = some sblk0) (hsrw0 : sblk0.perm = .rw)
    (hp0 : mInit.blocks pbufBid = some pblk0) (hprw0 : pblk0.perm = .rw)
    (htbls0 : CompressTablesOk prog baseEnv mInit)
    (hdtOk0 : TreeTableOk prog.tags mInit stBid pbufBid dtBid dtOff 30 activeD dtreeLen)
    (sh : BitStreamHeap prog.tags mInit osInit m os stBid pbufBid pbsz pend0 pend biBuf bv ["bi_buf", "bi_valid", "pending"])
    (hd_pos : 1 ≤ distVal) (hd_le : distVal ≤ 32768) (hact_d : activeD (distCodeOf (distVal - 1)))
    (hcap_d : 8 * pend + bv + dtreeLen (distCodeOf (distVal - 1)) + extraDbitsAt (distCodeOf (distVal - 1)) ≤ 8 * pbsz)
    (hnext : ∀ (m4 : Mem) (pend4 bv4 : Nat) (biBuf4 : BV16) (vDist4 : Val),
      1 ≤ bv4 → bv4 ≤ 16 →
      8 * pend4 + bv4 = 8 * pend + bv + dtreeLen (distCodeOf (distVal - 1)) + extraDbitsAt (distCodeOf (distVal - 1)) →
      BitStreamHeap prog.tags mInit osInit m4 os stBid pbufBid pbsz pend0 pend4 biBuf4 bv4 ["bi_buf", "bi_valid", "pending"] →
      kPost.normal
        { regs := compressRegs stBid ltBid ltOff dtBid dtOff
            (.int .i32 (bvi32 (extraDbitsAt (distCodeOf (distVal - 1)) : Int)))
            (.int .u32 (bvu32 (distCodeOf (distVal - 1)))) (.int .u32 (bvu32 sxVal)) vLc vDist4,
          stack := [], mem := m4, os := os }) :
    vcStmtListGen true prog cfg contracts baseEnv retTy kPost
      { regs := compressRegs stBid ltBid ltOff dtBid dtOff vExtra vCode
          (.int .u32 (bvu32 sxVal)) vLc (.int .u32 (bvu32 distVal)),
        stack := [], mem := m, os := os } matchDistStmts := by
  obtain ⟨_, hdcode_30, hed_le13, hbd_le, hdrem_lt⟩ := dist_table_bounds (dm1 := distVal - 1) (by omega)
  have htbls := htbls0.transfer hs0 hsrw0 hp0 hprw0 sh; have hdtOk := hdtOk0.transfer hs0 sh
  have hdcode_n8 : (bvu8 (distCodeOf (distVal - 1))).toNat = distCodeOf (distVal - 1) := bvu8_tn (by omega)
  have hdcode_n32 : (bvu32 (distCodeOf (distVal - 1))).toNat = distCodeOf (distVal - 1) := bvu32_tn (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk]
  refine vcR_var_incDec_u32 (a := distVal) (a' := distVal - 1) rfl List.not_mem_nil (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) ?_
  simp only [compressRegs, RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .u32 (bvu32 (distCodeOf (distVal - 1)))) rfl rfl ⟨_, rfl⟩
    (vc_eval_d_code htbls rfl rfl rfl (by omega) ⟨rfl, rfl, rfl, vcCast_int_pure rfl (by
      unfold valIntNum; simp only [show IntKind.u8.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hdcode_n8]
      exact congrArg (Val.int .u32) (bvu32_ofInt_nat _))⟩) ?_
  simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcStmtListGen_cons_mk]
  refine vc_send_code_tracked (N := 30) (idx := distCodeOf (distVal - 1)) htags sh hdtOk
    rfl rfl (by decide) rfl hdcode_30 hact_d (by omega)
    (fun r' hr' => vcR_var (hr' "code" (by decide)) (by decide) Val.noConfusion
      ⟨rfl, rfl, rfl, .u32, _, rfl, by simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hdcode_n32]⟩)
    (fun m3 pend3 bv3 biBuf3 hbv3_1 hbv3_16 hbits3 sh3 => ?_)
  dsimp only; have htbls3 := htbls0.transfer hs0 hsrw0 hp0 hprw0 sh3
  have hed_ti : (bvi32 (extraDbitsAt (distCodeOf (distVal - 1)) : Int)).toInt =
      (extraDbitsAt (distCodeOf (distVal - 1)) : Int) := bv32_ti_ofNat (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcD_var_assign_eq (cv := .int .i32 (bvi32 (extraDbitsAt (distCodeOf (distVal - 1)) : Int))) rfl rfl ⟨_, rfl⟩
    (vcR_ro_i32_at_code htbls3.edOk rfl rfl rfl hdcode_30 (by decide) ⟨rfl, rfl, rfl, by rw [vcCast_int_self]⟩) ?_
  simp only [RegEnv.set, beq_self_eq_true, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
  refine vcBin_i32_cmp (a := extraDbitsAt (distCodeOf (distVal - 1))) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
    (by simp only [valIntNum, show IntKind.i32.signed = true from rfl, ↓reduceIte, hed_ti]) (by decide) (by omega) (by decide) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hed0 : extraDbitsAt (distCodeOf (distVal - 1)) = 0
  · rw [cmpOrd_ne_false (by omega : (extraDbitsAt (distCodeOf (distVal - 1)) : Int) = 0), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    exact ⟨fun hc => False.elim (hc rfl), fun _ =>
      hnext m3 pend3 bv3 biBuf3 (.int .u32 (bvu32 (distVal - 1))) hbv3_1 hbv3_16 (by omega) sh3⟩
  · rw [cmpOrd_ne_true (by omega : (extraDbitsAt (distCodeOf (distVal - 1)) : Int) ≠ 0), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hbd_ti : (bvi32 (baseDistAt (distCodeOf (distVal - 1)) : Int)).toInt =
        (baseDistAt (distCodeOf (distVal - 1)) : Int) := bv32_ti_ofNat (by omega)
    have hdrem_n : (bvu32 (distVal - 1 - baseDistAt (distCodeOf (distVal - 1)))).toNat =
        distVal - 1 - baseDistAt (distCodeOf (distVal - 1)) := bvu32_tn (by omega)
    have hdrem_ti : (bvi32 ((distVal - 1 - baseDistAt (distCodeOf (distVal - 1)) : Nat) : Int)).toInt =
        ((distVal - 1 - baseDistAt (distCodeOf (distVal - 1)) : Nat) : Int) := bv32_ti_ofNat (by omega)
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcD_reg_addSub_u32 (a := bvu32 (distVal - 1)) (b := bvu32 (baseDistAt (distCodeOf (distVal - 1))))
      (res := bvu32 (distVal - 1 - baseDistAt (distCodeOf (distVal - 1))))
      (Or.inr ⟨rfl, (bvu32_sub hbd_le (by omega)).symm⟩) rfl ?_
    · rw [vcExprR_cast_mk]
      refine vcR_ro_i32_at_code htbls3.bdOk rfl rfl rfl hdcode_30 (by decide) ?_
      refine vcCast_int_pure rfl ⟨rfl, rfl, rfl, List.not_mem_nil, rfl, rfl, rfl, .u32, _, rfl, rfl, ?_, ?_⟩
      · rw [bv_u32_valIntNum_id]; unfold valIntNum
        simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hbd_ti]
        exact bvu32_ofInt_nat _
      · simp only [RegEnv.set, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcStmtListGen_singleton_mk]
        refine vc_send_bits_tracked (lenVal := extraDbitsAt (distCodeOf (distVal - 1))) sh3 rfl rfl (by omega) (by omega) (by omega)
          (vcR_var rfl (by decide) Val.noConfusion ⟨rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hed_ti]⟩)
          (by
            rw [vcExprR_paren_mk, vcExprR_cast_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_
            refine vcCast_int_pure rfl ⟨rfl, rfl, rfl, .i32, _, rfl, ?_⟩
            have hv_u32 : valIntNum .u32 (bvu32 (distVal - 1 - baseDistAt (distCodeOf (distVal - 1)))) =
                ((distVal - 1 - baseDistAt (distCodeOf (distVal - 1)) : Nat) : Int) := by
              unfold valIntNum; simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte, hdrem_n]
            rw [hv_u32]; simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hdrem_ti]
            dsimp only [IntKind.bits]; rw [BitVec.ofInt_natCast, bv16_tn_ofNat (by omega)]; omega)
          (fun m4 pend4 bv4 biBuf4 hbv4_1 hbv4_16 hbits4 sh4 => ?_)
        dsimp only [SymState.exitBlock]
        simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
        exact hnext m4 pend4 bv4 biBuf4
          (.int .u32 (bvu32 (distVal - 1 - baseDistAt (distCodeOf (distVal - 1))))) hbv4_1 hbv4_16 (by omega) sh4

/-! ## 4. `CompressBlockPre`, `CompressBlockPost`, `vcFn`, & `compressBlockSpec` -/

def CompressBlockPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (stBid pbufBid ltBid dtBid : BlockId) (ltOff dtOff pbsz litBuf symNext pend0 bv0 biBuf0 : Nat)
    (pblk : Block) (ltreeLen dtreeLen : Nat → Nat),
    args = [.ptr stBid 0, .ptr ltBid (Int64.ofNat ltOff), .ptr dtBid (Int64.ofNat dtOff)] ∧
    stBid ≠ pbufBid ∧ StructAt prog.tags m stBid 0 internalStateSchema true FieldVals.empty ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pbufBid 0) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbsz ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some pend0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "bi_buf" = some biBuf0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "bi_valid" = some bv0 ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "sym_buf" = some (.ptr pbufBid (Int64.ofNat litBuf)) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some symNext ∧
    bv0 ≤ 16 ∧ symNext % 3 = 0 ∧ litBuf + symNext ≤ pbsz ∧ pbsz < 2 ^ 63 ∧ symNext < 2 ^ 31 ∧
    m.blocks pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size ∧
    (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u) ∧
    (∀ k < symNext / 3, symDistAt pblk litBuf k ≤ 32768) ∧
    TreeTableOk prog.tags m stBid pbufBid ltBid ltOff 286 (fun i => 0 < symLtreeFreq pblk litBuf (symNext / 3) i) ltreeLen ∧
    TreeTableOk prog.tags m stBid pbufBid dtBid dtOff 30 (fun i => 0 < symDtreeFreq pblk litBuf (symNext / 3) i) dtreeLen ∧
    (∀ k < symNext / 3, pend0 + (bv0 + symPrefixBits ltreeLen dtreeLen pblk litBuf k) / 8 ≤ litBuf + 3 * k) ∧
    8 * pend0 + bv0 + symPrefixBits ltreeLen dtreeLen pblk litBuf (symNext / 3) + ltreeLen 256 ≤ 8 * pbsz

def CompressBlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  rv = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (stBid pbufBid ltBid dtBid : BlockId) (ltOff dtOff pbsz litBuf symNext pend0 bv0 pend' bv' : Nat)
    (biBuf' : BV16) (pblk0 pblk' : Block) (ltreeLen dtreeLen : Nat → Nat),
    args = [.ptr stBid 0, .ptr ltBid (Int64.ofNat ltOff), .ptr dtBid (Int64.ofNat dtOff)] ∧
    ltOff < 2 ^ 63 ∧ dtOff < 2 ^ 63 ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pbufBid 0) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbsz ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some pend0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "bi_valid" = some bv0 ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some symNext ∧
    m.blocks pbufBid = some pblk0 ∧
    (∀ i < 286, 0 < symLtreeFreq pblk0 litBuf (symNext / 3) i →
      Sem.readVal prog.tags m ltBid (Int64.ofNat (ltOff + 4 * i + 2)) (.int .u16) = some (.int .u16 (bvu16 (ltreeLen i)))) ∧
    (∀ i < 30, 0 < symDtreeFreq pblk0 litBuf (symNext / 3) i →
      Sem.readVal prog.tags m dtBid (Int64.ofNat (dtOff + 4 * i + 2)) (.int .u16) = some (.int .u16 (bvu16 (dtreeLen i)))) ∧
    BitStreamHeap prog.tags m os m' os' stBid pbufBid pbsz pend0 pend' biBuf' bv' ["bi_buf", "bi_valid", "pending"] ∧
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "pending" = some pend' ∧
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_valid" = some bv' ∧
    readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_valid" = some (bv' : Int) ∧
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_buf" = some biBuf'.toNat ∧
    1 ≤ bv' ∧ bv' ≤ 16 ∧
    8 * pend' + bv' = 8 * pend0 + bv0 + symPrefixBits ltreeLen dtreeLen pblk0 litBuf (symNext / 3) + ltreeLen 256 ∧
    8 * pend' + bv' ≤ 8 * pbsz ∧ pend0 ≤ pend' ∧ pend' ≤ pbsz ∧
    (8 ≤ bv' → pend' + 1 ≤ pbsz) ∧ (16 ≤ bv' → pend' + 2 ≤ pbsz) ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" fld = readField? prog.tags m (.ptr stBid 0) "internal_state" fld) ∧
    m'.blocks pbufBid = some pblk' ∧ BlockMetaEq pblk0 pblk' ∧
    (∀ i < pend0, pblk'.bytes i = pblk0.bytes i) ∧
    (∀ i, pend0 ≤ i → i < pend' → ∃ u : UInt8, pblk'.bytes i = .byte u) ∧
    ((∀ i < pend0, ∃ u : UInt8, pblk0.bytes i = .byte u) → ∀ i < pend', ∃ u : UInt8, pblk'.bytes i = .byte u) ∧
    LocalEffect m m' os os' [] (fun b => b = stBid ∨ b = pbufBid) (fun _ => False) (fun _ => False) ∧
    FramePreserved m m' (fun b => b = stBid ∨ b = pbufBid) ∧ NoHeapLeak m m' (fun _ => False)

abbrev FrozenCompressBlockPost := CompressBlockPost

private theorem CompressBlockPost.of_bitStreamHeap {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {stBid pbufBid ltBid dtBid : BlockId} {ltOff dtOff pbsz litBuf symNext pend0 bv0 pend' bv' : Nat}
    {biBuf' : BV16} {sblk0 pblk0 : Block} {ltreeLen dtreeLen : Nat → Nat}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hs0 : m.blocks stBid = some sblk0) (hp0 : m.blocks pbufBid = some pblk0) (hlt_lim : ltOff < 2 ^ 63) (hdt_lim : dtOff < 2 ^ 63)
    (hpb_f : readField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pbufBid 0))
    (hpbsz_f : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hpend0_f : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some pend0)
    (hbv0_f : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "bi_valid" = some bv0)
    (hlb_f : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lit_bufsize" = some litBuf)
    (hsn_f : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some symNext)
    (hlt_rd : ∀ i < 286, 0 < symLtreeFreq pblk0 litBuf (symNext / 3) i →
      Sem.readVal prog.tags m ltBid (Int64.ofNat (ltOff + 4 * i + 2)) (.int .u16) = some (.int .u16 (bvu16 (ltreeLen i))))
    (hdt_rd : ∀ i < 30, 0 < symDtreeFreq pblk0 litBuf (symNext / 3) i →
      Sem.readVal prog.tags m dtBid (Int64.ofNat (dtOff + 4 * i + 2)) (.int .u16) = some (.int .u16 (bvu16 (dtreeLen i))))
    (sh : BitStreamHeap prog.tags m os m' os stBid pbufBid pbsz pend0 pend' biBuf' bv' ["bi_buf", "bi_valid", "pending"])
    (hbv'1 : 1 ≤ bv') (hbv'16 : bv' ≤ 16)
    (hbits' : 8 * pend' + bv' = 8 * pend0 + bv0 + symPrefixBits ltreeLen dtreeLen pblk0 litBuf (symNext / 3) + ltreeLen 256)
    (hcap' : 8 * pend' + bv' ≤ 8 * pbsz) :
    CompressBlockPost prog gEnv m0 os0 m os
      [.ptr stBid 0, .ptr ltBid (Int64.ofNat ltOff), .ptr dtBid (Int64.ofNat dtOff)] .void m' os := by
  obtain ⟨pblk', hp', hmeta_p, _, hcon_p, hout_p⟩ := sh.pbuf_post_facts hp0
  have hpend'_f : readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "pending" = some pend' := by
    unfold readNatField?; rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp only [bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq]
    dsimp only [IntKind.bits]; exact bv64_tn_ofNat (by have := sh.pbszLt; have := sh.pendLe; omega)
  have hbv'_ti : (bvi32 (bv' : Int)).toInt = (bv' : Int) := bv32_ti_ofNat (by omega)
  have hbv'_nf := StructAt.readNatField?_i32_of_nonneg sh.sAt rfl fd_bi_valid (by vc_field_vals_tac)
    (by rw [hbv'_ti]; omega) (by rw [hbv'_ti])
  have hbv'_if : readIntField? prog.tags m' (.ptr stBid 0) "internal_state" "bi_valid" = some (bv' : Int) := by
    unfold readIntField?; rw [sh.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    dsimp only [bind, Option.bind, IntKind.signed]; rw [hbv'_ti]
  have hbb'_nf := StructAt.readNatField?_u16 sh.sAt rfl fd_bi_buf (by vc_field_vals_tac) rfl
  exact ⟨rfl, rfl, sh.libGlobalsOk hlib,
    stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext, pend0, bv0, pend', bv',
    biBuf', pblk0, pblk', ltreeLen, dtreeLen, rfl, hlt_lim, hdt_lim,
    hpb_f, hpbsz_f, hpend0_f, hbv0_f, hlb_f, hsn_f, hp0, hlt_rd, hdt_rd, sh,
    hpend'_f, hbv'_nf, hbv'_if, hbb'_nf, hbv'1, hbv'16, hbits', hcap',
    sh.pendMono, sh.pendLe, fun _ => by omega, fun _ => by omega,
    fun fld hnw => sh.readField?_unchanged (internalStateSchemaComplete_of_init h) hs0 hnw,
    hp', hmeta_p, fun i hi => hout_p i (by omega), hcon_p,
    fun hinit_b i hi => by
      by_cases hlt0 : i < pend0
      · rw [hout_p i (by omega)]; exact hinit_b i hlt0
      · exact hcon_p i (by omega) hi,
    sh.eff_blocks_both, sh.framePreserved (fun b hb => hb.imp id (·.2)), sh.noHeapLeak⟩

private structure CompressLoopCtx (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState)
    (stBid pbufBid ltBid dtBid : BlockId) (ltOff dtOff pbsz litBuf symNext pend0 bv0 : Nat)
    (sblk0 pblk0 : Block) (ltreeLen dtreeLen : Nat → Nat) : Prop where
  lib0 : LibGlobalsOk prog gEnv m0 os0 s0.mem s0.os
  lu_s : s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))
  lu_l : s0.regs.lookup "ltree" = some (.ptr ltBid (Int64.ofNat ltOff), .ptr ctDataConstTy)
  lu_d : s0.regs.lookup "dtree" = some (.ptr dtBid (Int64.ofNat dtOff), .ptr ctDataConstTy)
  hs0 : s0.mem.blocks stBid = some sblk0
  hsrw0 : sblk0.perm = .rw
  hp0 : s0.mem.blocks pbufBid = some pblk0
  hprw0 : pblk0.perm = .rw
  hpb_f : readField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "pending_buf" = some (.ptr pbufBid 0)
  hpbsz_f : readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbsz
  hpend0_f : readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "pending" = some pend0
  hbv0_f : readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "bi_valid" = some bv0
  hlb_f : readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "lit_bufsize" = some litBuf
  hsn_f : readNatField? prog.tags s0.mem (.ptr stBid 0) "internal_state" "sym_next" = some symNext
  hsbuf_rv0 : Sem.readVal prog.tags s0.mem stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
    some (.ptr pbufBid (Int64.ofNat litBuf))
  hsn_rv0 : Sem.readVal prog.tags s0.mem stBid 5900 (.int .u32) = some (.int .u32 (bvu32 symNext))
  tbls0 : CompressTablesOk prog gEnv s0.mem
  ltOk0 : TreeTableOk prog.tags s0.mem stBid pbufBid ltBid ltOff 286 (fun i => 0 < symLtreeFreq pblk0 litBuf (symNext / 3) i) ltreeLen
  dtOk0 : TreeTableOk prog.tags s0.mem stBid pbufBid dtBid dtOff 30 (fun i => 0 < symDtreeFreq pblk0 litBuf (symNext / 3) i) dtreeLen
  bv0_le : bv0 ≤ 16
  sn_mod3 : symNext % 3 = 0
  lb_sn_le : litBuf + symNext ≤ pbsz
  pbsz_lt63 : pbsz < 2 ^ 63
  sn_lt31 : symNext < 2 ^ 31
  sym_bytes : ∀ j < symNext, ∃ u : UInt8, pblk0.bytes (litBuf + j) = .byte u
  sym_dist : ∀ j < symNext / 3, symDistAt pblk0 litBuf j ≤ 32768
  no_ovl : ∀ j < symNext / 3, pend0 + (bv0 + symPrefixBits ltreeLen dtreeLen pblk0 litBuf j) / 8 ≤ litBuf + 3 * j
  cap_tot : 8 * pend0 + bv0 + symPrefixBits ltreeLen dtreeLen pblk0 litBuf (symNext / 3) + ltreeLen 256 ≤ 8 * pbsz

private def CompressStageState (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (s0 sCur : SymState) (k : Nat) : Prop :=
  ∃ (stBid pbufBid ltBid dtBid : BlockId) (ltOff dtOff pbsz litBuf symNext pend0 bv0 pend bv : Nat)
    (biBuf : BV16) (sblk0 pblk0 : Block) (ltreeLen dtreeLen : Nat → Nat) (vExtra vCode vLc vDist : Val),
    CompressLoopCtx prog gEnv m0 os0 s0 stBid pbufBid ltBid dtBid ltOff dtOff pbsz litBuf symNext pend0 bv0 sblk0 pblk0 ltreeLen dtreeLen ∧
    k ≤ symNext / 3 ∧ sCur.stack = [] ∧ sCur.os = s0.os ∧
    sCur.regs = compressRegs stBid ltBid ltOff dtBid dtOff vExtra vCode (.int .u32 (bvu32 (3 * k))) vLc vDist ∧
    bv ≤ 16 ∧ 8 * pend + bv = 8 * pend0 + bv0 + symPrefixBits ltreeLen dtreeLen pblk0 litBuf k ∧
    BitStreamHeap prog.tags s0.mem s0.os sCur.mem s0.os stBid pbufBid pbsz pend0 pend biBuf bv ["bi_buf", "bi_valid", "pending"]

private def symNextOfState (prog : Prog) (s : SymState) : Nat :=
  match s.regs.lookup "s" with
  | some (.ptr stBid _, _) =>
    match Sem.readVal prog.tags s.mem stBid 5900 (.int .u32) with | some (.int .u32 bvSn) => bvSn.toNat | _ => 0
  | _ => 0

private def compressLoopMeas (prog : Prog) (s1 : SymState) : Nat :=
  match s1.regs.lookup "sx" with | some (.int .u32 bvSx, _) => symNextOfState prog s1 - bvSx.toNat | _ => 0

private def compressLoopAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : LoopAnn where
  inv := fun s0 n s1 =>
    ∃ k : Nat, CompressStageState prog gEnv m0 os0 s0 s1 k ∧ 3 * k < symNextOfState prog s1 ∧ n = compressLoopMeas prog s1
  meas := compressLoopMeas prog

private def compressBlockAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt { loops := fun | 0 => some (compressLoopAnn prog gEnv m0 os0) | _ => none } treesTU_fn_compress_block.body

private theorem compressBlockAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (compressBlockAnn prog gEnv m0 os0).erase = treesTU_fn_compress_block.body :=
  erase_annotateCStmt _ treesTU_fn_compress_block.body

private theorem st_readVal_5888_5900_unchanged {tags : TypeEnv} {mInit mCur : Mem} {osInit os : OSState}
    {stBid pbufBid : BlockId} {pbsz pend0 pend : Nat} {biBuf : BV16} {bv : Nat} {sblk0 : Block}
    (sh : BitStreamHeap tags mInit osInit mCur os stBid pbufBid pbsz pend0 pend biBuf bv ["bi_buf", "bi_valid", "pending"])
    (hs0 : mInit.blocks stBid = some sblk0) :
    Sem.readVal tags mCur stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      Sem.readVal tags mInit stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) ∧
    Sem.readVal tags mCur stBid 5900 (.int .u32) = Sem.readVal tags mInit stBid 5900 (.int .u32) := by
  refine ⟨sh.readVal_st_unchanged_range hs0 (fun j hj => ?_), sh.readVal_st_unchanged_range hs0 (fun j hj => ?_)⟩
  · rw [sizeofTy_ptr] at hj; rw [show (5888 : Int64).toInt.toNat = 5888 by decide]
    exact outsideStFields_of_bitStream hw_bs_compress (by omega) (by omega)
  · rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 by decide]
    exact outsideStFields_of_bitStream hw_bs_compress (by omega) (by omega)

private theorem readVal_u32_of_readNatField?_tr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty = .typedef "uInt" (.int .u32))
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧ Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) (.int .u32) = some (.int .u32 (bvu32 n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf; rw [hfty] at hrd
    have hrd' : Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) (.int .u32) = some val := by simpa [Sem.readVal, CTy.unqual] using hrd
    have hinv : ∃ bv : BitVec IntKind.u32.bits, val = .int .u32 bv := by
      unfold Sem.readVal at hrd'; dsimp only [CTy.unqual, CTy.intKind?] at hrd'
      cases hb : m.blocks b with
      | none => rw [hb] at hrd'; cases hrd'
      | some blk =>
        rw [hb] at hrd'; dsimp only [bind, Option.bind] at hrd'
        cases hal : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off)) IntKind.u32.align with
        | false => rw [hal] at hrd'; simp [guard] at hrd'
        | true =>
          rw [hal] at hrd'; simp only [guard_true] at hrd'
          cases hrb : m.readBytes b (Int64.ofInt (off.toInt + fd.off)) IntKind.u32.bytes with
          | none => rw [hrb] at hrd'; cases hrd'
          | some bs =>
            rw [hrb] at hrd'; dsimp only [bind, Option.bind] at hrd'
            cases hdec : Mem.decodeInt .u32 bs with
            | none => rw [hdec] at hrd'; cases hrd'
            | some bv => rw [hdec] at hrd'; injection hrd' with hv; exact ⟨bv, hv.symm⟩
    obtain ⟨bv, rfl⟩ := hinv; rw [hrf] at hrn; dsimp only [bind, Option.bind, IntKind.signed] at hrn
    injection hrn with hn; subst hn
    have hbveq : bvu32 bv.toNat = bv := by
      dsimp only [bvu32, IntKind.bits] at bv ⊢
      exact BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt bv.isLt))
    exact ⟨by simpa [IntKind.bits] using bv.isLt, by rw [hbveq]; exact hrd'⟩

private theorem vc_finish_end_block {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState} {retTy : CTy} {kPost : ContPost} {s0 sEnd : SymState}
    {stBid ltBid dtBid : BlockId} {ltOff dtOff symNext : Nat} (h : InitLibzAllProps prog gEnv m0 os0)
    (hs0_lu_s : s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hs0_lu_l : s0.regs.lookup "ltree" = some (.ptr ltBid (Int64.ofNat ltOff), .ptr ctDataConstTy))
    (hs0_lu_d : s0.regs.lookup "dtree" = some (.ptr dtBid (Int64.ofNat dtOff), .ptr ctDataConstTy))
    (hstage : CompressStageState prog gEnv m0 os0 s0 sEnd (symNext / 3))
    (hsn_match : Sem.readVal prog.tags s0.mem stBid 5900 (.int .u32) = some (.int .u32 (bvu32 symNext)))
    (hsym_lt31 : symNext < 2 ^ 31) (hlt_lim : ltOff < 2 ^ 63) (hdt_lim : dtOff < 2 ^ 63)
    (hk : ∀ m', CompressBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .ptr ltBid (Int64.ofNat ltOff), .ptr dtBid (Int64.ofNat dtOff)] .void m' s0.os →
      kPost.normal { sEnd with mem := m' }) :
    vcStmtGen true prog cfg contracts gEnv retTy kPost sEnd (sendCodeAnn (.lit 256 .i32 .none .dec none) "ltree") := by
  rcases hstage with ⟨stBid', pbufBid, ltBid', dtBid', ltOff', dtOff', pbsz, litBuf, symNext',
    pend0, bv0, pendN, bvN, biBufN, sblk0, pblk0, ltreeLen, dtreeLen, vE, vC, vLc, vDist,
    ctx, _, hstkE, hosE, hregsE, _, hbitsN, shN⟩
  have hst_eq : stBid' = stBid := (Val.ptr.inj (Prod.mk.inj (Option.some.inj (ctx.lu_s.symm.trans hs0_lu_s))).1).1
  subst stBid'
  rcases Val.ptr.inj (Prod.mk.inj (Option.some.inj (ctx.lu_l.symm.trans hs0_lu_l))).1 with ⟨_, hloff_raw⟩; subst ltBid'
  have hltoff_eq : ltOff' = ltOff := by
    rcases ctx.ltOk0 with ⟨_, _, ⟨_, _, _, hl'⟩, _⟩; have hti := congrArg Int64.toInt hloff_raw
    rw [TreesBuild.int64_ofNat_toInt ltOff' (by omega), TreesBuild.int64_ofNat_toInt ltOff hlt_lim] at hti; omega
  subst ltOff'
  rcases Val.ptr.inj (Prod.mk.inj (Option.some.inj (ctx.lu_d.symm.trans hs0_lu_d))).1 with ⟨_, hdoff_raw⟩; subst dtBid'
  have hdtoff_eq : dtOff' = dtOff := by
    rcases ctx.dtOk0 with ⟨_, _, ⟨_, _, _, hl'⟩, _⟩; have hti := congrArg Int64.toInt hdoff_raw
    rw [TreesBuild.int64_ofNat_toInt dtOff' (by omega), TreesBuild.int64_ofNat_toInt dtOff hdt_lim] at hti; omega
  subst dtOff'
  have hsn_eq : symNext' = symNext := by
    have he := ctx.hsn_rv0.symm.trans hsn_match; injection he with hv; injection hv with _ hbv
    have htn := congrArg BitVec.toNat hbv; have hlt' := ctx.sn_lt31
    rw [bvu32_tn (by omega), bvu32_tn (by omega)] at htn; exact htn
  subst symNext'
  have hltOk := ctx.ltOk0.transfer ctx.hs0 shN; have hcap_tot := ctx.cap_tot
  refine vc_send_code_tracked (N := 286) (idx := 256) h.base.prog_tags_eq (hosE ▸ shN) hltOk
    (by rw [hregsE]; rfl) (by rw [hregsE]; rfl) (by decide) hstkE (by decide)
    (symLtreeFreq_pos_end pblk0 litBuf (symNext / 3)) (by omega)
    (fun _ _ => by rw [vcExprR_lit_mk]; exact ⟨rfl, rfl, rfl, .i32, _, rfl, rfl⟩)
    (fun m' pend' bv' biBuf' hbv'1 hbv'16 hbits' sh' => ?_)
  rcases ctx.ltOk0 with ⟨_, _, _, hlt_ent⟩; rcases ctx.dtOk0 with ⟨_, _, _, hdt_ent⟩
  exact hk m' (CompressBlockPost.of_bitStreamHeap h ctx.lib0 ctx.hs0 ctx.hp0 hlt_lim hdt_lim
    ctx.hpb_f ctx.hpbsz_f ctx.hpend0_f ctx.hbv0_f ctx.hlb_f ctx.hsn_f
    (fun i hi ha => by obtain ⟨_, _, _, _, _, hdl⟩ := hlt_ent i hi ha; exact hdl)
    (fun i hi ha => by obtain ⟨_, _, _, _, _, hdl⟩ := hdt_ent i hi ha; exact hdl)
    (hosE ▸ sh') hbv'1 hbv'16 (by omega) (by omega))

private theorem vc_compress_loop_cond {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState} {kLoop : ContPost} {s0 s2 : SymState} {k oldMeas : Nat}
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hnext_stage : CompressStageState prog gEnv m0 os0 s0 s2 (k + 1))
    (hold_meas : 3 * k < symNextOfState prog s0 ∧ oldMeas = symNextOfState prog s0 - 3 * k)
    (hexit : CompressStageState prog gEnv m0 os0 s0 s2 (symNextOfState prog s0 / 3) → kLoop.normal s2) :
    vcExprR prog cfg contracts gEnv s2 [] [] (.binary .lt (.var "sx") (.arrow (.var "s") "sym_next"))
      fun vc _ s3 _ _ => vcBranch vc
        (compressLoopMeas prog s3 < oldMeas ∧ (compressLoopAnn prog gEnv m0 os0).inv s0 (compressLoopMeas prog s3) s3)
        (kLoop.normal s3) := by
  rcases s2 with ⟨r2, stk2, m2, os2⟩; have hstage_keep := hnext_stage
  rcases hnext_stage with ⟨stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext,
    pend0, bv0, pend2, bv2, biBuf2, sblk0, pblk0, ltreeLen, dtreeLen, vE, vC, vLc, vDist,
    ctx, hk1_le, hstk2, hos2, hregs2, _, _, sh2⟩
  dsimp only at hstk2 hos2 hregs2; subst stk2 os2 r2
  obtain ⟨sblk2, hsb2, _, _, _, _, _⟩ := sh2.stBlk_meta ctx.hs0
  have hsn_lt31 := ctx.sn_lt31; have hsn_mod3 := ctx.sn_mod3
  have hsn_rv2 := (st_readVal_5888_5900_unchanged sh2 ctx.hs0).2.trans ctx.hsn_rv0
  have hsn_rv2_ty : Sem.readVal prog.tags m2 stBid 5900 (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (bvu32 symNext)) := by simpa [Sem.readVal, CTy.unqual] using hsn_rv2
  have hsn_n := bvu32_tn (by omega : symNext < 2 ^ 32); have hsx_n := bvu32_tn (by omega : 3 * (k + 1) < 2 ^ 32)
  have hsn_s0 : symNextOfState prog s0 = symNext := by unfold symNextOfState; rw [ctx.lu_s]; dsimp only; rw [ctx.hsn_rv0]; exact hsn_n
  rw [hsn_s0] at hold_meas hexit; rw [vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  refine vcExprR_stField_read htags rfl hsb2 fd_sym_next (fun _ _ hc => by cases hc) (by decide) hsn_rv2_ty ?_
  refine vcBin_u32_cmp (a := 3 * (k + 1)) (b := symNext) (Or.inr (Or.inr rfl)) rfl rfl rfl
    (by omega) (by omega) (bv_u32_valIntNum_id (bvu32 (3 * (k + 1)))) (bv_u32_valIntNum_id (bvu32 symNext)) ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hlt_next : 3 * (k + 1) < symNext
  · rw [cmpOrd_lt_true (a := ((3 * (k + 1) : Nat) : Int)) (b := (symNext : Int)) (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hsn_s2 : symNextOfState prog
        { regs := compressRegs stBid ltBid ltOff dtBid dtOff vE vC (.int .u32 (bvu32 (3 * (k + 1)))) vLc vDist,
          stack := [], mem := m2, os := s0.os } = symNext := by
      unfold symNextOfState; change (match Sem.readVal prog.tags m2 stBid 5900 (.int .u32) with
        | some (.int .u32 bvSn) => bvSn.toNat | _ => 0) = symNext
      rw [hsn_rv2]; exact hsn_n
    have hmeas2 : compressLoopMeas prog
        { regs := compressRegs stBid ltBid ltOff dtBid dtOff vE vC (.int .u32 (bvu32 (3 * (k + 1)))) vLc vDist,
          stack := [], mem := m2, os := s0.os } = symNext - 3 * (k + 1) := by
      unfold compressLoopMeas; rw [hsn_s2]; exact congrArg (symNext - ·) hsx_n
    exact ⟨by rw [hmeas2, hold_meas.2]; omega, k + 1, hstage_keep, by rw [hsn_s2]; exact hlt_next, rfl⟩
  · rw [cmpOrd_lt_false (a := ((3 * (k + 1) : Nat) : Int)) (b := (symNext : Int)) (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hk_eq : k + 1 = symNext / 3 := by omega
    rw [← hk_eq] at hexit; exact hexit hstage_keep

private abbrev compressLoopBodyAnn : AnnStmt :=
  .block (symTripleStmts
    (.ifStmt (.binary .eq (.var "dist") (.lit 0 .i32 .none .dec none))
      (.block [sendCodeAnn (.var "lc") "ltree"])
      (some (.block matchLenAndDistStmts))))

private theorem vc_compress_loop_step {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {gEnv : Env} {m0 : Mem} {os0 : OSState} {retTy : CTy} {kLoop : ContPost} {s0 : SymState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hexit : ∀ sEnd, CompressStageState prog gEnv m0 os0 s0 sEnd (symNextOfState prog s0 / 3) → kLoop.normal sEnd) :
    ∀ n s1, (compressLoopAnn prog gEnv m0 os0).inv s0 n s1 →
      let afterBody := fun s2 =>
        vcExprR prog cfg contracts gEnv s2 [] [] (.binary .lt (.var "sx") (.arrow (.var "s") "sym_next")) fun vc _ s3 _ _ =>
          vcBranch vc (compressLoopMeas prog s3 < n ∧ (compressLoopAnn prog gEnv m0 os0).inv s0 (compressLoopMeas prog s3) s3)
            (kLoop.normal s3)
      vcStmtGen true prog cfg contracts gEnv retTy
        { normal := afterBody, onBreak := kLoop.normal, onContinue := afterBody, onReturn := kLoop.onReturn,
          onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl compressLoopBodyAnn = false ∧ kLoop.onGoto lbl s3 }
        s1 compressLoopBodyAnn := by
  rintro n ⟨r1, stk1, m1, os1⟩ ⟨k, hstage, hk_lt_raw, rfl⟩; dsimp only
  rcases hstage with ⟨stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext,
    pend0, bv0, pend, bv, biBuf, sblk0, pblk0, ltreeLen, dtreeLen, vE, vC, vLc, vDist,
    ctx, hk_le, hstk1, hos1, hregs1, hbv_le, hbits_k, sh1⟩
  dsimp only at hstk1 hos1 hregs1 sh1; subst stk1 os1 r1
  obtain ⟨sblk1, hsb1, _, _, _, _, _⟩ := sh1.stBlk_meta ctx.hs0
  obtain ⟨hsbuf_eq, hsn_eq⟩ := st_readVal_5888_5900_unchanged sh1 ctx.hs0
  have hsbuf_rv1 := hsbuf_eq.trans ctx.hsbuf_rv0; have hsn_rv1 := hsn_eq.trans ctx.hsn_rv0
  have hsn_lt31 := ctx.sn_lt31; have hsn_mod3 := ctx.sn_mod3
  have hlb_sn_le := ctx.lb_sn_le; have hpbsz_lt63 := ctx.pbsz_lt63; have hcap_tot := ctx.cap_tot
  have hsn_n := bvu32_tn (by omega : symNext < 2 ^ 32); have hsx_n := bvu32_tn (by omega : 3 * k < 2 ^ 32)
  have hsn_s0 : symNextOfState prog s0 = symNext := by unfold symNextOfState; rw [ctx.lu_s]; dsimp only; rw [ctx.hsn_rv0]; exact hsn_n
  have hsn_s1 : symNextOfState prog
      { regs := compressRegs stBid ltBid ltOff dtBid dtOff vE vC (.int .u32 (bvu32 (3 * k))) vLc vDist,
        stack := [], mem := m1, os := s0.os } = symNext := by
    unfold symNextOfState; change (match Sem.readVal prog.tags m1 stBid 5900 (.int .u32) with
      | some (.int .u32 bvSn) => bvSn.toNat | _ => 0) = symNext
    rw [hsn_rv1]; exact hsn_n
  rw [hsn_s1] at hk_lt_raw; have hk_div : k < symNext / 3 := by omega
  have hold_meas : 3 * k < symNextOfState prog s0 ∧
      compressLoopMeas prog
        { regs := compressRegs stBid ltBid ltOff dtBid dtOff vE vC (.int .u32 (bvu32 (3 * k))) vLc vDist,
          stack := [], mem := m1, os := s0.os } = symNextOfState prog s0 - 3 * k := by
    rw [hsn_s0]; refine ⟨hk_lt_raw, ?_⟩; unfold compressLoopMeas; rw [hsn_s1]; exact congrArg (symNext - ·) hsx_n
  have hpend_no_ovl : pend ≤ litBuf + 3 * k := by have := ctx.no_ovl k hk_div; omega
  obtain ⟨pblk1, hpb1, _, hpbsz1, _, hout1⟩ := sh1.pbuf_post_facts ctx.hp0
  have hby_eq1 : ∀ off, litBuf + 3 * k ≤ off → pblk1.bytes off = pblk0.bytes off := fun off ho => hout1 off (by omega)
  have hlc_lt := symLcAt_lt_256 pblk0 litBuf k; have hd_le := ctx.sym_dist k hk_div
  have hpref_le : symPrefixBits ltreeLen dtreeLen pblk0 litBuf (k + 1) ≤
      symPrefixBits ltreeLen dtreeLen pblk0 litBuf (symNext / 3) := symPrefixBits_mono (by omega)
  rw [vcStmtGen_block_cons_mk]
  refine vc_read_sym_triple h.base.prog_tags_eq hsb1 hsbuf_rv1 hpb1 hby_eq1 ctx.sym_bytes (by omega) (by omega) (by omega) hsn_lt31 ?_
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_; rw [vcExprR_lit_mk]
  refine vcBin_u32_cmp (a := symDistAt pblk0 litBuf k) (b := 0) (Or.inl rfl) rfl rfl rfl (by omega) (by decide)
    (bv_u32_valIntNum_id (bvu32 (symDistAt pblk0 litBuf k))) rfl ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hd0 : symDistAt pblk0 litBuf k = 0
  · rw [cmpOrd_eq_true (b := ((0 : Nat) : Int)) (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hemit_lit : symPrefixBits ltreeLen dtreeLen pblk0 litBuf (k + 1) =
        symPrefixBits ltreeLen dtreeLen pblk0 litBuf k + ltreeLen (symLcAt pblk0 litBuf k) := by rw [symPrefixBits_succ]; simp [symEmitBits, hd0]
    have hltOk1 := ctx.ltOk0.transfer ctx.hs0 sh1
    have hlc_ti : (bvi32 (symLcAt pblk0 litBuf k : Int)).toInt = (symLcAt pblk0 litBuf k : Int) := bv32_ti_ofNat (by omega)
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
    refine vc_send_code_tracked (N := 286) (idx := symLcAt pblk0 litBuf k) h.base.prog_tags_eq sh1 hltOk1
      rfl rfl (by decide) rfl (by omega) (symLtreeFreq_pos_lit hk_div hd0) (by omega)
      (fun r' hr' => vcR_var (hr' "lc" (by decide)) (by decide) Val.noConfusion
        ⟨rfl, rfl, rfl, .i32, _, rfl, by simp only [show IntKind.i32.signed = true from rfl, ↓reduceIte, hlc_ti]⟩)
      (fun m2 pend2 bv2 biBuf2 _ hbv2_16 hbits2 sh2 => ?_)
    dsimp only [SymState.exitBlock]
    simp only [compressRegs, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact vc_compress_loop_cond h.base.prog_tags_eq
      ⟨stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext, pend0, bv0, pend2, bv2, biBuf2, sblk0, pblk0, ltreeLen, dtreeLen,
        vE, vC, .int .i32 (bvi32 (symLcAt pblk0 litBuf k : Int)), .int .u32 (bvu32 (symDistAt pblk0 litBuf k)),
        ctx, by omega, rfl, rfl, rfl, hbv2_16, by omega, sh2⟩ hold_meas (hexit _)
  · rw [cmpOrd_eq_false (b := ((0 : Nat) : Int)) (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hemit_m : symPrefixBits ltreeLen dtreeLen pblk0 litBuf (k + 1) =
        symPrefixBits ltreeLen dtreeLen pblk0 litBuf k +
          (ltreeLen (lengthCodeNat (symLcAt pblk0 litBuf k) + 257) + extraLbitsAt (lengthCodeNat (symLcAt pblk0 litBuf k)) +
            dtreeLen (distCodeOf (symDistAt pblk0 litBuf k - 1)) + extraDbitsAt (distCodeOf (symDistAt pblk0 litBuf k - 1))) := by
      rw [symPrefixBits_succ]; simp [symEmitBits, hd0]
    rw [vcStmtGen_block_cons_mk]
    refine vc_emit_match_len h.base.prog_tags_eq ctx.hs0 ctx.hsrw0 ctx.hp0 ctx.hprw0 ctx.tbls0 ctx.ltOk0 sh1
      hlc_lt (symLtreeFreq_pos_match hk_div hd0) (by omega) (fun m2 pend2 bv2 biBuf2 vLc2 _ _ hbits2 sh2 => ?_)
    refine vc_emit_match_dist h.base.prog_tags_eq ctx.hs0 ctx.hsrw0 ctx.hp0 ctx.hprw0 ctx.tbls0 ctx.dtOk0 sh2
      (by omega) hd_le (symDtreeFreq_pos_match hk_div hd0) (by omega) (fun m4 pend4 bv4 biBuf4 vDist4 _ hbv4_16 hbits4 sh4 => ?_)
    dsimp only [SymState.exitBlock]
    simp only [compressRegs, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact vc_compress_loop_cond h.base.prog_tags_eq
      ⟨stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext, pend0, bv0, pend4, bv4, biBuf4, sblk0, pblk0, ltreeLen, dtreeLen,
        .int .i32 (bvi32 (extraDbitsAt (distCodeOf (symDistAt pblk0 litBuf k - 1)) : Int)),
        .int .u32 (bvu32 (distCodeOf (symDistAt pblk0 litBuf k - 1))), vLc2, vDist4,
        ctx, by omega, rfl, rfl, rfl, hbv4_16, by omega, sh4⟩ hold_meas (hexit _)

private theorem vcStmtList_decl_reg_none {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {r : RegEnv} {m : Mem} {os : OSState}
    {nm : String} {ik : IntKind} {s2 : AnnStmt} {rest : List AnnStmt}
    (hsz : max 1 ik.bytes < ptrDiffLimit) (hal : 0 < max 1 ik.align)
    (hnext : vcStmtListGen true prog cfg contracts baseEnv retTy k
      { regs := (nm, .undef, .int ik) :: r, stack := [], mem := m, os := os } (s2 :: rest)) :
    vcStmtListGen true prog cfg contracts baseEnv retTy k
      { regs := r, stack := [], mem := m, os := os } (.decl ⟨nm, .int ik, false, none⟩ :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk]
  refine ⟨by rw [sizeofTy_int]; exact hsz, by rw [alignofTy_int]; exact hal, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; exact hnext

theorem compressBlock_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      treesTU_fn_compress_block (compressBlockAnn prog gEnv m0 os0)
      (CompressBlockPre prog gEnv m0 os0) (CompressBlockPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext,
    pend0, bv0, biBuf0, pblk0, ltreeLen, dtreeLen, rfl, hne, hs_at,
    hpb_f, hpbsz_f, hpend0_f, hbb0_f, hbv0_f, hsbuf_f, hlb_f, hsn_f,
    hbv0_le, hsn_mod3, hlb_sn_le, hpbsz_lt63, hsn_lt31,
    hp0, hprw0, hpbsz_sz, hsym_bytes, hsym_dist, hltOk0, hdtOk0, hno_ovl, hcap_tot⟩
  have hok := internalStateLayoutOK_of_init h
  rcases hs_at.cell with ⟨sblk0, hs0, hsrw_fn, _⟩; have hsrw0 : sblk0.perm = .rw := hsrw_fn rfl
  have hlt_lim : ltOff < 2 ^ 63 := by rcases hltOk0 with ⟨_, _, ⟨_, _, _, hl⟩, _⟩; omega
  have hdt_lim : dtOff < 2 ^ 63 := by rcases hdtOk0 with ⟨_, _, ⟨_, _, _, hl⟩, _⟩; omega
  have hpb_rv : Sem.readVal prog.tags m stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr pbufBid 0) := by simpa [bv_toInt_zero] using readVal_of_readField?_schema hok rfl fd_pending_buf hpb_f
  have hpend0_rv : Sem.readVal prog.tags m stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits pend0)) := by
    obtain ⟨_, hr⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hpend0_f; simpa [bv_toInt_zero] using hr
  have hbb0_rv : Sem.readVal prog.tags m stBid 5936 (.typedef "ush" (.int .u16)) =
      some (.int .u16 (BitVec.ofNat IntKind.u16.bits biBuf0)) := by
    obtain ⟨_, hr⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl hbb0_f; simpa [bv_toInt_zero] using hr
  have hbv0_rv : Sem.readVal prog.tags m stBid 5940 (.int .i32) = some (.int .i32 (bvi32 (bv0 : Int))) := by
    obtain ⟨_, hr⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv0_f; simpa [bv_toInt_zero] using hr
  have hsbuf_rv0 : Sem.readVal prog.tags m stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)) := by simpa [bv_toInt_zero] using readVal_of_readField?_schema hok rfl fd_sym_buf hsbuf_f
  have hsn_rv0 : Sem.readVal prog.tags m stBid 5900 (.int .u32) = some (.int .u32 (bvu32 symNext)) := by
    obtain ⟨_, hr⟩ := readVal_u32_of_readNatField?_tr hok rfl fd_sym_next rfl hsn_f; simpa [bv_toInt_zero] using hr
  have hsn_rv0_ty : Sem.readVal prog.tags m stBid 5900 (.typedef "uInt" (.int .u32)) =
      some (.int .u32 (bvu32 symNext)) := by simpa [Sem.readVal, CTy.unqual] using hsn_rv0
  have hsn_n := bvu32_tn (by omega : symNext < 2 ^ 32)
  have sh0 := (BitStreamHeap.init (os := os) hne hs_at hpb_rv hpend0_rv hbb0_rv hbv0_rv
    ⟨pblk0, hp0, hprw0, hpbsz_sz⟩ (by omega) hbv0_le).widen_written (w2 := ["bi_buf", "bi_valid", "pending"]) (fun _ hc => by cases hc)
  have htbls0 := compressTablesOk_of_libGlobalsOk h hlib
  dsimp only [treesTU_fn_compress_block, compressBlockAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  refine vcStmtList_decl_reg_none (by decide) (by decide) ?_
  refine vcStmtList_decl_reg_none (by decide) (by decide) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]; dsimp only [CTy.stripConst]
  refine vcCast_int_pure (k2 := .u32) rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide, rfl, ⟨_, rfl⟩, fun _ hsx => ?_⟩
  subst hsx; rw [vcDeclList_nil_mk]; dsimp only
  rw [show BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)) = bvu32 0 from rfl]
  refine vcStmtList_decl_reg_none (by decide) (by decide) ?_
  refine vcStmtList_decl_reg_none (by decide) (by decide) ?_
  let sLoop0 : SymState :=
    { regs := compressRegs stBid ltBid ltOff dtBid dtOff .undef .undef (.int .u32 (bvu32 0)) .undef .undef, stack := [], mem := m, os := os }
  have ctx0 : CompressLoopCtx prog gEnv m0 os0 sLoop0 stBid pbufBid ltBid dtBid
      ltOff dtOff pbsz litBuf symNext pend0 bv0 sblk0 pblk0 ltreeLen dtreeLen :=
    ⟨hlib, rfl, rfl, rfl, hs0, hsrw0, hp0, hprw0, hpb_f, hpbsz_f, hpend0_f, hbv0_f, hlb_f, hsn_f,
      hsbuf_rv0, hsn_rv0, htbls0, hltOk0, hdtOk0, hbv0_le, hsn_mod3, hlb_sn_le, hpbsz_lt63, hsn_lt31,
      hsym_bytes, hsym_dist, hno_ovl, hcap_tot⟩
  have hstage0 : CompressStageState prog gEnv m0 os0 sLoop0 sLoop0 0 :=
    ⟨stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext, pend0, bv0, pend0, bv0, bvu16 biBuf0, sblk0, pblk0,
      ltreeLen, dtreeLen, .undef, .undef, .undef, .undef, ctx0, Nat.zero_le _, rfl, rfl, rfl, hbv0_le, by simp, sh0⟩
  have hsn_loop0 : symNextOfState prog sLoop0 = symNext := by
    unfold symNextOfState; change (match Sem.readVal prog.tags m stBid 5900 (.int .u32) with
      | some (.int .u32 bvSn) => bvSn.toNat | _ => 0) = symNext
    rw [hsn_rv0]; exact hsn_n
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_stField_read h.base.prog_tags_eq rfl hs0 fd_sym_next (fun _ _ hc => by cases hc) (by decide) hsn_rv0_ty ?_
  rw [vcExprR_lit_mk]
  refine vcBin_u32_cmp (a := symNext) (b := 0) (Or.inr (Or.inl rfl)) rfl rfl rfl
    (by omega) (by decide) (bv_u32_valIntNum_id (bvu32 symNext)) rfl ?_
  dsimp only [vcBranch, vcTruthy]
  by_cases hsn0 : symNext = 0
  · rw [cmpOrd_ne_false (b := ((0 : Nat) : Int)) (by omega), show (if false = true then (1 : BV32) else 0) = 0 from rfl]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩; rw [vcStmtListGen_singleton_mk]
    refine vc_finish_end_block (s0 := sLoop0) (sEnd := sLoop0) h ctx0.lu_s ctx0.lu_l ctx0.lu_d
      (by simpa [hsn0] using hstage0) hsn_rv0 hsn_lt31 hlt_lim hdt_lim (fun m' hpost => ?_)
    dsimp only [sLoop0, SymState.exitBlock, SymState.exitFn]
    simp only [List.length_nil, Nat.reduceSub, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hpost
  · rw [cmpOrd_ne_true (b := ((0 : Nat) : Int)) (by omega), show (if true = true then (1 : BV32) else 0) = 1 from rfl]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    refine vcStmtGen_doWhileLoop_intro ⟨0, hstage0, by change 3 * 0 < symNextOfState prog sLoop0; rw [hsn_loop0]; omega, rfl⟩
      (vc_compress_loop_step (s0 := sLoop0) h (fun sEnd hstage_raw => ?_))
    rw [hsn_loop0] at hstage_raw; dsimp only; rw [vcStmtListGen_singleton_mk]
    refine vc_finish_end_block (s0 := sLoop0) (sEnd := sEnd) h ctx0.lu_s ctx0.lu_l ctx0.lu_d
      hstage_raw hsn_rv0 hsn_lt31 hlt_lim hdt_lim (fun m' hpost => ?_)
    rcases hstage_raw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstkE, hosE, _⟩
    rcases sEnd with ⟨rE, stkE, mE, osE⟩; dsimp only at hstkE hosE; subst stkE; subst hosE
    dsimp only [SymState.exitBlock, SymState.exitFn]
    simp only [List.length_nil, Nat.reduceSub, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
    exact hpost

noncomputable def compressBlockSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      treesTU_fn_compress_block (CompressBlockPre prog gEnv m0 os0) (FrozenCompressBlockPost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    treesTU_fn_compress_block (compressBlockAnn prog gEnv m0 os0)
    (CompressBlockPre prog gEnv m0 os0) (CompressBlockPost prog gEnv m0 os0)
    h.prog_fns_compress_block (compressBlockAnn_erase prog gEnv m0 os0)
    (fun p hp => by simp [treesTU_fn_compress_block] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1⟩) ?heff ?hext ?hpre ?hdrop (compressBlock_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨_, stBid, pbufBid, _, _, _, _, _, _, _, _, _, _, pblk_c, _, _, rfl, _, hs_at_c, hpb_c, _, _, _, _, _, _, _, _, _, _, _, _, hp_c, _⟩
      ⟨_, _, _, stBid', pbufBid', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, harg, _, _, hpb_m, _, _, _, _, _, _, _, _, sh, _⟩
    injection harg with h1 _; injection h1 with hst_eq _; subst stBid'
    rcases hs_at_c.blk_some with ⟨s0, hs0_c⟩
    have hst_not := hslot.not_mem_of_some hs0_c; have hpbuf_not := hslot.not_mem_of_some hp_c
    have hpb_eq : pbufBid' = pbufBid := by
      have hm_pb := (readField?_congr_block prog.tags (hslot.agree stBid hst_not)).trans hpb_c
      have he := hpb_m.symm.trans hm_pb; injection he with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    exact ⟨[], fun b => b = stBid ∨ b = pbufBid, fun _ => False, fun _ => False, sh.eff_blocks_both,
      fun x hx => ⟨touchesBlock_nil x, fun h => by rcases h with rfl | rfl; exact hst_not hx; exact hpbuf_not hx⟩⟩
  case hext =>
    rintro m0' m1 m2 os0' os' args rv hnb hblks
      ⟨hrv, hos, hlib', stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext,
        pend0, bv0, pend', bv', biBuf', pblk0, pblk', ltreeLen, dtreeLen,
        harg, hlt_lim, hdt_lim, hpb_f, hpbsz_f, hpend0_f, hbv0_f, hlb_f, hsn_f, hp0,
        hlt_rd, hdt_rd, sh, hpend'_f, hbv'_nf, hbv'_if, hbb'_nf,
        hbv'1, hbv'16, hbits', hcap', hp_mono, hp_le, h8, h16, hun, hp', hmeta_p, hout_p, hcon_p, hall_p, heff, hfp, hnhl⟩
    exact ⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib',
      stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext, pend0, bv0, pend', bv', biBuf', pblk0, pblk', ltreeLen, dtreeLen,
      harg, hlt_lim, hdt_lim, hpb_f, hpbsz_f, hpend0_f, hbv0_f, hlb_f, hsn_f, hp0, hlt_rd, hdt_rd, sh.of_mem_ext hnb hblks,
      (readNatField?_congr_block prog.tags (hblks stBid)).trans hpend'_f,
      (readNatField?_congr_block prog.tags (hblks stBid)).trans hbv'_nf,
      (readIntField?_congr_block prog.tags (hblks stBid)).trans hbv'_if,
      (readNatField?_congr_block prog.tags (hblks stBid)).trans hbb'_nf,
      hbv'1, hbv'16, hbits', hcap', hp_mono, hp_le, h8, h16,
      fun fld hnw => (readField?_congr_block prog.tags (hblks stBid)).trans (hun fld hnw),
      (hblks pbufBid).trans hp', hmeta_p, hout_p, hcon_p, hall_p,
      localEffect_of_mem_ext heff hnb hblks, FramePreserved.congr_blocks_right hblks hfp, NoHeapLeak.congr_blocks_right hblks hnhl⟩
  case hpre =>
    rintro m_clean m os args bs hslot
      ⟨hlib, stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext, pend0, bv0, biBuf0, pblk0, ltreeLen, dtreeLen,
        rfl, hne, hs_at, hpb_f, hpbsz_f, hpend0_f, hbb0_f, hbv0_f, hsbuf_f, hlb_f, hsn_f,
        hbv0_le, hsn_mod3, hlb_sn_le, hpbsz_lt63, hsn_lt31, hp0, hprw0, hpbsz_sz, hsym_bytes, hsym_dist, hltOk0, hdtOk0, hno_ovl, hcap_tot⟩
    rcases hs_at.blk_some with ⟨s0, hs0_c⟩
    rcases hltOk0 with ⟨hlt_ne, hlt_r, ⟨ltblk, hltb_c, hltsz, hltlim⟩, hlt_ent⟩
    rcases hdtOk0 with ⟨hdt_ne, hdt_r, ⟨dtblk, hdtb_c, hdtsz, hdtlim⟩, hdt_ent⟩
    have hst_eq := hslot.agree stBid (hslot.not_mem_of_some hs0_c)
    have hpb_eq := hslot.agree pbufBid (hslot.not_mem_of_some hp0)
    have hlt_eq := hslot.agree ltBid (hslot.not_mem_of_some hltb_c)
    have hdt_eq := hslot.agree dtBid (hslot.not_mem_of_some hdtb_c)
    exact ⟨hslot.libGlobalsOk hlib, stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, pbsz, litBuf, symNext,
      pend0, bv0, biBuf0, pblk0, ltreeLen, dtreeLen, rfl, hne, hs_at.of_blocks_eq hst_eq,
      (readField?_congr_block prog.tags hst_eq).trans hpb_f, (readNatField?_congr_block prog.tags hst_eq).trans hpbsz_f,
      (readNatField?_congr_block prog.tags hst_eq).trans hpend0_f, (readNatField?_congr_block prog.tags hst_eq).trans hbb0_f,
      (readNatField?_congr_block prog.tags hst_eq).trans hbv0_f, (readField?_congr_block prog.tags hst_eq).trans hsbuf_f,
      (readNatField?_congr_block prog.tags hst_eq).trans hlb_f, (readNatField?_congr_block prog.tags hst_eq).trans hsn_f,
      hbv0_le, hsn_mod3, hlb_sn_le, hpbsz_lt63, hsn_lt31, hpb_eq.trans hp0, hprw0, hpbsz_sz, hsym_bytes, hsym_dist,
      TreeTableOk.of_blocks_eq ⟨hlt_ne, hlt_r, ⟨ltblk, hltb_c, hltsz, hltlim⟩, hlt_ent⟩ hlt_eq,
      TreeTableOk.of_blocks_eq ⟨hdt_ne, hdt_r, ⟨dtblk, hdtb_c, hdtsz, hdtlim⟩, hdt_ent⟩ hdt_eq, hno_ovl, hcap_tot⟩
  case hdrop =>
    rintro m_clean m m_after os os' args rv bs hslot _
      ⟨hlib_c, stBid, pbufBid, ltBid, dtBid, ltOff, dtOff, _, _, _, _, _, _, pblk_c, _, _, rfl,
        _, hs_at_c, hpb_c, _, _, _, _, _, _, _, _, _, _, _, _, hp_c, _, _, _, _, hltOk_c, hdtOk_c, _⟩
      ⟨hrv, hos, _, stBid', pbufBid', ltBid', dtBid', ltOff', dtOff', pbsz, litBuf, symNext,
        pend0, bv0, pend', bv', biBuf', pblk0, _, ltreeLen, dtreeLen,
        harg, hlt_lim', hdt_lim', hpb_m, hpbsz_m, hpend0_m, hbv0_m, hlb_m, hsn_m, hp_m, hlt_rd, hdt_rd, sh, _, _, _, _, hbv'1, hbv'16, hbits', hcap', _⟩
    subst hrv hos; injection harg with h1 h2; injection h1 with hst_eq _; subst stBid'
    injection h2 with h21 h22; rcases Val.ptr.inj h21 with ⟨_, hloff_raw⟩; subst ltBid'
    injection h22 with h31 _; rcases Val.ptr.inj h31 with ⟨_, hdoff_raw⟩; subst dtBid'
    rcases hs_at_c.blk_some with ⟨s0, hs0_c⟩
    rcases hltOk_c with ⟨_, _, ⟨ltblk, hltb_c, _, hltlim_c⟩, _⟩; rcases hdtOk_c with ⟨_, _, ⟨dtblk, hdtb_c, _, hdtlim_c⟩, _⟩
    have hltoff_eq : ltOff' = ltOff := by
      have hti := congrArg Int64.toInt hloff_raw
      rw [TreesBuild.int64_ofNat_toInt ltOff' hlt_lim', TreesBuild.int64_ofNat_toInt ltOff (by omega)] at hti; omega
    subst ltOff'
    have hdtoff_eq : dtOff' = dtOff := by
      have hti := congrArg Int64.toInt hdoff_raw
      rw [TreesBuild.int64_ofNat_toInt dtOff' hdt_lim', TreesBuild.int64_ofNat_toInt dtOff (by omega)] at hti; omega
    subst dtOff'
    have hst_not := hslot.not_mem_of_some hs0_c; have hpbuf_not := hslot.not_mem_of_some hp_c
    have hlt_not := hslot.not_mem_of_some hltb_c; have hdt_not := hslot.not_mem_of_some hdtb_c
    have hst_c := hslot.agree stBid hst_not; have hpb_c_eq := hslot.agree pbufBid hpbuf_not
    have hlt_c := hslot.agree ltBid hlt_not; have hdt_c := hslot.agree dtBid hdt_not
    have hpb_eq : pbufBid' = pbufBid := by
      have hm_pb := (readField?_congr_block prog.tags hst_c).trans hpb_c
      have he := hpb_m.symm.trans hm_pb; injection he with hp; exact (Val.ptr.inj hp).1
    subst pbufBid'
    exact CompressBlockPost.of_bitStreamHeap h hlib_c hs0_c (hpb_c_eq.symm.trans hp_m) hlt_lim' hdt_lim'
      ((readField?_congr_block prog.tags hst_c.symm).trans hpb_m)
      ((readNatField?_congr_block prog.tags hst_c.symm).trans hpbsz_m)
      ((readNatField?_congr_block prog.tags hst_c.symm).trans hpend0_m)
      ((readNatField?_congr_block prog.tags hst_c.symm).trans hbv0_m)
      ((readNatField?_congr_block prog.tags hst_c.symm).trans hlb_m)
      ((readNatField?_congr_block prog.tags hst_c.symm).trans hsn_m)
      (fun i hi ha => (readVal_eq_of_blocks_eq prog.tags hlt_c.symm _ _).trans (hlt_rd i hi ha))
      (fun i hi ha => (readVal_eq_of_blocks_eq prog.tags hdt_c.symm _ _).trans (hdt_rd i hi ha))
      (sh.dropBlks_step hslot hst_not hpbuf_not) hbv'1 hbv'16 hbits' hcap'

/-! ## 5. Static-Tree & `DeflateStateInvCore` Bridges for `_tr_flush_block` -/

private theorem static_ltree_bounds_check :
    (List.range 286).all (fun i => decide (staticLtreeVals[i]!.1 < 2 ^ 15 ∧ 1 ≤ staticLtreeVals[i]!.2 ∧ staticLtreeVals[i]!.2 ≤ 15)) = true := by
  decide

private theorem static_dtree_bounds_check :
    (List.range 30).all (fun i => decide (staticDtreeVals[i]!.1 < 2 ^ 15 ∧ staticDtreeVals[i]!.2 = 5)) = true := by decide

theorem staticTrees_treeTableOk {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {stBid pbufBid : BlockId} {sblk pblk : Block} {activeL activeD : Nat → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw) (hpb : m.blocks pbufBid = some pblk) (hprw : pblk.perm = .rw) :
    ∃ b_slt b_sdt,
      gEnv.lookup "static_ltree" = some (b_slt, ctDataConstTy.array (some 288)) ∧
      gEnv.lookup "static_dtree" = some (b_sdt, ctDataConstTy.array (some 30)) ∧
      TreeTableOk prog.tags m stBid pbufBid b_slt 0 286 activeL (fun i => staticLtreeVals[i]!.2) ∧
      TreeTableOk prog.tags m stBid pbufBid b_sdt 0 30 activeD (fun _ => 5) := by
  obtain ⟨b_slt, blk_l, hlu_l, hb0_l, hro_l, _, hsz_l, _, _, hrd_l⟩ := h.static_ltree_prop
  obtain ⟨b_sdt, blk_d, hlu_d, hb0_d, hro_d, _, hsz_d, _, _, hrd_d⟩ := h.static_dtree_prop
  have hbm_l := libGlobals_ro_block_eq h hlib hb0_l hro_l; have hbm_d := libGlobals_ro_block_eq h hlib hb0_d hro_d
  have hne_l_pb : b_slt ≠ pbufBid := fun he => by subst b_slt; rw [hbm_l] at hpb; cases hpb; rw [hprw] at hro_l; cases hro_l
  have hne_l_st : b_slt ≠ stBid := fun he => by subst b_slt; rw [hbm_l] at hsb; cases hsb; rw [hsrw] at hro_l; cases hro_l
  have hne_d_pb : b_sdt ≠ pbufBid := fun he => by subst b_sdt; rw [hbm_d] at hpb; cases hpb; rw [hprw] at hro_d; cases hro_d
  have hne_d_st : b_sdt ≠ stBid := fun he => by subst b_sdt; rw [hbm_d] at hsb; cases hsb; rw [hsrw] at hro_d; cases hro_d
  refine ⟨b_slt, b_sdt, hlu_l, hlu_d, ?_, ?_⟩
  · refine ⟨hne_l_pb, fun he => absurd he hne_l_st, ⟨blk_l, hbm_l, by omega, by decide⟩, fun i hi _ => ?_⟩
    obtain ⟨hfc_lt, hl1, hl15⟩ := of_decide_eq_true (List.all_eq_true.mp static_ltree_bounds_check i (List.mem_range.mpr hi))
    obtain ⟨fc, dl, hfc0, hdl0, rfl, rfl, _, _⟩ := hrd_l i (by omega)
    have hfc_n : (BitVec.ofNat 16 staticLtreeVals[i]!.1).toNat < 2 ^ 15 := by rw [bv16_tn_ofNat (by omega)]; exact hfc_lt
    dsimp only [bvu16, IntKind.bits]
    exact ⟨hl1, hl15, _, hfc_n,
      (readVal_eq_of_blocks_eq prog.tags (hbm_l.trans hb0_l.symm) _ _).trans (by simpa using hfc0),
      (readVal_eq_of_blocks_eq prog.tags (hbm_l.trans hb0_l.symm) _ _).trans (by simpa using hdl0)⟩
  · refine ⟨hne_d_pb, fun he => absurd he hne_d_st, ⟨blk_d, hbm_d, by omega, by decide⟩, fun i hi _ => ?_⟩
    obtain ⟨hfc_lt, hdl5⟩ := of_decide_eq_true (List.all_eq_true.mp static_dtree_bounds_check i (List.mem_range.mpr hi))
    obtain ⟨fc, dl, hfc0, hdl0, rfl, rfl, _⟩ := hrd_d i hi
    have hfc_n : (BitVec.ofNat 16 staticDtreeVals[i]!.1).toNat < 2 ^ 15 := by rw [bv16_tn_ofNat (by omega)]; exact hfc_lt
    rw [hdl5] at hdl0; dsimp only [bvu16, IntKind.bits]
    exact ⟨by omega, by omega, _, hfc_n,
      (readVal_eq_of_blocks_eq prog.tags (hbm_d.trans hb0_d.symm) _ _).trans (by simpa using hfc0),
      (readVal_eq_of_blocks_eq prog.tags (hbm_d.trans hb0_d.symm) _ _).trans (by simpa using hdl0)⟩

theorem deflateCore_sym_buf_facts {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {strmPtr : Val} {dw : DeflateWitness} (hinv : DeflateStateInvCore tags gEnv m strmPtr dw) :
    ∃ (pbsz litBuf symNext : Nat) (pblk : Block),
      dw.stBid ≠ dw.pbufBid ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz ∧
      readField? tags m (.ptr dw.stBid 0) "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some symNext ∧
      symNext % 3 = 0 ∧ litBuf + symNext ≤ pbsz ∧ pbsz < 2 ^ 63 ∧ symNext < 2 ^ 31 ∧
      m.blocks dw.pbufBid = some pblk ∧ pblk.perm = .rw ∧ pbsz ≤ pblk.size ∧
      (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u) ∧
      (∀ k < symNext / 3, symDistAt pblk litBuf k ≤ 32768) := by
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf_part, _, _, _, _, _, _, _, _, hsym_part⟩
  rcases hpbuf_part with ⟨litBuf, pbsz, _, _, symNext, symEnd, _, _, _, _, _, _, pblk,
    hlb_f, hpbsz_f, hpb_f, _, _, hsbuf_f, hsn_f, _, _, _, _, _, _, _,
    hlb128, hlb32k, hpbsz_eq, hse_eq, hsn_le, _, _, _, _, _, _, _, hpblk, _, hprw, hpbsz_sz, _, _, hsym_bytes⟩
  rcases hsym_part with ⟨litBuf', symNext', _, _, pblk', hlb_f', hsn_f', _, _, hpblk', _, _, hsn_mod3, hsym_dist, _, _, _⟩
  have hlb_eq : litBuf' = litBuf := Option.some.inj (hlb_f'.symm.trans hlb_f); subst litBuf'
  have hsn_eq : symNext' = symNext := Option.some.inj (hsn_f'.symm.trans hsn_f); subst symNext'
  have hp_eq : pblk' = pblk := Option.some.inj (hpblk'.symm.trans hpblk); subst pblk'
  exact ⟨pbsz, litBuf, symNext, pblk, hne, hpb_f, hpbsz_f, hsbuf_f, hlb_f, hsn_f,
    hsn_mod3, by omega, by omega, by omega, hpblk, hprw, hpbsz_sz, hsym_bytes, hsym_dist⟩

end Zlib.Proof.TreesCompress
