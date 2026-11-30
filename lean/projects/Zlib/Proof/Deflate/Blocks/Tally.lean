import Zlib.Proof.Deflate.Blocks.Spec

/-!
# Inline `_tr_tally_lit` / `_tr_tally_dist`: `DeflateSymTreeInv` re-establishment, and the
`deflate_rle` packaging (`Zlib.Proof.DeflateBlocksTally`)

`_tr_tally_lit(s, c, flush)` (`Zlib/Code/abi.h.lean:418`) appends the 3-byte entry `0, 0, c`
to `sym_buf` and bumps `dyn_ltree[c].Freq`; `_tr_tally_dist` appends `dist, dist >> 8, len` and bumps
`dyn_ltree[_length_code[len] + 257].Freq` and `dyn_dtree[d_code(dist - 1)].Freq`. The lemmas here are
the memory-independent arithmetic of `symLtreeFreq` / `symDtreeFreq` under such an append, plus the
assembly of `DeflateSymTreeInv` after a literal tally.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

/-! ## 1. Prefix congruence and one-entry append for the symbol frequency functions -/

theorem symDistAt_congr {pblk pblk' : Machine.Block} {litBuf k : Nat}
    (h0 : pblk'.bytes (litBuf + 3 * k) = pblk.bytes (litBuf + 3 * k))
    (h1 : pblk'.bytes (litBuf + 3 * k + 1) = pblk.bytes (litBuf + 3 * k + 1)) :
    symDistAt pblk' litBuf k = symDistAt pblk litBuf k := by
  unfold symDistAt; rw [h0, h1]

theorem symLcAt_congr {pblk pblk' : Machine.Block} {litBuf k : Nat}
    (h2 : pblk'.bytes (litBuf + 3 * k + 2) = pblk.bytes (litBuf + 3 * k + 2)) :
    symLcAt pblk' litBuf k = symLcAt pblk litBuf k := by
  unfold symLcAt; rw [h2]

theorem symLtreeFreq_congr {pblk pblk' : Machine.Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j)) →
      ∀ i, symLtreeFreq pblk' litBuf n i = symLtreeFreq pblk litBuf n i
  | 0, _, _ => rfl
  | n + 1, h, i => by
    have ih := symLtreeFreq_congr n (fun j hj => h j (by omega)) i
    have hd := symDistAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (h (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact h (3 * n + 1) (by omega))
    have hl := symLcAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (by rw [Nat.add_assoc]; exact h (3 * n + 2) (by omega))
    simp only [symLtreeFreq, ih, hd, hl]

theorem symDtreeFreq_congr {pblk pblk' : Machine.Block} {litBuf : Nat} :
    ∀ n, (∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j)) →
      ∀ i, symDtreeFreq pblk' litBuf n i = symDtreeFreq pblk litBuf n i
  | 0, _, _ => rfl
  | n + 1, h, i => by
    have ih := symDtreeFreq_congr n (fun j hj => h j (by omega)) i
    have hd := symDistAt_congr (pblk := pblk) (pblk' := pblk') (litBuf := litBuf) (k := n)
      (h (3 * n) (by omega)) (by rw [Nat.add_assoc]; exact h (3 * n + 1) (by omega))
    simp only [symDtreeFreq, ih, hd]

/-- Appending the literal entry `0, 0, lc` at entry `n`. -/
theorem symLtreeFreq_lit {pblk pblk' : Machine.Block} {litBuf n : Nat} {lc : UInt8}
    (hpre : ∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j))
    (h0 : pblk'.bytes (litBuf + 3 * n) = .byte 0)
    (h1 : pblk'.bytes (litBuf + 3 * n + 1) = .byte 0)
    (h2 : pblk'.bytes (litBuf + 3 * n + 2) = .byte lc) (i : Nat) :
    symLtreeFreq pblk' litBuf (n + 1) i =
      symLtreeFreq pblk litBuf n i + (if lc.toNat = i then 1 else 0) := by
  simp only [symLtreeFreq, symDistAt, symLcAt, h0, h1, h2, symLtreeFreq_congr n hpre i]
  rfl

theorem symDtreeFreq_lit {pblk pblk' : Machine.Block} {litBuf n : Nat}
    (hpre : ∀ j < 3 * n, pblk'.bytes (litBuf + j) = pblk.bytes (litBuf + j))
    (h0 : pblk'.bytes (litBuf + 3 * n) = .byte 0)
    (h1 : pblk'.bytes (litBuf + 3 * n + 1) = .byte 0) (i : Nat) :
    symDtreeFreq pblk' litBuf (n + 1) i = symDtreeFreq pblk litBuf n i := by
  simp only [symDtreeFreq, symDistAt, h0, h1, symDtreeFreq_congr n hpre i]
  rfl

theorem symDistAt_lit {pblk' : Machine.Block} {litBuf n : Nat}
    (h0 : pblk'.bytes (litBuf + 3 * n) = .byte 0)
    (h1 : pblk'.bytes (litBuf + 3 * n + 1) = .byte 0) :
    symDistAt pblk' litBuf n = 0 := by
  simp only [symDistAt, h0, h1]; rfl

/-- The `u16` `Freq++` of `dyn_ltree[c]`. -/
theorem bv16_ofNat_succ (F : Nat) : BitVec.ofNat 16 F + 1#16 = BitVec.ofNat 16 (F + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## 2. `DeflateSymTreeInv` after an inline literal tally -/

/-- Memory-level assembly of `DeflateSymTreeInv` after `_tr_tally_lit(s, lc, ·)`: the three `sym_buf`
bytes appended at `lit_bufsize + sym_next`, `sym_next += 3`, `dyn_ltree[lc].Freq++`, every other
tracked frequency unchanged. -/
theorem deflateSymTreeInv_tally_lit {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness}
    {litBuf symNext : Nat} {pblk pblk' : Machine.Block} {lc : UInt8}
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
    (h0 : pblk'.bytes (litBuf + symNext) = .byte 0)
    (h1 : pblk'.bytes (litBuf + symNext + 1) = .byte 0)
    (h2 : pblk'.bytes (litBuf + symNext + 2) = .byte lc)
    (hlt : ∀ i < 286, i ≠ lc.toNat →
      Sem.readVal tags m' dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hlc : ∀ v : BitVec 16,
      Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * lc.toNat)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' dw.stBid (Int64.ofNat (212 + 4 * lc.toNat)) (.int .u16) = some (.int .u16 (v + 1#16)))
    (hdt : ∀ i < 30,
      Sem.readVal tags m' dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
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
  have h0' : pblk'.bytes (lb0 + 3 * (sn0 / 3)) = .byte 0 := by rw [h3n]; exact h0
  have h1' : pblk'.bytes (lb0 + 3 * (sn0 / 3) + 1) = .byte 0 := by rw [h3n]; exact h1
  have h2' : pblk'.bytes (lb0 + 3 * (sn0 / 3) + 2) = .byte lc := by rw [h3n]; exact h2
  refine ⟨lb0, sn0 + 3, 0, 0, pblk', hlb', hsn', hol', hsl', hpb', rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hn] at hk
    by_cases hkn : k < sn0 / 3
    · rw [symDistAt_congr (hpre (3 * k) (by omega))
        (by rw [Nat.add_assoc]; exact hpre (3 * k + 1) (by omega))]
      exact hdist k hkn
    · have hk' : k = sn0 / 3 := by omega
      subst hk'
      rw [symDistAt_lit h0' h1']; omega
  · intro i hi
    rw [hn, symLtreeFreq_lit hpre' h0' h1' h2' i]
    by_cases hil : i = lc.toNat
    · subst hil
      rw [hlc _ (hlt0 _ hi), bv16_ofNat_succ]
      simp
    · rw [hlt i hi hil, hlt0 i hi]
      simp [Ne.symm hil]
  · intro i hi
    rw [hn, symDtreeFreq_lit hpre' h0' h1' i, hdt i hi]
    exact hdt0 i hi
  · intro i hi
    rw [hbl i hi]; exact hbl0 i hi

/-! ## 3. `deflate_rle` packaging -/

/-- `deflate_rle` has two loops: `for (;;)` (index 0, `blockLoopInv`) and the run-length
`do {} while (prev == *++scan && ... && scan < strend)` (index 1, given by the caller). -/
def rleAnnCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := blockLoopInv prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | 1 => some { inv := scanInv, meas := scanMeas }
    | _ => none

def deflateRleAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  annotateCStmt (rleAnnCfg prog gEnv m0 os0 scanInv scanMeas) deflateTU_fn_deflate_rle.body

theorem deflateRleAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    (deflateRleAnn prog gEnv m0 os0 scanInv scanMeas).erase = deflateTU_fn_deflate_rle.body :=
  erase_annotateCStmt _ _

/-- The remaining VC of `deflate_rle` for a chosen run-length scan invariant / measure. -/
def DeflateRleVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_rle
    (deflateRleAnn prog gEnv m0 os0 scanInv scanMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)

noncomputable def deflateRleSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hvc : DeflateRleVC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_rle
    (deflateRleAnn prog gEnv m0 os0 scanInv scanMeas) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)
    h.prog_fns_deflate_rle (deflateRleAnn_erase prog gEnv m0 os0 scanInv scanMeas)
    (by intro p hp; simp [deflateTU_fn_deflate_rle] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) deflateBlockPost_ext (deflateFastPre2_mono h) deflateBlockPost_stack
    deflateBlockPost_drop hvc

end Zlib.Proof
