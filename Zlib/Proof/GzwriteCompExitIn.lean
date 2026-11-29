import Zlib.Proof.GzwriteCompTail2
import Zlib.Proof.GzwriteZeroHelp
import Zlib.Proof.GzwriteZeroAfterComp

/-! # The exit-state input clause on the first call (`Zlib.Proof.GzwriteCompExitIn`)

`gzw_cl_exitIn`: `GzwCLExitInHyp` holds — the loop entry's full invariant (after `gz_init`) gives the write-mode
input clause at the loop entry, and the invariant's `next_in` / `avail_in` relation carries it to every loop
state (input is only consumed from the front). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_cl_exitIn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    GzwCLExitInHyp prog gEnv m0 os0 := by
  intro mE osE gw flush mm osm m' os' _ hE hli' h0 gwQ hgQ invQ
  obtain ⟨gwE, gwX, _, hgX, F, _, hZ, _⟩ := hE
  obtain ⟨_, _, gwM, gwY, sz, hgM, hgY, hpM, T2, hinY, hibY, hszmm, hsz', h8, hinF, hrel, _⟩ := hli'
  have hMX : gwM = gwX := gzw_gw_unique hpM.2.1 F.1.2.2.2.2.2.1 (hgM.trans hgX.symm) hpM.2.2.1
  subst hMX
  have hQY : gwQ = gwY := gzw_gw_unique invQ T2.1.2.2.2.2.2.1 (hgQ.trans hgY.symm)
    (by rw [hgQ, ← hgY]; exact T2.1.2.2.2.2.2.2.1)
  subst hQY
  have invX := hZ (by rw [← hgX] at h0 ⊢; exact h0)
  have hmX := F.1.2.2.2.2.2.2.1
  rw [hgM] at hmX
  have hszX : readNatField? prog.tags mm (.ptr gwM.gzBid 0) "gz_state" "size" = some sz := by rw [hgM]; exact hszmm
  obtain ⟨ib, blk, nI, a, hinw, _, hblk, hbsz, hni, hav, hcl⟩ :=
    gzw_inClause_of_inv invX (by rw [hgM]; exact hmX) hszX (by omega)
  rw [hgM] at hni hav
  obtain ⟨nI', aI', hni', hai', hle, heq, hlt⟩ := hrel nI a hni hav
  have hblk' : m'.blocks ib = some blk := (hibY ib hinw).trans hblk
  have hblt := block_size_lt_2_63 blk
  have hinw' : gwQ.in? = some ib := hinY.trans hinw
  have hcl' : ∀ blk', m'.blocks ib = some blk' →
      ∃ nextIn availIn,
        readField? prog.tags m' (.ptr gwQ.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m' (.ptr gwQ.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
        ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
         (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
           ∀ j < availIn, ∃ u : UInt8, blk'.bytes (o + j) = .byte u)) := by
    intro blk' hb'
    rw [hblk'] at hb'; cases hb'
    refine ⟨nI', aI', by rw [hgY]; exact hni', by rw [hgY]; exact hai', ?_⟩
    rcases Nat.lt_or_ge aI' a with hl | hge
    · obtain ⟨ib', ioff, h1, _, h2, _⟩ := hlt hl
      rcases hcl with ⟨ha0, _⟩ | ⟨o, hnI, hoa, hby⟩
      · omega
      · rw [hnI] at h1; cases h1
        have ho : o < 2 ^ 63 := by omega
        have hn' : nI' = .ptr ib (Int64.ofNat (o + (a - aI'))) := by
          rw [h2, gzw_int64_ofNat_toInt ho, gzw_int64_ofNat_eq_ofInt]; congr 2; omega
        by_cases hz : aI' = 0
        · exact Or.inl ⟨hz, Or.inr ⟨o + (a - aI'), by omega, hn'⟩⟩
        · refine Or.inr ⟨o + (a - aI'), hn', by omega, fun j hj => ?_⟩
          have := hby (a - aI' + j) (by omega)
          rwa [show o + (a - aI' + j) = o + (a - aI') + j by omega] at this
    · have e : aI' = a := Nat.le_antisymm hle hge
      have e2 := heq e
      subst e e2
      exact hcl
  have U := gzw_frozen_upgrade_clause T2 (sz := sz) (ib := ib) (by rw [hgY]; exact hsz') (by omega)
    (by rw [hgY, hinF, ← hgM]; exact (by assumption)) (by rw [hgY] at hcl' ⊢; exact hcl')
  exact U.1.2.2.2.2.2.1

/-- **`gz_comp` against `GzCompPostC`**: remaining only the per-iteration segments `HF` (a+b) and `HD` (c+d)
and the two `deflate` facts `hLFO` / `hFin`. -/
noncomputable def gzCompSpec9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HF : GzwCLFlushHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts)
    (HD : GzwCLDeflHyp prog gEnv m0 os0 (gzwCompCfgC prog gEnv m0 os0 hLFO)
      (gzCompSpecs h userExt (gzInitSpecC h userExt hInit2) D R).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpec8 h userExt hInit2 D R hLFO hFin HF HD gzw_cl_exitIn

end Zlib.Proof
