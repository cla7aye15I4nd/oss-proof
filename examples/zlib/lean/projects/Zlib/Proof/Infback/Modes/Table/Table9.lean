import Zlib.Proof.Infback.Modes.Table.Table8

/-!
# `Zlib.Proof.InfbackModesTable9` — generic `inflate_table` precondition (for `LENS` / `DISTS`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_u16_slice_readable {ctx : IbCtx} {m : Mem} {stblk : Block} {lo c : Nat}
    (hb : m.blocks ctx.ibw.stBid = some stblk) (hsz : 8328 ≤ stblk.size) (hlo : lo + 2 * c ≤ 8328)
    (hreads : ∀ i < c, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat (lo + 2 * i)) (.int .u16) = some (.int .u16 v)) :
    Readable m (.ptr ctx.ibw.stBid (Int64.ofNat lo)) (2 * c) := by
  have hlim := stblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hlo' : (Int64.ofNat lo).toInt = (lo : Int) := int64_ofNat_toInt (by omega)
  have hlon : (Int64.ofNat lo).toInt.toNat = lo := by rw [hlo', Int.toNat_natCast]
  refine ⟨ctx.ibw.stBid, Int64.ofNat lo, stblk, rfl, hb,
    inBounds_iff.mpr ⟨by rw [hlo']; omega, by rw [hlon]; omega⟩, fun j hj => ?_⟩
  let i := j / 2
  have hi : i < c := by omega
  obtain ⟨v, hrv⟩ := hreads i hi
  have hoff : (Int64.ofNat (lo + 2 * i)).toInt = ((lo + 2 * i : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  have hnat : (Int64.ofNat (lo + 2 * i)).toInt.toNat = lo + 2 * i := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds stblk (Int64.ofNat (lo + 2 * i)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes ctx.ibw.stBid (Int64.ofNat (lo + 2 * i)) 2 =
    some [stblk.bytes (lo + 2 * i + 0), stblk.bytes (lo + 2 * i + 1)] at hrb
  rw [Nat.add_zero] at hrb
  obtain ⟨bs, hrb', v', hdec, _⟩ := ib_readVal_u16_inv hb hrv
  rw [hrb] at hrb'; cases hrb'
  obtain ⟨⟨u0, h0⟩, ⟨u1, h1⟩⟩ := ib_decodeInt_u16_bytes hdec
  rw [hlon]
  rcases (by omega : j = 2 * i ∨ j = 2 * i + 1) with hj' | hj'
  · refine ⟨u0, ?_⟩; rw [hj', ← h0]
  · refine ⟨u1, ?_⟩; rw [hj', ← h1, Nat.add_assoc]

/-- Generic `InflateTablePre` for `inflateBack`'s calls
`inflate_table(tc, state->lens + k, c, &state->next, &state->{len,dist}bits, state->work)`. -/
theorem ib_table_pre {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s : SymState} (hc : IbCore ctx strict rv sf sv s)
    (tc lo c bo root0 toff cap : Nat) (htc : tc ≤ 2)
    (hcodes : (tc = 0 → 1 ≤ c ∧ c ≤ 19) ∧ (tc = 1 → 1 ≤ c ∧ c ≤ 286) ∧ (tc = 2 → 1 ≤ c ∧ c ≤ 32))
    (hroot : (tc = 0 → 4 ≤ root0) ∧ (tc = 1 → 8 ≤ root0) ∧ (tc = 2 → 5 ≤ root0))
    (hr1 : 1 ≤ root0) (hr15 : root0 ≤ 15)
    (hlo : 168 ≤ lo) (hlo2 : lo + 2 * c ≤ 808) (hloe : lo % 2 = 0) (hbo : bo = 136 ∨ bo = 140)
    (hreads : ∀ i < c, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat (lo + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ (if tc = 0 then 7 else 15))
    (hrdT : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.ibw.stBid (Int64.ofNat toff)))
    (hrdB : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat bo) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root0)))
    (htoff : 1384 ≤ toff) (htoffe : toff % 2 = 0) (hcap : inflateTableMinCap tc ≤ cap)
    (htcap : toff + 4 * cap ≤ 8312) :
    InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os
      [.int .u32 (BitVec.ofNat 32 tc), .ptr ctx.ibw.stBid (Int64.ofNat lo), .int .u32 (BitVec.ofNat 32 c),
       .ptr ctx.ibw.stBid (Int64.ofNat 160), .ptr ctx.ibw.stBid (Int64.ofNat bo),
       .ptr ctx.ibw.stBid (Int64.ofNat 808)] := by
  obtain ⟨stblk, hstb, _, hperm, hsz, _, hba⟩ := st_block_meta_of_ibw hc.ibw_inv
  have htcn : (BitVec.ofNat 32 tc).toNat = tc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcn : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hti : ∀ x, x ≤ 8328 → (Int64.ofNat x).toInt = (x : Int) := fun x hx => int64_ofNat_toInt (by omega)
  have hal2 := fun o (h : o % 2 = 0) (hb : o < 8328) => ib_st_aligned (blk := stblk) o 2 hba (by decide)
    ⟨4, rfl⟩ h (by omega)
  have hbo1 : 136 ≤ bo ∧ bo + 4 ≤ 160 ∧ bo % 4 = 0 := by omega
  refine ⟨hc.frame.libOk, BitVec.ofNat 32 tc, _, BitVec.ofNat 32 c, _, _, _, ctx.ibw.stBid,
    ctx.ibw.stBid, ctx.ibw.stBid, ctx.ibw.stBid, ctx.ibw.stBid, Int64.ofNat lo, Int64.ofNat 160,
    Int64.ofNat bo, Int64.ofNat toff, Int64.ofNat 808, stblk, stblk, cap, root0, rfl,
    by rw [htcn]; exact htc, ?_⟩
  simp only [htcn, hcn]
  refine ⟨hcodes.1, hcodes.2.1, hcodes.2.2, hroot.1, hroot.2.1, hroot.2.2,
    trivial, ib_u16_slice_readable hstb hsz (by omega) (fun i hi => (hreads i hi).imp fun _ h => h.1),
    ⟨stblk, hstb, hal2 lo hloe (by omega)⟩, ?_,
    trivial, ⟨_, _, stblk, rfl, hstb, hperm, ib_st_inBounds 160 _ hsz (by rw [sizeofTy_ptr]; decide),
      ib_st_aligned 160 _ hba (by unfold alignofTy alignofAux; decide)
        ⟨1, by unfold alignofTy alignofAux; rfl⟩ (by unfold alignofTy alignofAux; rfl) (by decide)⟩,
    hrdT, hstb, hperm, hcap, ib_st_inBounds toff _ hsz (by omega), hal2 toff htoffe (by omega),
    trivial, ⟨_, _, stblk, rfl, hstb, hperm, ib_st_inBounds bo _ hsz (by rw [sizeofTy_int]; change _ + 4 ≤ _; omega),
      ib_st_aligned bo _ hba (by rw [alignofTy_int]; decide) ⟨2, by rw [alignofTy_int]; rfl⟩
        (by rw [alignofTy_int]; change bo % 4 = 0; omega) (by omega)⟩,
    hrdB, hr1, hr15, trivial,
    ⟨_, _, stblk, rfl, hstb, hperm, ib_st_inBounds 808 _ hsz (by decide)⟩, hstb,
    hal2 808 rfl (by decide), ?_⟩
  · intro i hi
    obtain ⟨v, hv, hvb⟩ := hreads i hi
    refine ⟨v, ?_, hvb⟩
    have he : Int64.ofInt ((Int64.ofNat lo).toInt + 2 * (i : Int)) = Int64.ofNat (lo + 2 * i) := by
      rw [hti lo (by omega), show (lo : Int) + 2 * (i : Int) = ((lo + 2 * i : Nat) : Int) by omega]
      exact ib_i64_ofInt_nat _ (by omega)
    rw [he]; exact hv
  · simp only [DisjointByteRanges]
    rw [hti 160 (by decide), hti bo (by omega), hti toff (by omega), hti 808 (by decide), hti lo (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Zlib.Proof.Infback
