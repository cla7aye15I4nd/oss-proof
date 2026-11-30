import Zlib.Proof.Inflate.Main.Tbl.Codes
import Zlib.Proof.Infback.Modes.Table.Table6

/-!
# `Zlib.Proof.InflateMainTblPre` — `InflateTablePre` for `inflate_table(CODES, ...)` in `inflate()`

`tl_codes_pre`: port of `InfbackModesTable6.ib_codes_pre` (with `IfCore`), the pre half of
`TlCodesCallFacts`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_lens_readable {tags : TypeEnv} {m : Mem} {b : BlockId} {stblk : Block}
    (hb : m.blocks b = some stblk) (hsz : 8328 ≤ stblk.size)
    (hl : ∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal tags m b (Int64.ofNat (168 + 2 * i)) (.int .u16) = some (.int .u16 v) ∧ v.toNat ≤ 7) :
    Readable m (.ptr b (Int64.ofNat 168)) (2 * 19) := by
  have hlim := stblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have h168 : (Int64.ofNat 168).toInt.toNat = 168 := rfl
  refine ⟨b, Int64.ofNat 168, stblk, rfl, hb,
    inBounds_iff.mpr ⟨by decide, by rw [h168]; omega⟩, fun j hj => ?_⟩
  let i := j / 2
  have hi : i < 19 := by omega
  obtain ⟨v, hrv, _⟩ := hl i hi
  have hoff : (Int64.ofNat (168 + 2 * i)).toInt = ((168 + 2 * i : Nat) : Int) :=
    int64_ofNat_toInt (by omega)
  have hnat : (Int64.ofNat (168 + 2 * i)).toInt.toNat = 168 + 2 * i := by rw [hoff, Int.toNat_natCast]
  have hin : Mem.inBounds stblk (Int64.ofNat (168 + 2 * i)) 2 = true :=
    inBounds_iff.mpr ⟨by omega, by rw [hnat]; omega⟩
  have hrb := readBytes_of_bounds hb hin
  rw [hnat] at hrb
  change m.readBytes b (Int64.ofNat (168 + 2 * i)) 2 =
    some [stblk.bytes (168 + 2 * i + 0), stblk.bytes (168 + 2 * i + 1)] at hrb
  rw [Nat.add_zero] at hrb
  obtain ⟨bs, hrb', v', hdec, _⟩ := Zlib.Proof.Infback.ib_readVal_u16_inv hb hrv
  rw [hrb] at hrb'; cases hrb'
  obtain ⟨⟨u0, h0⟩, ⟨u1, h1⟩⟩ := Zlib.Proof.Infback.ib_decodeInt_u16_bytes hdec
  rw [h168]
  rcases (by omega : j = 2 * i ∨ j = 2 * i + 1) with hj' | hj'
  · refine ⟨u0, ?_⟩; rw [hj', ← h0]
  · refine ⟨u1, ?_⟩; rw [hj', ← h1, Nat.add_assoc]

theorem tl_codes_pre {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hc : IfCore ctx rv sf sv s) (hsn : sf.snext = tlPc ctx) (hlb : sf.lenbits = 7)
    (hl : ∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7) :
    InflateTablePre ctx.prog ctx.gEnv ctx.m0 ctx.os0 s.mem s.os (tlCodesArgs ctx) := by
  obtain ⟨stblk, hstb, _, hperm, hsz, _, hba⟩ := hc.base.st_meta
  have r15 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) (.ptr codeCTy) =
      some sf.snext := hc.state_at (160, 8, .ptr codeCTy, fun sf => sf.snext) (by simp [ifFieldTable])
  have r9 : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 sf.lenbits) :=
    hc.state_at (136, 4, .int .u32, fun sf => .int .u32 sf.lenbits) (by simp [ifFieldTable])
  have hrdT : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 160) huffCodeCTy.ptr =
      some (.ptr ctx.iw.stBid (Int64.ofNat 1384)) := by
    rw [Zlib.Proof.Infback.ib_readVal_ptr_ty _ _ _ _ _ codeCTy, r15, hsn]; rfl
  have hrdB : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 136) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 7)) := by rw [r9, hlb]; rfl
  have hal2 := fun o (h : o % 2 = 0) (hb : o < 8328) =>
    Zlib.Proof.Infback.ib_st_aligned (blk := stblk) o 2 hba (by decide) ⟨4, rfl⟩ h (by omega)
  refine ⟨hc.frame.libOk, 0, _, 19, _, _, _, ctx.iw.stBid, ctx.iw.stBid, ctx.iw.stBid,
    ctx.iw.stBid, ctx.iw.stBid, Int64.ofNat 168, Int64.ofNat 160, Int64.ofNat 136,
    Int64.ofNat 1384, Int64.ofNat 808, stblk, stblk, 1732, 7, rfl, by decide,
    fun _ => ⟨by decide, by decide⟩, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
    rfl, tl_lens_readable hstb hsz hl, ⟨stblk, hstb, hal2 168 rfl (by decide)⟩, ?_,
    rfl, ⟨_, _, stblk, rfl, hstb, hperm,
      Zlib.Proof.Infback.ib_st_inBounds 160 _ hsz (by rw [sizeofTy_ptr]; decide),
      Zlib.Proof.Infback.ib_st_aligned 160 _ hba (by unfold alignofTy alignofAux; decide)
        ⟨1, by unfold alignofTy alignofAux; rfl⟩ (by unfold alignofTy alignofAux; rfl) (by decide)⟩,
    hrdT, hstb, hperm, by decide, Zlib.Proof.Infback.ib_st_inBounds 1384 _ hsz (by decide),
    hal2 1384 rfl (by decide),
    rfl, ⟨_, _, stblk, rfl, hstb, hperm,
      Zlib.Proof.Infback.ib_st_inBounds 136 _ hsz (by rw [sizeofTy_int]; decide),
      Zlib.Proof.Infback.ib_st_aligned 136 _ hba (by rw [alignofTy_int]; decide) ⟨2, by rw [alignofTy_int]; rfl⟩
        (by rw [alignofTy_int]; rfl) (by decide)⟩,
    hrdB, by decide, by decide, rfl,
    ⟨_, _, stblk, rfl, hstb, hperm, Zlib.Proof.Infback.ib_st_inBounds 808 _ hsz (by decide)⟩, hstb,
    hal2 808 rfl (by decide), ?_⟩
  · intro i hi
    obtain ⟨v, hv, hvb⟩ := hl i hi
    refine ⟨v, ?_, by simpa using hvb⟩
    have he : Int64.ofInt ((Int64.ofNat 168).toInt + 2 * (i : Int)) = Int64.ofNat (168 + 2 * i) := by
      rw [show (Int64.ofNat 168).toInt = 168 from rfl,
        show (168 : Int) + 2 * (i : Int) = ((168 + 2 * i : Nat) : Int) by omega]
      exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
    rw [he]; exact hv
  · simp only [DisjointByteRanges]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
        | exact Or.inr (Or.inl (by decide))
        | exact Or.inr (Or.inr (by decide))

end Zlib.Proof.InflateMain.Tbl
