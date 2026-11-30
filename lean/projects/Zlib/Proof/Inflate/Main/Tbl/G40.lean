import Zlib.Proof.Inflate.Main.Tbl.Lens4
import Zlib.Proof.Inflate.Main.Tbl.Facts

/-!
# `Zlib.Proof.InflateMainTblG40` — the gap clauses `TlG40`, `TlG40Lens`, `TlG40Dists`, `TlG3`
discharged from the refrozen `InflateTablePost` (`codes_bounds` / `lens_bounds` / `dists_bounds`)
and the mode-16198 clause of `InflateStateInv` (`distcode = codes`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_g40 (ctx : IfCtx) : TlG40 ctx := by
  intro m os rv' m' os' r hpo hrv h0 hrdT hrdB hl
  subst hrv
  have hp := hpo.1
  unfold tlCodesArgs at hp
  have hlens : ∀ i < (BitVec.ofNat 32 19 : BitVec 32).toNat, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofInt ((Int64.ofNat 168).toInt + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7 := fun i hi => by
    have hi' : i < 19 := by simpa using hi
    obtain ⟨v, hv, hvb⟩ := hl i hi'
    refine ⟨v, ?_, hvb⟩
    have he : Int64.ofInt ((Int64.ofNat 168).toInt + 2 * (i : Int)) = Int64.ofNat (168 + 2 * i) := by
      rw [show (Int64.ofNat 168).toInt = 168 from rfl,
        show (168 : Int) + 2 * (i : Int) = ((168 + 2 * i : Nat) : Int) by omega]
      exact Zlib.Proof.Infback.ib_i64_ofInt_nat _ (by omega)
    rw [he]; exact hv
  obtain ⟨newOff, L, used, hL, hu, hrN, hrL, hno, hct⟩ :=
    InflateTablePost.codes_bounds hp h0 (by decide) hrdT hrdB hlens
  have hno' : newOff = Int64.ofNat (1384 + 4 * used) := by
    apply Int64.toInt_inj.mp
    rw [hno, int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)]; push_cast; omega
  subst hno'
  exact ⟨L, used, hL, hu, hrL, hrN, hct⟩

theorem tl_g40_lens (ctx : IfCtx) : TlG40Lens ctx := by
  intro m os nl rv' m' os' r L hpo hrv h0 ⟨tb, toff, hrdT⟩ hrdB hrL hL15
  subst hrv
  have hp := hpo.1
  unfold tlTblArgs at hp
  obtain ⟨_, L', _, hL', _, _, hrL', _, _⟩ := InflateTablePost.lens_bounds hp h0 (by decide) hrdT hrdB (by decide)
  rw [hrL] at hrL'
  injection hrL' with h1; injection h1 with _ h2
  have := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem tl_g40_dists (ctx : IfCtx) : TlG40Dists ctx := by
  intro m os lo nd rv' m' os' r D hpo hrv h0 ⟨tb, toff, hrdT⟩ hrdB hrD hD15
  subst hrv
  have hp := hpo.1
  unfold tlTblArgs at hp
  obtain ⟨_, D', _, hD', _, _, hrD', _, _⟩ := InflateTablePost.dists_bounds hp h0 (by decide) hrdT hrdB (by decide)
  rw [hrD] at hrD'
  injection hrD' with h1; injection h1 with _ h2
  have := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

end Zlib.Proof.InflateMain.Tbl
