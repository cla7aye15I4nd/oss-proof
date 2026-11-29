import Zlib.Proof.DeflateFillWindowHWInv

/-!
# `fill_window`: `FwPost0` across the `high_water` zero-fill (`Zlib.Proof.DeflateFillWindowPostHW`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem fw_por_congr {m m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hb : m2.blocks b = m1.blocks b) (hp : PreservesOutsideRange m m1 b off len) :
    PreservesOutsideRange m m2 b off len :=
  ⟨fun blk h => let ⟨blk', hb', hm⟩ := hp.1 blk h; ⟨blk', hb.trans hb', hm⟩,
   fun blk h => let ⟨blk', hb', hby⟩ := hp.2 blk h; ⟨blk', hb.trans hb', hby⟩⟩

theorem fw_eff_trans {m m1 m3 : Mem} {os : OSState} {R : List (BlockId × Nat × Nat)} {S S2 : BlockId → Prop}
    (h1 : LocalEffect m m1 os os R S (fun _ => False) (fun _ => False))
    (h2 : LocalEffect m1 m3 os os [] S2 (fun _ => False) (fun _ => False))
    (hsub : ∀ b, S2 b → S b) :
    LocalEffect m m3 os os R S (fun _ => False) (fun _ => False) := by
  have ht := h1.trans h2
  have hf : (fun b => False ∨ (False ∧ (m.blocks b).isSome = true)) = fun _ => False :=
    funext fun _ => propext ⟨fun h => by simp at h, fun h => h.elim⟩
  rw [hf, List.append_nil] at ht
  refine LocalEffect.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_ ht
  · rintro b (h | h | ⟨_, h⟩)
    · exact h
    · exact hsub b h
    · exact h.elim
  · rintro b (⟨h, _⟩ | h) <;> exact h.elim

theorem fw_post0_hw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {dw : DeflateWitness} {m1 m2 m3 : Mem} {os1 : OSState}
    {s look hw winSize : Nat} {wblk wblk2 : Block} {vals : FieldVals}
    (hp : FwPost0 prog gEnv m0 os0 m os dw m1 os1)
    (r_ss : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_lk : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_hw : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw)
    (r_wz : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "window_size" = some winSize)
    (hwb : m1.blocks dw.winBid = some wblk)
    (hnext : m1.nextBlock ≤ m2.nextBlock)
    (e2 : ∀ x, x ≠ dw.winBid → m2.blocks x = m1.blocks x)
    (hwb2 : m2.blocks dw.winBid = some wblk2)
    (hbw : BlockWrittenAt wblk wblk2 (Int64.ofInt ((fwZeroRange winSize (s + look) hw).1 : Int))
      (List.replicate (fwZeroRange winSize (s + look) hw).2 (.byte 0)))
    (shb : SymHeap1B prog.tags m2 os1 m3 os1 dw.stBid 0 internalStateSchema vals ["high_water"])
    (hv : vals "high_water" = some (.int .u64 (BitVec.ofNat 64 (fwHighWater winSize (s + look) hw)))) :
    FwPost0 prog gEnv m0 os0 m os dw m3 os1 ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "high_water" =
      some (fwHighWater winSize (s + look) hw) ∧
    (∀ g, g ≠ "high_water" →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g) := by
  obtain ⟨hos, hlib1, sb, soff, nextIn, nextIn', availIn, availIn', look0, look', r_strm, hsbn, hwin, hwin1, hsi,
    hacc, r_ni, r_ai, r_ni', r_ai', r_lk0, r_lk', a1, a2, a3, a4, a5, a6, a7, ⟨str1, wz1, r_s1, r_w1, h263⟩,
    hpor, hsbS, hm4, hm5, heff⟩ := hp
  subst hos
  obtain ⟨hwin3, hframe, r3_hw, hF, heff13⟩ :=
    fw_hw_win h hwin1 hsbn hsbS r_ss r_lk r_hw r_wz hwb hnext e2 hwb2 hbw shb hv
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hwin1.1.1
  have hown : ∀ x, x ∉ dw.ownedList → x ≠ dw.winBid ∧ x ≠ dw.stBid := fun x hx =>
    ⟨fun e => hx (e ▸ by simp [DeflateWitness.ownedList]), fun e => hx (e ▸ by simp [DeflateWitness.ownedList])⟩
  have hsb3 : m3.blocks sb = m1.blocks sb := hframe sb (hown sb hsbn).1 (hown sb hsbn).2 hsbS
  have hN : ∀ g, g ≠ "high_water" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF g hg)
  have hI : ∀ g, g ≠ "high_water" → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF g hg)
  -- `LibGlobalsOk` at `m3`
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os1 := by
    refine LocalEffect.to_libGlobalsOk hlib1 heff13 (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    rcases hwin1.1 with ⟨_, hst_rw, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
    rcases hwg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwin_rw, _⟩
    rcases hst_rw with ⟨stb, hstb, _, hstp, _⟩
    rcases hwin_rw with ⟨wb, hwb', _, hwp, _⟩
    rintro (rfl | rfl)
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib1.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib1.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hwb'; cases hwb'; rw [hwp] at hro; cases hro.1
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib1.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib1.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hstb; cases hstb; rw [hstp] at hro; cases hro.1
  have hsi3 : ∀ lvl,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl ≠ 0 →
      ((∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
       (look' = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
      DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw := by
    intro lvl e1 e2 e3
    obtain ⟨_, _, _, hidle⟩ := hsi lvl e1 e2 e3
    refine ⟨hwin3.1, hwin3.2.1, hwin3.2.2, ?_⟩
    intro la lv lf bs ss f1 f2 f3 f4 f5
    rw [hN _ (by decide)] at f1 f5
    rw [hI _ (by decide)] at f2 f3 f4
    exact hidle la lv lf bs ss f1 f2 f3 f4 f5
  refine ⟨⟨rfl, hlib3, sb, soff, nextIn, nextIn', availIn, availIn', look0, look', r_strm, hsbn, hwin, hwin3, hsi3,
    fun ha => (hacc ha).congr_block hsb3, r_ni, r_ai, (readField?_congr_block _ hsb3).trans r_ni',
    (readNatField?_congr_block _ hsb3).trans r_ai', r_lk0, (hN _ (by decide)).trans r_lk', a1, a2, a3, ?_,
    fun fld hm => (readField?_congr_block _ hsb3).trans (a5 fld hm),
    fun fld hm => (hF fld (by rintro rfl; exact absurd hm (by decide))).trans (a6 fld hm),
    fun s0 b0 f1 f2 => by
      obtain ⟨s1, b1, g1, g2, g3⟩ := a7 s0 b0 f1 f2
      exact ⟨s1, b1, (hN _ (by decide)).trans g1, (hI _ (by decide)).trans g2, g3⟩,
    ⟨str1, wz1, (hN _ (by decide)).trans r_s1, (hN _ (by decide)).trans r_w1, h263⟩,
    fw_por_congr hsb3 hpor, by rw [hsb3]; exact hsbS, hm4,
    fun fld hm => (hF fld (by rintro rfl; exact hm (by decide))).trans (hm5 fld hm),
    fw_eff_trans heff heff13 (fun b hb => hb.elim (fun e => Or.inr (Or.inl e)) Or.inl)⟩, r3_hw, hF⟩
  intro hlt
  obtain ⟨ib, ioff, e1, e2', hr⟩ := a4 hlt
  refine ⟨ib, ioff, e1, e2', hr.imp id fun ⟨hrd, hd⟩ => ⟨fw_readable_congr (fun b hb => ?_) hrd, hd⟩⟩
  have hx : b ∉ dw.ownedList := fun hm => hd b hb (Or.inr hm)
  exact hframe b (hown b hx).1 (hown b hx).2 (fw_readable_isSome hrd hb)

end Zlib.Proof
