import Zlib.Proof.Deflate.Fill.WindowPostHW

/-!
# `fill_window`: `FwTailLeaves` from the tail-entry state predicate (`Zlib.Proof.DeflateFillWindowTailPost`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem fw_exit_mk (r : RegEnv) (m : Mem) (os : OSState) :
    (({ regs := r, stack := [], mem := m, os := os } : SymState).exitBlock 1 0).exitFn = m ∧
    (({ regs := r, stack := [], mem := m, os := os } : SymState).exitBlock 1 0).os = os := by
  refine ⟨?_, rfl⟩
  unfold SymState.exitBlock SymState.exitFn
  cases m; rfl

theorem fw_tailLeaves_of_post0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {dw : DeflateWitness} {m1 : Mem} {os1 : OSState} {vws vmore vn : Val}
    (hp : FwPost0 prog gEnv m0 os0 m os dw m1 os1) :
    FwTailLeaves h m os dw vws vmore vn m1 os1 := by
  have hok_d := internalStateLayoutOK_of_init h
  have hp' := hp
  obtain ⟨_, _, sb, soff, _, _, _, _, _, _, _, _, _, hwin1, _⟩ := hp'
  rcases hwin1.1 with ⟨hnd, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize, _, winSize, _, _, _, r_wsz, _, h15, hws_eq, _, hwinsz, r_win, hwin_rw, _, _, _, _,
    _, hgrp⟩
  rcases hgrp with ⟨_, _, _, _, strstart, _, look, _, _, _, _, _, _, _, hw, _, _, _, _, _, r_ss, _, r_lk, _, _, _, _,
    _, _, _, r_hw, _, hfit, hhw, _⟩
  rcases hwin_rw with ⟨wblk, hwb, _, hwperm, hwsz, _⟩
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hne : dw.stBid ≠ dw.winBid := hnd'.1.1
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hwz : winSize ≤ 65536 := by rw [hwinsz, hws_eq]; omega
  obtain ⟨_, rv_wsz⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_wsz
  obtain ⟨_, rv_hw⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) (by rfl) r_hw
  obtain ⟨_, rv_ss⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_ss
  obtain ⟨_, rv_lk⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) (by rfl) r_lk
  have rv_win := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r_win
  have hs := ((DeflateStateInvCore.to_structAt_empty h hwin1.1).withField (fld := "window_size")
      (by deflate_schema_field_tac) (by exact rv_wsz)
    |>.withField (fld := "high_water") (by deflate_schema_field_tac) (by exact rv_hw)
    |>.withField (fld := "strstart") (by deflate_schema_field_tac) (by exact rv_ss)
    |>.withField (fld := "lookahead") (by deflate_schema_field_tac) (by exact rv_lk)
    |>.withField (fld := "window") (by deflate_schema_field_tac) (by exact rv_win))
  have hspec := fwHighWater_spec hfit hhw
  have hmin : ∀ m' : Mem, (∀ g, g ≠ "high_water" →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g) →
      ∀ str1 look' wz,
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some str1 →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some look' →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "window_size" = some wz →
      min wz (str1 + look' + 258) ≤ fwHighWater winSize (strstart + look) hw := by
    intro m' hF str1 look' wz f1 f2 f3
    rw [fw_readNat_congr (hF _ (by decide))] at f1 f2 f3
    have e1 : str1 = strstart := Option.some.inj (f1.symm.trans r_ss)
    have e2 : look' = look := Option.some.inj (f2.symm.trans r_lk)
    have e3 : wz = winSize := Option.some.inj (f3.symm.trans r_wsz)
    subst e1 e2 e3
    exact Nat.le_trans (by omega) hspec.1
  refine ⟨_, strstart, look, hw, winSize, wblk, hs, by vc_field_vals_tac, by vc_field_vals_tac, by vc_field_vals_tac,
    by vc_field_vals_tac, by vc_field_vals_tac, hfit, hhw, hwz, hwb, hwperm, hwsz, hne,
    fun heq => ?_, fun _ _ m2 m3 wblk2 hnext e2 hwb2 hbw shb => ?_⟩
  · show FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void _ _
    rw [(fw_exit_mk _ _ _).1, (fw_exit_mk _ _ _).2]
    exact fw_postStrong_of_post0 hp (heq ▸ r_hw) (fun a b c f1 f2 f3 => heq ▸ hmin m1 (fun _ _ => rfl) a b c f1 f2 f3)
  · show FillWindowPostStrong prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void _ _
    rw [(fw_exit_mk _ _ _).1, (fw_exit_mk _ _ _).2]
    obtain ⟨hp3, r3, hF3⟩ := fw_post0_hw h hp r_ss r_lk r_hw r_wsz hwb hnext e2 hwb2 hbw shb
      (by rw [FieldVals.set_self])
    exact fw_postStrong_of_post0 hp3 r3 (hmin m3 hF3)

end Zlib.Proof
