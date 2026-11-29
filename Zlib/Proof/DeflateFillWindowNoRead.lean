import Zlib.Proof.DeflateFillWindowRestLeaves

/-!
# `fill_window`: `FwPost0` at the `avail_in == 0` exit (`Zlib.Proof.DeflateFillWindowNoRead`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem fw_eff_widen {m m' : Mem} {os : OSState} {R : List (BlockId × Nat × Nat)} {S S' : BlockId → Prop}
    (h : LocalEffect m m' os os [] S' (fun _ => False) (fun _ => False)) (hsub : ∀ b, S' b → S b) :
    LocalEffect m m' os os R S (fun _ => False) (fun _ => False) :=
  LocalEffect.mono (fun _ _ h => by obtain ⟨_, hr, _⟩ := h; cases hr)
    (fun _ h => by obtain ⟨_, hr, _⟩ := h; cases hr) hsub (fun _ h => h) h

theorem fw_internal_list_slW : ∀ fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
    "pending_buf_size", "last_flush", "match_available", "level", "strategy",
    "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
    "bi_valid", "bi_used"] : List String), fld ∉ fwSlW := by decide

/-- The `avail_in == 0` exit without a slide: nothing has changed. -/
theorem fw_post0_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {nextIn : Val} {ai look s wz : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw) (hsbn : sb ∉ dw.ownedList)
    (hsbS : (m.blocks sb).isSome)
    (r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai) (hai : ai = 0)
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_wz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "window_size" = some wz)
    (h263 : s + 263 ≤ wz) :
    FwPost0 prog gEnv m0 os0 m os dw m os := by
  refine ⟨rfl, hlib, sb, soff, nextIn, nextIn, ai, ai, look, look, r_strm, hsbn, hwin, hwin, ?_, id, r_ni, r_ai,
    r_ni, r_ai, r_lk, r_lk, Nat.le_refl _, rfl, fun _ => rfl, fun hlt => absurd hlt (Nat.lt_irrefl _),
    fun _ _ => rfl, fun _ _ => rfl, fun s0 b0 f1 f2 => ⟨s0, b0, f1, f2, rfl⟩, ⟨s, wz, r_ss, r_wz, h263⟩,
    PreservesOutsideRange.refl m sb soff 112, hsbS, Or.inr hai, fun _ _ => rfl,
    fw_eff_widen (LocalEffect.refl m os) (fun _ h => h.elim)⟩
  intro lvl e1 e2 hc
  rcases hc with ⟨lf, r_lf, hlf⟩ | ⟨_, hsi⟩
  · refine ⟨hwin.1, hwin.2.1, hwin.2.2, ?_⟩
    intro la lv lf' bs ss f1 f2 f3 f4 f5
    have elv : lv = lvl := Option.some.inj (f2.symm.trans e1)
    have elf : lf' = lf := Option.some.inj (f3.symm.trans r_lf)
    exact ⟨fun h0 => absurd (elv ▸ h0) e2, fun h0 => absurd (elf ▸ h0) hlf⟩
  · exact hsi

/-- The `avail_in == 0` exit after the slide. -/
theorem fw_post0_slide {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {nextIn : Val} {ai look s wsize : Nat} {bks : Int}
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw) (hsbn : sb ∉ dw.ownedList)
    (hsbS : (m.blocks sb).isSome)
    (r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai) (hai : ai = 0)
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_bs : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (r_ws : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (hsl : wsize + (wsize - 262) ≤ s)
    (hwin3 : DeflateWindowInv' prog.tags gEnv m3 (.ptr sb soff) dw)
    (hframe : ∀ x, x ∉ dw.ownedList → (m.blocks x).isSome → m3.blocks x = m.blocks x)
    (hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os)
    (r3_ss : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some (s - wsize))
    (r3_lk : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hF3 : ∀ g, g ∉ fwSlW → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" g)
    (r3_bs : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (bks - wsize))
    (heff : LocalEffect m m3 os os [] (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)) :
    FwPost0 prog gEnv m0 os0 m os dw m3 os := by
  have hsb3 : m3.blocks sb = m.blocks sb := hframe sb hsbn hsbS
  rcases hwin.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', _, winSize, _, r_ws', _, r_wsz, h9, _, hws_eq, _, hwinsz, _, _, _, _, _, _,
    _, hgrp⟩
  have e_ws : wsize = wsize' := Option.some.inj (r_ws.symm.trans r_ws')
  subst e_ws
  rcases hgrp with ⟨_, _, _, _, strstart, _, lookahead, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ss0, _, r_lk0, _, _,
    _, _, _, _, _, _, _, hfit, _⟩
  have e_ss : s = strstart := Option.some.inj (r_ss.symm.trans r_ss0)
  have e_lk : look = lookahead := Option.some.inj (r_lk.symm.trans r_lk0)
  subst e_ss e_lk
  have hpow_lo : 2 ^ 9 ≤ 2 ^ wbits := Nat.pow_le_pow_right (by decide) h9
  have hw512 : 512 ≤ wsize := by rw [hws_eq]; exact hpow_lo
  have hN3 : ∀ g, g ∉ fwSlW → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF3 g hg)
  have hI3 : ∀ g, g ∉ fwSlW → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF3 g hg)
  refine ⟨rfl, hlib3, sb, soff, nextIn, nextIn, ai, ai, look, look, r_strm, hsbn, hwin, hwin3, ?_,
    fun ha => ha.congr_block hsb3, r_ni, r_ai, (readField?_congr_block _ hsb3).trans r_ni,
    (readNatField?_congr_block _ hsb3).trans r_ai, r_lk, r3_lk, Nat.le_refl _, rfl, fun _ => rfl,
    fun hlt => absurd hlt (Nat.lt_irrefl _),
    fun fld _ => readField?_congr_block _ hsb3,
    fun fld hm => hF3 fld (fw_internal_list_slW fld hm),
    fun s0 b0 f1 f2 => by
      have e1 : s0 = s := Option.some.inj (f1.symm.trans r_ss)
      have e2 : b0 = bks := Option.some.inj (f2.symm.trans r_bs)
      subst e1 e2
      exact ⟨s0 - wsize, b0 - wsize, r3_ss, r3_bs, by omega⟩, ⟨s - wsize, winSize, r3_ss, (hN3 _ (by decide)).trans r_wsz, by omega⟩,
    fw_por_congr hsb3 (PreservesOutsideRange.refl m sb soff 112), by rw [hsb3]; exact hsbS, Or.inr hai,
    fun fld hm => hF3 fld (fun hs => hm (fw_slW_sub fld hs)),
    fw_eff_widen heff (fun _ h => h)⟩
  intro lvl e1 e2 hc
  refine ⟨hwin3.1, hwin3.2.1, hwin3.2.2, ?_⟩
  intro la lv lf' bs ss f1 f2 f3 f4 f5
  rw [hN3 _ (by decide)] at f1
  rw [hI3 _ (by decide)] at f2 f3
  have elv : lv = lvl := Option.some.inj (f2.symm.trans e1)
  have ebs : bs = bks - wsize := Option.some.inj (f4.symm.trans r3_bs)
  have ess : ss = s - wsize := Option.some.inj (f5.symm.trans r3_ss)
  refine ⟨fun h0 => absurd (elv ▸ h0) e2, fun hlf => ?_⟩
  rcases hc with ⟨lf, r_lf, hlf'⟩ | ⟨_, hsi⟩
  · exact absurd ((Option.some.inj (f3.symm.trans r_lf)) ▸ hlf) hlf'
  · obtain ⟨hl0, hb0⟩ := (hsi.2.2.2 la lvl lf' bks s f1 e1 f3 r_bs r_ss).2 hlf
    subst ebs ess
    exact ⟨hl0, by omega⟩

/-- Entry-to-loop relation without a slide. -/
theorem fw_start_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {nextIn : Val} {ai look s wz : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw) (hsbn : sb ∉ dw.ownedList)
    (hsbS : (m.blocks sb).isSome)
    (r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai)
    (hin_or : ai = 0 ∨ (Readable m nextIn ai ∧ DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList)))
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_wz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "window_size" = some wz)
    (h263 : s + 263 ≤ wz) :
    FwStart prog gEnv m0 os0 m os dw m os := by
  refine ⟨rfl, hlib, sb, soff, nextIn, nextIn, ai, ai, look, look, r_strm, hsbn, hwin, hwin, ?_, id, r_ni, r_ai,
    r_ni, r_ai, r_lk, r_lk, rfl, rfl, rfl, hin_or.imp id And.right,
    fun _ _ => rfl, fun _ _ => rfl, fun s0 b0 f1 f2 => ⟨s0, b0, f1, f2, rfl⟩, ⟨s, wz, r_ss, r_wz, h263⟩,
    PreservesOutsideRange.refl m sb soff 112, hsbS, fun _ _ => rfl,
    fw_eff_widen (LocalEffect.refl m os) (fun _ h => h.elim)⟩
  intro lvl e1 e2 hc
  rcases hc with ⟨lf, r_lf, hlf⟩ | ⟨_, hsi⟩
  · refine ⟨hwin.1, hwin.2.1, hwin.2.2, ?_⟩
    intro la lv lf' bs ss f1 f2 f3 f4 f5
    have elv : lv = lvl := Option.some.inj (f2.symm.trans e1)
    have elf : lf' = lf := Option.some.inj (f3.symm.trans r_lf)
    exact ⟨fun h0 => absurd (elv ▸ h0) e2, fun h0 => absurd (elf ▸ h0) hlf⟩
  · exact hsi

/-- Entry-to-loop relation after the slide. -/
theorem fw_start_slide {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {nextIn : Val} {ai look s wsize : Nat} {bks : Int}
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw) (hsbn : sb ∉ dw.ownedList)
    (hsbS : (m.blocks sb).isSome)
    (r_strm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nextIn)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai)
    (hin_or : ai = 0 ∨ (Readable m nextIn ai ∧ DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList)))
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_bs : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (r_ws : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (hsl : wsize + (wsize - 262) ≤ s)
    (hwin3 : DeflateWindowInv' prog.tags gEnv m3 (.ptr sb soff) dw)
    (hframe : ∀ x, x ∉ dw.ownedList → (m.blocks x).isSome → m3.blocks x = m.blocks x)
    (hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os)
    (r3_ss : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some (s - wsize))
    (r3_lk : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hF3 : ∀ g, g ∉ fwSlW → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" g)
    (r3_bs : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (bks - wsize))
    (heff : LocalEffect m m3 os os [] (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)) :
    FwStart prog gEnv m0 os0 m os dw m3 os := by
  have hsb3 : m3.blocks sb = m.blocks sb := hframe sb hsbn hsbS
  rcases hwin.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', _, winSize, _, r_ws', _, r_wsz, h9, _, hws_eq, _, hwinsz, _, _, _, _, _, _,
    _, hgrp⟩
  have e_ws : wsize = wsize' := Option.some.inj (r_ws.symm.trans r_ws')
  subst e_ws
  rcases hgrp with ⟨_, _, _, _, strstart, _, lookahead, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ss0, _, r_lk0, _, _,
    _, _, _, _, _, _, _, hfit, _⟩
  have e_ss : s = strstart := Option.some.inj (r_ss.symm.trans r_ss0)
  have e_lk : look = lookahead := Option.some.inj (r_lk.symm.trans r_lk0)
  subst e_ss e_lk
  have hpow_lo : 2 ^ 9 ≤ 2 ^ wbits := Nat.pow_le_pow_right (by decide) h9
  have hw512 : 512 ≤ wsize := by rw [hws_eq]; exact hpow_lo
  have hN3 : ∀ g, g ∉ fwSlW → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF3 g hg)
  have hI3 : ∀ g, g ∉ fwSlW → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF3 g hg)
  refine ⟨rfl, hlib3, sb, soff, nextIn, nextIn, ai, ai, look, look, r_strm, hsbn, hwin, hwin3, ?_,
    fun ha => ha.congr_block hsb3, r_ni, r_ai, (readField?_congr_block _ hsb3).trans r_ni,
    (readNatField?_congr_block _ hsb3).trans r_ai, r_lk, r3_lk, rfl, rfl, rfl,
    hin_or.imp id And.right,
    fun fld _ => readField?_congr_block _ hsb3,
    fun fld hm => hF3 fld (fw_internal_list_slW fld hm),
    fun s0 b0 f1 f2 => by
      have e1 : s0 = s := Option.some.inj (f1.symm.trans r_ss)
      have e2 : b0 = bks := Option.some.inj (f2.symm.trans r_bs)
      subst e1 e2
      exact ⟨s0 - wsize, b0 - wsize, r3_ss, r3_bs, by omega⟩, ⟨s - wsize, winSize, r3_ss, (hN3 _ (by decide)).trans r_wsz, by omega⟩,
    fw_por_congr hsb3 (PreservesOutsideRange.refl m sb soff 112), by rw [hsb3]; exact hsbS,
    fun fld hm => hF3 fld (fun hs => hm (fw_slW_sub fld hs)),
    fw_eff_widen heff (fun _ h => h)⟩
  intro lvl e1 e2 hc
  refine ⟨hwin3.1, hwin3.2.1, hwin3.2.2, ?_⟩
  intro la lv lf' bs ss f1 f2 f3 f4 f5
  rw [hN3 _ (by decide)] at f1
  rw [hI3 _ (by decide)] at f2 f3
  have elv : lv = lvl := Option.some.inj (f2.symm.trans e1)
  have ebs : bs = bks - wsize := Option.some.inj (f4.symm.trans r3_bs)
  have ess : ss = s - wsize := Option.some.inj (f5.symm.trans r3_ss)
  refine ⟨fun h0 => absurd (elv ▸ h0) e2, fun hlf => ?_⟩
  rcases hc with ⟨lf, r_lf, hlf'⟩ | ⟨_, hsi⟩
  · exact absurd ((Option.some.inj (f3.symm.trans r_lf)) ▸ hlf) hlf'
  · obtain ⟨hl0, hb0⟩ := (hsi.2.2.2 la lvl lf' bks s f1 e1 f3 r_bs r_ss).2 hlf
    subst ebs ess
    exact ⟨hl0, by omega⟩

end Zlib.Proof
