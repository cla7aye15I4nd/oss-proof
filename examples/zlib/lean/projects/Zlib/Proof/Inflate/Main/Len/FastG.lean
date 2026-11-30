import Zlib.Proof.Inflate.Main.Len.FastF

/-!
# `Zlib.Proof.InflateMainLenFastG` — the shared head across `state->back = b` in mode TYPE
(`if (state->mode == TYPE) state->back = -1;` after `inflate_fast`)
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem ln_head_back_type {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} {b : BitVec 32}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16191)
    (hc' : IfCore ctx rv { sf with back := b } sv s')
    (hmut : MemMutRange s.mem s'.mem ctx.iw.stBid 8316 8320)
    (hb : -1 ≤ b.toInt ∧ b.toInt ≤ 256) :
    IfHead ctx rv { sf with back := b } sv s' := by
  have hc := hh.core
  have hstb := hc.st_blk8328
  obtain ⟨stblk0, hstb0, hk0, _, _, _, _⟩ := hc.base.st_meta
  have hne : ∀ b, b ≠ ctx.iw.stBid → s'.mem.blocks b = s.mem.blocks b := fun b hb => hmut.2.1 b hb
  have hsbeq : s'.mem.blocks ctx.sb = s.mem.blocks ctx.sb := hne _ ctx.sb_ne_st
  have P := ln_keepB_of_mut hmut hstb
  have hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      LnKeepB fd.off →
      readField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
    intro fld fd hf hd
    obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
    have hall : ∀ x ∈ inflateStateSchema.fields, LnKeepB x.off → x.off + x.sz ≤ 8316 ∨ 8320 ≤ x.off := by
      unfold LnKeepB; decide
    exact P fld hf (hall fd hmem hd)
  have sa := hc'.state_at
  have rLB := IfStateAt.readNat_u32 sa (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rDB := IfStateAt.readNat_u32 sa (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNC := IfStateAt.readNat_u32 sa (fld := "ncode") (off := 144) (get := fun sf => sf.ncode)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rNL := IfStateAt.readNat_u32 sa (fld := "nlen") (off := 148) (get := fun sf => sf.nlen)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rND := IfStateAt.readNat_u32 sa (fld := "ndist") (off := 152) (get := fun sf => sf.ndist)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rHV := IfStateAt.readNat_u32 sa (fld := "have") (off := 156) (get := fun sf => sf.shave)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rLN := IfStateAt.readNat_u32 sa (fld := "length") (off := 108) (get := fun sf => sf.length)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rOF := IfStateAt.readNat_u32 sa (fld := "offset") (off := 112) (get := fun sf => sf.offset)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rEX := IfStateAt.readNat_u32 sa (fld := "extra") (off := 116) (get := fun sf => sf.extra)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rWS := IfStateAt.readNat_u32 sa (fld := "was") (off := 8320) (get := fun sf => sf.was)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rBK := tl_readInt_back sa
  have rLC := tl_readField_st sa (fld := "lencode") (get := fun sf => sf.lencode) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  have rDC := tl_readField_st sa (fld := "distcode") (get := fun sf => sf.distcode) (by zlib_schema_field_tac)
    (by simp [ifFieldTable])
  have rLC0 := tl_readField_st hc.state_at (fld := "lencode") (get := fun sf => sf.lencode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  have rDC0 := tl_readField_st hc.state_at (fld := "distcode") (get := fun sf => sf.distcode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  have rLB0 := IfStateAt.readNat_u32 hc.state_at (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  have rDB0 := IfStateAt.readNat_u32 hc.state_at (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  dsimp only at rLB rDB rNC rNL rND rHV rLN rOF rEX rWS rBK rLC rDC rLC0 rDC0 rLB0 rDB0
  have hmd : readNatField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf.mode.toNat := hc.readNat_mode
  have hmd' : readNatField? ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf.mode.toNat := hc'.readNat_mode
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnext, hcodes, _⟩ := hh.inv
  obtain ⟨lc', dc', hLC', hDC', hcd⟩ := hcodes
  rw [rLC0] at hLC'; injection hLC' with hLC'; subst hLC'
  rw [rDC0] at hDC'; injection hDC' with hDC'; subst hDC'
  have hmr : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16209 ∧ sf.mode.toNat ≠ 16185 := by omega
  have hnotst : ∀ (bf : BlockId) (blk : Block), s.mem.blocks bf = some blk → blk.kind = .global →
      bf ≠ ctx.iw.stBid := fun bf blk hb hk heq => by
    subst heq; rw [hstb0] at hb; injection hb with hb; subst hb; rw [hk0] at hk; cases hk
  have hcl : TlModeCl ctx.prog.tags s'.mem ctx.iw := by
    intro mode hm'
    rw [hmd'] at hm'; injection hm' with hm'; subst hm'
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h.1 (by omega)⟩
  obtain ⟨stb5, hstb5, hk5, hp5, hsz5, hal5, _⟩ := hc'.base.st_meta
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem (.ptr ctx.sb ctx.soff) ctx.iw :=
    lnInv_rebuild_back hh.inv ⟨stb5, hstb5, hk5, hp5, hsz5, hal5⟩
      (fun f _ => readField?_congr_block _ hsbeq) hkeep
      (fun wb hw => hne wb (hc.base.win_ne wb hw)) hmd' (by omega)
      (fun _ w hw => InflateStateInv.wbits8 hh.inv hc.readNat_mode (by omega) hw)
      ⟨_, _, _, _, _, _, rLB, rDB, rNC, rNL, rND, rHV⟩
      (by
        obtain ⟨ni, hni, hrn⟩ := hnext
        exact ⟨ni, hni, (P "next" (by zlib_schema_field_tac) (Or.inl (by decide))).trans hrn⟩)
      (by
        refine ⟨_, _, rLC, rDC, ?_⟩
        rcases hcd with h | ⟨b_lf, blk_lf, b_df, blk_df, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        · exact Or.inl h
        · refine Or.inr ⟨b_lf, blk_lf, b_df, blk_df, h1, ?_, h3, h4, h5, h6, ?_, h8, h9, h10⟩
          · rw [hne _ (hnotst _ _ h2 h3)]; exact h2
          · rw [hne _ (hnotst _ _ h7 h8)]; exact h7)
      hcl ⟨_, rBK, hb.1, hb.2⟩
  have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg hsbeq
    (fun bb blk hbb hk => hne bb (hnotst _ _ hbb hk))
  have hg' : IfGhost ctx rv { sf with back := b } := ⟨hh.ghost.noInput, hh.ghost.outReset⟩
  exact IfHead.step_nonExtra hh hc' hinv' hg' hmsg' (fun h => hh.ret0 h) rfl
    ⟨by dsimp only; unfold M_HEAD; omega, by dsimp only; omega⟩
    (fun bb hbb => hne bb (hh.headBlk_ok hbb).2.1)
    (IfLeaveFacts.step_oth hh.lf hh.core (Or.inl (by dsimp only; omega)) rfl (IfTotals.of_sb_eq hh.lf.2.2 hsbeq)
      id (fun bb _ _ hbb => hne bb hbb) (readField?_congr_block _ hsbeq))
    (by dsimp only [IfEntryMode]; unfold M_MEM M_HEAD; omega)

end Zlib.Proof.InflateMain.Len
