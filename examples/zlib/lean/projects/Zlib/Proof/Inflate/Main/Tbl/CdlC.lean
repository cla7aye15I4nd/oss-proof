import Zlib.Proof.Inflate.Main.Tbl.CdlB

/-!
# `Zlib.Proof.InflateMainTblCdlC` — CODELENS, segment 3: the `LEN_` entry head

`tl_len__head`: after items 117..125 (two `inflate_table` calls, open as `TlCdlTablesVC` in
`InflateMainTblCdlD`) and `state->mode = LEN_;` the shared head holds in mode LEN_ with the
mode-16199 clause rebuilt (`tlInv_rebuild`) from the new tables.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_readInt_back {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readIntField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "back" = some sf.back.toInt := by
  have h1 : readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "back" =
      some (.int .i32 sf.back) :=
    tl_readField_st h (get := fun sf => .int .i32 sf.back) (by zlib_schema_field_tac)
      (by simp [ifFieldTable])
  unfold readIntField?; rw [h1]; rfl

/-- Flat fields at LEN_ entry after CODELENS. -/
def tlLenF (sf : IfFields) (nx dc : Val) (L D : Nat) (lc : Val) : IfFields :=
  { sf with mode := BitVec.ofNat 32 16199, snext := nx, lencode := lc, distcode := dc, lenbits := BitVec.ofNat 32 L, distbits := BitVec.ofNat 32 D }

theorem ifMeasOf_len__eq (l h b : Nat) : ifMeasOf 16199 l h b = ifMeasOf 16198 l h b := by
  simp [ifMeasOf, ifTerminal, ifRank, M_DONE, M_HEAD, M_CHECK, M_LENGTH, M_TYPE, M_TYPEDO, M_COPY_,
    M_COPY]

theorem tl_len__head {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv sv' : IfStkVals}
    {s s5 : SymState} {m3 m3r : Mem} {nx dc : Val} {L D lcnt dcnt : Nat}
    (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16198)
    (hc5 : IfCore ctx { rv with ret := .int .i32 0 } (tlLenF sf nx dc L D (.ptr ctx.iw.stBid 1384)) sv' s5)
    (hmutA : MemMutRange s.mem m3 ctx.iw.stBid 120 8312)
    (hroA : ROExt m3 m3r) (hstA : m3r.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid)
    (hmutC : MemMutRange m3r s5.mem ctx.iw.stBid 8 12)
    (hL : L ≤ 10) (hD : D ≤ 8)
    (hlct : CodeTableValid ctx.prog.tags m3r (.ptr ctx.iw.stBid 1384) L lcnt false) (hlcnt : lcnt ≤ 1332)
    (hdc : ∃ doff : Nat, dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732)
    (hdct : CodeTableValid ctx.prog.tags m3r dc D dcnt true)
    (hdlay : (∀ doff : Nat, doff ≤ 1732 → dc = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + dcnt ≤ 1732))
    (hnx : ∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) :
    IfHead ctx { rv with ret := .int .i32 0 } (tlLenF sf nx dc L D (.ptr ctx.iw.stBid 1384)) sv' s5 ∧
      ifMeas ctx s5 = ifMeas ctx s := by
  have hc := hh.core
  have hstb1 := hc.st_blk8328
  have hstb3 := tl_st_blk_of_mut hmutA hstb1
  have hstb3r : ∃ blk, m3r.blocks ctx.iw.stBid = some blk ∧ 8328 ≤ blk.size := by
    rw [hstA]; exact hstb3
  have hne : ∀ b, b ≠ ctx.iw.stBid → (s.mem.blocks b).isSome = true →
      s5.mem.blocks b = s.mem.blocks b := fun b hb hs => by
    have h3 : m3.blocks b = s.mem.blocks b := hmutA.2.1 b hb
    have hlt : b < m3.nextBlock := by
      rcases Option.isSome_iff_exists.mp (h3 ▸ hs) with ⟨blk, hblk⟩
      exact mem_lt_nextBlock hblk
    rw [hmutC.2.1 b hb, hroA.2.1 b hlt, h3]
  have hsbeq : s5.mem.blocks ctx.sb = s.mem.blocks ctx.sb := by
    obtain ⟨sblk, hsb, _⟩ := hc.strm_bounds
    exact hne _ ctx.sb_ne_st (by rw [hsb]; rfl)
  have hL32 : (BitVec.ofNat 32 L).toNat = L := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hD32 : (BitVec.ofNat 32 D).toNat = D := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sa := hc5.state_at
  have rLB : readNatField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" = some L := by
    rw [IfStateAt.readNat_u32 sa (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    exact congrArg some hL32
  have rDB : readNatField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" = some D := by
    rw [IfStateAt.readNat_u32 sa (fld := "distbits") (off := 140) (get := fun sf => sf.distbits)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    exact congrArg some hD32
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
  simp only [tlLenF] at rNC rNL rND rHV rLN rOF rEX rWS rBK rLC rDC
  have hmd5 : readNatField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some 16199 := by rw [hc5.readNat_mode]; rfl
  obtain ⟨doff, rfl, hdoff⟩ := hdc
  have hlct5 := CodeTableValid.of_mut_low hmutC (fun off h => by cases h; decide) hlct
  have hdct5 := CodeTableValid.of_mut_low hmutC
    (fun off h => by cases h; rw [int64_ofNat_toInt (by omega)]; omega) hdct
  have hcl : TlModeCl ctx.prog.tags s5.mem ctx.iw := by
    intro mode hmd
    rw [hmd5] at hmd; injection hmd with hmd; subst hmd
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨_, _, L, D, _, _, _, _, _, rLC, rDC, rLB, rDB, rLN, rOF, rEX, rWS, rBK, hL, hD,
      ⟨lcnt, hlct5, fun _ => hlcnt⟩, ⟨dcnt, hdct5, hdlay⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hkeep : ∀ (fld : String) {fd : FieldDesc}, inflateStateSchema.field? fld = some fd →
      TlKeep fd.off →
      readField? ctx.prog.tags s5.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld =
        readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" fld := fun fld fd hf hd =>
    (tl_keep_of_mut hmutC hstb3r (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd).trans
      ((readField?_congr_block _ hstA).trans
        (tl_keep_of_mut hmutA hstb1 (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) fld hf hd))
  obtain ⟨stb5, hstb5, hk5, hp5, hsz5, hal5, _⟩ := hc5.base.st_meta
  have hinv5 : InflateStateInv ctx.prog.tags ctx.gEnv s5.mem (.ptr ctx.sb ctx.soff) ctx.iw :=
    tlInv_rebuild hh.inv ⟨stb5, hstb5, hk5, hp5, hsz5, hal5⟩
      (fun f _ => readField?_congr_block _ hsbeq) hkeep
      (fun wb hw => hne wb (hc.base.win_ne wb hw)
        (by rw [(hc.base.win_blk wb hw).2]; exact (hc.base.win_blk wb hw).1)) hmd5 (by decide)
      (fun _ w hw => InflateStateInv.wbits8 hh.inv hc.readNat_mode (by rw [hm]; decide) hw)
      ⟨_, _, _, _, _, _, rLB, rDB, rNC, rNL, rND, rHV⟩
      (by
        obtain ⟨ni, hni, rfl⟩ := hnx
        exact ⟨ni, hni, tl_readField_st sa (get := fun sf => sf.snext) (by zlib_schema_field_tac)
          (by simp [ifFieldTable])⟩)
      ⟨_, _, rLC, rDC, Or.inl ⟨rfl, doff, rfl, hdoff⟩⟩
      hcl
  have hmsg5 : IfMsgOk ctx s5.mem := IfMsgOk.of_pres hh.msg hsbeq
    (fun b blk hb hk => hne b (hc.glob_ne_st hb hk) (by rw [hb]; rfl))
  refine ⟨tl_head_mk hh (by rw [hm]; decide) hc5 hinv5 hmsg5 (by simp only [tlLenF]; decide)
    (fun _ => rfl) rfl (Nat.le_refl _) rfl rfl (fun b hb _ hs => hne b hb hs)
    (IfTotals.of_sb_eq hh.lf.2.2 hsbeq) rfl
    (tl_mc_keep hh (readField?_congr_block _ hsbeq) (fun b hb _ hs => hne b hb hs)), ?_⟩
  rw [hc5.ifMeas_eq', hc.ifMeas_eq', hm]
  simp only [tlLenF]
  exact ifMeasOf_len__eq _ _ _

end Zlib.Proof.InflateMain.Tbl
