import Zlib.Proof.Inflate.Main.Dx.DistSub
import Zlib.Proof.Inflate.Main.Tbl.SubLoop

/-!
# `Zlib.Proof.InflateMainDxDistLink` — DIST's second-level table walk

`dx_link_holds : DxDistLinkVC`: the taken block `{ last = here; for (;;) { here =
state->distcode[last.val + (BITS(last.bits + last.op) >> last.bits)]; if (… <= bits) break;
PULLBYTE(); } DROPBITS(last.bits); state->back += last.bits; }`, using the third agent's
generic sub-table loop `tl_vc_sub_loop` (instantiated on `distcode`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

def dxLinkAnn (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .block [.expr (.assign .eq (.var "last") (.var "here")), tlSubLoop ctx strict "distcode", tlDropLast,
    .expr (.assign .addEq (.arrow (.var "state") "back") (.member (.var "last") "bits"))]

theorem dx_and240_bits : ∀ x : Fin 256, x.val &&& 240 = 0 → x.val &&& 16 = 0 ∧ x.val &&& 64 = 0 := by
  decide

/-- A second-level distance entry is final. -/
theorem dx_sub_final {cnt R : Nat} {cv : CodeVal}
    (h : CodeSlotEntryValid false true cnt R cv.op.toNat cv.bits.toNat cv.val.toNat) : DxDistFinal cv := by
  obtain ⟨_, _, _, hbody⟩ := h
  by_cases h16 : cv.op.toNat &&& 16 ≠ 0
  · rw [ite_eq_left h16] at hbody
    exact Or.inl ⟨h16, by simpa using hbody.1, hbody.2.2.1, by simpa using hbody.2.2.2⟩
  · rw [ite_eq_right h16] at hbody
    by_cases hl : cv.op.toNat &&& 64 = 0 ∧ cv.op.toNat ≠ 0
    · rw [ite_eq_left hl] at hbody
      exact absurd hbody.1 (by decide)
    · rw [ite_eq_right hl] at hbody
      rcases hbody with ⟨_, h, _⟩ | h
      · exact absurd h (by decide)
      · exact Or.inr h

theorem dx_link_entry {cnt R : Nat} {cv : CodeVal}
    (h : CodeSlotEntryValid true true cnt R cv.op.toNat cv.bits.toNat cv.val.toNat)
    (h240 : cv.op.toNat &&& 240 = 0) :
    cv.bits.toNat = R ∧ cv.bits.toNat + cv.op.toNat ≤ 15 ∧ 2 ^ R ≤ cv.val.toNat ∧
      cv.val.toNat + 2 ^ cv.op.toNat ≤ cnt := by
  obtain ⟨h16, h64⟩ := dx_and240_bits ⟨cv.op.toNat, cv.op.isLt⟩ h240
  obtain ⟨_, _, _, hbody⟩ := h
  rw [ite_eq_right (fun h => h h16)] at hbody
  by_cases hop : cv.op.toNat = 0
  · have hl : ¬ (cv.op.toNat &&& 64 = 0 ∧ cv.op.toNat ≠ 0) := fun h => h.2 hop
    rw [ite_eq_right hl] at hbody
    rcases hbody with ⟨_, h, _⟩ | h
    · exact absurd h (by decide)
    · exact absurd h64 h
  · rw [ite_eq_left ⟨h64, hop⟩] at hbody
    obtain ⟨_, _, hb, hopR, hpow, hcnt⟩ := hbody
    refine ⟨hb, by omega, hpow, ?_⟩
    rw [Nat.one_shiftLeft] at hcnt; exact hcnt

theorem dx_link_holds {ctx : IfCtx} {strict : Bool} : DxDistLinkVC ctx strict := by
  refine ⟨dxLinkAnn ctx strict, rfl, fun lbl => rfl, ?_⟩
  intro rv sf sv s k cv R cnt tb toff hh hm hhere hbits htbp hR hct hent h240 hg hk
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  obtain ⟨lcode, dcode, lb, db, len, off, ex, was, back, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    _, _, _, m2, _, _⟩ := (tlModeCl_of_inv hh.inv) sf.mode.toNat hc.state_at.readNat_mode |>.2.2 hmo
  obtain ⟨_, _, _, hB0, hB30⟩ := m2 hm
  have eB : back = sf.back.toInt := by
    rw [dx_rd_back hc.state_at] at g9; exact (Option.some.inj g9).symm
  have eDC : dcode = sf.distcode := by
    rw [IfStateAt.readField_of hc.state_at (e := (128, 8, .ptr codeConstTy, fun sf => sf.distcode))
      (by simp [ifFieldTable]) (fd := ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩) (by zlib_schema_field_tac)
      rfl (fun _ => rfl)] at g2
    exact (Option.some.inj g2).symm
  subst eB eDC
  have htbne : tb ≠ ctx.hereBid ∧ tb ≠ ctx.lastBid := by
    have hinv0 := hh.inv
    rcases hinv0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩
    rcases hcodes with ⟨lc, dc, _, hdc, hcds⟩
    rw [hdc] at g2; cases g2
    rcases hcds with ⟨_, doff, hdo, _⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hm_df, hk_df, hp_df, hdo⟩
    · have := htbp.symm.trans hdo; cases this
      exact ⟨dx_st_ne_here ctx, dx_st_ne_last ctx⟩
    · have := htbp.symm.trans hdo; cases this
      exact ⟨(dx_glob_safe hc hm_df hk_df hp_df).1, (dx_glob_safe hc hm_df hk_df hp_df).2.1⟩
  obtain ⟨hLb, hLop, hpowv, hcntv⟩ := dx_link_entry hent h240
  have hfl_dc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "distcode" = some (128, .ptr codeConstTy) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "distcode" = some _)
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold dxLinkAnn
  rw [vcStmtGen_block_cons_mk]
  -- `last = here;`
  refine if_seq1 (fun s1 => IfCore ctx rv sf { sv with last := some cv } s1 ∧ s1.os = os ∧
      MemMutRange m s1.mem ctx.lastBid 0 4) (fun _ => rfl) (fun _ => rfl)
    (tl_vc_last_assign hc0 hhere (fun s' a b c => ⟨a, b, c⟩)) ?_
  rintro s1 ⟨hc1, ho1, hmut1⟩
  have hct1 : CodeTableValid ctx.prog.tags s1.mem (.ptr tb toff) R cnt true := by
    rcases hct with ⟨h1, h2, h3, h4, b, off, blk, hp, hb, hin, hal, hsl⟩
    obtain ⟨rfl, rfl⟩ := Val.ptr.inj hp
    exact CodeTableValid.congr_block rfl (hmut1.2.1 _ htbne.2) ⟨h1, h2, h3, h4, _, _, blk, rfl, hb, hin, hal, hsl⟩
  have hrd_dc : Sem.readVal ctx.prog.tags s1.mem ctx.iw.stBid (Int64.ofInt ((0 : Int64).toInt + ((128 : Nat) : Int)))
      (.ptr codeConstTy) = some (.ptr tb toff) := by
    rw [← htbp]; exact hc1.state_at (128, 8, .ptr codeConstTy, fun sf => sf.distcode) (by simp [ifFieldTable])
  -- the sub-table loop
  refine if_seq1 (fun s2 => ∃ (rv' : IfRegs) (sv' : IfStkVals) (cv' : CodeVal), IfCore ctx rv' sf sv' s2 ∧
      sv'.here = some cv' ∧ sv'.last = some cv ∧ NbAgree rv rv' ∧ rv'.have_ ≤ rv.have_ ∧
      (∀ b, b ≠ ctx.hereBid → s2.mem.blocks b = s1.mem.blocks b) ∧ s2.os = s1.os ∧
      cv.bits.toNat + cv'.bits.toNat ≤ rv'.bits ∧
      CodeSlotEntryValid false true cnt R cv'.op.toNat cv'.bits.toNat cv'.val.toNat) (fun _ => rfl) (fun _ => rfl)
    (tl_vc_sub_loop (lcoff := 128) hh hmr hc1 rfl (NbAgree.refl rv)
      (fun b _ h2 => hmut1.2.1 b h2) hbits hfl_dc hrd_dc htbne.1 hct1 hLb hLop hpowv hcntv
      (fun s' hl => by
        obtain ⟨rv0, sf0, sv0, hc0', _⟩ := hl
        try dsimp only
        rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hc0'.regs_eq]; try simp [mkIfRegs])
          (by rw [hc0'.stack_eq]; try rfl)]
        exact hg s' ⟨rv0, sf0, sv0, hc0', by assumption⟩)
      (fun rv' sv' cv' s' a b c d e f g h i => ⟨rv', sv', cv', a, b, c, d, e, f, g, h, i⟩)) ?_
  rintro s2 ⟨rv', sv', cv', hc2, hh2, hl2, hag2, hhv2, hblk2, ho2, hbits2, hent2⟩
  -- `DROPBITS(last.bits);`
  refine if_seq1 (fun s3 => IfCore ctx { rv' with hold := rv'.hold / 2 ^ cv.bits.toNat, bits := rv'.bits - cv.bits.toNat } sf sv' s3 ∧ s3.mem = s2.mem ∧ s3.os = s2.os) (fun _ => rfl) (fun _ => rfl)
    (tl_vc_drop_last hc2 hl2 (by omega) (fun s' a b c => ⟨a, b, c⟩)) ?_
  rintro s3 ⟨hc3, hm3, ho3⟩
  rw [vcStmtListGen_singleton_mk]
  have hlt : sf.back.toInt + cv.bits.toNat < 2 ^ 31 := by have := hent.2.1; omega
  refine tl_vc_back_add_last hc3 hl2 hB0 hlt (fun s4 hc4 hr4 hs4 ho4 hmut4 => ?_)
  try dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (s := s4) (by rw [hr4]; try simp [mkIfRegs]) (by rw [hs4]; try rfl)]
  have hR15 := hent2.2.2.1
  simp only [Bool.false_eq_true, ↓reduceIte] at hR15
  have hbk := tlBackAddU8_toInt hB0 hlt
  obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag2
  refine hk _ (tlBackAddU8 sf.back cv.bits) sv' cv' s4 hc4 hh2 (by dsimp only; omega) (dx_sub_final hent2)
    (by rw [hbk]; omega) (by rw [hbk]; omega) a1 a5 a7 hhv2 (by dsimp only; omega)
    (fun b h1 h2 h3 => by
      rw [hmut4.2.1 b h1, hm3, hblk2 b h2]; exact hmut1.2.1 b h3)
    ((DxFrT.of_blocks (m' := s3.mem) (fun b h1 h2 _ => by rw [hm3, hblk2 b h1]; exact hmut1.2.1 b h2)).trans
      (DxFrT.of_mut_st hmut4 (Or.inr (by decide))))
    (ho4.trans (ho3.trans (ho2.trans ho1)))

end Zlib.Proof.InflateMain.Dx
