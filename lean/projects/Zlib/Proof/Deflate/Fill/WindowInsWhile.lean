import Zlib.Proof.Deflate.Fill.WindowInsData

/-!
# `fill_window` insertion `while` loop (`Zlib.Proof.DeflateFillWindowInsWhile`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-- Invariant of the insertion loop `while (s->insert) { ... }`. -/
def fwInsInv (prog : Prog) : SymState → Nat → SymState → Prop := fun s0 n s1 =>
  ∃ (dw : DeflateWitness) (vws vmore vn : Val) (S L I0 ins hsh hm wk : Nat) (vals0 vals1 : FieldVals)
    (wblk pblk hblk : Block),
    s0.regs = fwStrRegs (S - I0) vws vmore vn dw.stBid ∧ s0.stack = [] ∧
    s1.regs = fwStrRegs (S - ins) vws vmore vn dw.stBid ∧ s1.stack = [] ∧ s1.os = s0.os ∧
    n = 2 ^ 32 - (S - ins) ∧ ins ≤ I0 ∧ 3 ≤ L + ins ∧
    FwInsStatic prog.tags s0.mem dw S L I0 hsh hm wk vals0 wblk pblk hblk ∧
    FwInsData prog.tags s0.mem s1.mem s0.os dw S I0 ins hm wk vals0 vals1

/-- Measure of the insertion loop: `2^32 - str`. -/
def fwInsMeas (s : SymState) : Nat :=
  match s.regs.lookup "str" with
  | some (.int .u32 bv, _) => 2 ^ 32 - bv.toNat
  | _ => 0

theorem fwInsMeas_eq {a : Nat} (ha : a < 2 ^ 32) {vws vmore vn : Val} {stBid : BlockId} {stk : Env}
    {m : Mem} {os : OSState} :
    fwInsMeas (SymState.mk (fwStrRegs a vws vmore vn stBid) stk m os) = 2 ^ 32 - a := by
  simp [fwInsMeas, fwStrRegs, fwRegs, RegEnv.lookup_cons]
  exact congrArg _ ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt ha))

theorem fw_ofNat32_ne_zero {a : Nat} (ha : a < 2 ^ 32) (h : a ≠ 0) : BitVec.ofNat IntKind.u32.bits a ≠ 0 := by
  intro hc
  have e := congrArg BitVec.toNat hc
  change (BitVec.ofNat 32 a).toNat = (0 : BitVec 32).toNat at e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at e
  exact h e

/-- The insertion `while` loop, for a continuation `K` that accepts every exit state. -/
theorem fw_ins_while_vc {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {m0 : Mem} {os : OSState}
    {dw : DeflateWitness} {vws vmore vn : Val} {S L I0 hsh hm wk : Nat} {vals0 : FieldVals}
    {wblk pblk hblk : Block} {K : ContPost}
    (hst : FwInsStatic prog.tags m0 dw S L I0 hsh hm wk vals0 wblk pblk hblk)
    (hd0 : FwInsData prog.tags m0 m0 os dw S I0 I0 hm wk vals0 vals0)
    (h3 : 3 ≤ L + I0)
    (hk_exit : ∀ (dw' : DeflateWitness) (vws' vmore' vn' : Val) (S' L' I0' ins hsh' hm' wk' : Nat)
      (vals0' vals1 : FieldVals) (wblk' pblk' hblk' : Block) (m1 : Mem),
      fwStrRegs (S - I0) vws vmore vn dw.stBid = fwStrRegs (S' - I0') vws' vmore' vn' dw'.stBid →
      FwInsStatic prog.tags m0 dw' S' L' I0' hsh' hm' wk' vals0' wblk' pblk' hblk' →
      FwInsData prog.tags m0 m1 os dw' S' I0' ins hm' wk' vals0' vals1 →
      ins ≤ I0' → (ins = 0 ∨ L' + ins < 3) → 2 ≤ L' + ins →
      K.normal (SymState.mk (fwStrRegs (S' - ins) vws' vmore' vn' dw'.stBid) [] m1 os)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void K
      (SymState.mk (fwStrRegs (S - I0) vws vmore vn dw.stBid) [] m0 os)
      (annotateCStmtAux (fwAnnCfg (fwInsInv prog) fwInsMeas) 1 1 fwInsWhileC).1 := by
  have hS32 : S < 2 ^ 32 := by have := hst.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  dsimp only [fwInsWhileC, fwS6pre, deflateTU_fn_fill_window, annotateCStmtAux, annotateCStmtListAux, fwAnnCfg]
  show vcStmtGen true prog zlibPointerConfig contracts gEnv .void K _
    (AnnStmt.whileLoop _ _ (fwInsInv prog) fwInsMeas)
  rw [vcStmtGen_whileLoop_mk]
  simp only [↓reduceIte]
  refine ⟨⟨dw, vws, vmore, vn, S, L, I0, I0, hsh, hm, wk, vals0, vals0, wblk, pblk, hblk, rfl, rfl, rfl, rfl, rfl,
    fwInsMeas_eq (by omega), Nat.le_refl _, h3, hst, hd0⟩, fun n s1 hinv => ?_⟩
  obtain ⟨dw', vws', vmore', vn', S', L', I0', ins, hsh', hm', wk', vals0', vals1, wblk', pblk', hblk',
    hr0, _, hr1, hk1, ho1, hn, hinsI, h3', hst', hd'⟩ := hinv
  rcases s1 with ⟨r1, stk1, mem1, os1⟩
  dsimp only at hr0 hr1 hk1 ho1 hd'
  subst hr1 hk1 ho1
  have hst2 := hst'
  have hd2 := hd'
  obtain ⟨hv_lk0, hv_ss0, hv_sh0, hv_hm0, hv_win0, hv_pv0, hv_hd0, hv_wm0, hsh16, hhm, hwk, hIS, hSL, hS2w,
    _, hwsz, hwinit, _, _, _, _, _, _, _, _, hne_sw, hne_sp, hne_sh, hne_wp, hne_wh, hne_ph⟩ := hst2
  obtain ⟨hs1, hfeq, hv_ins1, ⟨H, hv_ih1, hH⟩, _, heff1, _, hrd1, _⟩ := hd2
  obtain ⟨hwb1, ⟨pblkM, hpbM, hppM, hpszM, hpevM⟩, ⟨hblkM, hhbM, hhpM, hhszM, hhevM⟩⟩ := fwIns_blocks hst' heff1
  have shb1 : SymHeap1B prog.tags mem1 os1 mem1 os1 dw'.stBid 0 internalStateSchema vals1 [] := SymHeap1B.init hs1
  dsimp only [fwStrRegs, fwRegs]
  shb_read_fld shb1
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  rotate_left
  · have h0 : ins = 0 := by
      exact Classical.byContradiction fun hne' => heq (fw_ofNat32_ne_zero (by omega) hne')
    exact hk_exit dw' vws' vmore' vn' S' L' I0' ins hsh' hm' wk' vals0' vals1 wblk' pblk' hblk' mem1 hr0 hst' hd'
      hinsI (Or.inl h0) (by omega)
  have hins0 : ins ≠ 0 := by rintro rfl; exact hne rfl
  rw [vcStmtGen_block_cons_mk]
  refine fw_uh_vc (strv := S' - ins) (j := S' - ins + 2) (vws := vws') (vmore := vmore') (vn := vn') shb1 hv_ih1
    (by rw [hfeq _ (by decide) (by decide)]; exact hv_sh0) (by rw [hfeq _ (by decide) (by decide)]; exact hv_hm0)
    (by rw [hfeq _ (by decide) (by decide)]; exact hv_win0) hsh16 (by omega) (by omega) hwb1 (by omega)
    (hwinit _ (by omega)) (fun K' hK' => fw_idx_add3sub1 (by omega) hK') ?_
  intro mA H' hH' shbA
  have hA_pv : mA.blocks dw'.prevBid = mem1.blocks dw'.prevBid :=
    shbA.sh.eff_block.2.2.1 dw'.prevBid (by simp [hpbM]) (touchesBlock_nil _) (fun h => hne_sp h.symm) id
  have hA_hd : mA.blocks dw'.headBid = mem1.blocks dw'.headBid :=
    shbA.sh.eff_block.2.2.1 dw'.headBid (by simp [hhbM]) (touchesBlock_nil _) (fun h => hne_sh h.symm) id
  have hpbA := hA_pv.trans hpbM
  have hhbA := hA_hd.trans hhbM
  have hrdA : ∀ i < hm' + 1, ∃ hv : BitVec 16,
      Sem.readVal prog.tags mA dw'.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) := fun i hi => by
    obtain ⟨hv, hrv⟩ := hrd1 i hi
    exact ⟨hv, (readVal_eq_of_blocks_eq prog.tags hA_hd _ _).trans hrv⟩
  refine fw_ins_step_vc (str := S' - ins) (ins := ins) (look := L') (wk := wk') (hsize := hm' + 1) shbA
    (FieldVals.set_self _ _ _) (by omega)
    (by rw [FieldVals.set_ne _ _ (by decide), hfeq _ (by decide) (by decide)]; exact hv_pv0)
    (by rw [FieldVals.set_ne _ _ (by decide), hfeq _ (by decide) (by decide)]; exact hv_hd0)
    (by rw [FieldVals.set_ne _ _ (by decide), hfeq _ (by decide) (by decide)]; exact hv_wm0) hwk (by omega)
    hpbA hppM hpszM hpevM hhbA hhpM hhszM hhevM hrdA
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_ins1) (by omega) (by omega)
    (by rw [FieldVals.set_ne _ _ (by decide), hfeq _ (by decide) (by decide)]; exact hv_lk0) (by omega)
    hne_sp hne_sh hne_ph ?_
  intro hv m1' pblk1 m2 hblk2 m3 hhv hb1 hwa1 hmut1 hrd_same1 hrd_oth1 hb2 hwa2 hmut2 hrd_same2 hrd_oth2 hs3 hmut3
  have hdat := fwInsData_step hst' hd' (by omega) hinsI shbA (by omega) hpbA hpszM hhbA hhszM hhv hmut1
    hrd_same1 hrd_oth1 hmut2 hrd_same2 hrd_oth2 hs3 hmut3
  have he : S' - ins + 1 = S' - (ins - 1) := by omega
  refine ⟨fun hbrk => ?_, fun hnorm => ?_⟩
  · dsimp only
    simp only [symState_exitBlock_mk, fwStrRegs, fwRegs, List.length, List.drop, List.take, List.map,
      freeStack_nil, Nat.sub_self, he]
    exact hk_exit dw' vws' vmore' vn' S' L' I0' (ins - 1) hsh' hm' wk' vals0' _ wblk' pblk' hblk' m3 hr0 hst' hdat
      (by omega) (Or.inr hbrk) (by omega)
  · dsimp only
    simp only [symState_exitBlock_mk, fwStrRegs, fwRegs, List.length, List.drop, List.take, List.map,
      freeStack_nil, Nat.sub_self, he]
    have hmeas := fwInsMeas_eq (a := S' - (ins - 1)) (by omega) (vws := vws') (vmore := vmore') (vn := vn')
      (stBid := dw'.stBid) (stk := []) (m := m3) (os := os1)
    dsimp only [fwStrRegs, fwRegs] at hmeas
    refine ⟨by rw [hmeas, hn]; omega, dw', vws', vmore', vn', S', L', I0', ins - 1, hsh', hm', wk', vals0', _,
      wblk', pblk', hblk', hr0, rfl, rfl, rfl, rfl, hmeas, by omega, by omega, hst', hdat⟩

end Zlib.Proof
