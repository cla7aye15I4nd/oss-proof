import Zlib.Proof.Inflate.Main.Len.FastG
import Zlib.Proof.Inflate.Main.Len.Arms

/-!
# `Zlib.Proof.InflateMainLenFastH` — `LnFastHeadOK` from the callee gap `LnG8`

The frozen post of `inflate_fast` read back into the `LOAD` registers and the shared head (modes
LEN / TYPE / BAD), with the measure decrease from the post's progress clause; on BAD, `IfMsgOk`
comes from `LnG8`; on TYPE the `back = -1` store is `ln_head_back_type`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx

set_option maxRecDepth 200000

theorem ln_readable_shift {m : Mem} {b : BlockId} {o : Int64} {n k : Nat}
    (h : Readable m (.ptr b o) n) (hk : k ≤ n) :
    Readable m (.ptr b (Int64.ofInt (o.toInt + k))) (n - k) := by
  obtain ⟨b', o', blk, hp, hb, hin, hcon⟩ := h
  injection hp with e1 e2; subst e1 e2
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have ho : (Int64.ofInt (o.toInt + k)).toInt = o.toInt + k := int64_ofInt_toInt (by omega) (by omega)
  refine ⟨_, _, blk, rfl, hb, inBounds_iff.mpr ⟨by rw [ho]; omega, by rw [ho]; omega⟩, fun i hi => ?_⟩
  have := hcon (k + i) (by omega)
  have hidx : (Int64.ofInt (o.toInt + k)).toInt.toNat + i = o.toInt.toNat + (k + i) := by rw [ho]; omega
  rw [hidx]; exact this

theorem ln_meas_lt2 {m m' l l' h h' b b' : Nat} (hm : 16199 ≤ m ∧ m ≤ 16205)
    (hm' : ifTerminal m' = false) (hr' : ifRank m' ≤ 3) (hl : l' ≤ l)
    (hp : 8 * h' + b' < 8 * h + b) : ifMeasOf m' l' h' b' < ifMeasOf m l h b := by
  have ht : ifTerminal m = false := by
    show (decide (16208 ≤ m) || decide (m < 16180)) = false; simp; omega
  have hr : ifRank m = 3 := by
    show (if m = 16206 ∨ m = 16207 then 0 else if m = 16191 ∨ m = 16192 then 1
      else if m = 16194 ∨ m = 16195 then 2 else 3) = 3
    have n1 : ¬(m = 16206 ∨ m = 16207) := by omega
    have n2 : ¬(m = 16191 ∨ m = 16192) := by omega
    have n3 : ¬(m = 16194 ∨ m = 16195) := by omega
    simp only [n1, n2, n3, ↓reduceIte]
  unfold ifMeasOf
  rw [ht, hm', hr]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold ifProg
  omega

theorem ln_g8 (ctx : IfCtx) : LnG8 ctx := by
  intro m os args rv m' os' sb soff stBid hpo hhd hst hmd
  obtain ⟨_, sb2, ob2, st2, soff2, ooff2, aO2, hhead, hrst2, _, _, _, hbad, _⟩ := hpo
  rw [hhd] at hhead
  injection hhead with h; injection h with h1 h2
  subst h1 h2
  rw [hst] at hrst2; injection hrst2 with h; injection h with h3
  subst h3
  exact hbad hmd

theorem ln_g31 (ctx : IfCtx) : LnG31 ctx := by
  intro m os args rv m' os' sb soff ob ooff aO hpo hhd hno hao hao'
  obtain ⟨_, sb2, ob2, st2, soff2, ooff2, aO2, hhead, _, hrno2, hrao2, _, _, hout⟩ := hpo
  rw [hhd] at hhead
  injection hhead with h; injection h with h1 h2
  subst h1 h2
  rw [hno] at hrno2; injection hrno2 with h; injection h with h3 _
  subst h3
  rw [hao] at hrao2; injection hrao2 with h4
  subst h4
  exact hout hao'

set_option maxHeartbeats 1600000 in
theorem ln_fast_head {ctx : IfCtx} {strict : Bool} (hG31 : LnG31 ctx) : LnFastHeadOK ctx strict := by
  intro rv sf sv s s1 rv' m' os' n hR hn hpo
  obtain ⟨md, ho, bi, hos', hho, hbi8, hrmd, hrho, hrbi, hcD, nI', nO', aI', aO', hrni', hrai', hrno', hrao',
    haiLe, haoLe, ⟨ib, inOff, hnI1, hnI2⟩, ⟨ob, po, hput, hnO2, hrdBeg⟩, hmd3, hprog, hmsgS, htin, htout,
    hinv', hblkS, hnewS, hacc1, hbad1, hg31c⟩ := ln_fast_core hR hpo
  have hR0 := hR
  obtain ⟨hh, hm, h6, h258, hb8, hc1, hr1, hs1, hos1, hres, hinv1, hfr1⟩ := hR
  have hc := hh.core
  have hpos : 0 < rv.left := by omega
  have hA : 0 < ctx.availOut0 := by have := hc.left_le; have := hc.out_le; omega
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      rw [hm] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hc.out_le hge
  have hl32 : rv.out < 2 ^ 32 := Nat.lt_of_le_of_lt hc1.out_le hc1.out_lt
  have hst : (BitVec.ofNat 32 rv.out).toNat = rv.out := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
  obtain ⟨ob0, oo, po0, blk, hno, hput0, hb, hperm, hoo0, hsz, hpo', hpo0, hpob⟩ := hc1.out_buf.put_bounds hpos
  rw [hput] at hput0; injection hput0 with e1 e2; subst e1 e2
  have hpb : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  obtain ⟨hob_own, hob_sb, _⟩ := ctx.out_foreign hA ob hpb
  have hob_st : ob ≠ ctx.iw.stBid := fun h => hob_own (h ▸ ctx.st_mem_owned)
  have hleo := hc1.out_buf.1
  -- registers after `LOAD()`
  have hmd_lt : md < 2 ^ 32 := by rcases hmd3 with h | h | h <;> omega
  have hmdN : (BitVec.ofNat 32 md).toNat = md := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd_lt]
  -- input buffer
  have hin' : IfInBuf ctx m' aI' nI' := by
    have hib := hcD.in_buf
    rw [hnI1] at hib
    have h := IfInBuf.advance hib (c := rv.have_ - aI') (by omega) (by omega)
    have e1 : rv.have_ - (rv.have_ - aI') = aI' := by omega
    have e2 : inOff.toInt + ((rv.have_ - aI' : Nat) : Int) = inOff.toInt + ((rv.have_ : Int) - (aI' : Int)) := by
      omega
    rw [e1, e2] at h
    rw [hnI2]; exact h
  -- output buffer
  have hbeg : Int64.ofInt (po.toInt - (((BitVec.ofNat 32 rv.out).toNat : Int) - (rv.left : Int))) = oo := by
    rw [hst, hpo', hout_eq]
    have : oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int) - ((ctx.availOut0 : Int) - (rv.left : Int)) = oo.toInt := by
      omega
    rw [this, Int64.ofInt_toInt]
  have hrdPut : Readable m' (.ptr ob po) (rv.left - aO') := by
    have h1 := hrdBeg
    rw [hbeg, hst, hout_eq] at h1
    have h2 := ln_readable_shift h1 (k := ctx.availOut0 - rv.left) (by omega)
    have e : Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int)) = po := by
      rw [← hpo', Int64.ofInt_toInt]
    rw [e] at h2
    have e2 : ctx.availOut0 - aO' - (ctx.availOut0 - rv.left) = rv.left - aO' := by omega
    rw [e2] at h2; exact h2
  have hout' : IfOutBuf ctx m' aO' nO' := by
    have h := IfOutBuf.advance hcD.out_buf hput (c := rv.left - aO') (by omega) hpos (by rw [hput]; exact hrdPut)
    have e1 : rv.left - (rv.left - aO') = aO' := by omega
    have e2 : po.toInt + ((rv.left - aO' : Nat) : Int) = po.toInt + ((rv.left : Int) - (aO' : Int)) := by omega
    rw [e1, e2] at h
    rw [hnO2]; exact h
  let rvL := loadRegs rv nO' aO' nI' aI' ho bi
  have hcL : IfCore ctx rvL (lnFastSf rv sf md ho bi) sv ⟨mkIfRegs ctx rvL, ctx.stkEnv, m', os'⟩ :=
    hcD.with_regs rvL hcD.ret_ty hcD.len_ty hcD.from_ty hcD.copy_ty (by show bi ≤ 39; omega) hho hcD.in_eq
      (by show aO' ≤ rv.out; have := hc1.left_le; omega) hcD.out_le hin' hout'
  -- the `LOAD` reads
  obtain ⟨sblk', hsb', _, _, _, _⟩ := hcD.strm_bounds
  obtain ⟨stb', hstb', _⟩ := hcD.st_blk8328
  rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl] at hrni' hrai' hrno' hrao'
  have rNO : Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((24 : Nat) : Int)))
      (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some nO' :=
    (ln_rf_eq (ln_zfl ctx (fld := "next_out") (by zlib_schema_field_tac))).symm.trans hrno'
  have rNI : Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((0 : Nat) : Int)))
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some nI' :=
    (ln_rf_eq (ln_zfl ctx (fld := "next_in") (by zlib_schema_field_tac))).symm.trans hrni'
  have rAO : Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((32 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 aO')) :=
    Zlib.Proof.Infback.ib_readVal_of_readNat (ln_rf_eq (ln_zfl ctx (fld := "avail_out") (by zlib_schema_field_tac))) (k := .u32) rfl rfl hrao'
  have rAI : Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((8 : Nat) : Int)))
      (.typedef "uInt" (.int .u32)) = some (.int .u32 (BitVec.ofNat 32 aI')) :=
    Zlib.Proof.Infback.ib_readVal_of_readNat (ln_rf_eq (ln_zfl ctx (fld := "avail_in") (by zlib_schema_field_tac))) (k := .u32) rfl rfl hrai'
  have rHO : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 ho)) :=
    Zlib.Proof.Infback.ib_readVal_of_readNat
      (readField?_state_eq (ctx := ctx) (fld := "hold") (by zlib_schema_field_tac)) (k := .u64) rfl rfl hrho
  have rBI : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 bi)) :=
    Zlib.Proof.Infback.ib_readVal_of_readNat
      (readField?_state_eq (ctx := ctx) (fld := "bits") (by zlib_schema_field_tac)) (k := .u32) rfl rfl hrbi
  -- blocks other than `strm`, `state`, the output block
  have hblk' : ∀ b, b ≠ ctx.sb → b ≠ ctx.iw.stBid → b ≠ ob → b < s1.mem.nextBlock →
      m'.blocks b = s1.mem.blocks b := fun b h1 h2 h3 hlt => by
    cases hs : s1.mem.blocks b with
    | some _ =>
      rw [← hs]
      refine hblkS b h1 h2 (fun ob' po' hp => ?_) (by rw [hs]; rfl)
      rw [hput] at hp; injection hp with e _; rw [← e]; exact h3
    | none =>
      cases hm' : m'.blocks b with
      | none => rfl
      | some blk' => exact absurd (hnewS b blk' hs hm') (Nat.not_le.mpr hlt)
  -- message
  have hmsg1 : IfMsgOk ctx s1.mem := IfMsgOk.of_restore hc hh.msg hfr1
  obtain ⟨sblk1, hsb1, hsp1, _⟩ := hc1.strm_bounds
  obtain ⟨stblk1, hstb1, hstk1, _⟩ := hc1.base.st_meta
  have hglob : ∀ b blk, s1.mem.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = s1.mem.blocks b := fun b blk' hb' hk hp =>
    hblk' b (fun e => by subst e; rw [hsb1] at hb'; injection hb' with hb'; subst hb'; rw [hsp1] at hp; cases hp)
      (fun e => by subst e; rw [hstb1] at hb'; injection hb' with hb'; subst hb'; rw [hstk1] at hk; cases hk)
      (fun e => by subst e; rw [hb] at hb'; injection hb' with hb'; subst hb'; rw [hperm] at hp; cases hp)
      (mem_lt_nextBlock hb')
  have hmsgL : md ≠ 16209 → IfMsgOk ctx m' := fun hne msg0 h0 => by
    obtain ⟨msg', hrd, hor⟩ := hmsg1 msg0 h0
    refine ⟨msg', (hmsgS hne).trans hrd, ?_⟩
    rcases hor with h | ⟨b, blk', hb', hin, hbb, hk, hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, blk', hb', hin, by rw [hglob b blk' hbb hk hp]; exact hbb, hk, hp⟩
  have hmsgB : md = 16209 → IfMsgOk ctx m' := fun h => by
    obtain ⟨mb, blk', hrd, hb', hk, hp, hnone, _⟩ := hbad1 h
    intro msg0 _
    refine ⟨.ptr mb 0, hrd, Or.inr ⟨mb, blk', rfl, ?_, hb', hk, hp⟩⟩
    have hlt := hnewS mb blk' (Option.isNone_iff_eq_none.mp hnone) hb'
    exact ctx.mIn.fresh mb (Nat.le_trans hc1.frame.next_le hlt)
  have hmsgM : IfMsgOk ctx m' := by
    by_cases h : md = 16209
    · exact hmsgB h
    · exact hmsgL h
  have hg' : IfGhost ctx rvL (lnFastSf rv sf md ho bi) := by
    refine ⟨fun hm0 hb0 hhv => ?_, fun hlt => ?_⟩
    · have hle := hc.in_buf.1
      have hhv' : rv.have_ = ctx.availIn0 := by
        have : aI' = ctx.availIn0 := hhv
        omega
      have := (hh.ghost.noInput hm0 hb0 hhv').2.2
      rw [hm] at this; unfold M_HEAD M_TYPEDO at this; omega
    · have : rv.out < ctx.availOut0 := hlt
      omega
  have hblkH : ∀ b, IfHeadBlk ctx.prog.tags s.mem ctx.head0 b → m'.blocks b = s.mem.blocks b := fun b hbh => by
    obtain ⟨h1, h2, h3⟩ := hh.headBlk_ok hbh
    have h4 : b ≠ ob := fun he => by
      subst he; exact (ctx.hheadBlks b (hh.headBlk_mIn hbh)).2.2.2.1 hA hpb
    rcases Option.isSome_iff_exists.mp h3 with ⟨x, hx⟩
    rw [hblk' b h1 h2 h4 (Nat.lt_of_lt_of_le (mem_lt_nextBlock hx) hc1.frame.next_le), hfr1.others b h1 h2]
  have htot : IfTotals ctx m' := by
    obtain ⟨⟨ti, h1⟩, ⟨to_, h2⟩, hacc⟩ := hh.lf.2.2
    have e1 := ln_rf_eq (tags := ctx.prog.tags) (m := m') (b := ctx.sb) (off := ctx.soff)
      (ln_zfl ctx (by zlib_schema_field_tac : zStreamSchema.field? "total_in" = some _))
    have e0 := ln_rf_eq (tags := ctx.prog.tags) (m := s.mem) (b := ctx.sb) (off := ctx.soff)
      (ln_zfl ctx (by zlib_schema_field_tac : zStreamSchema.field? "total_in" = some _))
    have f1 := ln_rf_eq (tags := ctx.prog.tags) (m := m') (b := ctx.sb) (off := ctx.soff)
      (ln_zfl ctx (by zlib_schema_field_tac : zStreamSchema.field? "total_out" = some _))
    have f0 := ln_rf_eq (tags := ctx.prog.tags) (m := s.mem) (b := ctx.sb) (off := ctx.soff)
      (ln_zfl ctx (by zlib_schema_field_tac : zStreamSchema.field? "total_out" = some _))
    refine ⟨⟨ti, ?_⟩, ⟨to_, ?_⟩, fun h0 => hacc1 (ln_sai_congr hfr1.strm_tin
      (hfr1.strm_hi "total_out" _ (by zlib_schema_field_tac) (by decide))
      (hfr1.strm_hi "adler" _ (by zlib_schema_field_tac) (by decide))
      (hfr1.strm_hi "data_type" _ (by zlib_schema_field_tac) (by decide)) (hacc h0))⟩
    · rw [← e1]
      have := htin.trans hfr1.strm_tin
      rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl] at this
      rw [this, e0]; exact h1
    · rw [← f1]
      have := htout.trans (hfr1.strm_hi "total_out" _ (by zlib_schema_field_tac) (by decide))
      rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl] at this
      rw [this, f0]; exact h2
  have hmc1 : IfMsgC ctx s1.mem := hh.lf.1.2.2.1.of_oth hc
    (hfr1.strm_hi "msg" _ (by zlib_schema_field_tac) (by decide)) (fun b _ h1 h2 => hfr1.others b h1 h2)
  have hmc : IfMsgC ctx m' := by
    by_cases h : md = 16209
    · obtain ⟨mb, blk', hrd, hb', hk, hp, hnone, hcs⟩ := hbad1 h
      have hlt := hnewS mb blk' (Option.isNone_iff_eq_none.mp hnone) hb'
      exact IfMsgC.of_lit hrd (ctx.mIn.fresh mb (Nat.le_trans hc1.frame.next_le hlt)) hb' hk hp hcs
    · exact hmc1.congr (hmsgS h) hglob
  have hou : IfOutUnch ctx rvL m' := by
    intro hl' b hpos hob
    have hl0 : rv.left = ctx.availOut0 := by
      have : aO' = ctx.availOut0 := hl'
      have := hc.left_le; have := hc.out_le; omega
    have haeq : aO' = rv.left := by have : aO' = ctx.availOut0 := hl'; omega
    have hb1 : b ≠ ctx.sb := fun he => by
      subst he
      have : PtrBlock ctx.nextOut0 = some ctx.sb := hob
      rw [hpb] at this; exact hob_sb (Option.some.inj this)
    have hb2 : b ≠ ctx.iw.stBid := fun he => by
      subst he
      have : PtrBlock ctx.nextOut0 = some ctx.iw.stBid := hob
      rw [hpb] at this; exact hob_st (Option.some.inj this)
    rw [hg31c hG31 haeq b hob, hfr1.others b hb1 hb2]
    exact hh.lf.1.2.1 hl0 b hpos hob
  have hhL : IfHead ctx rvL (lnFastSf rv sf md ho bi) sv ⟨mkIfRegs ctx rvL, ctx.stkEnv, m', os'⟩ :=
    IfHead.step_nonExtra hh hcL hinv' hg' hmsgM (fun _ => hh.ret0 (by rw [hm]; decide)) rfl
      (by show (BitVec.ofNat 32 md).toNat ≠ M_HEAD ∧ (BitVec.ofNat 32 md).toNat ≠ 16185
          rw [hmdN]; unfold M_HEAD; rcases hmd3 with h | h | h <;> omega)
      hblkH
      (IfLeaveFacts.step hh.lf (Or.inl (by
        show 16181 ≤ (BitVec.ofNat 32 md).toNat; rw [hmdN]; rcases hmd3 with h | h | h <;> omega)) rfl htot
        hou hmc)
      (by show ¬ IfEntryMode (BitVec.ofNat 32 md).toNat
          rw [hmdN]; unfold IfEntryMode M_MEM M_HEAD; rcases hmd3 with h | h | h <;> omega)
  have hmeas0 : strict = true → ifMeasOf 16200 rv.left rv.have_ rv.bits ≤ n := fun hs => by
    have := hn hs; rw [hc.ifMeas_eq', hm] at this; exact this
  refine ⟨nO', nI', aO', aI', ho, bi, ⟨sblk', hsb'⟩, ⟨stb', hstb'⟩, rNO, rAO, rNI, rAI, rHO, rBI,
    Or.inr ⟨_, _, hnO2⟩, Or.inr ⟨_, _, hnI2⟩, lnFastSf rv sf md ho bi, sv, hcL,
    by show (BitVec.ofNat 32 md).toNat = 16200 ∨ (BitVec.ofNat 32 md).toNat = 16191 ∨ (BitVec.ofNat 32 md).toNat = 16209
       rw [hmdN]; exact hmd3, fun hne => ⟨hhL, fun hs => ?_⟩,
    fun ht s'' hc'' hos'' hmut'' => ⟨ln_head_back_type hhL (by show (BitVec.ofNat 32 md).toNat = 16191; exact ht)
      hc'' hmut'' (by rw [lnBM1_toInt]; decide), fun hs => ?_⟩⟩
  · rw [hcL.ifMeas_eq']
    show ifMeasOf (BitVec.ofNat 32 md).toNat aO' aI' bi < n
    have hne' : md ≠ 16191 := by
      intro h; apply hne; show (BitVec.ofNat 32 md).toNat = 16191; rw [hmdN]; exact h
    rw [hmdN]
    rcases hmd3 with h | h | h
    · subst h
      exact Nat.lt_of_lt_of_le (ln_meas_lt2 ⟨by decide, by decide⟩ (by decide) (by decide) haoLe
        (hprog (Or.inl rfl))) (hmeas0 hs)
    · exact absurd h hne'
    · subst h
      have hb2 := dx_meas_bad aO' aI' bi 16200 rv.left rv.have_ rv.bits ⟨by decide, by decide⟩
      rw [hb2.1]; have := hmeas0 hs; omega
  · rw [hc''.ifMeas_eq']
    show ifMeasOf (BitVec.ofNat 32 md).toNat aO' aI' bi < n
    have hmd' : md = 16191 := by rw [← hmdN]; exact ht
    rw [hmdN, hmd']
    exact Nat.lt_of_lt_of_le (ln_meas_lt2 ⟨by decide, by decide⟩ (by decide) (by decide) haoLe
      (hprog (Or.inr hmd'))) (hmeas0 hs)

end Zlib.Proof.InflateMain.Len
