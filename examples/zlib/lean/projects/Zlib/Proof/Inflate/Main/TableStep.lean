import Zlib.Proof.Inflate.Main.Table
import Zlib.Proof.Inflate.Main.TableInv
import Zlib.Proof.Inflate.Main.TypeStep

/-!
# `Zlib.Proof.InflateMainTableStep` — the TABLE header as a loop step

`if_step_table`: from the shared invariant in mode TABLE, `ifTableHeadAnn ++ tl` is a loop step
given the LENLENS continuation `IfLenlensStep` on `tl` (BAD break, `NEEDBITS(14)` leave, and the
fall-through into LENLENS with `nlen ≤ 286`, `ndist ≤ 30`, `ncode ≤ 19`, `have = 0` re-established
in `InflateStateInv`'s mode-16197 clause; measure strictly smaller: 14 bits dropped).

Hand-off (open): `IfLenlensStep` — LENLENS / CODELENS on a hand-annotated tail `tl` (erasing to
`ifSwitchList.drop 103`; the cfg0 annotation gives the `while` loops `False` invariants).
`InflateStateInv` already carries the resumable state: mode 16197 (`ncode ≤ 19`, `have ≤ ncode`,
`lens[order[j]] ≤ 7` for `j < have`), mode 16198 (`have ≤ nlen + ndist`, `CODES` table valid at
`codes` with `lenbits ≤ 7`, `count ≤ 128`, `lens[i] ≤ 15` for `i < have`); missing only
`lencode = codes` at 16198 (gap G3). Port plan: `InfbackModesTable2..16` loop bodies with
`IfCore` in place of `IbCore`, `infbackInflateTableSpec` via `ctx.hasContract_table`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (annotateInfbackListAux)

set_option maxRecDepth 200000

theorem IfStateAt.readNat_u32 {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf)
    {fld : String} {off : Nat} {get : IfFields → BitVec 32}
    (hmem : (off, 4, CTy.int .u32, fun sf => Val.int .u32 (get sf)) ∈ ifFieldTable)
    (hf : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) :
    readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld = some (get sf).toNat := by
  have hrd := h _ hmem
  unfold readNatField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) hf]
  dsimp only at hrd ⊢
  rw [hrd]; rfl

theorem IfStateAt.readNat_mode {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf) :
    readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some sf.mode.toNat := by
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 8)
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 sf.mode) := by
    simpa [Sem.readVal, CTy.unqual] using
      h (8, 4, .int .u32, fun sf => .int .u32 sf.mode) (by simp [ifFieldTable])
  unfold readNatField?
  rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl, readField?_state_eq (ctx := ctx) (fld := "mode")]
  rw [hrd]; rfl

theorem tabF3_mode (sf : IfFields) (h : Nat) : (tabF3 sf h).mode = sf.mode := by
  simp only [tabF3, tabF2, tabF1]
theorem tabF4_mode (sf : IfFields) (h : Nat) : (tabF4 sf h).mode = sf.mode := by
  simp only [tabF4, tabF3, tabF2, tabF1]

theorem IfTabChain.st_blk {ctx : IfCtx} {m m3 : Mem} {sf : IfFields} {h : Nat}
    (hch : IfTabChain ctx m m3 sf h) {blk : Block} (hb : m.blocks ctx.iw.stBid = some blk) :
    ∃ blk', m3.blocks ctx.iw.stBid = some blk' := by
  obtain ⟨m1, m2, h1, _, h2, _, h3, _⟩ := hch
  obtain ⟨b1, hb1, _⟩ := h1.2.2 blk hb
  obtain ⟨b2, hb2, _⟩ := h2.2.2 b1 hb1
  obtain ⟨b3, hb3, _⟩ := h3.2.2 b2 hb2
  exact ⟨b3, hb3⟩

/-- `InflateStateInv` along the three count stores of the TABLE header. -/
theorem IfTabChain.inv {ctx : IfCtx} {m m3 : Mem} {sf : IfFields} {h : Nat}
    (hch : IfTabChain ctx m m3 sf h)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw)
    (hmode : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some sf.mode.toNat)
    (hmd : ¬ (16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)) :
    InflateStateInv ctx.prog.tags ctx.gEnv m3 ctx.strm ctx.iw := by
  obtain ⟨m1, m2, h1, s1, h2, s2, h3, s3⟩ := hch
  have md : ∀ (m' : Mem) (sf' : IfFields), IfStateAt ctx m' sf' → sf'.mode = sf.mode →
      ∀ mode, readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some mode →
      ¬ (16197 ≤ mode ∧ mode ≤ 16205) := by
    intro m' sf' hs he mode hr
    rw [hs.readNat_mode, he] at hr
    injection hr with hr; rw [← hr]; exact hmd
  have i1 := InflateStateInv.of_nlen (ctx := ctx) hinv h1
    ⟨_, s1.readNat_u32 (fld := "nlen") (off := 148) (get := fun sf => sf.nlen) (by simp [ifFieldTable]) (by zlib_schema_field_tac)⟩
    (fun mode hr => by rw [hmode] at hr; injection hr with hr; rw [← hr]; exact hmd)
  have i2 := InflateStateInv.of_ndist (ctx := ctx) i1 h2
    ⟨_, s2.readNat_u32 (fld := "ndist") (off := 152) (get := fun sf => sf.ndist) (by simp [ifFieldTable]) (by zlib_schema_field_tac)⟩
    (md m1 _ s1 rfl)
  exact InflateStateInv.of_ncode (ctx := ctx) i2 h3
    ⟨_, s3.readNat_u32 (fld := "ncode") (off := 144) (get := fun sf => sf.ncode) (by simp [ifFieldTable]) (by zlib_schema_field_tac)⟩
    (md m2 _ s2 rfl)

theorem IfTabChain.blocks {ctx : IfCtx} {m m3 : Mem} {sf : IfFields} {h : Nat}
    (hch : IfTabChain ctx m m3 sf h) : ∀ b, b ≠ ctx.iw.stBid → m3.blocks b = m.blocks b := by
  obtain ⟨m1, m2, h1, _, h2, _, h3, _⟩ := hch
  intro b hb
  rw [h3.2.1 b hb, h2.2.1 b hb, h1.2.1 b hb]

theorem IfTabChain.next_le {ctx : IfCtx} {m m3 : Mem} {sf : IfFields} {h : Nat}
    (hch : IfTabChain ctx m m3 sf h) : m.nextBlock ≤ m3.nextBlock := by
  obtain ⟨m1, m2, h1, _, h2, _, h3, _⟩ := hch
  exact Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1)

/-- **Open obligation** (hand-off): `case LENLENS:` onwards (`tl`) as a loop step from mode LENLENS. -/
def IfLenlensStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost)
    (tl : List AnnStmt) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16197 → (strict = true → ifMeas ctx s < n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s tl

theorem ifMeasOf_lenlens_eq (l h b : Nat) : ifMeasOf 16197 l h b = ifMeasOf 16196 l h b := by
  simp [ifMeasOf, ifTerminal, ifRank, M_DONE, M_HEAD, M_CHECK, M_LENGTH, M_TYPE, M_TYPEDO, M_COPY_,
    M_COPY]

theorem if_step_table {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {tl : List AnnStmt}
    (hK : IfStepK ctx strict n kp) (hh : IfHead ctx rv sf sv s)
    (hn : strict = true → n = ifMeas ctx s)
    (hmode : sf.mode.toNat = 16196)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (hlen : IfLenlensStep ctx strict contracts n kp tl) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (ifTableHeadAnn ctx strict ++ tl) := by
  have hc := hh.core
  have hnt : ifTerminal sf.mode.toNat = false := by rw [hmode]; decide
  have hret : rv.ret = .int .i32 0 := hh.ret0 (by rw [hmode]; decide)
  have hm0 : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits := hc.ifMeas_eq'
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · rcases hh.ghost.outReset hlt with h | h | h | h <;> (rw [hmode] at h; cases h)
    · exact Nat.le_antisymm hc.out_le hge
  have hrange : 16181 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16208 := by rw [hmode]; decide
  have hmdn : ¬ (16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205) := by rw [hmode]; decide
  have hnoin : ctx.mode0 = M_HEAD → ctx.bits0 = 0 → rv.have_ ≠ ctx.availIn0 := by
    intro hm0' hb0' hhv
    rcases (hh.ghost.noInput hm0' hb0' hhv).2.2 with h | h <;> (rw [hmode] at h; cases h)
  have hle := hc.in_buf.1
  refine vcStmtListGen_append (fun _ => rfl) hno
    (J := fun s' => vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s' tl)
    ?_ (fun s' h => h)
  refine vc_table_head hc ?_ ?_ ?_
  · -- NEEDBITS(14) out of input
    intro rv' s' hc' h0 _ hag hm _
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    refine hK.2 s' ⟨rv', sf, sv, hc', by rw [hm]; exact hh.inv, ⟨?_, ?_⟩, by rw [hm]; exact hh.msg,
      ⟨0, a1.trans hret, fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
      by rw [hm]; exact hh.lf.step_eq (Or.inr ⟨a7, a5, rfl⟩) rfl (fun h => by rw [← a7]; exact h)⟩
    · intro hm0' hb0' hhv
      exact absurd (by omega) (hnoin hm0' hb0')
    · intro hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · intro r hr h1
      rw [a1, hret] at hr; injection hr with _ h; subst h; exact absurd h1 (by decide)
  · -- too many length or distance symbols
    intro rv1 sf1 s' bid hag hn14 hhv hc' hsf1 _ hb2 hb3 hb4 ⟨m3, hch, _, mA, mB, hro, hmutS, hmutT⟩ hcs
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    have inv3 := hch.inv hh.inv hc.readNat_mode hmdn
    obtain ⟨_, _, _, _, _, _, _, s3⟩ := id hch
    have hg' : IfGhost ctx { rv1 with hold := rv1.hold / 2 ^ 5 / 2 ^ 5 / 2 ^ 4, bits := rv1.bits - 5 - 5 - 4 }
        { sf1 with mode := BitVec.ofNat 32 M_BAD } := by
      refine ⟨fun hm0' hb0' hhv' => absurd (by dsimp only at hhv'; omega) (hnoin hm0' hb0'), fun hlt => ?_⟩
      dsimp only at hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc.strm_bounds
    have hsb3 : m3.blocks ctx.sb = some sblk := (hch.blocks _ ctx.sb_ne_st).trans hsb
    have hsbA : mA.blocks ctx.sb = some sblk := by
      rw [hro.2.1 _ (mem_lt_nextBlock hsb3)]; exact hsb3
    have invA := InflateStateInv.roExt rfl (by rw [hsb3]; rfl) hro inv3
    have invB := InflateStateInv.of_strm_mut (ctx := ctx) invA hmutS ⟨sblk, hsbA, hsp, h0, hsize⟩
      (by omega)
    obtain ⟨stblk0, hstb0, _⟩ := hc.st_blk8328
    obtain ⟨stblk, hstb⟩ := hch.st_blk hstb0
    have hstA : mA.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid := hro.2.1 _ (mem_lt_nextBlock hstb)
    have hmodeB : readNatField? ctx.prog.tags mB (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat := by
      rw [readNatField?_congr_block _ ((hmutS.2.1 _ (Ne.symm ctx.sb_ne_st)).trans hstA)]
      have := s3.readNat_mode; rw [tabF3_mode] at this; exact this
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) invB hmutT 16209 (by rw [hc'.readNat_mode]; rfl)
        (by decide) (by decide)
        (fun w hw _ => InflateStateInv.wbits8 invB hmodeB hrange hw)
    have hTB : IfTotals ctx mB := ((hh.lf.2.2.of_sb_eq (hch.blocks _ ctx.sb_ne_st)).of_sb_eq
      (hro.2.1 _ (mem_lt_nextBlock hsb3))).of_sb_mut hmutS (Nat.le_refl _) ⟨sblk, hsbA, h0, hsize⟩
    refine hK.1 s' _ _ _ (IfHead.step_nonExtra
      (hlf := hh.lf.step (Or.inl (by dsimp only; decide)) (by rw [hsf1]; simp only [tabF3, tabF2, tabF1])
        (hTB.of_sb_eq (hmutT.2.1 _ ctx.sb_ne_st))
        (hh.lf.1.2.1.of_oth (fun h => by first | exact h | (rw [← a7]; exact h)) (fun b hs h1 h2 => by
          rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩
          have hlt : b < m3.nextBlock :=
            Nat.lt_of_lt_of_le (mem_lt_nextBlock hblk) hch.next_le
          rw [hmutT.2.1 b h2, hmutS.2.1 b h1, hro.2.1 b hlt, hch.blocks b h2]))
        (by obtain ⟨blk, hb, hk, hp⟩ := hb4; exact IfMsgC.of_lit hb3 hb2 hb hk hp hcs)
        (by rw [hsf1]; simp only [tabF3, tabF2, tabF1]))
      hh hc' hinv' hg' (IfMsgOk.of_fresh hb3 hb2 hb4)
      (fun h => absurd rfl h) (by rw [hsf1]; simp only [tabF3, tabF2, tabF1])
      ⟨by dsimp only; decide, by dsimp only; decide⟩ (fun b hb => ?_))
      (fun hs => ?_)
    · obtain ⟨hbs, hbt, hbin⟩ := hh.headBlk_ok hb
      rcases Option.isSome_iff_exists.mp hbin with ⟨blk, hblk⟩
      have hlt : b < m3.nextBlock :=
        Nat.lt_of_lt_of_le (mem_lt_nextBlock hblk) (Nat.le_trans hc.frame.next_le hch.next_le)
      rw [hmutT.2.1 b hbt, hmutS.2.1 b hbs, hro.2.1 b hlt, hch.blocks b hbt]
    · rw [hc'.ifMeas_eq', hn hs, hm0]
      exact ifMeasOf_lt_of_terminal hnt (by dsimp only; decide)
  · -- fall through into LENLENS
    intro rv1 s' hag hn14 hhv hc' _ hnl hnd ⟨m3, m4, hch, hmut4, s4, hmut5⟩
    obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
    have inv3 := hch.inv hh.inv hc.readNat_mode hmdn
    obtain ⟨_, _, _, _, _, _, _, s3⟩ := id hch
    have hmode3 : readNatField? ctx.prog.tags m3 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat := by
      have := s3.readNat_mode; rw [tabF3_mode] at this; exact this
    have inv4 := InflateStateInv.of_shave (ctx := ctx) inv3 hmut4
      ⟨_, s4.readNat_u32 (fld := "have") (off := 156) (get := fun sf => sf.shave) (by simp [ifFieldTable]) (by zlib_schema_field_tac)⟩
      (fun mode hr => by rw [hmode3] at hr; injection hr with hr; rw [← hr]; exact hmdn)
    have hmode4 : readNatField? ctx.prog.tags m4 (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
        some sf.mode.toNat := by
      have := s4.readNat_mode; rw [tabF4_mode] at this; exact this
    have hh32 : ∀ x : Nat, x < 2 ^ 32 → (BitVec.ofNat 32 x).toNat = x := fun x hx => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    have hnc4 := s4.readNat_u32 (fld := "ncode") (off := 144) (get := fun sf => sf.ncode) (by simp [ifFieldTable]) (by zlib_schema_field_tac)
    have hnl4 := s4.readNat_u32 (fld := "nlen") (off := 148) (get := fun sf => sf.nlen) (by simp [ifFieldTable]) (by zlib_schema_field_tac)
    have hnd4 := s4.readNat_u32 (fld := "ndist") (off := 152) (get := fun sf => sf.ndist) (by simp [ifFieldTable]) (by zlib_schema_field_tac)
    have hhv4 := s4.readNat_u32 (fld := "have") (off := 156) (get := fun sf => sf.shave) (by simp [ifFieldTable]) (by zlib_schema_field_tac)
    have hc16 : rv1.hold / 2 ^ 5 / 2 ^ 5 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      InflateStateInv.of_mode_lenlens (ctx := ctx) inv4 hmut5 (by rw [hc'.readNat_mode]; rfl)
        hnc4 hnl4 hnd4 hhv4
        (by
          simp only [tabF4, tabF3, tabF2, tabF1]
          rw [hh32 _ (by omega), hh32 _ (by omega), hh32 _ (by omega)]
          omega)
        (fun w hw => InflateStateInv.wbits8 inv4 hmode4 hrange hw)
    have hmsg' : IfMsgOk ctx s'.mem := IfMsgOk.of_pres hh.msg
      ((hmut5.2.1 _ ctx.sb_ne_st).trans ((hmut4.2.1 _ ctx.sb_ne_st).trans (hch.blocks _ ctx.sb_ne_st)))
      (fun b blk hb hk => by
        have hne := hc.glob_ne_st hb hk
        rw [hmut5.2.1 b hne, hmut4.2.1 b hne, hch.blocks b hne])
    have hg' : IfGhost ctx { rv1 with hold := rv1.hold / 2 ^ 5 / 2 ^ 5 / 2 ^ 4, bits := rv1.bits - 5 - 5 - 4 }
        (tableFields sf rv1.hold) := by
      refine ⟨fun hm0' hb0' hhv' => absurd (by dsimp only at hhv'; omega) (hnoin hm0' hb0'), fun hlt => ?_⟩
      dsimp only at hlt; rw [a5, hout_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    have hmT : (tableFields sf rv1.hold).mode = BitVec.ofNat 32 16197 := by simp only [tableFields]
    refine hlen _ _ _ s' (IfHead.step_nonExtra (hent := by rw [hmT]; decide)
      (hlf := hh.lf.step_oth hh.core (Or.inl (by rw [hmT]; decide))
        (by simp only [tableFields, tabF4, tabF3, tabF2, tabF1])
        (hh.lf.2.2.of_sb_eq ((hmut5.2.1 _ ctx.sb_ne_st).trans
          ((hmut4.2.1 _ ctx.sb_ne_st).trans (hch.blocks _ ctx.sb_ne_st))))
        (fun h => by first | exact h | (rw [← a7]; exact h))
        (fun b _ _ h2 => by rw [hmut5.2.1 b h2, hmut4.2.1 b h2, hch.blocks b h2])
        (readField?_congr_block _ ((hmut5.2.1 _ ctx.sb_ne_st).trans
          ((hmut4.2.1 _ ctx.sb_ne_st).trans (hch.blocks _ ctx.sb_ne_st))))
        (by simp only [tableFields, tabF4, tabF3, tabF2, tabF1])) hh hc' hinv' hg' hmsg' (fun _ => a1.trans hret)
      (by simp only [tableFields, tabF4, tabF3, tabF2, tabF1])
      ⟨by rw [hmT]; decide, by rw [hmT]; decide⟩
      (fun b hb => by
        have hbt := (hh.headBlk_ok hb).2.1
        rw [hmut5.2.1 b hbt, hmut4.2.1 b hbt, hch.blocks b hbt]))
      (by rw [hmT]; rfl) (fun hs => ?_)
    rw [hc'.ifMeas_eq', hn hs, hm0, hmT, hmode]
    rw [show (BitVec.ofNat 32 16197).toNat = 16197 from rfl, ifMeasOf_lenlens_eq]
    refine ifMeasOf_lt_of_prog (by decide) ?_
    change rv1.left = rv.left at a7
    change 8 * rv1.have_ + rv1.bits = 8 * rv.have_ + rv.bits at a9
    simp only [ifProg]
    rw [a7]; omega

end Zlib.Proof.InflateMain
