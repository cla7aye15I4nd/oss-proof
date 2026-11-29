import Zlib.Proof.InflateMainLenFastE

/-!
# `Zlib.Proof.InflateMainLenFastF` — the flat state after `inflate_fast`

`ln_fast_core`: from the restored state and the callee's frozen post, `IfCore` (old registers)
at the post memory with the flat fields `{restoreFields rv sf with mode, shold, sbits}` read back
from the post.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

def lnFastSf (rv : IfRegs) (sf : IfFields) (md ho bi : Nat) : IfFields :=
  { restoreFields rv sf with mode := BitVec.ofNat 32 md, shold := BitVec.ofNat 64 ho, sbits := BitVec.ofNat 32 bi }

theorem ln_readNat_bound {tags : TypeEnv} {m : Mem} {p : Val} {tag fld : String} {b : BlockId}
    {off : Int64} {ty : CTy} {k : IntKind} {n : Nat}
    (hrf : readField? tags m p tag fld = Sem.readVal tags m b off ty) (hty : ty.unqual = .int k)
    (hsg : k.signed = false)
    (h : readNatField? tags m p tag fld = some n) : n < 2 ^ k.bits := by
  unfold readNatField? at h
  rw [hrf] at h
  cases hr : Sem.readVal tags m b off ty with
  | none => simp [hr] at h
  | some v =>
    obtain ⟨bv, rfl⟩ := Zlib.Proof.Infback.ib_readVal_int_kind hty hr
    simp only [hr, bind, Option.bind, hsg, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact bv.isLt

theorem ln_sai_congr {tags : TypeEnv} {m m' : Mem} {p : Val}
    (h1 : readField? tags m' p "z_stream_s" "total_in" = readField? tags m p "z_stream_s" "total_in")
    (h2 : readField? tags m' p "z_stream_s" "total_out" = readField? tags m p "z_stream_s" "total_out")
    (h3 : readField? tags m' p "z_stream_s" "adler" = readField? tags m p "z_stream_s" "adler")
    (h4 : readField? tags m' p "z_stream_s" "data_type" = readField? tags m p "z_stream_s" "data_type")
    (h : StreamAccumulatorsInit tags m p) : StreamAccumulatorsInit tags m' p := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · unfold readNatField? at ha ⊢; rw [h1]; exact ha
  · unfold readNatField? at hb ⊢; rw [h2]; exact hb
  · unfold readNatField? at hc ⊢; rw [h3]; exact hc
  · unfold readIntField? at hd ⊢; rw [h4]; exact hd

/-- Gap G31 (callee, `inflate_fast`): when `avail_out` is unchanged by the call, the output block is
unchanged. -/
def LnG31 (ctx : IfCtx) : Prop :=
  ∀ m os args rv m' os' sb soff ob ooff availOut,
    FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 m os args rv m' os' →
    args.head? = some (.ptr sb soff) →
    readField? ctx.prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) →
    readNatField? ctx.prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    readNatField? ctx.prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut →
    m'.blocks ob = m.blocks ob

set_option maxHeartbeats 1600000 in
theorem ln_fast_core {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s s1 : SymState}
    {rv' : Val} {m' : Mem} {os' : OSState}
    (hR : LnFastRestored ctx rv sf sv s s1)
    (hpo : FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s1.mem s1.os (lnFastArgs ctx rv) rv' m' os') :
    ∃ md ho bi : Nat, os' = s1.os ∧ ho < 2 ^ 64 ∧ bi < 8 ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some md ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "hold" = some ho ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "bits" = some bi ∧
      IfCore ctx rv (lnFastSf rv sf md ho bi) sv ⟨mkIfRegs ctx rv, ctx.stkEnv, m', os'⟩ ∧
      ∃ (nI' nO' : Val) (aI' aO' : Nat),
        readField? ctx.prog.tags m' ctx.strm "z_stream_s" "next_in" = some nI' ∧
        readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" "avail_in" = some aI' ∧
        readField? ctx.prog.tags m' ctx.strm "z_stream_s" "next_out" = some nO' ∧
        readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" "avail_out" = some aO' ∧
        aI' ≤ rv.have_ ∧ aO' ≤ rv.left ∧
        (∃ ib inOff, rv.next = .ptr ib inOff ∧ nI' = .ptr ib (Int64.ofInt (inOff.toInt + (rv.have_ - aI')))) ∧
        (∃ ob po, rv.put = .ptr ob po ∧ nO' = .ptr ob (Int64.ofInt (po.toInt + (rv.left - aO'))) ∧
          Readable m' (.ptr ob (Int64.ofInt (po.toInt - ((BitVec.ofNat 32 rv.out).toNat - rv.left))))
            ((BitVec.ofNat 32 rv.out).toNat - aO')) ∧
        (md = 16200 ∨ md = 16191 ∨ md = 16209) ∧
        (md = 16200 ∨ md = 16191 → 8 * aI' + bi < 8 * rv.have_ + rv.bits) ∧
        (md ≠ 16209 → readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
          readField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "msg") ∧
        readField? ctx.prog.tags m' ctx.strm "z_stream_s" "total_in" =
          readField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "total_in" ∧
        readField? ctx.prog.tags m' ctx.strm "z_stream_s" "total_out" =
          readField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "total_out" ∧
        InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw ∧
        (∀ b, b ≠ ctx.sb → b ≠ ctx.iw.stBid → (∀ ob po, rv.put = .ptr ob po → b ≠ ob) →
          (s1.mem.blocks b).isSome = true → m'.blocks b = s1.mem.blocks b) ∧
        (∀ b blk, s1.mem.blocks b = none → m'.blocks b = some blk → s1.mem.nextBlock ≤ b) ∧
        (StreamAccumulatorsInit ctx.prog.tags s1.mem ctx.strm → StreamAccumulatorsInit ctx.prog.tags m' ctx.strm) ∧
        (md = 16209 → ∃ mb blk, readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some (.ptr mb 0) ∧
          m'.blocks mb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro ∧ (s1.mem.blocks mb).isNone = true ∧
          CString m' (.ptr mb 0)) ∧
        (LnG31 ctx → aO' = rv.left → ∀ b, ctx.outBlk? = some b → m'.blocks b = s1.mem.blocks b) := by
  obtain ⟨hh, hm, h6, h258, hb8, hc1, hr1, hs1, hos1, hres, hinv1, hfr1⟩ := hR
  have hc := hh.core
  have hpos : 0 < rv.left := by omega
  have hA : 0 < ctx.availOut0 := by have := hc.left_le; have := hc.out_le; omega
  rcases s1 with ⟨r1, st1, m1, o1⟩
  simp only at hr1 hs1 hos1 hres hinv1 hpo
  subst hr1 hs1
  have hpoK := hpo
  obtain ⟨ob, oo, po, blk, hno, hput, hb, hperm, hoo0, hsz, hpo', hpo0, hpob⟩ := hc1.out_buf.put_bounds hpos
  have hpb : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  obtain ⟨hob_own, hob_sb, _⟩ := ctx.out_foreign hA ob hpb
  have hob_st : ob ≠ ctx.iw.stBid := fun h => hob_own (h ▸ ctx.st_mem_owned)
  -- reads at the restored state
  have rNO : readField? ctx.prog.tags m1 ctx.strm "z_stream_s" "next_out" = some rv.put := by
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, ln_rf_eq (ln_zfl ctx (by zlib_schema_field_tac))]
    exact hres.1
  have rAO : readNatField? ctx.prog.tags m1 ctx.strm "z_stream_s" "avail_out" = some rv.left :=
    Zlib.Proof.Infback.ib_readNat_of_readVal
      (ln_rf_eq (b := ctx.sb) (off := ctx.soff) (ln_zfl ctx (by zlib_schema_field_tac))) (k := .u32) rfl
      hc1.left_lt hres.2.1
  -- the frozen part of the post
  obtain ⟨hpost, sb2, ob2, st2, soff2, ooff2, aO2, hhead, hrst2, hrno2, hrao2, heff, hbadF⟩ := hpo
  obtain ⟨_, hos', _, strmPtr, start, nI, nI', nO, nO', stP, aI, aI', aO, aO', bI, bI', md', stB, sbX, obX,
    inOff, outOff, soffX, hargs, hsp, hrst, hstp, hrni, hrai, hrno, hrao, hrbi0, _, hniRel, hrni', hrai',
    haiLe, _, hnoX, hno', hrno', hrao', haoLe, _, _, hrdBeg,
    hrbi', hbi8', hrmd', hmd3, hprog, hbadP, hmsgS, htin, htout, _, _, _, _, _, _, hhold', _, _, _, _, _, hinvP, _⟩ := hpost
  unfold lnFastArgs at hargs
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, hstart⟩ := hargs
  subst hsP
  injection hstart with _ hstart
  subst hstart
  have hstP : stP = .ptr ctx.iw.stBid 0 := by
    rw [hc1.base.s_state] at hrst; exact (Option.some.inj hrst).symm
  subst hstP
  injection hstp with hstB
  subst hstB
  subst hos'
  -- identify the frozen footprint
  simp only [lnFastArgs, List.head?_cons, Option.some.injEq] at hhead
  rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl] at hhead
  injection hhead with hsb2 hsoff2
  subst hsb2 hsoff2
  have hst2 : st2 = ctx.iw.stBid := by
    have : readField? ctx.prog.tags m1 (.ptr ctx.sb ctx.soff) "z_stream_s" "state" =
        some (.ptr ctx.iw.stBid 0) := hc1.base.s_state
    rw [this] at hrst2; injection hrst2 with h; injection h with h; exact h.symm
  subst hst2
  have hob2 : Val.ptr ob2 ooff2 = .ptr ob po := by
    rw [← hput]; rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl] at rNO; rw [rNO] at hrno2
    exact (Option.some.inj hrno2).symm
  injection hob2 with hob2 hooff2
  subst hob2 hooff2
  have haO2 : aO2 = rv.left := by
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl] at rAO; rw [rAO] at hrao2; exact (Option.some.inj hrao2).symm
  subst haO2
  obtain ⟨ho, hrho⟩ := hhold'
  -- split the effect
  obtain ⟨sblk, hsb, _, _, _, _⟩ := hc1.strm_bounds
  obtain ⟨stblk, hstb, _, _, hstsz, _, _⟩ := hc1.base.st_meta
  obtain ⟨mA, mB, mC, hmA, hmB, hmC, hro, _, _, hcb3⟩ := ln_split3 (b1 := ctx.sb) (b2 := ob2) (b3 := ctx.iw.stBid)
    (l1 := ctx.soff.toInt.toNat) (h1 := ctx.soff.toInt.toNat + 56)
    (l2 := ooff2.toInt.toNat) (h2 := ooff2.toInt.toNat + rv.left) (l3 := 8) (h3 := 108) heff
    (fun h => hob_sb h.symm) ctx.sb_ne_st hob_st
    (fun r hr hrb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hrb ⊢ <;>
        first | omega | exact absurd hrb hob_sb | exact absurd hrb (Ne.symm hob_sb) | exact absurd hrb ctx.sb_ne_st | exact absurd hrb (Ne.symm ctx.sb_ne_st) | exact absurd hrb hob_st | exact absurd hrb (Ne.symm hob_st))
    (fun r hr hrb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hrb ⊢ <;>
        first | omega | exact absurd hrb hob_sb | exact absurd hrb (Ne.symm hob_sb) | exact absurd hrb ctx.sb_ne_st | exact absurd hrb (Ne.symm ctx.sb_ne_st) | exact absurd hrb hob_st | exact absurd hrb (Ne.symm hob_st))
    (fun r hr hrb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hrb ⊢ <;>
        first | omega | exact absurd hrb hob_sb | exact absurd hrb (Ne.symm hob_sb) | exact absurd hrb ctx.sb_ne_st | exact absurd hrb (Ne.symm ctx.sb_ne_st) | exact absurd hrb hob_st | exact absurd hrb (Ne.symm hob_st))
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (mem_lt_nextBlock hsb) (mem_lt_nextBlock hb) (mem_lt_nextBlock hstb)
  -- the core through the three writes
  have hcA := hc1.step_sb_mut hmA (Nat.le_refl _) (by omega) (Or.inl (Nat.le_refl _))
  have hsomeB : (mA.blocks ob2).isSome = true := by rw [hmA.2.1 _ (fun h => hob_sb h)]; rw [hb]; rfl
  have hleA := hc1.out_buf.1
  have hpoN : ooff2.toInt.toNat = oo.toInt.toNat + (ctx.availOut0 - rv.left) := by omega
  have hcB := hcA.step_out_mut hmB hno hA (by omega) (by omega) hsomeB
  -- reads of the three new state fields
  have rMD : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 8) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 md')) := by
    have h := Zlib.Proof.Infback.ib_readVal_of_readNat
      (readField?_state_eq (ctx := ctx) (fld := "mode") (by zlib_schema_field_tac)) (k := .u32) rfl rfl hrmd'
    simp only [Sem.readVal, CTy.unqual] at h ⊢
    exact h
  have rBI : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 bI')) :=
    Zlib.Proof.Infback.ib_readVal_of_readNat
      (readField?_state_eq (ctx := ctx) (fld := "bits") (by zlib_schema_field_tac)) (k := .u32) rfl rfl hrbi'
  have rHO : Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 ho)) :=
    Zlib.Proof.Infback.ib_readVal_of_readNat
      (readField?_state_eq (ctx := ctx) (fld := "hold") (by zlib_schema_field_tac)) (k := .u64) rfl rfl hrho
  have hho : ho < 2 ^ 64 := ln_readNat_bound
    (readField?_state_eq (ctx := ctx) (fld := "hold") (by zlib_schema_field_tac)) (k := .u64) rfl rfl hrho
  have hstB : mB.blocks ctx.iw.stBid = m1.blocks ctx.iw.stBid := by
    rw [hmB.2.1 _ (fun h => hob_st h.symm), hmA.2.1 _ (fun h => ctx.sb_ne_st h.symm)]
  have hsaB : IfStateAt ctx mB (restoreFields rv sf) := hc1.state_at.congr_st hstB
  have hsaC : IfStateAt ctx mC (lnFastSf rv sf md' ho bI') :=
    hsaB.of_mut hcB.base.st_meta hmC
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        rw [readVal_eq_of_blocks_eq ctx.prog.tags hcb3]
        have hs := ifFieldTable_size ctx.prog.tags e he
        have hgen : e.1 + e.2.1 ≤ 8328 →
            (∀ r ∈ [(ctx.sb, ctx.soff.toInt.toNat, ctx.soff.toInt.toNat + 12),
              (ctx.sb, ctx.soff.toInt.toNat + 24, ctx.soff.toInt.toNat + 36),
              (ctx.sb, ctx.soff.toInt.toNat + 48, ctx.soff.toInt.toNat + 56),
              (ob2, ooff2.toInt.toNat, ooff2.toInt.toNat + rv.left),
              (ctx.iw.stBid, 8, 12), (ctx.iw.stBid, 96, 108)], r.1 = ctx.iw.stBid → r.2.2 ≤ e.1 ∨ e.1 + e.2.1 ≤ r.2.1) →
            Sem.readVal ctx.prog.tags m' ctx.iw.stBid (Int64.ofNat e.1) e.2.2.1 =
              some (e.2.2.2 (restoreFields rv sf)) := fun hbd hd =>
          (ln_rd_eff_b heff hstb hstsz e.1 e.2.1 e.2.2.1 hs hbd hd).trans (hc1.state_at e he)
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd (by decide) hnd
            | exact rMD
            | exact rBI
            | exact rHO
            | exact hgen (by decide) (fun r hr hrb => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hrb ⊢ <;>
                  first | omega | exact absurd hrb hob_sb | exact absurd hrb (Ne.symm hob_sb) | exact absurd hrb ctx.sb_ne_st | exact absurd hrb (Ne.symm ctx.sb_ne_st) | exact absurd hrb hob_st | exact absurd hrb (Ne.symm hob_st)))
  have hcC := hcB.step_st_mut hmC hsaC
  have hcD := hcC.step_roExt hro
  -- identify the entry values of the post
  have rNI : readField? ctx.prog.tags m1 ctx.strm "z_stream_s" "next_in" = some rv.next := by
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, ln_rf_eq (ln_zfl ctx (by zlib_schema_field_tac))]
    exact hres.2.2.1
  have rAI : readNatField? ctx.prog.tags m1 ctx.strm "z_stream_s" "avail_in" = some rv.have_ :=
    Zlib.Proof.Infback.ib_readNat_of_readVal
      (ln_rf_eq (b := ctx.sb) (off := ctx.soff) (ln_zfl ctx (by zlib_schema_field_tac))) (k := .u32) rfl
      hc1.have_lt hres.2.2.2
  have rBI0 : readNatField? ctx.prog.tags m1 (.ptr ctx.iw.stBid 0) "inflate_state" "bits" = some rv.bits := by
    rw [IfStateAt.readNat_u32 hc1.state_at (fld := "bits") (off := 104) (get := fun sf => sf.sbits)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    show some (BitVec.ofNat 32 rv.bits).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bits_le; omega)]
  rw [rNI] at hrni; injection hrni with hnI; subst hnI
  rw [rAI] at hrai; injection hrai with haI; subst haI
  rw [rNO] at hrno; injection hrno with hnO; subst hnO
  rw [rAO] at hrao; injection hrao with haO; subst haO
  rw [rBI0] at hrbi0; injection hrbi0 with hbI; subst hbI
  rw [hput] at hnoX; injection hnoX with hobX hout; subst hobX hout
  obtain ⟨ib, hnI1, hnI2⟩ := hniRel
  refine ⟨md', ho, bI', rfl, hho, hbi8', hrmd', hrho, hrbi', hcD, nI', nO', aI', aO', hrni', hrai', hrno', hrao',
    haiLe, haoLe, ⟨ib, inOff, hnI1, hnI2⟩, ⟨ob2, ooff2, hput, hno', hrdBeg⟩, hmd3, hprog, hmsgS, htin, htout,
    hinvP _ hinv1, ?_, ?_, ?_, ?_, ?_⟩
  · intro b h1 h2 h3 hs
    have hb3 := h3 ob2 ooff2 hput
    exact heff.2.2.1 b hs (fun ⟨r, hr, hrb⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hrb <;>
        first | exact h1 hrb.symm | exact hb3 hrb.symm | exact h2 hrb.symm) id id
  · intro b blk hn hs
    exact (heff.2.2.2.2.2 b blk hn hs).1
  · have hCA : mC.blocks ctx.sb = mA.blocks ctx.sb := by
      rw [hmC.2.1 _ ctx.sb_ne_st, hmB.2.1 _ (fun h => hob_sb h.symm)]
    have hsbm : m'.blocks ctx.sb = mA.blocks ctx.sb := by
      obtain ⟨blkA, hblkA, _⟩ := hmA.2.2 sblk hsb
      rw [hro.2.1 _ (mem_lt_nextBlock (show mC.blocks ctx.sb = some blkA by rw [hCA]; exact hblkA)), hCA]
    have hbS : ∃ blk, m1.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk.size := by
      obtain ⟨sb0, hsb0, h0a, h0b, h0c, h0d⟩ := hc1.strm_bounds
      exact ⟨sb0, hsb0, by omega, by omega⟩
    refine ln_sai_congr htin htout ?_ ?_
    · exact (readField?_congr_block _ hsbm).trans
        (ifacc_rf_pres (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) (by zlib_schema_field_tac) hmA hbS
          (Or.inl (by dsimp only; omega)))
    · exact (readField?_congr_block _ hsbm).trans
        (ifacc_rf_pres (fd := ⟨"data_type", 88, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) hmA hbS
          (Or.inl (by dsimp only; omega)))

  · intro h
    obtain ⟨mb, blk, hrd, hb1, hk, hp, hn⟩ := hbadF (by rw [← h]; exact hrmd')
    obtain ⟨msg, hrd2, hor⟩ := hbadP h
    have hmsg : msg = .ptr mb 0 := by
      have : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" = some (.ptr mb 0) := hrd
      rw [this] at hrd2; exact (Option.some.inj hrd2).symm
    subst hmsg
    refine ⟨mb, blk, hrd, hb1, hk, hp, hn, ?_⟩
    rcases hor with h0 | h0
    · cases h0
    · exact h0
  · intro hG31 haeq b hob
    have hb2 : b = ob2 := by
      have : (some b : Option BlockId) = some ob2 := (show PtrBlock ctx.nextOut0 = some b from hob).symm.trans hpb
      exact Option.some.inj this
    subst hb2
    exact hG31 m1 o1 (lnFastArgs ctx rv) rv' m' os' ctx.sb ctx.soff b ooff2 rv.left hpoK rfl
      (by rw [← hput]; exact rNO) rAO (by rw [haeq] at hrao'; exact hrao')

end Zlib.Proof.InflateMain.Len
