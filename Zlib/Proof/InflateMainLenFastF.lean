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

set_option maxHeartbeats 1600000 in
theorem ln_fast_core {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s s1 : SymState}
    {rv' : Val} {m' : Mem} {os' : OSState}
    (hR : LnFastRestored ctx rv sf sv s s1)
    (hpo : FrozenInflateFastPost ctx.prog ctx.gEnv ctx.m0 ctx.os0 s1.mem s1.os (lnFastArgs ctx rv) rv' m' os') :
    ∃ md ho bi : Nat, os' = s1.os ∧ ho < 2 ^ 64 ∧ bi < 8 ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some md ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "hold" = some ho ∧
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "bits" = some bi ∧
      IfCore ctx rv (lnFastSf rv sf md ho bi) sv ⟨mkIfRegs ctx rv, ctx.stkEnv, m', os'⟩ := by
  obtain ⟨hh, hm, h6, h258, hb8, hc1, hr1, hs1, hos1, hres, hinv1, hfr1⟩ := hR
  have hc := hh.core
  have hpos : 0 < rv.left := by omega
  have hA : 0 < ctx.availOut0 := by have := hc.left_le; have := hc.out_le; omega
  rcases s1 with ⟨r1, st1, m1, o1⟩
  simp only at hr1 hs1 hos1 hres hinv1 hpo
  subst hr1 hs1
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
  obtain ⟨hpost, sb2, ob2, st2, soff2, ooff2, aO2, hhead, hrst2, hrno2, hrao2, heff, _⟩ := hpo
  obtain ⟨_, hos', _, strmPtr, start, nI, nI', nO, nO', stP, aI, aI', aO, aO', bI, bI', md', stB, sbX, obX,
    inOff, outOff, soffX, hargs, hsp, hrst, hstp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hrbi', hbi8', hrmd', _, _, _, _, _, _, _, _, _, _, _, _, hhold', _⟩ := hpost
  unfold lnFastArgs at hargs
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, _⟩ := hargs
  subst hsP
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
  refine ⟨md', ho, bI', rfl, hho, hbi8', hrmd', hrho, hrbi', hcD⟩

end Zlib.Proof.InflateMain.Len
