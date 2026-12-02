import Zlib.Proof.Inflate.Main.Len.FastC
import Zlib.Proof.Infback.Modes.Len.Len33

/-!
# `Zlib.Proof.InflateMainLenFastD` — `LnFastPreOK`: `inflate_fast`'s precondition at the
restored state
-/

namespace Zlib.Proof.InflateMain.Len

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem ln_rf_eq {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {st fld : String}
    {foff : Nat} {fty : CTy} (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty)) :
    readField? tags m (.ptr b off) st fld = Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty := by
  simp [readField?, hfl, bind, Option.bind]

theorem ln_zfl (ctx : IfCtx) {fld : String} {fd : FieldDesc} (h : zStreamSchema.field? fld = some fd) :
    fieldLayout? ctx.prog.tags (.structTy "z_stream_s") fld = some (fd.off, fd.ty) :=
  (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "z_stream_s") rfl h

set_option maxHeartbeats 400000 in
theorem ln_fast_pre {ctx : IfCtx} : LnFastPreOK ctx := by
  intro rv sf sv s s1 hR
  obtain ⟨hh, hm, h6, h258, hb8, hc1, _, _, _, hres, hinv1, _⟩ := hR
  have hc := hh.core
  have hpos : 0 < rv.left := by omega
  have hA : 0 < ctx.availOut0 := by have := hc.left_le; have := hc.out_le; omega
  have hout_eq : rv.out = ctx.availOut0 := by
    rcases Nat.lt_or_ge rv.out ctx.availOut0 with hlt | hge
    · have := hh.ghost.outReset hlt
      rw [hm] at this; unfold M_CHECK M_LENGTH M_DONE M_BAD at this; omega
    · exact Nat.le_antisymm hc.out_le hge
  have hl32 : rv.out < 2 ^ 32 := Nat.lt_of_le_of_lt hc1.out_le hc1.out_lt
  obtain ⟨ob, oo, po, blk, hno, hput, hb, hperm, hoo0, hsz, hpo, hpo0, hpob⟩ := hc1.out_buf.put_bounds hpos
  have hpb : PtrBlock ctx.nextOut0 = some ob := by rw [hno]; rfl
  obtain ⟨hob_own, hob_sb, _⟩ := ctx.out_foreign hA ob hpb
  have hob_st : ob ≠ ctx.iw.stBid := fun h => hob_own (h ▸ ctx.st_mem_owned)
  obtain ⟨_, hdo⟩ := ctx.out_writable hA
  -- input side
  have hAi : 0 < ctx.availIn0 := Nat.lt_of_lt_of_le (by omega) hc1.in_buf.1
  obtain ⟨_, hdi⟩ := ctx.hin_buf.resolve_left (by omega)
  have hnext_blk : ∀ b, PtrBlock rv.next = some b → PtrBlock ctx.nextIn0 = some b := fun b hp => by
    rcases hc1.in_buf.2.2 with ⟨_, hnx⟩ | ⟨ib, io, hn0, _, _, hnx⟩
    · rw [← hnx]; exact hp
    · rw [hnx] at hp; rw [hn0]; exact hp
  have hsep_io : SeparatedSlices rv.next rv.have_ rv.put rv.left := by
    obtain ⟨ib, io, _, hnx, _, _, _, _⟩ := hc1.in_buf.next_bounds (by omega)
    have hrel0 : ∃ io0, ctx.nextIn0 = .ptr ib io0 ∧
        io0.toInt ≤ io.toInt ∧ io.toInt + rv.have_ ≤ io0.toInt + ctx.availIn0 := by
      rcases hc1.in_buf.2.2 with ⟨hh, hn⟩ | ⟨ib0, io0, hn0, _, _, hn⟩
      · exact ⟨io, by rw [← hn, hnx], Int.le_refl _, by omega⟩
      · rw [hnx] at hn; injection hn with e1 e2; subst e1
        obtain ⟨⟨_, _, iblk0, hp0, _, hin_i0, _⟩, _⟩ := ctx.hin_buf.resolve_left (by omega)
        rw [hn0] at hp0; injection hp0 with e1 e3; subst e1 e3
        have hsz0 := (inBounds_iff.mp hin_i0).2
        have hlt0 := iblk0.sizeLt; rw [ptrDiffLimit_val] at hlt0
        have hle_i := hc1.in_buf.1
        have hti : io.toInt = io0.toInt + ((ctx.availIn0 - rv.have_ : Nat) : Int) := by
          rw [e2]; exact int64_ofInt_toInt (by omega) (by omega)
        exact ⟨io0, hn0, by omega, by omega⟩
    obtain ⟨io0, hn0, hlo_i, hhi_i⟩ := hrel0
    have hle_o := hc1.out_buf.1
    have h0 := ctx.hio_disj; rw [hn0, hno] at h0
    rw [hnx, hput]
    exact separatedSlices_subranges' h0 hlo_i hhi_i (by omega) (by omega)
  -- reads of the stream fields
  have rNI : readField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "next_in" = some rv.next := by
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, ln_rf_eq (ln_zfl ctx (by zlib_schema_field_tac))]
    exact hres.2.2.1
  have rNO : readField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "next_out" = some rv.put := by
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, ln_rf_eq (ln_zfl ctx (by zlib_schema_field_tac))]
    exact hres.1
  have rAI : readNatField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "avail_in" = some rv.have_ :=
    Zlib.Proof.Infback.ib_readNat_of_readVal
      (ln_rf_eq (b := ctx.sb) (off := ctx.soff) (ln_zfl ctx (by zlib_schema_field_tac))) (k := .u32) rfl
      hc1.have_lt hres.2.2.2
  have rAO : readNatField? ctx.prog.tags s1.mem ctx.strm "z_stream_s" "avail_out" = some rv.left :=
    Zlib.Proof.Infback.ib_readNat_of_readVal
      (ln_rf_eq (b := ctx.sb) (off := ctx.soff) (ln_zfl ctx (by zlib_schema_field_tac))) (k := .u32) rfl
      hc1.left_lt hres.2.1
  have rMD : readNatField? ctx.prog.tags s1.mem (.ptr ctx.iw.stBid 0) "inflate_state" "mode" = some 16200 := by
    rw [hc1.readNat_mode]; show some sf.mode.toNat = _; rw [hm]
  have rBI : readNatField? ctx.prog.tags s1.mem (.ptr ctx.iw.stBid 0) "inflate_state" "bits" = some rv.bits := by
    rw [IfStateAt.readNat_u32 hc1.state_at (fld := "bits") (off := 104) (get := fun sf => sf.sbits)
      (by simp [ifFieldTable]) (by zlib_schema_field_tac)]
    show some (BitVec.ofNat 32 rv.bits).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bits_le; omega)]
  have hhold : ∃ hold : Nat, readNatField? ctx.prog.tags s1.mem (.ptr ctx.iw.stBid 0) "inflate_state" "hold" = some hold := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsc, _⟩ := hinv1
    obtain ⟨ho, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := hsc
    exact ⟨ho, h1⟩
  -- the output prefix of this call
  have hst : (BitVec.ofNat 32 rv.out).toNat = rv.out := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
  have hleo : rv.left ≤ ctx.availOut0 := hc1.out_buf.1
  have hbeg : Int64.ofInt (po.toInt - (((BitVec.ofNat 32 rv.out).toNat : Int) - (rv.left : Int))) = oo := by
    rw [hst, hpo, hout_eq]
    have : oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int) - ((ctx.availOut0 : Int) - (rv.left : Int)) = oo.toInt := by
      omega
    rw [this, Int64.ofInt_toInt]
  have hrdBeg : Readable s1.mem (.ptr ob oo) (ctx.availOut0 - rv.left) := by
    rcases hc1.out_buf.2.2.2 with h0 | hr
    · rw [h0]
      exact ⟨ob, oo, blk, rfl, hb, inBounds_iff.mpr ⟨hoo0, by omega⟩, fun i hi => absurd hi (by omega)⟩
    · rw [← hno]; exact hr
  have hwrBeg : Writable s1.mem (.ptr ob oo) ctx.availOut0 := by
    rcases hc1.out_buf.2.2.1 with h0 | hw
    · omega
    · rw [← hno]; exact hw
  refine ⟨hc1.frame.libOk, ctx.strm, BitVec.ofNat 32 rv.out, rv.next, rv.put,
    .ptr ob (Int64.ofInt (po.toInt - (((BitVec.ofNat 32 rv.out).toNat : Int) - (rv.left : Int)))),
    .ptr ctx.iw.stBid 0, rv.have_, rv.left, rv.bits, ctx.iw.stBid, rfl, hc1.sb_tc, hc1.base.s_state, rfl,
    rNI, rAI, rNO, rAO, h6, ?_, h258, ⟨ob, po, blk, hput, hb, hperm, inBounds_iff.mpr ⟨hpo0, hpob⟩⟩,
    by rw [hst]; exact hc1.left_le, ⟨ob, po, hput, rfl, ?_, ?_, hob_st, ?_, ?_⟩, ?_, rMD, rBI, hb8, hhold,
    Or.inl ⟨ctx.iw, hinv1, rfl, ?_, ?_, ?_⟩⟩
  · rcases hc1.in_buf.2.1 with h0 | hr
    · omega
    · exact hr
  · rw [hbeg, hst, hout_eq]; exact hrdBeg
  · rw [hbeg, hst, hout_eq]; exact hwrBeg
  · exact hsep_io
  · intro sb' hp
    have : sb' = ctx.sb := by simpa [IfCtx.strm, PtrBlock] using hp.symm
    subst this
    exact ⟨hob_sb, ctx.sb_ne_st⟩
  · intro b hp hor
    have hb0 := hnext_blk b hp
    rcases hor with he | he
    · subst he; exact hdi _ hb0 (Or.inl ctx.st_mem_owned)
    · have : b = ctx.sb := by simpa [IfCtx.strm, PtrBlock] using he.symm
      subst this; exact hdi _ hb0 (Or.inr rfl)
  · intro b hp hown
    have : b = ctx.sb := by simpa [IfCtx.strm, PtrBlock] using hp.symm
    subst this; exact ctx.hsb_not_own hown
  · intro b hp hown
    exact hdi _ (hnext_blk b hp) (Or.inl hown)
  · intro b hp hown
    rw [hput] at hp
    have : b = ob := by simpa [PtrBlock] using hp.symm
    subst this
    exact hdo _ hpb (Or.inl hown)

end Zlib.Proof.InflateMain.Len
