import Zlib.Proof.Inflate.Main.Inv
import Zlib.Proof.Inflate.Main.Leave

/-!
# `Zlib.Proof.InflateMainLeave1` — `RESTORE()` with invariant transport; first epilogue step

* `InflateStateInv.of_strm_mut`: `InflateStateInv` survives stream-cell writes below `soff+56`.
* `IfRestoreFrame`: what `RESTORE()` leaves untouched (all blocks but `strm`/`state`, and every
  `strm` field at offset `≥ 36`).
* `vc_restore_inv`: `RESTORE()` carrying `InflateStateInv` and `IfRestoreFrame`.
* `if_leave_of_tail`: `IfLeaveObligation` from the obligation `IfLeaveTail` on the epilogue after
  `RESTORE()` (statements `[25..34]`, still open).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (vcStmtGen_doWhileZero u8ConstPtrTy strmParamTy infStatePtrTy)

set_option maxRecDepth 200000

theorem InflateStateInv.of_strm_mut {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (h : InflateStateInv ctx.prog.tags ctx.gEnv m (.ptr ctx.sb ctx.soff) ctx.iw)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hsblk : ∃ sblk, m.blocks ctx.sb = some sblk ∧ sblk.perm = .rw ∧ 0 ≤ ctx.soff.toInt ∧
      ctx.soff.toInt.toNat + 112 ≤ sblk.size)
    (hhi : hi ≤ ctx.soff.toInt.toNat + 56) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw := by
  obtain ⟨sblk, hsb, hsp, h0, hsize⟩ := hsblk
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have hza : sizeofTy ctx.prog.tags (.typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
      [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
      false)) = 8 := by rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hzf : sizeofTy ctx.prog.tags (.typedef "free_func" (.fnPtr .void
      [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false)) = 8 := by
    rw [← sizeofTy_unqual]; unfold sizeofTy sizeofAux; rfl
  have hop : sizeofTy ctx.prog.tags (.typedef "voidpf" (.ptr .void)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_ptr _ _
  refine h.congr_blocks rfl
    (fun b hb => hmut.2.1 b (fun he => ctx.hsb_not_own (he ▸ hb))) ⟨?_, ?_, ?_, ?_⟩
    (fun b blk hb _ hp => hmut.2.1 b (fun he => by
      subst he; rw [hsb] at hb; cases hb; rw [hsp] at hp; cases hp))
  · exact ctx.strm_field_pres (fd := ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩)
      hsb h0 hsize hmut (by rw [h8p]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)]
        false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hza]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hzf]; decide) (Or.inl (by dsimp only; omega))
  · exact ctx.strm_field_pres (fd := ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩)
      hsb h0 hsize hmut (by rw [hop]; decide) (Or.inl (by dsimp only; omega))

/-- What `RESTORE()` leaves untouched. -/
structure IfRestoreFrame (ctx : IfCtx) (m m' : Mem) : Prop where
  others : ∀ b, b ≠ ctx.sb → b ≠ ctx.iw.stBid → m'.blocks b = m.blocks b
  strm_hi : ∀ fld fd, zStreamSchema.field? fld = some fd → 36 ≤ fd.off →
    readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" fld
  /-- `total_in` (offset 16) is not written by `RESTORE()` either. -/
  strm_tin : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "total_in" =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" "total_in"

theorem vc_restore_inv {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IfCore ctx rv sf sv s)
    (hput : rv.put = .null ∨ ∃ b o, rv.put = .ptr b o)
    (hnext : rv.next = .null ∨ ∃ b o, rv.next = .ptr b o)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem (.ptr ctx.sb ctx.soff) ctx.iw)
    (hk : ∀ s', IfCore ctx rv (restoreFields rv sf) sv s' → s'.regs = mkIfRegs ctx rv →
      s'.stack = ctx.stkEnv → s'.os = s.os → IfRestored ctx rv s'.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s'.mem (.ptr ctx.sb ctx.soff) ctx.iw →
      IfRestoreFrame ctx s.mem s'.mem →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .eq (.arrow (.var "strm") "next_out") (.var "put")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.var "left")),
          .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
          .expr (.assign .eq (.arrow (.var "state") "hold") (.var "hold")),
          .expr (.assign .eq (.arrow (.var "state") "bits") (.var "bits")) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hzs := zStreamLayoutOK_of_init ctx.h
  have hfl_no : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  have hfl_ao : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_out" =
      some (32, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_out" = some _)
  have hfl_ni : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
      some (8, .typedef "uInt" (.int .u32)) :=
    hzs.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
  have his := inflateStateLayoutOK_of_init ctx.h
  have hfl_ho : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  have hfl_bi : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    his.fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  have h8p : ∀ t : CTy, sizeofTy ctx.prog.tags (.ptr t) = 8 := fun t => sizeofTy_ptr _ _
  have h4u : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  -- next_out = put
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_ptr hc hfl_no rfl rfl hput (by decide) (by decide)
    (fun s1 hc1 hr1 hs1 ho1 hmut1 hrd1 => ?_)
  rcases s1 with ⟨r1, st1, m1, os1⟩
  simp only at hr1 hs1 ho1; subst hr1 hs1 ho1
  try dsimp only
  -- avail_out = left
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_u32 (n := rv.left) hc1 hfl_ao rfl (by decide) (by decide)
    (fun s2 hc2 hr2 hs2 ho2 hmut2 hrd2 => ?_)
  rcases s2 with ⟨r2, st2, m2, os2⟩
  simp only at hr2 hs2 ho2; subst hr2 hs2 ho2
  try dsimp only
  -- next_in = next
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_ptr hc2 hfl_ni rfl rfl hnext (by decide) (by decide)
    (fun s3 hc3 hr3 hs3 ho3 hmut3 hrd3 => ?_)
  rcases s3 with ⟨r3, st3, m3, os3⟩
  simp only at hr3 hs3 ho3; subst hr3 hs3 ho3
  try dsimp only
  -- avail_in = have
  rw [vcStmtListGen_cons_mk]
  refine vc_strm_set_u32 (n := rv.have_) hc3 hfl_ai rfl (by decide) (by decide)
    (fun s4 hc4 hr4 hs4 ho4 hmut4 hrd4 => ?_)
  rcases s4 with ⟨r4, st4, m4, os4⟩
  simp only at hr4 hs4 ho4; subst hr4 hs4 ho4
  try dsimp only
  -- state->hold = hold
  rw [vcStmtListGen_cons_mk]
  refine vc_st_set (sf' := { sf with shold := BitVec.ofNat 64 rv.hold }) hc4 hfl_ho rfl rfl rfl
    Val.noConfusion (fun m K => Zlib.Proof.Infback.vcCast_u64_id _) ⟨_, rfl⟩ rfl
    (sizeofTy_int _ _) (alignofTy_int _ _) ⟨1, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s5 hc5 hr5 hs5 ho5 hmut5 => ?_)
  rcases s5 with ⟨r5, st5, m5, os5⟩
  simp only at hr5 hs5 ho5; subst hr5 hs5 ho5
  try dsimp only
  -- state->bits = bits
  rw [vcStmtListGen_singleton_mk]
  refine vc_st_set (sf' := restoreFields rv sf) hc5 hfl_bi rfl rfl rfl
    Val.noConfusion (fun m K => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl
    (sizeofTy_int _ _) (alignofTy_int _ _) ⟨2, rfl⟩ (by decide) (by decide)
    (fun e he hd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hd (by decide))
    (fun e he hnd => by
      simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
    (fun s6 hc6 hr6 hs6 ho6 hmut6 => ?_)
  rcases s6 with ⟨r6, st6, m6, os6⟩
  simp only at hr6 hs6 ho6; subst hr6 hs6 ho6
  -- invariant transport
  obtain ⟨sb0, hsb0, hsp0, h00, hsz0, _⟩ := hc.strm_bounds
  obtain ⟨sb1, hsb1, hsp1, h01, hsz1, _⟩ := hc1.strm_bounds
  obtain ⟨sb2, hsb2, hsp2, h02, hsz2, _⟩ := hc2.strm_bounds
  obtain ⟨sb3, hsb3, hsp3, h03, hsz3, _⟩ := hc3.strm_bounds
  have hinv1 := InflateStateInv.of_strm_mut hinv hmut1 ⟨sb0, hsb0, hsp0, h00, hsz0⟩ (by omega)
  have hinv2 := InflateStateInv.of_strm_mut hinv1 hmut2 ⟨sb1, hsb1, hsp1, h01, hsz1⟩ (by omega)
  have hinv3 := InflateStateInv.of_strm_mut hinv2 hmut3 ⟨sb2, hsb2, hsp2, h02, hsz2⟩ (by omega)
  have hinv4 := InflateStateInv.of_strm_mut hinv3 hmut4 ⟨sb3, hsb3, hsp3, h03, hsz3⟩ (by omega)
  have hmut56 : MemMutRange m4 m6 ctx.iw.stBid 96 108 :=
    (hmut5.widen (by decide) (by decide)).trans (hmut6.widen (by decide) (by decide))
  have hsa6 := hc6.state_at
  have hho6 : Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofNat 96) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 rv.hold)) :=
      hsa6 (96, 8, .int .u64, fun sf => .int .u64 sf.shold) (by simp [ifFieldTable])
  have hbi6 : Sem.readVal ctx.prog.tags m6 ctx.iw.stBid (Int64.ofNat 104) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 rv.bits)) :=
      hsa6 (104, 4, .int .u32, fun sf => .int .u32 sf.sbits) (by simp [ifFieldTable])
  have hinv6 := InflateStateInv.of_hold_bits (ctx := ctx) hinv4 hmut56
    ⟨_, by unfold readNatField?; rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
      readField?_state_eq (ctx := ctx) (fld := "hold")]; rw [hho6]; rfl⟩
    ⟨rv.bits, by
      unfold readNatField?; rw [show (Val.ptr ctx.iw.stBid 0) = ctx.st from rfl,
        readField?_state_eq (ctx := ctx) (fld := "bits")]; rw [hbi6]
      show some (BitVec.ofNat 32 rv.bits).toNat = some rv.bits
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bits_le; omega)], hc.bits_le⟩
  have hframe : IfRestoreFrame ctx m m6 := by
    refine ⟨fun b h1 h2 => ?_, fun fld fd hf hoff => ?_, ?_⟩
    · rw [hmut6.2.1 b h2, hmut5.2.1 b h2, hmut4.2.1 b h1, hmut3.2.1 b h1, hmut2.2.1 b h1,
        hmut1.2.1 b h1]
    · have hok := zStreamLayoutOK_of_init ctx.h
      obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
      have hsz := (hok.fieldSizesAligns fd hmem).1
      have hmeta := hok.fieldMeta hmem
      have hS : zStreamSchema.size = 112 := rfl
      rw [hS] at hmeta
      have hfit : fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 112 := by rw [hsz]; omega
      have heq56 : m6.blocks ctx.sb = m4.blocks ctx.sb :=
        (hmut6.2.1 _ ctx.sb_ne_st).trans (hmut5.2.1 _ ctx.sb_ne_st)
      have e1 : readField? ctx.prog.tags m6 ctx.strm "z_stream_s" fld =
          readField? ctx.prog.tags m4 ctx.strm "z_stream_s" fld :=
        readField?_congr_block _ heq56
      rw [e1, ctx.strm_field_pres hsb3 h03 hsz3 hmut4 hfit (Or.inl (by omega)) hf,
        ctx.strm_field_pres hsb2 h02 hsz2 hmut3 hfit (Or.inl (by omega)) hf,
        ctx.strm_field_pres hsb1 h01 hsz1 hmut2 hfit (Or.inl (by omega)) hf,
        ctx.strm_field_pres hsb0 h00 hsz0 hmut1 hfit (Or.inl (by omega)) hf]
    · have hf : zStreamSchema.field? "total_in" = some ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩ := by
        zlib_schema_field_tac
      have hsz8 : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
        rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
      have hfit : 16 + sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) ≤ 112 := by rw [hsz8]; decide
      have heq56 : m6.blocks ctx.sb = m4.blocks ctx.sb :=
        (hmut6.2.1 _ ctx.sb_ne_st).trans (hmut5.2.1 _ ctx.sb_ne_st)
      have e1 : readField? ctx.prog.tags m6 ctx.strm "z_stream_s" "total_in" =
          readField? ctx.prog.tags m4 ctx.strm "z_stream_s" "total_in" :=
        readField?_congr_block _ heq56
      rw [e1,
        ctx.strm_field_pres hsb3 h03 hsz3 hmut4 hfit (by first | exact Or.inl (by omega) | exact Or.inr (by dsimp only; rw [hsz8]; omega) | exact Or.inr (by rw [hsz8]; omega) | exact Or.inr (by omega) | exact Or.inl (by dsimp only; omega)) hf,
        ctx.strm_field_pres hsb2 h02 hsz2 hmut3 hfit (by first | exact Or.inl (by omega) | exact Or.inr (by dsimp only; rw [hsz8]; omega) | exact Or.inr (by rw [hsz8]; omega) | exact Or.inr (by omega) | exact Or.inl (by dsimp only; omega)) hf,
        ctx.strm_field_pres hsb1 h01 hsz1 hmut2 hfit (by first | exact Or.inl (by omega) | exact Or.inr (by dsimp only; rw [hsz8]; omega) | exact Or.inr (by rw [hsz8]; omega) | exact Or.inr (by omega) | exact Or.inl (by dsimp only; omega)) hf,
        ctx.strm_field_pres hsb0 h00 hsz0 hmut1 hfit (by first | exact Or.inl (by omega) | exact Or.inr (by dsimp only; rw [hsz8]; omega) | exact Or.inr (by rw [hsz8]; omega) | exact Or.inr (by omega) | exact Or.inl (by dsimp only; omega)) hf]
  refine ⟨rfl, rfl, hk _ hc6 rfl rfl rfl ?_ hinv6 hframe⟩
  -- readbacks: strm cell untouched by the two state writes
  have hsb56 : m6.blocks ctx.sb = m4.blocks ctx.sb :=
    (hmut6.2.1 _ ctx.sb_ne_st).trans (hmut5.2.1 _ ctx.sb_ne_st)
  have rw6 := fun off ty => readVal_eq_of_blocks_eq ctx.prog.tags hsb56 off ty
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rw6]
    refine hc3.strm_rd_pres hmut4 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    refine hc2.strm_rd_pres hmut3 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    refine hc1.strm_rd_pres hmut2 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    exact hrd1
  · rw [rw6]
    refine hc3.strm_rd_pres hmut4 (by rw [h4u]; decide) (by rw [h4u]; omega) ?_
    refine hc2.strm_rd_pres hmut3 (by rw [h4u]; decide) (by rw [h4u]; omega) ?_
    exact hrd2
  · rw [rw6]
    refine hc3.strm_rd_pres hmut4 (by rw [h8p]; decide) (by rw [h8p]; omega) ?_
    exact hrd3
  · rw [rw6]; exact hrd4

/-! ## `RESTORE()` from the leave post -/

/-- Pointer shape of the entry `next_in` / `next_out` (provable from `Sem.readVal` at pointer
type, which only returns `NULL` or block pointers; kept as an explicit hypothesis). -/
def IfPtrShapes (ctx : IfCtx) : Prop :=
  (ctx.nextIn0 = .null ∨ ∃ b o, ctx.nextIn0 = .ptr b o) ∧
  (ctx.nextOut0 = .null ∨ ∃ b o, ctx.nextOut0 = .ptr b o)

theorem IfInBuf.shape {ctx : IfCtx} {m : Mem} {h : Nat} {nx : Val} (hs : IfPtrShapes ctx)
    (hib : IfInBuf ctx m h nx) : nx = .null ∨ ∃ b o, nx = .ptr b o := by
  rcases hib.2.2 with ⟨_, rfl⟩ | ⟨ib, io, _, _, _, rfl⟩
  · exact hs.1
  · exact Or.inr ⟨_, _, rfl⟩

theorem IfOutBuf.shape {ctx : IfCtx} {m : Mem} {l : Nat} {p : Val} (hs : IfPtrShapes ctx)
    (hob : IfOutBuf ctx m l p) : p = .null ∨ ∃ b o, p = .ptr b o := by
  rcases hob.2.1 with ⟨_, rfl⟩ | ⟨ob, oo, _, rfl⟩
  · exact hs.2
  · exact Or.inr ⟨_, _, rfl⟩

/-- `IfMsgOk` survives `RESTORE()`. -/
theorem IfMsgOk.of_restore {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} (hc : IfCore ctx rv sf sv s) (hmsg : IfMsgOk ctx s.mem)
    (hfr : IfRestoreFrame ctx s.mem m') : IfMsgOk ctx m' := by
  intro msg0 h0
  obtain ⟨msg', hrd, hor⟩ := hmsg msg0 h0
  refine ⟨msg', by rw [hfr.strm_hi "msg" _ (by zlib_schema_field_tac) (by decide)]; exact hrd, ?_⟩
  rcases hor with h | ⟨b, blk, hb, hin, hbb, hk, hp⟩
  · exact Or.inl h
  · obtain ⟨sblk, hsb, hsp, _⟩ := hc.strm_bounds
    obtain ⟨stblk, hstb, hstk, _⟩ := hc.base.st_meta
    have h1 : b ≠ ctx.sb := fun he => by subst he; rw [hsb] at hbb; cases hbb; rw [hsp] at hp; cases hp
    have h2 : b ≠ ctx.iw.stBid := fun he => by
      subst he; rw [hstb] at hbb; cases hbb; rw [hstk] at hk; cases hk
    exact Or.inr ⟨b, blk, hb, hin, (hfr.others b h1 h2).trans hbb, hk, hp⟩

/-- **Open obligation**: the epilogue after `RESTORE()` (statements `[25..34]`). -/
def IfLeaveTail (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv)
    (R : Val → Mem → OSState → Prop) : Prop :=
  ∀ s rv sf sv, IfCore ctx rv (restoreFields rv sf) sv s → IfRestored ctx rv s.mem →
    InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw →
    IfGhost ctx rv sf → IfMsgOk ctx s.mem → IfRetOk ctx rv →
    (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD →
      ctx.bits0 = 0 → rv.have_ < ctx.availIn0) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { normal := fun _ => False, onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := R, onGoto := fun _ _ => False } s (ifLeaveAnn.drop 1)

/-- The `RESTORE()` step of the epilogue. -/
theorem if_leave_of_tail {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {R : Val → Mem → OSState → Prop}
    (hshape : IfPtrShapes ctx) (htail : IfLeaveTail ctx strict contracts R) :
    IfLeaveObligation ctx strict contracts R := by
  intro s ⟨rv, sf, sv, hc, hinv, hg, hmsg, hret, hr1⟩
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) _ _
    (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  exact vc_restore_inv hc (hc.out_buf.shape hshape) (hc.in_buf.shape hshape) hinv
    (fun s' hc' _ _ _ hrest hinv' hfr =>
      htail s' rv sf sv hc' hrest hinv' hg (hmsg.of_restore hc hfr) hret hr1)

end Zlib.Proof.InflateMain
