import Zlib.Proof.Inflate.Main.Tbl.Cdl

/-!
# `Zlib.Proof.InflateMainTblCdlB` — CODELENS, segment 2: `if (mode == BAD) break;`, `lens[256]`, BAD heads

* `tl_vc_mode_bad_check` (item 115), `tl_vc_lens256` (item 116, "invalid code -- missing
  end-of-block").
* `tl_bad_head`: the shared head in mode BAD after `strm->msg = "..."; state->mode = BAD;` from any
  head in modes 16197..16205 whose memory only changed by the `IfBadChain` (msg literal, mode).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

set_option maxRecDepth 200000

theorem tl_bv_of_toNat {x : BitVec 32} {n : Nat} (h : x.toNat = n) (hn : n < 2 ^ 32) :
    x = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

def tlModeBadCheck : AnnStmt :=
  .ifStmt (.binary .eq (.arrow (.var "state") "mode") (.var "BAD")) .breakStmt none

/-- `if (state->mode == BAD) break;` -/
theorem tl_vc_mode_bad_check {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hc : IfCore ctx rv sf sv s) (hmode : sf.mode.toNat = 16198 ∨ sf.mode.toNat = M_BAD)
    (hbrkK : sf.mode.toNat = M_BAD → k.onBreak s) (hok : sf.mode.toNat = 16198 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlModeBadCheck := by
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 8)
      (.typedef "inflate_mode" (.int .u32)) = some (.int .u32 sf.mode) := by
    simpa [Sem.readVal, CTy.unqual] using
      hc.state_at (8, 4, .int .u32, fun sf => .int .u32 sf.mode) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlModeBadCheck
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = Int64.ofNat 8 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  dsimp only at hrd
  rw [h8, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcExprR_var_mk]
  have hlu_b : (mkIfRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bs : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bb : ctx.baseEnv.lookup "BAD" = none :=
    ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide))
  have hen : Sem.enumConst? ctx.prog.tags "BAD" = some ((16209 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [hlu_b, vcVarCont_none]
  try dsimp only
  rw [hlu_bs]
  try dsimp only
  rw [hlu_bb]
  try dsimp only
  rw [hen]
  try dsimp only
  refine Zlib.Proof.Infback.ib_vcBinary_int_ty rfl rfl ⟨trivial, ?_⟩
  refine ⟨fun hne => ?_, fun hz => ?_⟩
  · rcases hmode with h | h
    · exfalso; apply hne; rw [tl_bv_of_toNat h (by decide)]; decide
    · rw [vcStmtGen_breakStmt_mk]; exact hbrkK h
  · rcases hmode with h | h
    · exact hok h
    · exfalso; apply hz; rw [tl_bv_of_toNat h (by decide)]; decide

def tlLens256Check : AnnStmt :=
  .ifStmt (.binary .eq (.index (.arrow (.var "state") "lens") (.lit 256)) (.lit 0))
    (.block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
        (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid code -- missing end-of-block"))),
      .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]) none

/-- `if (state->lens[256] == 0) { msg; state->mode = BAD; break; }` -/
theorem tl_vc_lens256 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {v : BitVec 16}
    (hc : IfCore ctx rv sf sv s)
    (hv : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * 256)) (.int .u16) =
      some (.int .u16 v))
    (hbad : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      IfBadChain ctx s.mem s'.mem → CString s'.mem (.ptr bid 0) → k.onBreak s')
    (hok : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlLens256Check := by
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlLens256Check
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_index_mk]
  refine tl_read_state_arr hc (tl_fl_arr ctx "lens" 168 640 (.int .u16) 320 2 (by zlib_schema_field_tac))
    (by simp) ?_
  rw [vcExprR_lit_mk]
  have hva : Sem.valAsInt? (Sem.ofIntCast .i32 256) = some (.i32, ((256 : Nat) : Int)) := rfl
  dsimp only [CTy.decay, CTy.unqual]
  rw [hva]
  try dsimp only
  have e168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [e168, Zlib.Proof.Infback.ib_evalPtrAdd_u16 hstb (by decide) (by change 168 + 2 * 256 ≤ _; omega)]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have e680 : Int64.ofInt ((Int64.ofNat 168).toInt + (256 : Nat) * 2) = Int64.ofNat (168 + 2 * 256) := rfl
  dsimp only at hv
  rw [e680, hv]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  try dsimp only
  rw [vcExprR_lit_mk]
  refine Zlib.Proof.Infback.ib_vcBinary_int ⟨trivial, ?_⟩
  refine Zlib.Proof.Infback.ib_vcBranch_int ?_ hok
  rw [vcStmtGen_block_cons_mk]
  refine vc_msg_bad_brkS (by decide) hc (fun s' bid hc' hos hr hs h1 h2 h3 h4 h5 h6 => ?_)
  try dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr]) (by rw [hs])]
  exact hbad s' bid hc' hos h1 h2 h3 h4 h5 h6

/-- The shared head in mode BAD after the `IfBadChain` from a head in modes 16197..16205. -/
theorem tl_bad_head {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s s' : SymState} {bid : BlockId}
    (hh : IfHead ctx rv sf sv s) (hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hc' : IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s')
    (hch : IfBadChain ctx s.mem s'.mem) (hbin : ctx.mIn.blocks bid = none)
    (hrd : readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0))
    (hblkm : ∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)
    (hcs : CString s'.mem (.ptr bid 0)) :
    IfHead ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' ∧ ifMeas ctx s' = 0 := by
  have hc := hh.core
  obtain ⟨mA, mB, hro, hmutS, hmutT⟩ := hch
  obtain ⟨sblk, hsb, hsp, h0, hsize, _⟩ := hc.strm_bounds
  have hsbA : mA.blocks ctx.sb = some sblk := by rw [hro.2.1 _ (mem_lt_nextBlock hsb)]; exact hsb
  have invA := InflateStateInv.roExt rfl (by rw [hsb]; rfl) hro hh.inv
  have invB := InflateStateInv.of_strm_mut (ctx := ctx) invA hmutS ⟨sblk, hsbA, hsp, h0, hsize⟩
    (by omega)
  obtain ⟨stblk, hstb, _⟩ := hc.st_blk8328
  have hstA : mA.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hro.2.1 _ (mem_lt_nextBlock hstb)
  have hmodeB : readNatField? ctx.prog.tags mB (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf.mode.toNat := by
    rw [readNatField?_congr_block _ ((hmutS.2.1 _ (Ne.symm ctx.sb_ne_st)).trans hstA)]
    exact hc.readNat_mode
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
    InflateStateInv.of_mode (ctx := ctx) invB hmutT 16209 (by rw [hc'.readNat_mode]; rfl)
      (by decide) (by decide)
      (fun w hw _ => InflateStateInv.wbits8 invB hmodeB (by omega) hw)
  have hTB : IfTotals ctx mB := (hh.lf.2.2.of_sb_eq
    (hro.2.1 _ (mem_lt_nextBlock hsb))).of_sb_mut hmutS (Nat.le_refl _) ⟨sblk, hsbA, h0, hsize⟩
  refine ⟨tl_head_mk hh hmr hc' hinv' (IfMsgOk.of_fresh hrd hbin hblkm)
    (by dsimp only; decide) (fun h => absurd rfl h) rfl (Nat.le_refl _) rfl rfl
    (fun b hb hbs hs => by
      have hlt : b < s.mem.nextBlock := by
        rcases Option.isSome_iff_exists.mp hs with ⟨blk, hblk⟩; exact mem_lt_nextBlock hblk
      rw [hmutT.2.1 b hb, hmutS.2.1 b hbs, hro.2.1 b hlt])
    (hTB.of_sb_eq (hmutT.2.1 _ ctx.sb_ne_st)) rfl (tl_mc_lit hbin hrd hblkm hcs), ?_⟩
  rw [hc'.ifMeas_eq']
  simp [ifMeasOf, ifTerminal, M_BAD, M_DONE, M_HEAD]

end Zlib.Proof.InflateMain.Tbl
