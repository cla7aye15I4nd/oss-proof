import Zlib.Proof.Inflate.Main.Leave
import Zlib.Proof.Inflate.Main.Msg

/-!
# `Zlib.Proof.InflateMainTerm` — `BITS(n)` and the Terminal Cases of `inflate()`

* `vc_bits_reg`: `BITS(e)` (`((unsigned)hold & ((1U << (e)) - 1))`) over any register file.
* `ifSwAnn i`: annotated switch-item list from index `i` (`annotateInfbackListAux ifAnnCfg0`).
* `vc_ret_goto_tail`: `ret = e; goto inf_leave; …rest` (rest unreachable).
* Case VCs (target lists `ifSwAnn (i+1)` after the `case` label at item `i`):
  `if_case_done` (item 181), `if_case_bad` (184), `if_case_mem` (187), `if_case_sync` (189),
  `if_case_default` (190).
* `IfReturnErr`: open obligation for the two in-loop `return`s (`Z_MEM_ERROR`, `Z_STREAM_ERROR`):
  the post at the current state.  It is the same "core ⇒ `FrozenInflatePostL`" lemma that the
  epilogue needs, without `RESTORE`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (annotateInfbackListAux)

set_option maxRecDepth 200000

/-! ## 1. `BITS(e)` -/

/-- `BITS(e)` for any register file where `hold` holds `hold < 2^64`, and any side-effect-free
`e` evaluating to `n < 32`. -/
theorem vc_bits_reg {ctx : IfCtx} {contracts : ContractEnv}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)} {hold : Nat}
    {e : CExpr} {ik : IntKind} {nbv : BitVec ik.bits} {n : Nat}
    {sfx1 sfx2 : LitSuffix} {lb1 lb2 : LitRadix} {raw1 raw2 : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlu_h : s.regs.lookup "hold" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits hold), .int .u64))
    (hh64 : hold < 2 ^ 64)
    (hn_lt : n < 32)
    (hnbv : valIntNum ik nbv = (n : Int))
    (hmv_hold : "hold" ∉ mv)
    (he : ∀ K', K' (.int ik nbv) (.int ik) s mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh e K')
    (hK : K (.int .u32 (BitVec.ofNat 32 (hold % 2 ^ n))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.paren (.binary .bitAnd
        (.cast (.int .u32) (.var "hold"))
        (.paren (.binary .sub
          (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren e)))
          (.lit 1 .i32 sfx2 lb2 raw2))))) K := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu_h
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, hmv_hold, Val.noConfusion, ?_⟩
  unfold vcCast vcPureCast?
  have hv_hold : valIntNum .u64 (BitVec.ofNat IntKind.u64.bits hold) = (hold : Int) := by
    change ((BitVec.ofNat 64 hold).toNat : Int) = (hold : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  rw [hv_hold]
  dsimp only [Sem.ofIntCast]
  rw [BitVec.ofInt_natCast]
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_lit_mk, vcExprR_paren_mk]
  refine he _ ?_
  have h1_u32 : Sem.ofIntCast .u32 1 = .int .u32 (BitVec.ofNat IntKind.u32.bits 1) := rfl
  rw [h1_u32, Zlib.Proof.Infback.vcBinary_shl_u32, hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (n : Int) < 32; omega⟩, ?_⟩
  rw [vcExprR_lit_mk]
  have h1_i32 : Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) := rfl
  rw [h1_i32, Zlib.Proof.Infback.vcBinary_sub_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  rw [Zlib.Proof.Infback.vcBinary_bitAnd_u32_u32]
  refine ⟨trivial, ?_⟩
  have hpow32 : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hn_lt
  have h1_le : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have h1_cast : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits 1 := rfl
  rw [h1_cast]
  have hres_eq : (BitVec.ofNat IntKind.u32.bits hold &&&
      ((BitVec.ofNat IntKind.u32.bits 1 <<< n) - BitVec.ofNat IntKind.u32.bits 1)) =
      BitVec.ofNat IntKind.u32.bits (hold % 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [IntKind.bits]
    change (BitVec.ofNat 32 hold &&& ((1#32 <<< n) - 1#32)).toNat = _
    rw [Zlib.Proof.Infback.bv32_bits_mask_toNat hold n hn_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h1_le) hpow32)]
  rw [hres_eq]
  exact hK

/-! ## 2. Annotated switch items and `ret = e; goto inf_leave;` -/

/-- Annotated switch items from index `i` on. -/
def ifSwAnn (i : Nat) : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 (ifSwitchList.drop i)).1

/-- `ret = e; goto inf_leave; hd2; …tl` (the statements after the `goto` are unreachable). -/
theorem vc_ret_goto_tail {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {r : BitVec 32} {hd2 : AnnStmt} {tl : List AnnStmt}
    (hc : IfCore ctx rv sf sv s)
    (htl1 : AnnStmt.findGotoAnnList "inf_leave" (hd2 :: tl) = none)
    (htl2 : AnnStmt.annHasLabelList "inf_leave" (hd2 :: tl) = false)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .i32 r) (.int .i32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s', IfCore ctx { rv with ret := .int .i32 r } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "ret") e) :: .gotoStmt "inf_leave" :: hd2 :: tl) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu : (mkIfRegs ctx rv).lookup "ret" = some (rv.ret, .int .i32) := rfl
  rw [hlu, vcDiscardAssignVarCont_some]
  refine he _ ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  rw [vcCast_i32_id]
  refine ⟨⟨_, rfl⟩, vcBindVal_self ?_⟩
  have hset : (mkIfRegs ctx rv).set "ret" (.int .i32 r) (.int .i32) =
      mkIfRegs ctx { rv with ret := .int .i32 r } := rfl
  try dsimp only
  rw [hset, vcStmtListGen_cons_mk, vcStmtGen_gotoStmt_mk]
  have hc' := hc.with_regs { rv with ret := .int .i32 r } (Or.inl ⟨_, rfl⟩) hc.len_ty hc.from_ty
    hc.copy_ty hc.bits_le hc.hold_lt hc.in_eq hc.left_le hc.out_le hc.in_buf hc.out_buf
  try dsimp only
  split
  · rename_i heq; rw [htl1] at heq; cases heq
  · exact ⟨htl2, hk _ hc' rfl rfl⟩

/-! ## 3. DONE / BAD -/

/-- G31 (`hacc`): the stream accumulators (`total_in`, `total_out`, `adler`, `data_type`) stay
initialised if they were at entry. -/
def IfAccOk (ctx : IfCtx) (m : Mem) : Prop :=
  StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm → StreamAccumulatorsInit ctx.prog.tags m ctx.strm

/-- G27: `strm->total_in` / `strm->total_out` readable (as `uLong` values); G31: `IfAccOk`. -/
def IfTotals (ctx : IfCtx) (m : Mem) : Prop :=
  (∃ ti, Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((16 : Nat) : Int)))
    (.typedef "uLong" (.int .u64)) = some (.int .u64 ti)) ∧
  (∃ to_, Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((40 : Nat) : Int)))
    (.typedef "uLong" (.int .u64)) = some (.int .u64 to_)) ∧
  IfAccOk ctx m

/-- G31 (`hout`): while no output was produced in this call (`left = availOut0`), the output
block is unchanged since entry. -/
def IfOutUnch (ctx : IfCtx) (rv : IfRegs) (m : Mem) : Prop :=
  rv.left = ctx.availOut0 → ∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b →
    m.blocks b = ctx.mIn.blocks b

theorem IfOutUnch.entry (ctx : IfCtx) (rv : IfRegs) : IfOutUnch ctx rv ctx.mIn :=
  fun _ _ _ _ => rfl

/-- Steps keeping the output block (and not lowering `left` from `availOut0` back up). -/
theorem IfOutUnch.of_blocks {ctx : IfCtx} {rv rv' : IfRegs} {m m' : Mem} (h : IfOutUnch ctx rv m)
    (hl : rv'.left = ctx.availOut0 → rv.left = ctx.availOut0)
    (hb : ∀ b, ctx.outBlk? = some b → m'.blocks b = m.blocks b) : IfOutUnch ctx rv' m' :=
  fun hl' b hpos hob => (hb b hob).trans (h (hl hl') b hpos hob)

/-- Vacuous once output was produced. -/
theorem IfOutUnch.of_ne {ctx : IfCtx} {rv : IfRegs} {m : Mem} (hne : rv.left ≠ ctx.availOut0) :
    IfOutUnch ctx rv m := fun h => absurd h hne

/-- G26 / G27: the facts the epilogue needs about every loop state: output is only produced after
the header modes, `state->wsize` is unchanged since entry, and the totals are readable. -/
def IfLeaveFacts (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (m : Mem) : Prop :=
  ((rv.left ≠ rv.out → 16181 ≤ sf.mode.toNat) ∧ IfOutUnch ctx rv m ∧ IfMsgC ctx m ∧
      sf.head = ctx.head0) ∧
    sf.wsize.toNat = ctx.wsize0 ∧ IfTotals ctx m

/-- G22: modes that no in-loop transition produces (`MEM`, `SYNC`, and every value reaching the
switch's `default:`); they can only be seen at the first loop head. -/
abbrev IfEntryMode (mode : Nat) : Prop :=
  mode = M_MEM ∨ mode = 16211 ∨ mode < M_HEAD ∨ 16211 < mode

/-- G22: the call is still at its loop entry: no input or output consumed, the entry blocks
unchanged, and the only new blocks are the three stack cells. -/
def IfAtEntry (ctx : IfCtx) (rv : IfRegs) (s : SymState) : Prop :=
  rv.have_ = ctx.availIn0 ∧ rv.left = ctx.availOut0 ∧ rv.next = ctx.nextIn0 ∧ rv.put = ctx.nextOut0 ∧
  (∀ b, (ctx.mIn.blocks b).isSome = true → s.mem.blocks b = ctx.mIn.blocks b) ∧
  (∀ b, ctx.mIn.blocks b = none → (s.mem.blocks b).isSome = true → b ∈ ctx.stkBlks)

/-- Facts available at the head of an iteration (the loop invariant without the measure). -/
structure IfHead (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) :
    Prop where
  core : IfCore ctx rv sf sv s
  inv : InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw
  ghost : IfGhost ctx rv sf
  msg : IfMsgOk ctx s.mem
  /-- G9: `ret` is `Z_OK` at every loop head except in BAD (after a failed `inflate_table`);
  missing from `IfLoopInv` (Env), needed by the TYPE / NEEDBITS leave posts (`IfRetOk`). -/
  ret0 : sf.mode.toNat ≠ M_BAD → rv.ret = .int .i32 0
  /-- G12a: `state->head` is never stored by `inflate()`. -/
  head_eq : sf.head = ctx.head0
  /-- G13: HEAD is only seen before any input was consumed in this call. -/
  headIn : sf.mode.toNat = M_HEAD → rv.have_ = ctx.availIn0
  /-- G12b/G12c: the contract's `gz_header` facts at the current memory (including the EXTRA
  clause `length ≤ extra_len ≤ 65535`, now loop-carried). -/
  headC : IfHeadContract ctx.prog.tags ctx.iw ctx.strm ctx.nextIn0 ctx.nextOut0
    ctx.availIn0 ctx.availOut0 s.mem ctx.head0
  /-- G12b: the header's pointer / capacity fields are unchanged since entry. -/
  headFix : ∀ f ∈ (["extra", "extra_max", "name", "name_max", "comment", "comm_max"] : List String),
    readField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" f =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" f ∨
    /- G15: `EXLEN` / `NAME` / `COMMENT` store `Z_NULL` into these three pointer fields. -/
    ((f = "extra" ∨ f = "name" ∨ f = "comment") ∧
      readField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" f = some .null)
  /-- G22: entry-only modes are only seen at the loop entry. -/
  entry : IfEntryMode sf.mode.toNat → IfAtEntry ctx rv s
  /-- G26 / G27 (discharge with `IfLeaveFacts.step`). -/
  lf : IfLeaveFacts ctx rv sf s.mem

/-- Discharges `IfHead.entry` for every state whose mode is not entry-only
(`ifEntry_vacuous (by decide)` for a literal mode, `(by rw [hmode]; decide)` otherwise). -/
theorem ifEntry_vacuous {ctx : IfCtx} {rv : IfRegs} {s : SymState} {mode : Nat}
    (h : ¬ IfEntryMode mode) : IfEntryMode mode → IfAtEntry ctx rv s := fun h' => absurd h' h

theorem IfAccOk.congr_sb {ctx : IfCtx} {m m' : Mem}
    (h : StreamAccumulatorsInit ctx.prog.tags m ctx.strm) (heq : m'.blocks ctx.sb = m.blocks ctx.sb) :
    StreamAccumulatorsInit ctx.prog.tags m' ctx.strm := by
  have F : ∀ fld, readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" fld := fun _ => readField?_congr_block _ heq
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · unfold readNatField? at ha ⊢; rw [F]; exact ha
  · unfold readNatField? at hb ⊢; rw [F]; exact hb
  · unfold readNatField? at hc ⊢; rw [F]; exact hc
  · unfold readIntField? at hd ⊢; rw [F]; exact hd

/-- A stream field is unchanged by a write into the stream block that misses it. -/
theorem ifacc_rf_pres {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} {fld : String} {fd : FieldDesc}
    (hf : zStreamSchema.field? fld = some fd)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hb : ∃ blk, m.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk.size)
    (hd : hi ≤ ctx.soff.toInt.toNat + fd.off ∨ ctx.soff.toInt.toNat + fd.off + fd.sz ≤ lo) :
    readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld =
      readField? ctx.prog.tags m ctx.strm "z_stream_s" fld := by
  have hok := zStreamLayoutOK_of_init ctx.h
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hf
  have hsz := (hok.fieldSizesAligns fd hmem).1
  have hfm := hok.fieldMeta hmem
  have hS : zStreamSchema.size = 112 := rfl
  rw [hS] at hfm
  obtain ⟨blk, hblk, h0, hsz2⟩ := hb
  have hlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  have ho : (Int64.ofInt (ctx.soff.toInt + (fd.off : Int))).toInt = ctx.soff.toInt + fd.off :=
    int64_ofInt_toInt (by omega) (by omega)
  rw [readField?_strm_eq hf, readField?_strm_eq hf]
  exact Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hblk (by rw [ho]; omega)
    (by rw [hsz, ho]; omega) (by rw [hsz, ho]; omega)

/-- `StreamAccumulatorsInit` across a stream-block write missing `total_in`, `total_out`,
`data_type` and `adler`. -/
theorem IfAccOk.pres_mut {ctx : IfCtx} {m m' : Mem} {lo hi : Nat}
    (h : StreamAccumulatorsInit ctx.prog.tags m ctx.strm)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hb : ∃ blk, m.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk.size)
    (d1 : hi ≤ ctx.soff.toInt.toNat + 16 ∨ ctx.soff.toInt.toNat + 24 ≤ lo)
    (d2 : hi ≤ ctx.soff.toInt.toNat + 40 ∨ ctx.soff.toInt.toNat + 48 ≤ lo)
    (d3 : hi ≤ ctx.soff.toInt.toNat + 88 ∨ ctx.soff.toInt.toNat + 92 ≤ lo)
    (d4 : hi ≤ ctx.soff.toInt.toNat + 96 ∨ ctx.soff.toInt.toNat + 104 ≤ lo) :
    StreamAccumulatorsInit ctx.prog.tags m' ctx.strm := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · unfold readNatField? at ha ⊢
    rw [ifacc_rf_pres (fld := "total_in") (by zlib_schema_field_tac) hmut hb (by dsimp only; omega)]; exact ha
  · unfold readNatField? at hb' ⊢
    rw [ifacc_rf_pres (fld := "total_out") (by zlib_schema_field_tac) hmut hb (by dsimp only; omega)]; exact hb'
  · unfold readNatField? at hc ⊢
    rw [ifacc_rf_pres (fld := "adler") (by zlib_schema_field_tac) hmut hb (by dsimp only; omega)]; exact hc
  · unfold readIntField? at hd ⊢
    rw [ifacc_rf_pres (fld := "data_type") (by zlib_schema_field_tac) hmut hb (by dsimp only; omega)]; exact hd

/-- Totals stay readable when the stream block is unchanged. -/
theorem IfTotals.of_sb_eq {ctx : IfCtx} {m m' : Mem} (h : IfTotals ctx m)
    (heq : m'.blocks ctx.sb = m.blocks ctx.sb) : IfTotals ctx m' := by
  obtain ⟨⟨ti, h1⟩, ⟨to_, h2⟩, hac⟩ := h
  exact ⟨⟨ti, by rw [readVal_of_blocks_eq heq]; exact h1⟩, ⟨to_, by rw [readVal_of_blocks_eq heq]; exact h2⟩,
    fun h0 => IfAccOk.congr_sb (hac h0) heq⟩

/-- Totals stay readable across a write into the stream block at or after offset 48. -/
theorem IfTotals.of_sb_mut {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} (h : IfTotals ctx m)
    (hmut : MemMutRange m m' ctx.sb lo hi) (hlo : ctx.soff.toInt.toNat + 48 ≤ lo)
    (hb : ∃ blk, m.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk.size)
    (hhi : hi ≤ ctx.soff.toInt.toNat + 88 := by omega) :
    IfTotals ctx m' := by
  have hacc' : IfAccOk ctx m' := fun h0 => IfAccOk.pres_mut (h.2.2 h0) hmut hb (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inl hhi) (Or.inl (by omega))
  obtain ⟨⟨ti, h1⟩, ⟨to_, h2⟩, _⟩ := h
  obtain ⟨blk, hblk, h0, hsz⟩ := hb
  have hlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  have hsz8 : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have ho : ∀ off : Nat, off ≤ 104 →
      (Int64.ofInt (ctx.soff.toInt + (off : Int))).toInt = ctx.soff.toInt + off := fun off hoff =>
    int64_ofInt_toInt (by omega) (by omega)
  refine ⟨⟨ti, ?_⟩, ⟨to_, ?_⟩, hacc'⟩
  · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hblk (by rw [ho 16 (by decide)]; omega)
      (by rw [hsz8, ho 16 (by decide)]; omega) (Or.inr (by rw [hsz8, ho 16 (by decide)]; omega))]
    exact h1
  · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hblk (by rw [ho 40 (by decide)]; omega)
      (by rw [hsz8, ho 40 (by decide)]; omega) (Or.inr (by rw [hsz8, ho 40 (by decide)]; omega))]
    exact h2

private theorem ift_readVal_u64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : Val} (h : Sem.readVal tags m b off (.typedef "uLong" (.int .u64)) = some v) :
    ∃ bv, v = .int .u64 bv := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?] at h
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind] at h
  | some blk =>
    rw [hb] at h
    cases hal : Mem.isAligned blk off IntKind.u64.align
    · simp [hal, guard, bind, Option.bind] at h
    · cases hrb : m.readBytes b off IntKind.u64.bytes with
      | none => simp [hal, hrb, guard, bind, Option.bind] at h
      | some bs =>
        cases hd : Mem.decodeInt .u64 bs with
        | none => simp [hal, hrb, hd, guard, bind, Option.bind] at h
        | some bv =>
          simp [hal, hrb, hd, guard, bind, Option.bind, pure] at h
          exact ⟨bv, h.symm⟩

private theorem ift_of_nat {ctx : IfCtx} {m : Mem} {fld : String} {off : Nat}
    (hf : zStreamSchema.field? fld = some ⟨fld, off, .typedef "uLong" (.int .u64), 8, 8⟩)
    (h : ∃ n, readNatField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) "z_stream_s" fld = some n) :
    ∃ t, Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + (off : Int)))
      (.typedef "uLong" (.int .u64)) = some (.int .u64 t) := by
  obtain ⟨n, h⟩ := h
  unfold readNatField? at h
  rw [show (Val.ptr ctx.sb ctx.soff) = ctx.strm from rfl, readField?_strm_eq (ctx := ctx) hf] at h
  dsimp only at h
  cases hv : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + (off : Int)))
      (.typedef "uLong" (.int .u64)) with
  | none => rw [hv] at h; simp at h
  | some v =>
    obtain ⟨bv, rfl⟩ := ift_readVal_u64 hv
    exact ⟨bv, rfl⟩

/-- G27/G28: `IfTotals` at entry (from `ctx.htin` / `ctx.htout`). -/
theorem IfTotals.entry (ctx : IfCtx) : IfTotals ctx ctx.mIn :=
  ⟨ift_of_nat (by zlib_schema_field_tac) ctx.htin, ift_of_nat (by zlib_schema_field_tac) ctx.htout,
    fun h => h⟩

/-- G28: the discharge lemma for any memory step: `IfTotals` survives a write that is not to the
stream cell, or to the stream cell outside `total_in` (`[16, 24)`) and `total_out` (`[40, 48)`). -/
theorem IfTotals.of_mut {ctx : IfCtx} {m m' : Mem} {b : BlockId} {lo hi : Nat} (h : IfTotals ctx m)
    (hmut : MemMutRange m m' b lo hi)
    (hd : b ≠ ctx.sb ∨ ((hi ≤ ctx.soff.toInt.toNat + 16 ∨ ctx.soff.toInt.toNat + 24 ≤ lo) ∧
      (hi ≤ ctx.soff.toInt.toNat + 40 ∨ ctx.soff.toInt.toNat + 48 ≤ lo)))
    (hb : ∃ blk, m.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk.size)
    (hd2 : b ≠ ctx.sb ∨ ((hi ≤ ctx.soff.toInt.toNat + 88 ∨ ctx.soff.toInt.toNat + 92 ≤ lo) ∧
      (hi ≤ ctx.soff.toInt.toNat + 96 ∨ ctx.soff.toInt.toNat + 104 ≤ lo)) := by
      first
        | exact Or.inr ⟨Or.inl (by omega), Or.inl (by omega)⟩
        | exact Or.inr ⟨Or.inr (by omega), Or.inr (by omega)⟩
        | exact Or.inr ⟨Or.inr (by omega), Or.inl (by omega)⟩
        | exact Or.inl (by assumption)) :
    IfTotals ctx m' := by
  by_cases hbs : b = ctx.sb
  case neg => exact h.of_sb_eq (hmut.2.1 _ (fun e => hbs e.symm))
  subst hbs
  obtain ⟨d1, d2⟩ := hd.resolve_left (fun h => h rfl)
  obtain ⟨d3, d4⟩ := hd2.resolve_left (fun h => h rfl)
  have hacc' : IfAccOk ctx m' := fun h0 => IfAccOk.pres_mut (h.2.2 h0) hmut hb d1 d2 d3 d4
  obtain ⟨⟨ti, h1⟩, ⟨to_, h2⟩, _⟩ := h
  obtain ⟨blk, hblk, h0, hsz⟩ := hb
  have hlt := blk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  have hsz8 : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have ho : ∀ off : Nat, off ≤ 104 →
      (Int64.ofInt (ctx.soff.toInt + (off : Int))).toInt = ctx.soff.toInt + off := fun off hoff =>
    int64_ofInt_toInt (by omega) (by omega)
  refine ⟨⟨ti, ?_⟩, ⟨to_, ?_⟩, hacc'⟩
  · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hblk (by rw [ho 16 (by decide)]; omega)
      (by rw [hsz8, ho 16 (by decide)]; omega)
      (by rcases d1 with d | d
          · exact Or.inl (by rw [ho 16 (by decide)]; omega)
          · exact Or.inr (by rw [hsz8, ho 16 (by decide)]; omega))]
    exact h1
  · rw [Zlib.Proof.Infback.readVal_eq_of_memMutRange_disjoint_ib hmut hblk (by rw [ho 40 (by decide)]; omega)
      (by rw [hsz8, ho 40 (by decide)]; omega)
      (by rcases d2 with d | d
          · exact Or.inl (by rw [ho 40 (by decide)]; omega)
          · exact Or.inr (by rw [hsz8, ho 40 (by decide)]; omega))]
    exact h2

/-- `IfTotals` survives a read-only extension (string literal allocation). -/
theorem IfTotals.of_roExt {ctx : IfCtx} {m m' : Mem} (h : IfTotals ctx m) (hro : ROExt m m')
    (hsb : (m.blocks ctx.sb).isSome = true) : IfTotals ctx m' := by
  rcases Option.isSome_iff_exists.mp hsb with ⟨blk, hb⟩
  exact h.of_sb_eq (hro.2.1 _ (mem_lt_nextBlock hb))

/-- `IfTotals` across a store of an initialised value into `strm->adler` (`[96, 104)` of the
stream cell): the header arms' `strm->adler = state->check = …`. -/
theorem IfTotals.of_adler {ctx : IfCtx} {m m' : Mem} {lo hi : Nat} (h : IfTotals ctx m)
    (hmut : MemMutRange m m' ctx.sb lo hi)
    (hlo : ctx.soff.toInt.toNat + 96 ≤ lo) (_hhi : hi ≤ ctx.soff.toInt.toNat + 104)
    (hb : ∃ blk, m.blocks ctx.sb = some blk ∧ 0 ≤ ctx.soff.toInt ∧ ctx.soff.toInt.toNat + 112 ≤ blk.size)
    (had : ∃ a, readNatField? ctx.prog.tags m' ctx.strm "z_stream_s" "adler" = some a) :
    IfTotals ctx m' := by
  have hRV : ∀ (fld : String) (off : Nat), zStreamSchema.field? fld = some ⟨fld, off, .typedef "uLong" (.int .u64), 8, 8⟩ →
      off + 8 ≤ 96 →
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofInt (ctx.soff.toInt + ((off : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) =
      Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + ((off : Nat) : Int)))
        (.typedef "uLong" (.int .u64)) := by
    intro fld off hf hoff
    have e := ifacc_rf_pres hf hmut hb (Or.inr (by dsimp only; omega))
    rwa [readField?_strm_eq hf, readField?_strm_eq hf] at e
  have hRF : ∀ (fld : String) {fd : FieldDesc}, zStreamSchema.field? fld = some fd → fd.off + fd.sz ≤ 96 →
      readField? ctx.prog.tags m' ctx.strm "z_stream_s" fld = readField? ctx.prog.tags m ctx.strm "z_stream_s" fld :=
    fun _ _ hf hoff => ifacc_rf_pres hf hmut hb (Or.inr (by omega))
  have hacc' : IfAccOk ctx m' := fun h0 => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩, _, ⟨d, hd⟩⟩ := h.2.2 h0
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, had, ⟨d, ?_⟩⟩
    · unfold readNatField? at ha ⊢; rw [hRF "total_in" (by zlib_schema_field_tac) (by decide)]; exact ha
    · unfold readNatField? at hb' ⊢; rw [hRF "total_out" (by zlib_schema_field_tac) (by decide)]; exact hb'
    · unfold readIntField? at hd ⊢; rw [hRF "data_type" (by zlib_schema_field_tac) (by decide)]; exact hd
  obtain ⟨⟨ti, h1⟩, ⟨to_, h2⟩, _⟩ := h
  exact ⟨⟨ti, (hRV "total_in" 16 (by zlib_schema_field_tac) (by decide)).trans h1⟩,
    ⟨to_, (hRV "total_out" 40 (by zlib_schema_field_tac) (by decide)).trans h2⟩, hacc'⟩
/-- Transfer of `IfLeaveFacts` to a successor state: the new mode is past the header (or `left`,
`out` and the mode are unchanged), `wsize` is unchanged, and the totals are still readable. -/
theorem IfLeaveFacts.step {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {m m' : Mem}
    (h : IfLeaveFacts ctx rv sf m)
    (hm : 16181 ≤ sf'.mode.toNat ∨ (rv'.left = rv.left ∧ rv'.out = rv.out ∧ sf'.mode = sf.mode))
    (hws : sf'.wsize = sf.wsize) (ht : IfTotals ctx m') (hou : IfOutUnch ctx rv' m')
    (hmc : IfMsgC ctx m') (hhd : sf'.head = sf.head := by first | rfl | (subst_vars; rfl)) : IfLeaveFacts ctx rv' sf' m' := by
  obtain ⟨⟨h1, _, _, h4⟩, h2, _⟩ := h
  refine ⟨⟨fun hne => ?_, hou, hmc, hhd.trans h4⟩, by rw [hws]; exact h2, ht⟩
  rcases hm with hm | ⟨hl, ho, hmd⟩
  · exact hm
  · rw [hmd]; exact h1 (by rw [← hl, ← ho]; exact hne)

/-- `IfOutUnch` across a step changing only the stream and state blocks. -/
theorem IfOutUnch.of_oth {ctx : IfCtx} {rv rv' : IfRegs} {m m' : Mem} (h : IfOutUnch ctx rv m)
    (hl : rv'.left = ctx.availOut0 → rv.left = ctx.availOut0)
    (hoth : ∀ b, (m.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid →
      m'.blocks b = m.blocks b) : IfOutUnch ctx rv' m' := by
  intro hl' b hpos hob
  obtain ⟨⟨b1, o1, blk1, hp1, hb1', _⟩, hd⟩ := ctx.out_writable hpos
  have hb1 : b ≠ ctx.sb := fun he => hd b hob (Or.inr he)
  have hb2 : b ≠ ctx.iw.stBid := fun he => hd b hob (Or.inl (he ▸ ctx.st_mem_owned))
  have he := h (hl hl') b hpos hob
  have hob' : PtrBlock ctx.nextOut0 = some b := hob
  rw [hp1] at hob'; simp only [PtrBlock, Option.some.injEq] at hob'; subst hob'
  exact (hoth b1 (by rw [he, hb1']; rfl) hb1 hb2).trans he

/-- `IfMsgC` across a step keeping `msg` and changing only the stream and state blocks. -/
theorem IfMsgC.of_oth {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {m' : Mem} (h : IfMsgC ctx s.mem) (hc : IfCore ctx rv sf sv s)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags s.mem ctx.strm "z_stream_s" "msg")
    (hoth : ∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid →
      m'.blocks b = s.mem.blocks b) : IfMsgC ctx m' := by
  refine h.congr hrd (fun b blk hb hk hp => hoth b (by rw [hb]; rfl) ?_ ?_)
  · intro he; subst he
    obtain ⟨_, _, blk', hpt, hb', hperm, _⟩ := hc.sb_tc
    cases hpt; rw [hb'] at hb; cases hb; rw [hperm] at hp; cases hp
  · intro he; subst he
    obtain ⟨stblk, hstb, hstk, _⟩ := hc.base.st_meta
    rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk

/-- `IfMsgC` across a write into a read-write block other than the stream cell. -/
theorem IfMsgC.step_rw {ctx : IfCtx} {m m' : Mem} {ob : BlockId} {lo hi : Nat}
    (h : IfMsgC ctx m) (hmut : MemMutRange m m' ob lo hi) (hne_sb : ob ≠ ctx.sb)
    (hrw : ∀ blk, m.blocks ob = some blk → blk.perm = .rw) : IfMsgC ctx m' :=
  h.congr (readField?_congr_block _ (hmut.2.1 _ (fun h => hne_sb h.symm)))
    (fun b blk hb _ hp => hmut.2.1 b (fun he => by subst he; rw [hrw blk hb] at hp; cases hp))

/-- `IfLeaveFacts.step` for a step changing only the stream and state blocks and keeping `msg`. -/
theorem IfLeaveFacts.step_oth {ctx : IfCtx} {rv rv' rv0 : IfRegs} {sf sf' sf0 : IfFields} {sv0 : IfStkVals}
    {s0 : SymState} {m' : Mem}
    (h : IfLeaveFacts ctx rv sf s0.mem) (hc : IfCore ctx rv0 sf0 sv0 s0)
    (hm : 16181 ≤ sf'.mode.toNat ∨ (rv'.left = rv.left ∧ rv'.out = rv.out ∧ sf'.mode = sf.mode))
    (hws : sf'.wsize = sf.wsize) (ht : IfTotals ctx m')
    (hl : rv'.left = ctx.availOut0 → rv.left = ctx.availOut0)
    (hoth : ∀ b, (s0.mem.blocks b).isSome = true → b ≠ ctx.sb → b ≠ ctx.iw.stBid →
      m'.blocks b = s0.mem.blocks b)
    (hrd : readField? ctx.prog.tags m' ctx.strm "z_stream_s" "msg" =
      readField? ctx.prog.tags s0.mem ctx.strm "z_stream_s" "msg")
    (hhd : sf'.head = sf.head := by first | rfl | (subst_vars; rfl)) : IfLeaveFacts ctx rv' sf' m' :=
  h.step hm hws ht (h.1.2.1.of_oth hl hoth) (h.1.2.2.1.of_oth hc hrd hoth) hhd

/-- `IfLeaveFacts.step` without a memory change. -/
theorem IfLeaveFacts.step_eq {ctx : IfCtx} {rv rv' : IfRegs} {sf sf' : IfFields} {m : Mem}
    (h : IfLeaveFacts ctx rv sf m)
    (hm : 16181 ≤ sf'.mode.toNat ∨ (rv'.left = rv.left ∧ rv'.out = rv.out ∧ sf'.mode = sf.mode))
    (hws : sf'.wsize = sf.wsize) (hl : rv'.left = ctx.availOut0 → rv.left = ctx.availOut0)
    (hhd : sf'.head = sf.head := by first | rfl | (subst_vars; rfl)) :
    IfLeaveFacts ctx rv' sf' m :=
  h.step hm hws h.2.2 (h.1.2.1.of_oth hl (fun _ _ _ _ => rfl)) h.1.2.2.1 hhd

/-- The former restored-state gap `gS`, now discharged: `state->head` as at entry follows from the
`sf.head = head0` clause of `IfLeaveFacts` (`ifgs_head`). Kept as `True` for interface stability. -/
def IfGS (_ctx : IfCtx) : Prop := True

/-- `state->head` reads as at entry at a state whose flat fields satisfy `sf.head = head0`. -/
theorem ifgs_head {ctx : IfCtx} {s : SymState} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = ctx.head0) :
    readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" := by
  have hrd : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat 56)
      (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))) = some sf.head :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _)))))))))))
  rw [ctx.hhead0, ← hh]
  show readField? ctx.prog.tags s.mem ctx.st "inflate_state" "head" = _
  rw [readField?_state_eq (ctx := ctx) (fld := "head")]
  rw [← hrd]
  unfold Sem.readVal
  rfl

/-- The former `gS` facts from `IfGS` and the loop clauses of `IfLeaveFacts`. -/
theorem ifgs_full {ctx : IfCtx} {s : SymState} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    (_hgS : IfGS ctx) (hc : IfCore ctx rv (restoreFields rv sf) sv s)
    (hlf : IfLeaveFacts ctx rv (restoreFields rv sf) s.mem) :
    IfMsgStrE ctx s.mem ∧
      (StreamAccumulatorsInit ctx.prog.tags ctx.mIn ctx.strm →
        StreamAccumulatorsInit ctx.prog.tags s.mem ctx.strm) ∧
      readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
        readField? ctx.prog.tags ctx.mIn (.ptr ctx.iw.stBid 0) "inflate_state" "head" ∧
      (∀ b, 0 < ctx.availOut0 → ctx.outBlk? = some b → ¬ rv.left < ctx.availOut0 →
        s.mem.blocks b = ctx.mIn.blocks b) :=
  ⟨hlf.1.2.2.1, hlf.2.2.2.2, ifgs_head hc hlf.1.2.2.2,
    fun b hpos hob hnlt => hlf.1.2.1 (by have := hc.out_buf.1; omega) b hpos hob⟩

/-- The strengthened leave post: `IfLeavePost` plus `IfLeaveFacts` for the same state. Every
`goto inf_leave` exit establishes it (from its `IfHead` via `IfLeaveFacts.step`). -/
def IfLeavePostG (ctx : IfCtx) (s : SymState) : Prop :=
  ∃ rv sf sv,
    IfCore ctx rv sf sv s ∧
    InflateStateInv ctx.prog.tags ctx.gEnv s.mem ctx.strm ctx.iw ∧
    IfGhost ctx rv sf ∧ IfMsgOk ctx s.mem ∧ IfRetOk ctx rv ∧
    (∀ r : BitVec 32, rv.ret = .int .i32 r → r.toInt = 1 → ctx.mode0 = M_HEAD →
      ctx.bits0 = 0 → rv.have_ < ctx.availIn0) ∧
    IfLeaveFacts ctx rv sf s.mem

theorem IfLeavePostG.toPost {ctx : IfCtx} {s : SymState} (h : IfLeavePostG ctx s) :
    IfLeavePost ctx s := by
  obtain ⟨rv, sf, sv, a, b, c, d, e, f, _⟩ := h
  exact ⟨rv, sf, sv, a, b, c, d, e, f⟩

/-- The shared loop invariant of `for (;;) switch (state->mode)` (supersedes `IfLoopInv`): all
`IfHead` facts plus the measure. -/
def IfLoopInvS (ctx : IfCtx) (n : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv, IfHead ctx rv sf sv s ∧ n = ifMeas ctx s

/-- `case DONE: ret = Z_STREAM_END; goto inf_leave;` -/
theorem if_case_done {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = M_DONE)
    (hk : ∀ s', IfLeavePost ctx s' → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 182) := by
  refine vc_ret_goto_tail (r := BitVec.ofInt 32 1) hh.core rfl rfl
    (fun K hK => by rcases s with ⟨_, _, _, _⟩; rw [vcExprR_lit_mk]; exact hK)
    (fun s' hc' hm ho => hk s' ⟨_, sf, sv, hc', hm ▸ hh.inv, ⟨hh.ghost.noInput, hh.ghost.outReset⟩, hm ▸ hh.msg, ?_, ?_⟩)
  · exact ⟨BitVec.ofInt 32 1, rfl, fun h => absurd h (by decide), Or.inr (Or.inl (by decide))⟩
  · intro r hr _ hm0 hb0
    have hr' : r = BitVec.ofInt 32 1 := by injection hr with _ h; exact h.symm
    have hle := hh.core.in_buf.1
    rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
    · exact hlt
    · obtain ⟨_, _, hmd⟩ := hh.ghost.noInput hm0 hb0 (by omega)
      rw [hmode] at hmd; rcases hmd with h | h <;> cases h

/-- `case BAD: ret = Z_DATA_ERROR; goto inf_leave;` -/
theorem if_case_bad {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s)
    (hk : ∀ s', IfLeavePost ctx s' → k.onGoto "inf_leave" s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 185) := by
  refine vc_ret_goto_tail (r := BitVec.ofInt 32 (-3)) hh.core rfl rfl
    (fun K hK => by
      rcases s with ⟨_, _, _, _⟩
      rw [vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
      dsimp only [Sem.ofIntCast]
      rw [vcUnary_int_mk]
      dsimp only [vcUnBody]
      have hv3 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) = 3 := by decide
      rw [hv3]
      refine ⟨fun _ => by decide, ?_⟩
      change K (.int .i32 (BitVec.ofInt 32 (-3))) (.int .i32) _ _ _
      exact hK)
    (fun s' hc' hm ho => hk s' ⟨_, sf, sv, hc', hm ▸ hh.inv, ⟨hh.ghost.noInput, hh.ghost.outReset⟩, hm ▸ hh.msg, ?_, ?_⟩)
  · exact ⟨BitVec.ofInt 32 (-3), rfl, fun h => absurd h (by decide), Or.inr (Or.inr (by decide))⟩
  · intro r hr h1
    have hr' : r = BitVec.ofInt 32 (-3) := by injection hr with _ h; exact h.symm
    subst hr'; exact absurd h1 (by decide)

/-! ## 4. MEM / SYNC / default: `return` from inside the loop -/

/-- **Open obligation.**  The in-loop error returns (`Z_MEM_ERROR` from MEM, `Z_STREAM_ERROR` from
SYNC/default) establish the call post `R` at the current state, stack frame popped. -/
def IfReturnErr (ctx : IfCtx) (R : Val → Mem → OSState → Prop) : Prop :=
  ∀ rv sf sv s (r : BitVec 32), IfHead ctx rv sf sv s → (r.toInt = -4 ∨ r.toInt = -2) →
    R (.int .i32 r) s.exitFn s.os

theorem vc_return_neg_lit {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {n : Nat} {sfx : LitSuffix} {lb : LitRadix} {raw : Option String}
    (hn : n < 2 ^ 31) (hrange : IntKind.i32.inRange (-(n : Int)) = true)
    (hk : k.onReturn (.int .i32 (BitVec.ofInt 32 (-(n : Int)))) s.exitFn s.os) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.returnStmt (some (.paren (.unary .neg (.lit n .i32 sfx lb raw))))) := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
  dsimp only [Sem.ofIntCast]
  rw [vcUnary_int_mk]
  have hv : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (n : Int)) = (n : Int) := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte, IntKind.bits]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  dsimp only [vcUnBody]
  rw [hv]
  refine ⟨fun _ => hrange, ?_⟩
  split
  · rename_i h; exact absurd h (by decide)
  change vcCast _ (.int .i32) (.int .i32 (BitVec.ofInt 32 (-(n : Int)))) _
  rw [vcCast_i32_id]
  exact hk

/-- `case MEM: return Z_MEM_ERROR;` -/
theorem if_case_mem {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hR : IfReturnErr ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 188) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ (_ :: _ :: _)
  rw [vcStmtListGen_cons_mk]
  exact vc_return_neg_lit (n := 4) (by decide) (by decide) (hR rv sf sv _ _ hh (Or.inl (by decide)))

/-- `case SYNC: default: return Z_STREAM_ERROR;` (SYNC target, item 189). -/
theorem if_case_sync {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hR : IfReturnErr ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 190) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    [AnnStmt.defaultStmt .nop, _]
  rw [vcStmtListGen_cons_mk, vcStmtGen_defaultStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 2) (by decide) (by decide) (hR rv sf sv _ _ hh (Or.inr (by decide)))

/-- `default: return Z_STREAM_ERROR;` (item 190's body, target list from 191). -/
theorem if_case_default {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hR : IfReturnErr ctx k.onReturn) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifSwAnn 191) := by
  rcases s with ⟨regs, stk, m, os⟩
  show vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _ [_]
  rw [vcStmtListGen_singleton_mk]
  exact vc_return_neg_lit (n := 2) (by decide) (by decide) (hR rv sf sv _ _ hh (Or.inr (by decide)))

end Zlib.Proof.InflateMain
