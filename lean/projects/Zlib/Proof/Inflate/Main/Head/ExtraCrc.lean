import Zlib.Proof.Inflate.Main.Head.ExtraCopy

/-!
# `Zlib.Proof.InflateMainHeadExtraCrc` — `if ((state->flags & 0x0200) && (state->wrap & 4))
state->check = crc32(state->check, next, copy);` in `case EXTRA:` (discharges `hG17c`)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

def crcNextStmt : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "check")
    (.call (.var "crc32") [.arrow (.var "state") "check", .var "next", .var "copy"]))

theorem extraCrcIf_eq : extraCrcIf = .ifStmt (ifHdrCrcCond 4) crcNextStmt none := rfl

theorem readable_mono {m : Mem} {p : Val} {n1 n2 : Nat} (h : Readable m p n1) (hle : n2 ≤ n1) :
    Readable m p n2 := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  obtain ⟨h0, hl⟩ := inBounds_iff.mp hin
  exact ⟨b, off, blk, hp, hb, inBounds_iff.mpr ⟨h0, by omega⟩, fun i hi => hby i (by omega)⟩

set_option linter.unusedSimpArgs false in
theorem vc_crc_next {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {ib : BlockId} {io : Int64} {c : Nat}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hnx : rv.next = .ptr ib io) (hcp : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hrd : Readable s.mem (.ptr ib io) c)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s crcNextStmt := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx rv).lookup "crc32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "crc32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "crc32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ crc32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "crc32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem crc32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_crc32 ctx.h.base
  have hlu_nx : (mkIfRegs ctx rv).lookup "next" = some (rv.next, u8ConstPtrTy) := rfl
  have hlu_cp : (mkIfRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  have hrdck : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) =
      some (.int .u64 sf.check) :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold crcNextStmt
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.crc
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, vcExprR_call_mk,
    infStatePtrTy, CTy.decay, CTy.unqual, hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte, hlu_cr,
    vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, hluX]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, (by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.decay,
    CTy.unqual, hfl_ck, vcReadHeapPlace, h40, hrdck]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_var_mk, hlu_nx, vcVarCont_some]
  rw [hnx]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_var_mk, hlu_cp, vcVarCont_some]
  rw [hcp]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hp_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys =
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] := rfl
  have hv_c : (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic = false := rfl
  have hco : Sem.coerceCallArgs m (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).paramTys
      (crc32ProtoCallSpec (ext := zlibExt ctx.userExt) ctx.h.base).variadic
      [(.int .u64 sf.check, .int .u64), (.ptr ib io, u8ConstPtrTy),
       (.int .u32 (BitVec.ofNat 32 c), .int .u32)] =
      some [.int .u64 sf.check, .ptr ib io, .int .u32 (BitVec.ofNat 32 c)] := by
    rw [hp_c, hv_c]
    have e1 : (Val.int .u64 (BitVec.ofNat IntKind.u64.bits sf.check.toNat)) = Val.int .u64 sf.check :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sf.check.isLt)))
    have e2 : Val.int .u32 (BitVec.ofNat IntKind.u32.bits (BitVec.ofNat 32 c).toNat) =
        Val.int .u32 (BitVec.ofNat 32 c) :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
        (Nat.mod_eq_of_lt (BitVec.ofNat 32 c).isLt)))
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, u8ConstPtrTy]
    exact ⟨e1, e2⟩
  rw [hpX, hvX, hco]; dsimp only
  have hnn : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) (crc32Pre_of_baseInv ctx.h.base hc.frame.libOk.2.2 (Or.inr ⟨_, _, rfl⟩)
    (Or.inr (Or.inr (by rw [hnn]; exact hrd)))), ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  have hc7 := hc.step_roExt hro7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk7, hstb7, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk7, hstb7⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  try dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m7) bv_cr).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m7) hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_cr) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl
    ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m7 ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_cr) = some m8 at hwr
  rw [hwr]
  have hsa8 : IfStateAt ctx m8 { sf with check := bv_cr } :=
    IfStateAt.write1 (sf' := { sf with check := bv_cr }) (off := 40) (sz := 8)
      hc7.state_at hc7.base.st_meta hmut8 hrd8
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
  have hc8 := hc7.step_st_mut hmut8 hsa8
  refine hk _ bv_cr hc8 ⟨fun b hs hne_st _ _ => ?_, ?_, ?_⟩
  · dsimp only
    rw [hmut8.2.1 b hne_st]
    rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro7.2.1 b (mem_lt_nextBlock hb)
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m7.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m7.blocks ctx.sb = m.blocks ctx.sb := by
      obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
      rw [hro7.2.1 _ (mem_lt_nextBlock hsb0)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb0, hsb0, _⟩ := hc.strm_bounds
    exact (ht.of_roExt hro7 (by rw [hsb0]; rfl)).of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)


set_option linter.unusedSimpArgs false in
theorem vc_if_crc_next {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {ib : BlockId} {io : Int64} {c : Nat}
    (hctr : IfHdrContracts ctx contracts) (hc : IfCore ctx rv sf sv s)
    (hnx : rv.next = .ptr ib io) (hcp : rv.copy = .int .u32 (BitVec.ofNat 32 c)) (hc32 : c < 2 ^ 32)
    (hrd : Readable s.mem (.ptr ib io) c)
    (hk : ∀ s' (bv : BitVec 64), IfCore ctx rv { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s extraCrcIf := by
  have hcrc := vc_crc_next (strict := strict) (k := k) hctr hc hnx hcp hc32 hrd hk
  have hnorm : k.normal s := hk s sf.check hc (SetFr.refl _ _)
  rw [extraCrcIf_eq]
  rcases s with ⟨regs, stk, m, os⟩
  have hr : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hr
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hrd_fl := hc.state_at.rd_flags
  have hrd_wr := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold ifHdrCrcCond
  rw [vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk,
      vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl,
      hfl_wr, vcReadHeapPlace, h28, h16, hrd_fl, hrd_wr, vcExprR_lit_mk, vcExprR_cast_mk, Sem.ofIntCast,
      vcBranch, vcTruthy]
  repeat' (first | exact hcrc | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)

/-- `hG17c` of `vc_extra_case3` holds. -/
theorem extraCrc_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {sf : IfFields} {sv : IfStkVals} (hctr : IfHdrContracts ctx contracts)
    (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat) (h1 : HdrState ctx n rv1 sf sv s1)
    (hcp : rv1.copy = .int .u32 (BitVec.ofNat 32 c)) (hpos : 0 < c) (hle : c ≤ rv1.have_)
    (hk : ∀ s' ck, HdrState ctx n rv1 { sf with check := ck } sv s' → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraCrcIf := by
  have hc1 := h1.core
  have hc32 : c < 2 ^ 32 := by have := hc1.in_buf.1; have := hc1.in_lt; omega
  rcases hc1.in_buf.2.1 with h0 | hrdH
  · omega
  have hrdC := readable_mono hrdH hle
  have hrdC' := hrdC
  obtain ⟨ib, io, _, hnx, _⟩ := hrdC'
  rw [hnx] at hrdC
  exact vc_if_crc_next hctr hc1 hnx hcp hc32 hrdC (fun s' bv hc' hfr =>
    hk s' bv (hdr_step h1 hc' rfl h1.lo h1.hi (h1.msg.of_fr h1.core.frame hfr) (h1.headOk.of_fr hfr)
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl))

/-- `case EXTRA:` with only the `zmemcpy` statement open (`hG17m`). -/
theorem vc_extra_case4 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16185) (hK : IfCaseK ctx n k)
    (hlen : hdrFlagX sf → ctx.head0 ≠ .null → ∃ elen,
      readNatField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen)
    (hG17m : hdrFlagX sf → ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat),
      HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c → c ≤ rv1.have_ → c ≤ sf.length.toNat →
      (ctx.head0 ≠ .null → ∃ elen, readNatField? ctx.prog.tags s1.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen) →
      (∀ s' rv', HdrState ctx n rv' sf sv s' → rv'.copy = rv1.copy → rv'.have_ = rv1.have_ →
        rv'.next = rv1.next → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraMemIf)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16186 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (extraTail ++ rest) :=
  vc_extra_case3 hrest h hmode hK hlen hG17m
    (fun _ rv1 s1 k' c h1 hcp hpos hle hk => extraCrc_holds hctr rv1 s1 k' c h1 hcp hpos hle hk) hnext

/-! ## The `zmemcpy` statement when no header was supplied -/

def extraMemCond : CExpr :=
  match extraMemIf with
  | .ifStmt c _ _ => c
  | _ => .lit 0

def extraMemC2 : CExpr :=
  match extraMemCond with
  | .logAnd (.logAnd _ c2) _ => c2
  | _ => .lit 0

def extraMemC3 : CExpr :=
  match extraMemCond with
  | .logAnd _ c3 => c3
  | _ => .lit 0

def extraMemThen : AnnStmt :=
  match extraMemIf with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem extraMemIf_eq : extraMemIf = .ifStmt (.logAnd (.logAnd
    (.binary .ne (.arrow (.var "state") "head") (.lit 0)) extraMemC2) extraMemC3) extraMemThen none := rfl

/-- `hG17m` holds when no header was supplied (`head0 = NULL`). -/
theorem extraMem_null {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {sf : IfFields} {sv : IfStkVals} (h0 : ctx.head0 = .null)
    (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (h : HdrState ctx n rv1 sf sv s1)
    (hk : ∀ s', HdrState ctx n rv1 sf sv s' → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraMemIf := by
  have hc := h.core
  rcases s1 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv1 := hc.regs_eq
  subst hregs0
  rw [extraMemIf_eq, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk,
    vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv1).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrd0 : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) = some .null := by
    rw [← h0, ← h.headC]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_null_zero_ne]
  split
  · simp only [vcBranch, vcTruthy]
    repeat' (first | exact hk _ h | exact (fun h1 => absurd rfl h1) | apply And.intro | intro _)
  · rename_i hnp; exact absurd (by decide) hnp

/-- `case EXTRA:` with only the `zmemcpy` statement for a supplied header open. -/
theorem vc_extra_case5 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16185) (hK : IfCaseK ctx n k)
    (hlen : hdrFlagX sf → ctx.head0 ≠ .null → ∃ elen,
      readNatField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen)
    (hG17m : ctx.head0 ≠ .null → hdrFlagX sf → ∀ (rv1 : IfRegs) (s1 : SymState) (k' : ContPost) (c : Nat),
      HdrState ctx n rv1 sf sv s1 →
      rv1.copy = .int .u32 (BitVec.ofNat 32 c) → 0 < c → c ≤ rv1.have_ → c ≤ sf.length.toNat →
      (ctx.head0 ≠ .null → ∃ elen, readNatField? ctx.prog.tags s1.mem ctx.head0 "gz_header_s" "extra_len" = some elen ∧
        sf.length.toNat ≤ elen) →
      (∀ s' rv', HdrState ctx n rv' sf sv s' → rv'.copy = rv1.copy → rv'.have_ = rv1.have_ →
        rv'.next = rv1.next → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s1 extraMemIf)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16186 → sf'.length = 0 →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (extraTail ++ rest) := by
  refine vc_extra_case4 hctr hrest h hmode hK hlen (fun hX rv1 s1 k' c h1 hcp hpos hle hleL hel hk => ?_) hnext
  by_cases h0 : ctx.head0 = .null
  · exact extraMem_null h0 rv1 s1 k' h1 (fun s' hs => hk s' rv1 hs rfl rfl rfl)
  · exact hG17m h0 hX rv1 s1 k' c h1 hcp hpos hle hleL hel hk

end Zlib.Proof.InflateMain
