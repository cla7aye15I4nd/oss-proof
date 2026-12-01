import Zlib.Proof.Inflate.Main.Table
import Zlib.Proof.Inflate.Main.Head.Hdr

/-!
# `Zlib.Proof.InflateMainHeadExlen` — `case EXLEN:` of `inflate()` (falls through into EXTRA)

EXLEN stores the extra-field length in this stream and reports it in a registered header.
The no-extra-field branch clears the caller's pointer, as proved in `ExlenNull`.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

theorem IfHeadOk0.step_elen {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk0 ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 32) (hhi : hi = ho.toInt.toNat + 36)
    : IfHeadOk0 ctx m' := by
  rcases h with h0 | ⟨⟨htc, hdj, ⟨ep, emax, np, nmax, cp, cmax, hep, hem, hnp, hnm,
    hcp, hcm, hwe, hwn, hwc, d1, d2, d3, d4, d5, d6⟩⟩, htie⟩
  · exact Or.inl h0
  have htc' := htc
  rw [hptr] at htc'
  obtain ⟨_, _, blk, hpi, hblk, _, hin, _⟩ := htc'
  cases hpi
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  rw [hsz80] at hin
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have s4 : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have s8 : sizeofTy ctx.prog.tags (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 8 :=
    sizeofTy_ptr _ _
  have g : ∀ {fld : String} {fd : FieldDesc}, gzHeaderSchema.field? fld = some fd →
      (fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 32 ∨ 36 ≤ fd.off) → fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 68 →
      readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
        readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld := fun hf hlo' hhi' => by
    rw [hptr]; exact gz_field_pres hf hblk h0 (by omega) hmut (by omega) (by omega)
  have rN : ∀ {fld : String}, readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
      readField? ctx.prog.tags m ctx.head0 "gz_header_s" fld →
      readNatField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld =
        readNatField? ctx.prog.tags m ctx.head0 "gz_header_s" fld := fun e => by
    unfold readNatField?; rw [e]
  have f_extra := g (fld := "extra") (fd := ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s8]; decide) (by dsimp only; rw [s8]; decide)
  have f_emax := g (fld := "extra_max") (fd := ⟨"extra_max", 36, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_name := g (fld := "name") (fd := ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s8]; decide) (by dsimp only; rw [s8]; decide)
  have f_nmax := g (fld := "name_max") (fd := ⟨"name_max", 48, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_comm := g (fld := "comment") (fd := ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s8]; decide) (by dsimp only; rw [s8]; decide)
  have f_cmax := g (fld := "comm_max") (fd := ⟨"comm_max", 64, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have hbuf : ∀ p n, PtrDisjoint ctx.head0 p →
      (p = .null ∨ (Writable m p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) →
      (p = .null ∨ (Writable m' p n ∧ DisjointFrom p (fun b => b ∈ ctx.iw.ownedList))) := by
    intro p n hd hw
    rcases hw with e | ⟨hw, hdf⟩
    · exact Or.inl e
    · refine Or.inr ⟨Writable.congr_blk hw (fun b hpb => hmut.2.1 b (fun hbe => ?_)), hdf⟩
      subst hbe
      exact hd b (by rw [hptr]; rfl) hpb
  have hpres : PreservesBlockMeta m m' hb := by
    intro blk0 hb0
    obtain ⟨blk', hb', ⟨a, b', c, d, e⟩, _⟩ := hmut.2.2 blk0 hb0
    exact ⟨blk', hb', a, b', c, d, e⟩
  refine Or.inr ⟨⟨by rw [hptr] at htc ⊢; exact PreservesBlockMeta.typedCell hpres htc, hdj,
    ⟨ep, emax, np, nmax, cp, cmax, f_extra.trans hep, (fun hn => (rN f_emax).trans (hem hn)), f_name.trans hnp,
      (fun hn => (rN f_nmax).trans (hnm hn)), f_comm.trans hcp, (fun hn => (rN f_cmax).trans (hcm hn)),
      hbuf ep emax d1 hwe, hbuf np nmax d2 hwn, hbuf cp cmax d3 hwc, d1, d2, d3, d4, d5, d6⟩⟩, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact HdrFix.tr f_extra (htie _ (by simp))
  · exact HdrFix.tr f_emax (htie _ (by simp))
  · exact HdrFix.tr f_name (htie _ (by simp))
  · exact HdrFix.tr f_nmax (htie _ (by simp))
  · exact HdrFix.tr f_comm (htie _ (by simp))
  · exact HdrFix.tr f_cmax (htie _ (by simp))

theorem IfHeadOk.step_elen {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 32) (hhi : hi = ho.toInt.toNat + 36)
    : IfHeadOk ctx m' :=
  ⟨IfHeadOk0.step_elen h.1 hptr hmut hlo hhi, hd_tot_hb h.2 hptr hmut⟩

theorem vc_head_store_uInt {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64} {fld : String} {fo : Nat} {rhs : CExpr} {bv0 : BitVec 32}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, .typedef "uInt" (.int .u32))) (hfo : fo + 4 ≤ 80) (hfa : fo % 4 = 0)
    (hrhs : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      K (.int .u32 bv0) (.int .u32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (htc : TypedCell ctx.prog.tags s.mem (.ptr hb ho) (.structTy "gz_header_s"))
    (hk : ∀ m', MemMutRange s.mem m' hb (ho.toInt.toNat + fo) (ho.toInt.toNat + fo + 4) →
      Sem.readVal ctx.prog.tags m' hb (Int64.ofInt (ho.toInt + (fo : Int))) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 bv0) →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "head" =
      some (56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "head" = some _)
  have h56 : Int64.ofInt ((0 : Int64).toInt + (56 : Nat)) = Int64.ofNat 56 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 56)
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some (.ptr hb ho) := by
    rw [← hh]; simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl, vcReadHeapPlace, h56, hrd, hfl_f,
    isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  refine hrhs _ ?_
  obtain ⟨_, _, hblk, hpi, hbk, hperm, hin, hal⟩ := htc
  cases hpi
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  have hal8 : alignofTy ctx.prog.tags (.structTy "gz_header_s") = 8 :=
    (gzHeaderLayoutOK_of_init ctx.h).alignEq
  rw [hsz80] at hin; rw [hal8] at hal
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hszl := hblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have hoF : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt = ho.toInt + fo :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszU : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have halU : alignofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hinF : Mem.inBounds hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32))) = true := by
    rw [inBounds_iff, hoF, hszU]; omega
  have halF : Mem.isAligned hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (alignofTy ctx.prog.tags (.typedef "uInt" (.int .u32))) = true := by
    rw [halU]
    unfold Mem.isAligned at hal ⊢
    rw [hoF]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    omega
  obtain ⟨m2, hwr, hrdw, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .int .u32 bv0)
      hbk hperm hinF halF rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have htn : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt.toNat = ho.toInt.toNat + fo := by
    rw [hoF]; omega
  rw [htn, hszU] at hmut
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hbk⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (vcCast_uInt_u32 m _ _).symm ?_
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut hrdw


/-- `if (state->head != Z_NULL) state->head->fld = rhs;` for an `int` field outside `[24, 68)`. -/
theorem headIfStore_elen {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rhs : CExpr} {bv0 : BitVec 32}
    {rv2 : IfRegs} {sf : IfFields} {sv : IfStkVals} {s2 : SymState} {k : ContPost}
    (hrhs : ∀ (s : SymState), IfCore ctx rv2 sf sv s →
      ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      K (.int .u32 bv0) (.int .u32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] rhs K)
    (hc : IfCore ctx rv2 sf sv s2) (hhd : sf.head = ctx.head0) (hho : IfHeadOk ctx s2.mem)
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw) (hmsg : IfMsgOk ctx s2.mem)
    (hk : ∀ s3, IfCore ctx rv2 sf sv s3 → IfHeadOk ctx s3.mem →
      InflateStateInv ctx.prog.tags ctx.gEnv s3.mem ctx.strm ctx.iw → IfMsgOk ctx s3.mem →
      (ctx.head0 ≠ .null →
        readNatField? ctx.prog.tags s3.mem ctx.head0 "gz_header_s" "extra_len" = some bv0.toNat) →
      HdOutFr ctx s2.mem s3.mem → k.normal s3) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s2
      (.ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
        (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "extra_len") rhs)) none) := by
  rcases s2 with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv2 := hc.regs_eq
  subst hregs0
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv2).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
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
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some sf.head := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rcases hho with ⟨h0 | ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  · rw [hhd, h0]
    erw [vcBinary_null_zero_ne]
    split
    · unfold vcBranch vcTruthy
      exact ⟨fun h => absurd rfl h, fun _ => hk _ hc ⟨Or.inl h0, hhoT⟩ hinv hmsg (fun hn => absurd h0 hn) (HdOutFr.refl _ _)⟩
    · rename_i hnp; exact absurd (by decide) hnp
  have hho : IfHeadOk ctx m := ⟨Or.inr ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := hhd.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    have hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) "extra_len" =
        some (32, .typedef "uInt" (.int .u32)) :=
      (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl
        (by zlib_schema_field_tac : gzHeaderSchema.field? "extra_len" = some _)
    refine vc_head_store_uInt hfl_f (by decide) (by decide) (hrhs _ hc) hc hh htc (fun m' hmut hrdw => ?_)
    have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
    have hel : readNatField? ctx.prog.tags m' ctx.head0 "gz_header_s" "extra_len" = some bv0.toNat := by
      rw [hptr]; unfold readNatField?
      rw [readField?_gz_eq (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
        (by zlib_schema_field_tac)]
      dsimp only
      rw [hrdw]; rfl
    exact hk _ (hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc)))
      (hho.step_elen hptr hmut rfl rfl)
      (InflateStateInv.step_head hinv hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
      (IfMsgOk.step_head hmsg hmut hhb) (fun _ => hel) (HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm))
  · rename_i hnp; exact absurd (by decide) hnp

def lenBv (hold : Nat) : BitVec 32 :=
  BitVec.ofInt IntKind.u32.bits (valIntNum .u64 (BitVec.ofNat IntKind.u64.bits hold))

/-- The `flags & 0x0400` test value is nonzero. -/
def hdrFlagX (sf : IfFields) : Prop :=
  (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofNat IntKind.i32.bits sf.flags.toNat)) &&&
    BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1024))) ≠ 0

def exlenThen (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .block [ ifNeedAnnM ctx strict 16,
    .expr (.assign .eq (.arrow (.var "state") "length") (.cast (.int .u32) (.paren (.var "hold")))),
    .expr (.assign .eq (.arrow (.var "state") "was") (.arrow (.var "state") "length")),
    .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "extra_len")
        (.cast (.int .u32) (.var "hold")))) none,
    .ifStmt (ifHdrCrcCond 4) ifCrc2Ann none,
    ifInitBitsAnn ]

def exlenElse : AnnStmt :=
  .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
    (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") "extra") (.lit 0))) none

def exlenTail (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  [ .ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 1024 .i32 .none .hex))
      (exlenThen ctx strict) (some exlenElse),
    .expr (hdSetMode "EXTRA") ]

theorem ifSwitchList_exlen (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 38).take 3 = .caseStmt 16184 .nop :: AnnStmt.eraseList (exlenTail ctx strict) :=
  rfl

theorem vcBinary_bitAnd_i32_any' {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a b : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K =
      (True ∧ K (.int .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 a) &&&
        BitVec.ofInt IntKind.i32.bits (valIntNum .i32 b))) (.int .i32)) := rfl

/-- `extra_len` reads survive a `SetFr` frame. -/
theorem readElen_fr {ctx : IfCtx} {s s' : SymState} (hho : IfHeadOk ctx s.mem) (hf : SetFr ctx s s')
    (hnn : ctx.head0 ≠ .null) :
    readNatField? ctx.prog.tags s'.mem ctx.head0 "gz_header_s" "extra_len" =
      readNatField? ctx.prog.tags s.mem ctx.head0 "gz_header_s" "extra_len" := by
  rcases hho with ⟨h0 | ⟨⟨htc, _⟩, _⟩, hhoT⟩
  · exact absurd h0 hnn
  obtain ⟨hb, ho, hblk, hptr, hbk, _⟩ := htc
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  have heq : s'.mem.blocks hb = s.mem.blocks hb :=
    hf.1 hb (by rw [hbk]; rfl) (ctx.headBlk_ne_st hhb) (ctx.headBlk_ne_sb hhb)
      (ctx.not_stk_of_mIn (by rw [((ctx.hheadBlks hb hhb).1).choose_spec.1]; rfl))
  rw [hptr]; unfold readNatField?; rw [readField?_congr_block _ heq]

/-- Post of the EXLEN `if`. -/
def ExlenJ (ctx : IfCtx) (n : Nat) (sf : IfFields) (sv : IfStkVals) (s1 : SymState) : Prop :=
  ∃ rv1 sf1, HdrState ctx n rv1 sf1 sv s1 ∧ sf1.flags = sf.flags ∧ sf1.mode = sf.mode ∧
    (hdrFlagX sf → ctx.head0 ≠ .null →
      readNatField? ctx.prog.tags s1.mem ctx.head0 "gz_header_s" "extra_len" = some sf1.length.toNat)

set_option linter.unusedSimpArgs false in
/-- `case EXLEN:` -/
theorem vc_exlen_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (_hmode : sf.mode.toNat = 16184) (hK : IfCaseK ctx n k)
    (hG15 : ∀ k' : ContPost, (∀ s', HdrState ctx n rv sf sv s' → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s exlenElse)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16185 →
      (hdrFlagX sf' → ctx.head0 ≠ .null →
        readNatField? ctx.prog.tags s'.mem ctx.head0 "gz_header_s" "extra_len" = some sf'.length.toNat) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (exlenTail ctx strict ++ rest) := by
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have hfl_ln : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  refine if_seq1 (ExlenJ ctx n sf sv) (fun _ => rfl) (fun lbl => hrest lbl) ?_ ?_
  · -- the then block
    have hthen : hdrFlagX sf → vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv
        (.int .i32) { k with normal := ExlenJ ctx n sf sv } s (exlenThen ctx strict) := by
      intro hX
      rcases s with ⟨regs, stk, m, os⟩
      have hregs0 : regs = mkIfRegs ctx rv := h.core.regs_eq
      have hstk0 : stk = ctx.stkEnv := h.core.stack_eq
      subst hregs0 hstk0
      unfold exlenThen
      rw [vcStmtGen_block_cons_mk]
      refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 16 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
          rv2.have_ ≤ rv.have_ ∧ s2.mem = m ∧ s2.os = os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
      · unfold ifNeedAnnM
        refine vc_needbitsM (e := .lit ((16 : Nat) : Int)) (nValFn := fun _ => 16) (ik := .i32)
          (nbv := BitVec.ofInt IntKind.i32.bits ((16 : Nat) : Int)) h.core (by decide) rfl
          (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
        · intro rv' s' hc' h0 _ hag hmem _
          refine hK.leave _ ?_
          try dsimp only
          rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
            (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
          exact hdr_leave_of_pull h hc' h0 hag hmem
        · intro rv' s' hc' hlo _ hag hhv hmem hos
          exact ⟨rv', hc', hlo, hag, hhv, hmem, hos⟩
      rintro s2 ⟨rv2, hc2, hlo2, hag2, hhv2, hmem2, _⟩
      have h9 := hag2.2.2.2.2.2.2.2.2
      have h2 : HdrState ctx n rv2 sf sv s2 :=
        hdr_step h hc2 rfl h.lo h.hi (by rw [hmem2]; exact h.msg) (by rw [hmem2]; exact h.headOk)
          (by unfold ifProg; rw [hag2.2.2.2.2.2.2.1]; omega) hhv2 hag2.2.2.2.2.1 hag2.1
      have hlu_h : (mkIfRegs ctx rv2).lookup "hold" =
          some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv2.hold), .int .u64) := rfl
      -- `state->length = (unsigned)(hold);`
      refine if_seq1 (fun s3 => IfCore ctx rv2 { sf with length := lenBv rv2.hold } sv s3 ∧ SetFr ctx s2 s3)
        (fun _ => rfl) (fun _ => rfl) ?_ ?_
      · refine hd_vc_st_set_e (P := fun v t => v = .int .u32 (lenBv rv2.hold) ∧ t = .int .u32)
          (cvf := fun v => v) (sff := fun _ => { sf with length := lenBv rv2.hold }) (rty := .int .u32)
          hc2 hfl_ln rfl ?_
          (fun v t hP m K => by obtain ⟨rfl, rfl⟩ := hP; exact Zlib.Proof.Infback.vcCast_u32_id _)
          (fun v t hP => by obtain ⟨rfl, rfl⟩ := hP; exact ⟨_, rfl⟩) rfl
          (sizeofTy_int _ _) (alignofTy_int _ _) ⟨2, rfl⟩ rfl (by decide)
          (fun _ _ _ e he hd => by
            simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rfl | exact absurd hd (by decide))
          (fun _ => rfl)
          (fun v t hP e he hnd => by
            obtain ⟨rfl, rfl⟩ := hP
            simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
          (fun v t s' _ hc' hfr => ⟨hc', hfr⟩)
        intro K hK
        rcases s2 with ⟨regs2, stk2, m2, os2⟩
        have hr2 : regs2 = mkIfRegs ctx rv2 := hc2.regs_eq
        subst hr2
        rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
        exact ⟨rfl, List.not_mem_nil, Val.noConfusion, hK _ _ ⟨rfl, rfl⟩⟩
      rintro s3 ⟨hc3, hfr3⟩
      have h3 : HdrState ctx n rv2 { sf with length := lenBv rv2.hold } sv s3 :=
        hdr_step h2 hc3 rfl h.lo h.hi (h2.msg.of_fr h2.core.frame hfr3) (h2.headOk.of_fr hfr3)
          (Nat.le_refl _) (Nat.le_refl _) rfl rfl
      -- Keep XLEN in this decoder while its extra field is consumed.
      have hfl_w : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "was" = some (8320, .int .u32) :=
        (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
          (by zlib_schema_field_tac : inflateStateSchema.field? "was" = some _)
      refine if_seq1 (fun sw => IfCore ctx rv2 { sf with length := lenBv rv2.hold, was := lenBv rv2.hold } sv sw ∧
        SetFr ctx s3 sw) (fun _ => rfl) (fun _ => rfl) ?_ ?_
      · refine vc_st_set_e (sf' := { sf with length := lenBv rv2.hold, was := lenBv rv2.hold }) hc3 hfl_w rfl
          (fun K hK => if_read_state_u32 hc3 hfl_ln (hc3.state_at
            (108, 4, .int .u32, fun fields => .int .u32 fields.length) (by simp [ifFieldTable])) (by simp) rfl hK)
          (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
          (by decide) (by decide) (by decide)
          (fun e he hd => by
            simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rfl | exact absurd hd (by decide))
          (fun e he hnd => by
            simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
          (fun sw hcw _ _ _ hmut => ⟨hcw, SetFr.of_st (fun b hb => hmut.2.1 b hb)⟩)
      rintro sw ⟨hcWas, hfw⟩
      have hw := hdr_step h3 hcWas rfl h.lo h.hi (h3.msg.of_fr h3.core.frame hfw)
        (h3.headOk.of_fr hfw) (Nat.le_refl _) (Nat.le_refl _) rfl rfl
      -- `if (state->head != Z_NULL) state->head->extra_len = (unsigned)hold;`
      refine if_seq1 (fun s4 => IfCore ctx rv2 { sf with length := lenBv rv2.hold, was := lenBv rv2.hold } sv s4 ∧
          IfHeadOk ctx s4.mem ∧ IfMsgOk ctx s4.mem ∧ (ctx.head0 ≠ .null →
            readNatField? ctx.prog.tags s4.mem ctx.head0 "gz_header_s" "extra_len" =
              some (lenBv rv2.hold).toNat) ∧ HdOutFr ctx sw.mem s4.mem)
        (fun _ => rfl) (fun _ => rfl)
        (headIfStore_elen (bv0 := lenBv rv2.hold) ?_ hcWas hw.headC hw.headOk hw.inv hw.msg
          (fun s4 hc4 hho4 _ hm4 hel4 hfo => ⟨hc4, hho4, hm4, hel4, hfo⟩)) ?_
      · intro sx hcx K hK
        rcases sx with ⟨regsx, stkx, mx, osx⟩
        have hrx : regsx = mkIfRegs ctx rv2 := hcx.regs_eq
        subst hrx
        rw [vcExprR_cast_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
        exact ⟨rfl, List.not_mem_nil, Val.noConfusion, hK⟩
      rintro s4 ⟨hc4, hho4, hm4, hel4, hfo4⟩
      have h4 : HdrState ctx n rv2 { sf with length := lenBv rv2.hold, was := lenBv rv2.hold } sv s4 :=
        hdr_step hw hc4 rfl h.lo h.hi hm4 hho4 (Nat.le_refl _) (Nat.le_refl _) rfl rfl (hofr := hfo4)
      -- conditional `CRC2`
      refine if_seq1 (fun s5 => ∃ ck : BitVec 64,
          IfCore ctx rv2 { { sf with length := lenBv rv2.hold, was := lenBv rv2.hold } with check := ck } sv s5 ∧ SetFr ctx s4 s5)
        (fun _ => rfl) (fun _ => rfl) (vc_if_crc2 hctr hc4 (fun s' bv hc' hfr => ⟨bv, hc', hfr⟩)) ?_
      rintro s5 ⟨ck5, hc5, hfr5⟩
      have h5 : HdrState ctx n rv2 { { sf with length := lenBv rv2.hold, was := lenBv rv2.hold } with check := ck5 } sv s5 :=
        hdr_step h4 hc5 rfl h.lo h.hi (h4.msg.of_fr h4.core.frame hfr5) (h4.headOk.of_fr hfr5)
          (Nat.le_refl _) (Nat.le_refl _) rfl rfl
      have hel5 : ctx.head0 ≠ .null →
          readNatField? ctx.prog.tags s5.mem ctx.head0 "gz_header_s" "extra_len" =
            some (lenBv rv2.hold).toNat := fun hnn => (readElen_fr hho4 hfr5 hnn).trans (hel4 hnn)
      rcases s5 with ⟨regs5, stk5, m5, os5⟩
      rw [vcStmtListGen_singleton_mk]
      unfold ifInitBitsAnn ifDw0
      refine vc_initbits hc5 (fun s6 hc6 hm6 _ => ?_)
      rcases s6 with ⟨regs6, stk6, m6, os6⟩
      have hr6 := hc6.regs_eq; have hs6 := hc6.stack_eq
      dsimp only at hr6 hs6 hm6
      subst hr6 hs6 hm6
      dsimp only
      rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx { rv2 with hold := 0, bits := 0 },
        ctx.stkEnv, _, os6⟩) (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
      exact ⟨_, _, hdr_step h5 hc6 rfl h.lo h.hi h5.msg h5.headOk (by unfold ifProg; dsimp only; omega)
        (Nat.le_refl _) rfl rfl, rfl, rfl, fun _ hnn => hel5 hnn⟩
    have helse : ¬ hdrFlagX sf → vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv
        (.int .i32) { k with normal := ExlenJ ctx n sf sv } s exlenElse := fun hX =>
      hG15 _ (fun s' hs' => ⟨rv, sf, hs', rfl, rfl, fun h1 => absurd h1 hX⟩)
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := h.core.regs_eq
    subst hregs0
    have hlu_st : (mkIfRegs ctx rv).lookup "state" =
        some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
    have hrd_fl : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 28) (.int .i32) =
        some (.int .i32 (BitVec.ofNat IntKind.i32.bits sf.flags.toNat)) := by
      rw [h.core.state_at.rd_flags]
      have he : BitVec.ofNat IntKind.i32.bits sf.flags.toNat = sf.flags :=
        BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sf.flags.isLt))
      rw [he]
    obtain ⟨stblk, hstb, _⟩ := h.core.base.st_meta
    rw [vcStmtGen_ifStmt_some_mk]
    simp only [vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
      infStatePtrTy, CTy.unqual, CTy.decay, hfl_fl, vcReadHeapPlace, h28, hrd_fl, vcExprR_lit_mk,
      Sem.ofIntCast, vcBinary_bitAnd_i32_any']
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
      fun _ h => absurd h List.not_mem_nil, trivial, ?_⟩
    unfold vcBranch vcTruthy
    exact ⟨fun hX => hthen hX, fun hX => helse hX⟩
  rintro s1 ⟨rv1, sf1, h1, hfl1, hmo1, hel1⟩
  -- `state->mode = EXTRA;`
  have hlu_g : ctx.baseEnv.lookup "EXTRA" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "EXTRA" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "EXTRA" = some ((16185 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_EXTRA
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  change vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k _
    (.expr (hdSetMode "EXTRA") :: rest)
  refine if_seq1 (fun s2 => IfCore ctx rv1 { sf1 with mode := BitVec.ofNat 32 16185 } sv s2 ∧
      SetFr ctx ⟨regs1, stk1, m1, os1⟩ s2) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode h1.core rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s2 ⟨hc2, hfr2⟩
  refine hnext _ _ s2 (hdr_step h1 hc2 rfl (by dsimp only; decide) (by dsimp only; decide)
    (h1.msg.of_fr h1.core.frame hfr2) (h1.headOk.of_fr hfr2) (Nat.le_refl _) (Nat.le_refl _) rfl rfl)
    rfl (fun hX hnn => ?_)
  have hX' : hdrFlagX sf := by
    have : ({ sf1 with mode := BitVec.ofNat 32 16185 } : IfFields).flags = sf.flags := hfl1
    unfold hdrFlagX at hX ⊢; rw [this] at hX; exact hX
  exact (readElen_fr h1.headOk hfr2 hnn).trans (hel1 hX' hnn)

/-- `hG15` holds when no header was supplied (`head0 = NULL`): the store is skipped. -/
theorem exlenElse_null {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (h : HdrState ctx n rv sf sv s) (h0 : ctx.head0 = .null) (k' : ContPost)
    (hk : ∀ s', HdrState ctx n rv sf sv s' → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s exlenElse := by
  have hc := h.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  unfold exlenElse
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : (mkIfRegs ctx rv).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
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
  · unfold vcBranch vcTruthy
    exact ⟨fun h1 => absurd rfl h1, fun _ => hk _ h⟩
  · rename_i hnp; exact absurd (by decide) hnp

/-- `case EXLEN:` with `hG15` needed only for a supplied header. -/
theorem vc_exlen_case2 {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (h : HdrState ctx n rv sf sv s) (hmode : sf.mode.toNat = 16184) (hK : IfCaseK ctx n k)
    (hG15 : ctx.head0 ≠ .null → ∀ k' : ContPost, (∀ s', HdrState ctx n rv sf sv s' → k'.normal s') →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s exlenElse)
    (hnext : ∀ rv' sf' s', HdrState ctx n rv' sf' sv s' → sf'.mode.toNat = 16185 →
      (hdrFlagX sf' → ctx.head0 ≠ .null →
        readNatField? ctx.prog.tags s'.mem ctx.head0 "gz_header_s" "extra_len" = some sf'.length.toNat) →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (exlenTail ctx strict ++ rest) := by
  refine vc_exlen_case hctr hrest h hmode hK (fun k' hk => ?_) hnext
  by_cases h0 : ctx.head0 = .null
  · exact exlenElse_null h h0 k' hk
  · exact hG15 h0 k' hk

/-- The real public header readiness survives the EXLEN store to its output field. -/
theorem inflateHeaderReady_extraLen_range {ctx : IfCtx} {m' : Mem}
    {hb : BlockId} {ho : Int64}
    (hptr : ctx.head0 = .ptr hb ho)
    (hmut : MemMutRange ctx.mIn m' hb (ho.toInt.toNat + 32) (ho.toInt.toNat + 36)) :
    InflateHeaderReady ctx.prog.tags (fun b => b ∈ ctx.iw.ownedList) m' ctx.head0 := by
  rcases ctx.hheadC with hnull | ⟨hready, _, _, _⟩
  · rw [hnull] at hptr; cases hptr
  have hbase : IfHeadOk0 ctx ctx.mIn :=
    Or.inr ⟨hready, fun _ _ => Or.inl rfl⟩
  have hafter := IfHeadOk0.step_elen hbase hptr hmut rfl rfl
  rcases hafter with hnull | ⟨hready', _⟩
  · rw [hnull] at hptr; cases hptr
  · exact hready'

/-- The EXLEN store also preserves the public header separation clauses. -/
theorem headerDisjoint_extraLen_range {ctx : IfCtx} {m' : Mem}
    {hb : BlockId} {ho : Int64} {q : Val}
    (hptr : ctx.head0 = .ptr hb ho)
    (hmut : MemMutRange ctx.mIn m' hb (ho.toInt.toNat + 32) (ho.toInt.toNat + 36))
    (hd : HeaderDisjoint ctx.prog.tags ctx.mIn ctx.head0 q) :
    HeaderDisjoint ctx.prog.tags m' ctx.head0 q := by
  rcases ctx.hheadC with hnull | ⟨hready, _, _, _⟩
  · rw [hnull] at hptr; cases hptr
  obtain ⟨htc, _⟩ := hready
  rw [hptr] at htc
  obtain ⟨_, _, blk, hpe, hblk, _, hin, _⟩ := htc
  cases hpe
  have hsz80 : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  rw [hsz80] at hin
  obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
  have s8 : sizeofTy ctx.prog.tags (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = 8 :=
    sizeofTy_ptr _ _
  have f_extra : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "extra" =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" "extra" := by
    rw [hptr]
    apply gz_field_pres (ctx := ctx)
      (fd := ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
      (by zlib_schema_field_tac) hblk h0 hsz hmut
    · dsimp only; rw [s8]; decide
    · right; dsimp only; rw [s8]; omega
  have f_name : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "name" =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" "name" := by
    rw [hptr]
    apply gz_field_pres (ctx := ctx)
      (fd := ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
      (by zlib_schema_field_tac) hblk h0 hsz hmut
    · dsimp only; rw [s8]; decide
    · left; dsimp only; omega
  have f_comm : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "comment" =
      readField? ctx.prog.tags ctx.mIn ctx.head0 "gz_header_s" "comment" := by
    rw [hptr]
    apply gz_field_pres (ctx := ctx)
      (fd := ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
      (by zlib_schema_field_tac) hblk h0 hsz hmut
    · dsimp only; rw [s8]; decide
    · left; dsimp only; omega
  obtain ⟨hhead, he, hn, hc⟩ := hd
  exact ⟨hhead, (fun ep hrd => he ep (f_extra.symm.trans hrd)),
    (fun np hrd => hn np (f_name.symm.trans hrd)),
    (fun cp hrd => hc cp (f_comm.symm.trans hrd))⟩

/-- A concrete `extra_len` integer store preserves the public `inflate` header clause,
    regardless of the value stored. -/
theorem inflate_public_header_extraLen_store {ctx : IfCtx} {m' : Mem}
    {hb : BlockId} {ho : Int64} {v : BitVec 32}
    (hptr : ctx.head0 = .ptr hb ho)
    (hwr : Sem.writeVal ctx.mIn hb (Int64.ofInt (ho.toInt + 32))
      (.typedef "uInt" (.int .u32)) (.int .u32 v) = some m') :
    IfHeadContract ctx.prog.tags ctx.iw (.ptr ctx.sb ctx.soff) ctx.nextIn0 ctx.nextOut0
      ctx.availIn0 ctx.availOut0 m' ctx.head0 := by
  rcases ctx.hheadC with hnull | ⟨hready, hds, hdi, hdo⟩
  · rw [hnull] at hptr; cases hptr
  obtain ⟨htc, _⟩ := hready
  rw [hptr] at htc
  obtain ⟨_, _, blk, hpe, hblk, _, hin, _⟩ := htc
  cases hpe
  have hs : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  rw [hs] at hin
  obtain ⟨h0, hsize⟩ := inBounds_iff.mp hin
  have hlimit := blk.sizeLt
  rw [ptrDiffLimit_val] at hlimit
  have hoff : (Int64.ofInt (ho.toInt + 32)).toInt = ho.toInt + 32 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hwr' : Sem.writeVal ctx.mIn hb (Int64.ofInt (ho.toInt + 32))
      (.int .u32) (.int .u32 v) = some m' := by
    exact hwr
  have hmut0 := memMutRange_of_writeVal_int hblk hwr'
  have hmut : MemMutRange ctx.mIn m' hb (ho.toInt.toNat + 32) (ho.toInt.toNat + 36) := by
    simpa only [hoff, show IntKind.u32.bytes = 4 from rfl, show (ho.toInt + 32).toNat = ho.toInt.toNat + 32 from by omega] using hmut0
  refine Or.inr ⟨inflateHeaderReady_extraLen_range hptr hmut,
    headerDisjoint_extraLen_range hptr hmut hds, ?_, ?_⟩
  · rcases hdi with hz | hd
    · exact Or.inl hz
    · exact Or.inr (headerDisjoint_extraLen_range hptr hmut hd)
  · rcases hdo with hz | hd
    · exact Or.inl hz
    · exact Or.inr (headerDisjoint_extraLen_range hptr hmut hd)

/-- An arbitrary write to the caller-visible length preserves the public precondition
    of a registered decoder that was ready before the write. -/
theorem inflate_contract_pre_extraLen_store {ctx : IfCtx} {m' : Mem}
    {hb : BlockId} {ho : Int64} {v : BitVec 32} {view : ClientView}
    (hptr : ctx.head0 = .ptr hb ho)
    (hwr : Sem.writeVal ctx.mIn hb (Int64.ofInt (ho.toInt + 32))
      (.typedef "uInt" (.int .u32)) (.int .u32 v) = some m')
    (readyBefore : StreamReady ctx.prog.tags (fun b => b ∈ ctx.iw.ownedList) view ctx.mIn
      (.ptr ctx.sb ctx.soff) .inflate) :
    Zlib.Inflate.inflate_contract.pre ctx.prog.tags (fun b => b ∈ ctx.iw.ownedList) view m'
      [.ptr ctx.sb ctx.soff, .int .i32 ctx.flush] := by
  rcases ctx.hheadC with hnull | ⟨hreadyHead, _, _, _⟩
  · rw [hnull] at hptr; cases hptr
  obtain ⟨htc, _⟩ := hreadyHead
  rw [hptr] at htc
  obtain ⟨_, _, blk, hpe, hblk, _, hin, _⟩ := htc
  cases hpe
  have hs : sizeofTy ctx.prog.tags (.structTy "gz_header_s") = 80 :=
    (gzHeaderLayoutOK_of_init ctx.h).sizeEq
  rw [hs] at hin
  obtain ⟨h0, hsize⟩ := inBounds_iff.mp hin
  have hlimit := blk.sizeLt
  rw [ptrDiffLimit_val] at hlimit
  have hoff : (Int64.ofInt (ho.toInt + 32)).toInt = ho.toInt + 32 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hwr' : Sem.writeVal ctx.mIn hb (Int64.ofInt (ho.toInt + 32))
      (.int .u32) (.int .u32 v) = some m' := hwr
  have hmut0 := memMutRange_of_writeVal_int hblk hwr'
  have hmut : MemMutRange ctx.mIn m' hb (ho.toInt.toNat + 32) (ho.toInt.toNat + 36) := by
    simpa only [hoff, show IntKind.u32.bytes = 4 from rfl,
      show (ho.toInt + 32).toNat = ho.toInt.toNat + 32 from by omega] using hmut0
  obtain ⟨_, hbs, hnot, outSeparate, inSeparate⟩ := ctx.hheadBlks hb (Or.inl (by rw [hptr]; rfl))
  have hsbEq : m'.blocks ctx.sb = ctx.mIn.blocks ctx.sb := hmut.2.1 ctx.sb (Ne.symm hbs)
  have hstNe : ctx.iw.stBid ≠ hb := by
    intro e; exact hnot (e ▸ by simp [InflateWitness.ownedList])
  have hstEq : m'.blocks ctx.iw.stBid = ctx.mIn.blocks ctx.iw.stBid := hmut.2.1 _ hstNe
  have hstate : readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" "state" =
      some (.ptr ctx.iw.stBid 0) :=
    (readField?_congr_block ctx.prog.tags hsbEq).trans ctx.hinv0.2.2.1
  have hhead : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      some ctx.head0 :=
    (readField?_congr_block ctx.prog.tags hstEq).trans ctx.hhead0
  have hni : readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" "next_in" =
      some ctx.nextIn0 := (readField?_congr_block ctx.prog.tags hsbEq).trans ctx.hnin
  have hai : readNatField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" "avail_in" =
      some ctx.availIn0 := (readNatField?_congr_block ctx.prog.tags hsbEq).trans ctx.hain
  have hno : readField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" "next_out" =
      some ctx.nextOut0 := (readField?_congr_block ctx.prog.tags hsbEq).trans ctx.hnout
  have hao : readNatField? ctx.prog.tags m' (.ptr ctx.sb ctx.soff) "z_stream_s" "avail_out" =
      some ctx.availOut0 := (readNatField?_congr_block ctx.prog.tags hsbEq).trans ctx.haout
  have hready : StreamReady ctx.prog.tags (fun b => b ∈ ctx.iw.ownedList) view m'
      (.ptr ctx.sb ctx.soff) .inflate := by
    rcases readyBefore with impossible | ⟨base, registered, cell, disjoint, ⟨ti, hti⟩, ⟨to_, hto⟩,
      ni, ai, no, ao, hni0, hai0, hno0, hao0, input, output, separate⟩
    · cases impossible
    obtain rfl := Option.some.inj (ctx.hnin.symm.trans hni0)
    obtain rfl := Option.some.inj (ctx.hain.symm.trans hai0)
    obtain rfl := Option.some.inj (ctx.hnout.symm.trans hno0)
    obtain rfl := Option.some.inj (ctx.haout.symm.trans hao0)
    refine Or.inr ⟨base, registered, Zlib.Proof.Infback.TypedCell.congr_block hsbEq cell, disjoint,
      ⟨ti, (readNatField?_congr_block _ hsbEq).trans hti⟩,
      ⟨to_, (readNatField?_congr_block _ hsbEq).trans hto⟩,
      _, _, _, _, hni, hai, hno, hao, ?_, ?_, separate⟩
    · by_cases hz : ctx.availIn0 = 0
      · exact Or.inl hz
      obtain ⟨⟨b, off, block, ptr, live, bytes⟩, hd⟩ := input.resolve_left hz
      have ne : b ≠ hb := fun e => inSeparate (by omega) (by rw [ptr, e]; rfl)
      exact Or.inr ⟨⟨b, off, block, ptr, (hmut.2.1 b ne).trans live, bytes⟩, hd⟩
    · by_cases hz : ctx.availOut0 = 0
      · exact Or.inl hz
      obtain ⟨⟨b, off, block, ptr, live, capacity⟩, hd⟩ := output.resolve_left hz
      have ne : b ≠ hb := fun e => outSeparate (by omega) (by rw [ptr, e]; rfl)
      exact Or.inr ⟨⟨b, off, block, ptr, (hmut.2.1 b ne).trans live, capacity⟩, hd⟩
  have hout : ctx.availOut0 > 0 ∨
      readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" = some 0 ∨
      Readable m' ctx.nextOut0 0 := by
    by_cases hpos : 0 < ctx.availOut0
    · exact Or.inl hpos
    rcases ctx.hout0 (by omega) _ ctx.hwsize0 with zero | ⟨b, off, block, ptr, live, bounds, _⟩
    · exact Or.inr (Or.inl ((readNatField?_congr_block _ hstEq).trans (zero ▸ ctx.hwsize0)))
    have metadata : PreservesBlockMeta ctx.mIn m' b := PreservesBlockMeta.step_mut (PreservesBlockMeta.refl ctx.mIn b) hmut
    obtain ⟨newBlock, newLive, sameSize, _⟩ := metadata block live
    exact Or.inr (Or.inr ⟨b, off, newBlock, ptr, newLive,
      by simpa only [Mem.inBounds, sameSize] using bounds, by simp⟩)
  have hcontract := inflate_public_header_extraLen_store hptr hwr
  rcases hcontract with hnull | ⟨hrdy, hds, hdi, hdo⟩
  · rw [hnull] at hptr; cases hptr
  dsimp only [Zlib.Inflate.inflate_contract]
  refine ⟨hready, Or.inr ?_⟩
  intro st hst hd hhd
  have hste : st = .ptr ctx.iw.stBid 0 := Option.some.inj (hst.symm.trans hstate)
  subst st
  have hhde : hd = ctx.head0 := Option.some.inj (hhd.symm.trans hhead)
  subst hd
  refine ⟨?_, Or.inr ⟨hrdy, hds, ?_, ?_⟩⟩
  · rcases hout with hpos | hzero | hrd
    · exact Or.inr (Or.inl (fun av hav => Option.some.inj (hav.symm.trans hao) ▸ hpos))
    · exact Or.inr (Or.inr (Or.inl (fun ws hws => Option.some.inj (hws.symm.trans hzero))))
    · exact Or.inr (Or.inr (Or.inr (fun no hno' => Option.some.inj (hno'.symm.trans hno) ▸ hrd)))
  · rcases hdi with hz | hdj
    · exact Or.inl (fun av hav => Option.some.inj (hav.symm.trans hai) ▸ hz)
    · exact Or.inr (fun ni hni' => Option.some.inj (hni'.symm.trans hni) ▸ hdj)
  · rcases hdo with hz | hdj
    · exact Or.inl (fun av hav => Option.some.inj (hav.symm.trans hao) ▸ hz)
    · exact Or.inr (fun no hno' => Option.some.inj (hno'.symm.trans hno) ▸ hdj)

end Zlib.Proof.InflateMain
