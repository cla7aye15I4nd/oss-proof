import Zlib.Proof.Inflate.Main.Head.ExtraMem

/-!
# `Zlib.Proof.InflateMainHeadName` — `case NAME:` / `case COMMENT:` of `inflate()`

Both cases share `strBody` / `strThen` / `strElse`, parameterized by the header field (`name` /
`comment`) and its capacity field (`name_max` / `comm_max`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

def strBody (fld fmax : String) : AnnStmt :=
  .block [
    .expr (.assign .eq (.var "len") (.cast (.int .u32) (.paren (.index (.var "next")
      (.incDec .postInc (.var "copy")))))),
    .ifStmt (.logAnd (.logAnd (.binary .ne (.arrow (.var "state") "head") (.lit 0))
        (.binary .ne (.arrow (.arrow (.var "state") "head") fld) (.lit 0)))
        (.binary .lt (.arrow (.var "state") "length") (.arrow (.arrow (.var "state") "head") fmax)))
      (.expr (.assign .eq (.index (.arrow (.arrow (.var "state") "head") fld)
        (.incDec .postInc (.arrow (.var "state") "length")))
        (.cast (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (.var "len")))) none ]

def strCond : CExpr := .logAnd (.var "len") (.binary .lt (.var "copy") (.var "have"))

def strThen (fld fmax : String) (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    AnnStmt :=
  .block [
    .ifStmt (.binary .eq (.var "have") (.lit 0)) (.gotoStmt "inf_leave") none,
    .expr (.assign .eq (.var "copy") (.lit 0)),
    .doWhileLoop (strBody fld fmax) strCond Inv meas,
    .ifStmt (ifHdrCrcCond 4) crcNextStmt none,
    .expr (.assign .subEq (.var "have") (.var "copy")),
    .expr (.assign .addEq (.var "next") (.var "copy")),
    .ifStmt (.var "len") (.gotoStmt "inf_leave") none ]

def strElse (fld : String) : AnnStmt :=
  .ifStmt (.binary .ne (.arrow (.var "state") "head") (.lit 0))
    (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) (.lit 0))) none

def nameTail (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  [ .ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 2048 .i32 .none .hex))
      (strThen "name" "name_max" Inv meas) (some (strElse "name")),
    .expr (.assign .eq (.arrow (.var "state") "length") (.lit 0)),
    .expr (hdSetMode "COMMENT") ]

def commentTail (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  [ .ifStmt (.binary .bitAnd (.arrow (.var "state") "flags") (.lit 4096 .i32 .none .hex))
      (strThen "comment" "comm_max" Inv meas) (some (strElse "comment")),
    .expr (hdSetMode "HCRC") ]

theorem ifSwitchList_name (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (ifSwitchList.drop 45).take 4 = .caseStmt 16186 .nop :: AnnStmt.eraseList (nameTail Inv meas) :=
  rfl

theorem ifSwitchList_comment (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (ifSwitchList.drop 49).take 3 = .caseStmt 16187 .nop :: AnnStmt.eraseList (commentTail Inv meas) :=
  rfl

/-- A write of `Z_NULL` into `head->name` keeps `IfHeadOk` (relaxed `headFix`). -/
theorem IfHeadOk0.step_name_null {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk0 ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 40) (hhi : hi = ho.toInt.toNat + 48)
    (hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "name" = some .null) :
    IfHeadOk0 ctx m' := by
  rcases h with h0 | ⟨⟨htc, hdj, ⟨elen, hel⟩, ⟨ep, emax, np, nmax, cp, cmax, hep, hem, hnp, hnm,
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
      (fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 40 ∨ 48 ≤ fd.off) → fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 80 →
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
  have f_elen := g (fld := "extra_len") (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_emax := g (fld := "extra_max") (fd := ⟨"extra_max", 36, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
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
  have hnd : ∀ q, PtrDisjoint .null q := fun _ b hb => by cases hb
  have hnd' : ∀ q, PtrDisjoint q .null := fun _ b _ hb => by cases hb
  refine Or.inr ⟨⟨by rw [hptr] at htc ⊢; exact PreservesBlockMeta.typedCell hpres htc, hdj,
    ⟨elen, (rN f_elen).trans hel⟩,
    ⟨ep, emax, .null, nmax, cp, cmax, f_extra.trans hep, (rN f_emax).trans hem, hnull,
      (rN f_nmax).trans hnm, f_comm.trans hcp, (rN f_cmax).trans hcm,
      hbuf ep emax d1 hwe, Or.inl rfl, hbuf cp cmax d3 hwc, d1, hnd' _, d3, hnd' _, d5, hnd _⟩⟩, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact HdrFix.tr f_extra (htie _ (by simp))
  · exact HdrFix.tr f_emax (htie _ (by simp))
  · exact Or.inr ⟨Or.inr (Or.inl rfl), hnull⟩
  · exact HdrFix.tr f_nmax (htie _ (by simp))
  · exact HdrFix.tr f_comm (htie _ (by simp))
  · exact HdrFix.tr f_cmax (htie _ (by simp))

theorem IfHeadOk.step_name_null {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 40) (hhi : hi = ho.toInt.toNat + 48)
    (hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "name" = some .null) :
    IfHeadOk ctx m' :=
  ⟨IfHeadOk0.step_name_null h.1 hptr hmut hlo hhi hnull, hd_tot_hb h.2 hptr hmut⟩

/-- A write of `Z_NULL` into `head->comment` keeps `IfHeadOk` (relaxed `headFix`). -/
theorem IfHeadOk0.step_comment_null {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk0 ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 56) (hhi : hi = ho.toInt.toNat + 64)
    (hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "comment" = some .null) :
    IfHeadOk0 ctx m' := by
  rcases h with h0 | ⟨⟨htc, hdj, ⟨elen, hel⟩, ⟨ep, emax, np, nmax, cp, cmax, hep, hem, hnp, hnm,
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
      (fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 56 ∨ 64 ≤ fd.off) → fd.off + sizeofTy ctx.prog.tags fd.ty ≤ 80 →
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
  have f_elen := g (fld := "extra_len") (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_emax := g (fld := "extra_max") (fd := ⟨"extra_max", 36, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
  have f_name := g (fld := "name") (fd := ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s8]; decide) (by dsimp only; rw [s8]; decide)
  have f_nmax := g (fld := "name_max") (fd := ⟨"name_max", 48, .typedef "uInt" (.int .u32), 4, 4⟩)
    (by zlib_schema_field_tac) (by dsimp only; rw [s4]; decide) (by dsimp only; rw [s4]; decide)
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
  have hnd : ∀ q, PtrDisjoint .null q := fun _ b hb => by cases hb
  have hnd' : ∀ q, PtrDisjoint q .null := fun _ b _ hb => by cases hb
  refine Or.inr ⟨⟨by rw [hptr] at htc ⊢; exact PreservesBlockMeta.typedCell hpres htc, hdj,
    ⟨elen, (rN f_elen).trans hel⟩,
    ⟨ep, emax, np, nmax, .null, cmax, f_extra.trans hep, (rN f_emax).trans hem, f_name.trans hnp,
      (rN f_nmax).trans hnm, hnull, (rN f_cmax).trans hcm,
      hbuf ep emax d1 hwe, hbuf np nmax d2 hwn, Or.inl rfl, d1, d2, hnd' _, d4, hnd' _, hnd' _⟩⟩, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact HdrFix.tr f_extra (htie _ (by simp))
  · exact HdrFix.tr f_emax (htie _ (by simp))
  · exact HdrFix.tr f_name (htie _ (by simp))
  · exact HdrFix.tr f_nmax (htie _ (by simp))
  · exact Or.inr ⟨Or.inr (Or.inr rfl), hnull⟩
  · exact HdrFix.tr f_cmax (htie _ (by simp))

theorem IfHeadOk.step_comment_null {ctx : IfCtx} {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}
    (h : IfHeadOk ctx m) (hptr : ctx.head0 = .ptr hb ho) (hmut : MemMutRange m m' hb lo hi)
    (hlo : lo = ho.toInt.toNat + 56) (hhi : hi = ho.toInt.toNat + 64)
    (hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" "comment" = some .null) :
    IfHeadOk ctx m' :=
  ⟨IfHeadOk0.step_comment_null h.1 hptr hmut hlo hhi hnull, hd_tot_hb h.2 hptr hmut⟩

/-- `state->head->fld = Z_NULL;` for a supplied header. -/
theorem vc_head_store_ptr_null {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {hb : BlockId} {ho : Int64} {fld : String} {fo : Nat}
    (hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
      some (fo, bytefPtrTy)) (hfo : fo + 8 ≤ 80) (hfa : fo % 8 = 0)
    (hc : IfCore ctx rv sf sv s) (hh : sf.head = .ptr hb ho)
    (htc : TypedCell ctx.prog.tags s.mem (.ptr hb ho) (.structTy "gz_header_s"))
    (hk : ∀ m', MemMutRange s.mem m' hb (ho.toInt.toNat + fo) (ho.toInt.toNat + fo + 8) →
      Sem.readVal ctx.prog.tags m' hb (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))) bytefPtrTy = some .null →
      k.normal { s with mem := m' }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.arrow (.var "state") "head") fld) (.lit 0))) := by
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
  rw [vcExprR_lit_mk]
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
  have hszP : sizeofTy ctx.prog.tags bytefPtrTy = 8 := sizeofTy_ptr _ _
  have halP : alignofTy ctx.prog.tags bytefPtrTy = 8 := by unfold alignofTy alignofAux; rfl
  have hinF : Mem.inBounds hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (sizeofTy ctx.prog.tags bytefPtrTy) = true := by
    rw [inBounds_iff, hoF, hszP]; omega
  have halF : Mem.isAligned hblk (Int64.ofInt (ho.toInt + ((fo : Nat) : Int)))
      (alignofTy ctx.prog.tags bytefPtrTy) = true := by
    rw [halP]
    unfold Mem.isAligned at hal ⊢
    rw [hoF]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    omega
  obtain ⟨m2, hwr, hrdw, hmut⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (v := .null) hbk hperm hinF halF rfl (by simp [ValScalarTyped, CTy.unqual])
  have htn : (Int64.ofInt (ho.toInt + ((fo : Nat) : Int))).toInt.toNat = ho.toInt.toNat + fo := by
    rw [hoF]; omega
  rw [htn, hszP] at hmut
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hbk⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  have hcast : ∀ K : Val → CTy → Prop, vcCast m bytefPtrTy (Sem.ofIntCast .i32 0) K = K .null bytefPtrTy := by
    intro K; first | rfl | simp [vcCast, vcPureCast?, Sem.castVal, Sem.ofIntCast, CTy.unqual]
  rw [hcast]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [hwr]
  exact hk m2 hmut hrdw

/-- The else arm `if (state->head != Z_NULL) state->head->fld = Z_NULL;`. -/
theorem strElse_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {fld : String} {fo : Nat}
    (hfd : gzHeaderSchema.field? fld = some ⟨fld, fo, bytefPtrTy, 8, 8⟩) (hfo : fo + 8 ≤ 80) (hfa : fo % 8 = 0)
    (hstep : ∀ {m m' : Mem} {hb : BlockId} {ho : Int64} {lo hi : Nat}, IfHeadOk ctx m →
      ctx.head0 = .ptr hb ho → MemMutRange m m' hb lo hi → lo = ho.toInt.toNat + fo →
      hi = ho.toInt.toNat + fo + 8 →
      readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld = some .null → IfHeadOk ctx m')
    (h : HdrState ctx n rv sf sv s) (k' : ContPost)
    (hk : ∀ s', HdrState ctx n rv sf sv s' → k'.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k' s (strElse fld) := by
  have hc := h.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  unfold strElse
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
      (.typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s")))) =
      some sf.head := by
    simpa [Sem.readVal, CTy.unqual] using hc.state_at.rd_head
  rw [h56, hrd0]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  have hho := h.headOk
  rcases hho with ⟨h0 | ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  · rw [h.headC, h0]
    erw [vcBinary_null_zero_ne]
    split
    · unfold vcBranch vcTruthy
      exact ⟨fun h1 => absurd rfl h1, fun _ => hk _ h⟩
    · rename_i hnp; exact absurd (by decide) hnp
  have hho : IfHeadOk ctx m := ⟨Or.inr ⟨⟨htc, hrest⟩, hfix⟩, hhoT⟩
  have htc0 := htc
  obtain ⟨hb, ho, hblk, hptr, hbk, hperm, _, _⟩ := htc0
  rw [hptr] at htc
  have hh : sf.head = .ptr hb ho := h.headC.trans hptr
  have hhb : IfHeadBlk ctx.prog.tags ctx.mIn ctx.head0 hb := Or.inl (by rw [hptr]; rfl)
  rw [hh]
  erw [vcBinary_ptr_zero_ne]
  split
  · unfold vcBranch vcTruthy
    refine ⟨fun _ => ?_, fun h1 => absurd (by decide) h1⟩
    have hfl_f : fieldLayout? ctx.prog.tags (.typedef "gz_header" (.structTy "gz_header_s")) fld =
        some (fo, bytefPtrTy) :=
      (gzHeaderLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "gz_header" (.structTy "gz_header_s")) rfl hfd
    refine vc_head_store_ptr_null hfl_f hfo hfa hc hh htc (fun m' hmut hrdw => ?_)
    have hsome : (m.blocks hb).isSome = true := by rw [hbk]; rfl
    have hnull : readField? ctx.prog.tags m' ctx.head0 "gz_header_s" fld = some .null := by
      rw [hptr, readField?_gz_eq hfd]
      exact hrdw
    have hc' := hc.step_head_mut hmut hhb hsome (fun he => absurd he (hc.frame.headCell_ne_errno htc))
    have hho' := hstep hho hptr hmut rfl rfl hnull
    refine hk _ (hdr_step h hc' rfl h.lo h.hi (IfMsgOk.step_head h.msg hmut hhb) hho'
      (Nat.le_refl _) (Nat.le_refl _) rfl rfl
      (hofr := HdOutFr.of_head hmut hhb (fun blk h => by rw [hbk] at h; cases h; exact hperm)))
  · rename_i hnp; exact absurd (by decide) hnp

end Zlib.Proof.InflateMain
