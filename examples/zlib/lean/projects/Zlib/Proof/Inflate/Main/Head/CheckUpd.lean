import Zlib.Proof.Inflate.Main.Head.CheckMid
import Zlib.Proof.Inflate.Main.Head.NameStore

/-!
# `Zlib.Proof.InflateMainHeadCheckUpd` — `UPDATE_CHECK` of `case CHECK:` (discharges `HdChkUpdVC`)
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy u8ConstPtrTy)

set_option maxRecDepth 200000

theorem hd_vcBinary_ptr_sub_int {cfg tags m b o k2 bv2} {t1 t2 : CTy} {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b o) t1 (.int k2 bv2) t2 K =
      match Sem.applyBinary cfg tags m .sub (.ptr b o) t1 (.int k2 bv2) t2 with
      | some (rv, rt) => K rv rt
      | none => False := by
  unfold vcBinary
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  cases t1.intKind? <;> cases t2.intKind? <;> simp only [hne, Bool.and_false] <;> rfl

theorem hd_readable_sub {m : Mem} {b : BlockId} {off : Int64} {n k n' : Nat}
    (h : Readable m (.ptr b off) n) (hk : k + n' ≤ n) :
    Readable m (.ptr b (Int64.ofInt (off.toInt + k))) n' := by
  obtain ⟨_, _, blk, hp, hb, hin, hby⟩ := h
  cases hp
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hs := blk.sizeLt
  rw [ptrDiffLimit_val] at hs
  have ho : (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k := int64_ofInt_toInt (by omega) (by omega)
  refine ⟨b, _, blk, rfl, hb, inBounds_iff.mpr ⟨by rw [ho]; omega, by rw [ho]; omega⟩, fun i hi => ?_⟩
  have hn : (Int64.ofInt (off.toInt + k)).toInt.toNat + i = off.toInt.toNat + (k + i) := by rw [ho]; omega
  rw [hn]; exact hby (k + i) (by omega)

/-- `put - out` in a mid-CHECK state with `out ≠ 0`: a pointer to the `out` bytes just written. -/
theorem hd_vc_put_sub_out {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hm : HdMid ctx rv o sf sv s) (hpos : 0 < o) (hmv : "put" ∉ mv ∧ "out" ∉ mv)
    (hk : ∀ ob q, Readable s.mem (.ptr ob q) o → K (.ptr ob q) (.ptr (.int .u8)) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.paren (.binary .sub (.var "put") (.var "out"))) K := by
  obtain ⟨hc, hregs, ho⟩ := hm
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc hk ⊢
  subst hregs
  have hob := hc.out_buf
  obtain ⟨hlA, hput, _, hrdO⟩ := hob
  have hle := hc.left_le
  have hout := hc.out_le
  have hlt : rv.left < ctx.availOut0 := by omega
  rcases hput with ⟨hl, _⟩ | ⟨ob, oo, hno, hput⟩
  · omega
  rcases hrdO with h0 | hrdO
  · omega
  rw [hno] at hrdO
  have hlu_put : (mkIfRegs ctx { rv with out := o }).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  have hlu_out : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hlu_put' : (mkIfRegs ctx { rv with out := o }).lookup "put" =
      some (.ptr ob (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int))), .ptr (.int .u8)) := by
    rw [hlu_put, hput]
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk, hlu_put', vcVarCont_some]
  refine ⟨by decide, hmv.1, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, hmv.2, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay]
  rw [hd_vcBinary_ptr_sub_int]
  obtain ⟨_, _, oblk, hp, hbk, hin, hby⟩ := hrdO
  cases hp
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hs := oblk.sizeLt
  rw [ptrDiffLimit_val] at hs
  have hoo : (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int))).toInt =
      oo.toInt + (ctx.availOut0 - rv.left : Nat) := int64_ofInt_toInt (by omega) (by omega)
  have ho32' : o < 2 ^ 32 := by have := hc.out_lt; omega
  have ho32 : (BitVec.ofNat 32 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
  have hpa : Sem.applyBinary zlibPointerConfig ctx.prog.tags m .sub
      (.ptr ob (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int)))) (.ptr (.int .u8))
      (.int .u32 (BitVec.ofNat IntKind.u32.bits o)) (.int .u32) =
      some (.ptr ob (Int64.ofInt (oo.toInt + ((ctx.availOut0 - rv.out : Nat) : Int))), .ptr (.int .u8)) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
    have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat IntKind.u32.bits o)) = some (.u32, (o : Int)) := by
      simp [Sem.valAsInt?, IntKind.signed]
      change ((BitVec.ofNat 32 o).toNat : Int) = o
      rw [ho32]
    rw [hv]
    dsimp only
    rw [hd_evalPtrAdd_u8 (sizeofTy_int _ _) hbk (by have := hoo; omega) (by have := hoo; omega)]
    have : oo.toInt + ((ctx.availOut0 - rv.left : Nat) : Int) + -(o : Int) =
        oo.toInt + ((ctx.availOut0 - rv.out : Nat) : Int) := by omega
    rw [hoo, this]; rfl
  rw [hpa]
  refine hk _ _ ?_
  have hr := hd_readable_sub ⟨ob, oo, oblk, rfl, hbk, hin, hby⟩ (k := ctx.availOut0 - rv.out) (n' := o)
    (by omega)
  exact hr


set_option linter.unusedSimpArgs false in
/-- `crc32(state->check, put - out, out)` in a mid-CHECK state with `out ≠ 0`. -/
theorem hd_vc_crc_out {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hctr : IfHdrContracts ctx contracts) (hm : HdMid ctx rv o sf sv s) (hpos : 0 < o)
    (hk : ∀ (bv : BitVec 64) (t : CTy) (m' : Mem), ROExt s.mem m' → K (.int .u64 bv) t { s with mem := m' } [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.call (.var "crc32") [.arrow (.var "state") "check", .paren (.binary .sub (.var "put") (.var "out")),
        .var "out"]) K := by
  have hm' := hm
  obtain ⟨hc, hregs, ho⟩ := hm
  have ho32 : o < 2 ^ 32 := by have := hc.out_lt; have := hc.out_le; omega
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc hk hm' ⊢
  subst hregs
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hstk0
  have hlu_st : (mkIfRegs ctx { rv with out := o }).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx { rv with out := o }).lookup "crc32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "crc32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "crc32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ crc32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "crc32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem crc32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_crc32 ctx.h.base
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  have hrdck : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) =
      some (.int .u64 sf.check) :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.crc
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  rw [vcExprR_call_mk]
  simp only [vcExprR_var_mk, hlu_cr, vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, CTy.unqual, hluX]
  refine ⟨(by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.decay,
    CTy.unqual, hfl_ck, vcReadHeapPlace, h40, hrdck]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  unfold vcCallArgs
  refine hd_vc_put_sub_out hm' hpos ⟨by simp, by simp⟩ (fun ob q hrd => ?_)
  unfold vcCallArgs
  simp only [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco : Sem.coerceCallArgs m
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] false
      [(.int .u64 sf.check, .int .u64), (.ptr ob q, .ptr (.int .u8)),
       (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32)] =
      some [.int .u64 sf.check, .ptr ob q, .int .u32 (BitVec.ofNat 32 o)] := by
    have e1 : (Val.int .u64 (BitVec.ofNat IntKind.u64.bits sf.check.toNat)) = Val.int .u64 sf.check :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sf.check.isLt)))
    have e2 : Val.int .u32 (BitVec.ofNat IntKind.u32.bits (BitVec.ofNat 32 o).toNat) =
        Val.int .u32 (BitVec.ofNat 32 o) :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
        (Nat.mod_eq_of_lt (BitVec.ofNat 32 o).isLt)))
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
    first | exact ⟨e1, e2⟩ | exact e1 | rfl
  rw [hpX, hvX]
  erw [hco]
  dsimp only
  have hnn : (BitVec.ofNat 32 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) (crc32Pre_of_baseInv ctx.h.base hc.frame.libOk.2.2 (Or.inr ⟨_, _, rfl⟩) (Or.inr (Or.inr (by rw [hnn]; exact hrd)))), ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  exact hk _ _ _ hro7

set_option linter.unusedSimpArgs false in
/-- `adler32(state->check, put - out, out)` in a mid-CHECK state with `out ≠ 0`. -/
theorem hd_vc_adler_out {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hctr : IfHdrContracts ctx contracts) (hm : HdMid ctx rv o sf sv s) (hpos : 0 < o)
    (hk : ∀ (bv : BitVec 64) (t : CTy) (m' : Mem), ROExt s.mem m' → K (.int .u64 bv) t { s with mem := m' } [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.call (.var "adler32") [.arrow (.var "state") "check", .paren (.binary .sub (.var "put") (.var "out")),
        .var "out"]) K := by
  have hm' := hm
  obtain ⟨hc, hregs, ho⟩ := hm
  have ho32 : o < 2 ^ 32 := by have := hc.out_lt; have := hc.out_le; omega
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc hk hm' ⊢
  subst hregs
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hstk0
  have hlu_st : (mkIfRegs ctx { rv with out := o }).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  have hlu_cr : (mkIfRegs ctx { rv with out := o }).lookup "adler32" = none := rfl
  have hstk_cr : ctx.stkEnv.lookup "adler32" = none := rfl
  have hbe_cr : ctx.baseEnv.lookup "adler32" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ adler32_not_global)
  have hen_cr : Sem.enumConst? ctx.prog.tags "adler32" = none := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_none_of_not_mem adler32_not_enum
  have hpr_cr := Zlib.Proof.prog_fnProtos_adler32 ctx.h.base
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  have hrdck : Sem.readVal ctx.prog.tags m ctx.iw.stBid (Int64.ofNat 40) (.int .u64) =
      some (.int .u64 sf.check) :=
    hc.state_at _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  obtain ⟨cX, hluX, hsX, hrX, hpX, hvX, hpreX, hpostX⟩ := hctr.adler
  have hos0X : os = ctx.osIn := hc.frame.os_eq
  rw [vcExprR_call_mk]
  simp only [vcExprR_var_mk, hlu_cr, vcVarCont_none, hstk_cr, hbe_cr, hen_cr, hpr_cr, CTy.unqual, hluX]
  refine ⟨(by rw [hsX]; rfl), (by rw [hrX]; rfl), (by rw [hpX]; rfl), (by rw [hvX]; rfl), ?_⟩
  unfold vcCallArgs
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some, infStatePtrTy, CTy.decay,
    CTy.unqual, hfl_ck, vcReadHeapPlace, h40, hrdck]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, ⟨stblk, hstb⟩,
    fun _ h => absurd h List.not_mem_nil, ?_⟩
  unfold vcCallArgs
  refine hd_vc_put_sub_out hm' hpos ⟨by simp, by simp⟩ (fun ob q hrd => ?_)
  unfold vcCallArgs
  simp only [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
  have hco : Sem.coerceCallArgs m
      [.typedef "uLong" (.int .u64), .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       .typedef "uInt" (.int .u32)] false
      [(.int .u64 sf.check, .int .u64), (.ptr ob q, .ptr (.int .u8)),
       (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32)] =
      some [.int .u64 sf.check, .ptr ob q, .int .u32 (BitVec.ofNat 32 o)] := by
    have e1 : (Val.int .u64 (BitVec.ofNat IntKind.u64.bits sf.check.toNat)) = Val.int .u64 sf.check :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sf.check.isLt)))
    have e2 : Val.int .u32 (BitVec.ofNat IntKind.u32.bits (BitVec.ofNat 32 o).toNat) =
        Val.int .u32 (BitVec.ofNat 32 o) :=
      congrArg _ (BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat _ _).trans
        (Nat.mod_eq_of_lt (BitVec.ofNat 32 o).isLt)))
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed]
    first | exact ⟨e1, e2⟩ | exact e1 | rfl
  rw [hpX, hvX]
  erw [hco]
  dsimp only
  have hnn : (BitVec.ofNat 32 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨hpreX _ _ _ (fun hs => by rw [hos0X]; exact hctr.bud hs) ⟨sf.check, .ptr ob q, BitVec.ofNat 32 o, rfl, Or.inr ⟨_, _, rfl⟩, fun _ => readable_mono hrd hpos, fun _ => Or.inr (Or.inr (by rw [hnn]; exact hrd))⟩, ?_⟩
  intro rv_cr m7 os7 hpoX
  rw [hpostX] at hpoX
  obtain ⟨rfl, hro7, bv_cr, rfl⟩ := hpoX
  exact hk _ _ _ hro7

def hdUpdCall (f : String) : CExpr :=
  .call (.var f) [.arrow (.var "state") "check", .paren (.binary .sub (.var "put") (.var "out")), .var "out"]

def hdUpdE : CExpr := .paren (.cond (.arrow (.var "state") "flags") (hdUpdCall "crc32") (hdUpdCall "adler32"))

def hdUpdC : CExpr := .logAnd (.paren (.binary .bitAnd (.arrow (.var "state") "wrap") (.lit 4))) (.var "out")

theorem hd_chkUpd_eq : hdChkUpd = .ifStmt hdUpdC
    (.expr (.assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check") hdUpdE))) none :=
  rfl

set_option linter.unusedSimpArgs false in
/-- `strm->adler = state->check = e;` in a mid-CHECK state, for an `e` that may call out
(read-only memory extension). -/
theorem hd_vc_check_adler_mid {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {o : Nat} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} (hm : HdMid ctx rv o sf sv s)
    (he : ∀ K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ (bv : BitVec 64) (t : CTy) (m' : Mem), ROExt s.mem m' → K (.int .u64 bv) t { s with mem := m' } [] []) →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s' (bv : BitVec 64), HdMid ctx rv o { sf with check := bv } sv s' → SetFr ctx s s' →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "strm") "adler") (.assign .eq (.arrow (.var "state") "check") e))) := by
  obtain ⟨hc, hregs, ho⟩ := hm
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc he hk ⊢
  subst hregs
  have hlu_st : (mkIfRegs ctx { rv with out := o }).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_strm : (mkIfRegs ctx { rv with out := o }).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  have hfl_ad' : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "adler" =
      some (96, .typedef "uLong" (.int .u64)) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "adler" = some _)
  have hfl_ck : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "check" =
      some (40, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "check" = some _)
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  simp only [vcExprL_arrow_mk, vcExprR_var_mk, hlu_strm, hlu_st, vcVarCont_some,
    vcExprR_assign_arrow_mk, infStatePtrTy, strmParamTy, CTy.decay, CTy.unqual,
    hfl_ad', hfl_ck, isAggTy, Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine he _ (fun bv_ad t m' hro => ?_)
  have hc7 := hc.step_roExt hro
  dsimp only at hc7
  unfold vcAssignPlaceFinish
  obtain ⟨stblk, hstb, _⟩ := hc7.base.st_meta
  refine ⟨⟨stblk, hstb⟩, fun _ h => absurd h List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine cast (Zlib.Proof.Infback.vcCast_u64_id (m := m') bv_ad).symm ?_
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h40 : Int64.ofInt ((0 : Int64).toInt + ((40 : Nat) : Int)) = Int64.ofNat 40 := rfl
  rw [h40]
  have hsz8 : sizeofTy ctx.prog.tags (.int .u64) = 8 := sizeofTy_int _ _
  have hal8 : alignofTy ctx.prog.tags (.int .u64) = 8 := alignofTy_int _ _
  obtain ⟨m8, hwr, hrd8, hmut8⟩ := writeVal_st_scalar (m := m') hc7.base.st_meta 40 (.int .u64)
    (.int .u64 bv_ad) (by rw [hsz8]; decide) (by rw [hal8]; exact Nat.dvd_refl 8) (by rw [hal8]) rfl ⟨_, rfl⟩
  rw [hsz8] at hmut8
  change Sem.writeVal m' ctx.iw.stBid (Int64.ofNat 40) (.int .u64) (.int .u64 bv_ad) = some m8 at hwr
  rw [hwr]
  try dsimp only
  have hsa8 : IfStateAt ctx m8 { sf with check := bv_ad } :=
    IfStateAt.write1 (sf' := { sf with check := bv_ad }) (off := 40) (sz := 8)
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
  obtain ⟨sblk, hsb, hsp, h0, hsize, hal1⟩ := hc8.strm_bounds
  refine ⟨⟨sblk, hsb⟩, fun p hp => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact Or.inl (fun h => ctx.sb_ne_st h.symm)
  try dsimp only [Sem.assignOpToBin?]
  unfold vcCast
  rw [vcPureCast_uLong_self bv_ad]
  dsimp only
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  have hszl := sblk.sizeLt
  rw [ptrDiffLimit_val] at hszl
  have ho' : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt = ctx.soff.toInt + 96 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hszU : sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have halU : alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have hin : Mem.inBounds sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [inBounds_iff, ho', hszU]; omega
  have halg : Mem.isAligned sblk (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.typedef "uLong" (.int .u64))) = true := by
    rw [halU]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho']
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m9, hwr9, hrd9, hmut9⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))) (ty := .typedef "uLong" (.int .u64))
      (v := .int .u64 bv_ad) hsb hsp hin halg rfl (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  have htn : (Int64.ofInt (ctx.soff.toInt + ((96 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 96 := by rw [ho']; omega
  rw [htn, hszU] at hmut9
  have hc9 := hc8.step_sb_mut hmut9 (by omega) (by omega) (Or.inr (by omega))
  rw [hwr9]
  obtain ⟨sblk0, hsb0, _⟩ := hc.strm_bounds
  refine hk _ bv_ad ⟨hc9, rfl, ho⟩ ⟨fun b hs hne_st hne_sb _ => ?_, ?_, ?_⟩
  · dsimp only
    rw [hmut9.2.1 b hne_sb, hmut8.2.1 b hne_st]
    rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
    exact hro.2.1 b (mem_lt_nextBlock hb)
  · dsimp only
    have hsb8 : m8.blocks ctx.sb = m'.blocks ctx.sb := hmut8.2.1 _ ctx.sb_ne_st
    have hsb7 : m'.blocks ctx.sb = m.blocks ctx.sb := hro.2.1 _ (mem_lt_nextBlock hsb0)
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    rw [ctx.strm_field_pres (fld := "msg") (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩)
      hsb8' h08 hsz8' hmut9 (by rw [sizeofTy_ptr]; decide) (by rw [sizeofTy_ptr]; dsimp only; omega)]
    show readField? ctx.prog.tags m8 (.ptr ctx.sb ctx.soff) _ _ = readField? ctx.prog.tags m (.ptr ctx.sb ctx.soff) _ _
    rw [readField?_congr_block _ hsb8, readField?_congr_block _ hsb7]
  · intro ht
    obtain ⟨sb8, hsb8', _, h08, hsz8', _⟩ := hc8.strm_bounds
    have had : ∃ a, readNatField? ctx.prog.tags m9 ctx.strm "z_stream_s" "adler" = some a := by
      unfold readNatField?
      rw [readField?_strm_eq (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)]
      erw [hrd9]
      exact ⟨_, rfl⟩
    exact ((ht.of_roExt hro (by rw [hsb0]; rfl)).of_sb_eq (hmut8.2.1 _ ctx.sb_ne_st)).of_adler hmut9
      (by omega) (by omega) ⟨sb8, hsb8', h08, hsz8'⟩ had

set_option linter.unusedSimpArgs false in
/-- `HdChkUpdVC` holds. -/
theorem hd_chkUpd_holds {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    (hctr : IfHdrContracts ctx contracts) : HdChkUpdVC ctx strict contracts := by
  intro rv o sf sv s k' hm hk
  have hm' := hm
  obtain ⟨hc, hregs, ho⟩ := hm
  have ho32 : o < 2 ^ 32 := by have := hc.out_lt; have := hc.out_le; omega
  have hnorm : k'.normal s := hk s sf.check hm' (SetFr.refl _ _)
  rw [hd_chkUpd_eq]
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hc
  subst hregs
  have hlu_st : (mkIfRegs ctx { rv with out := o }).lookup "state" = some (.ptr ctx.iw.stBid 0, infStatePtrTy) := rfl
  have hlu_out : (mkIfRegs ctx { rv with out := o }).lookup "out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits o), .int .u32) := rfl
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have hfl_fl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "flags" = some (28, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "flags" = some _)
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have h28 : Int64.ofInt ((0 : Int64).toInt + (28 : Nat)) = Int64.ofNat 28 := rfl
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  have hrdP : ∀ {s : SymState} {mv : List String} {b : BlockId} {off : Int64} {ty : CTy} {v : Val}
      {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop},
      isNonAggRvalTy ty = true → (∀ a n, ty.unqual ≠ .array a n) → (∃ blk, s.mem.blocks b = some blk) →
      Sem.readVal ctx.prog.tags s.mem b off ty = some v → K v ty.decay s mv [] →
      vcReadHeapPlace ctx.prog s mv [] b off ty K := by
    intro s mv b off ty v K hna hua hblk hrd hK
    unfold vcReadHeapPlace
    split
    · rename_i a n h; exact absurd h (hua a n)
    · exact ⟨hna, hblk, fun _ h => absurd h List.not_mem_nil, by rw [hrd]; exact hK⟩
  have hua : ∀ (k : IntKind) a n, (CTy.int k).unqual ≠ .array a n := fun _ _ _ h => by cases h
  rw [vcStmtGen_ifStmt_none_mk]
  unfold hdUpdC
  rw [vcExprR_logAnd_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st,
    vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_wr]
  try dsimp only
  rw [h16]
  refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hc.state_at.rd_wrap ?_
  rw [vcExprR_lit_mk]
  try dsimp only [CTy.decay, Sem.ofIntCast]
  erw [hd_vcBinary_bitAnd_i32]
  refine ⟨trivial, hd_vcBranch_both ?_ (vcBranch_i32_zero hnorm)⟩
  rw [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  refine hd_vcBranch_u32 ho32 (fun hne => vcBranch_i32_one ?_) (fun _ => vcBranch_i32_zero hnorm)
  have hpos : 0 < o := Nat.pos_of_ne_zero hne
  refine hd_vc_check_adler_mid hm' (fun K hK => ?_) hk
  unfold hdUpdE
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  try dsimp only [CTy.decay, CTy.unqual, infStatePtrTy]
  rw [hfl_fl]
  try dsimp only
  rw [h28]
  refine hrdP rfl (hua _) ⟨stblk, hstb⟩ hc.state_at.rd_flags (hd_vcBranch_both ?_ ?_)
  · exact hd_vc_crc_out hctr hm' hpos (fun bv t m' hro => hK bv t m' hro)
  · exact hd_vc_adler_out hctr hm' hpos (fun bv t m' hro => hK bv t m' hro)

end Zlib.Proof.InflateMain
