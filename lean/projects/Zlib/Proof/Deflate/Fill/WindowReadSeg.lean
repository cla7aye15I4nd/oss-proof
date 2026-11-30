import Zlib.Proof.Deflate.Fill.WindowSlideSeg

/-!
# `fill_window` loop-body statements 3–5 (`Zlib.Proof.DeflateFillWindowReadSeg`)

`if (s->strm->avail_in == 0) break;`, `n = read_buf(s->strm, s->window + s->strstart + s->lookahead, more);`
and `s->lookahead += n;`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

local macro "fw_reg_simp" : tactic => `(tactic| (
  simp only [RegEnv.lookup_cons, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "fw_reg_read" : tactic => `(tactic| (
  unfold vcExprR
  fw_reg_simp
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩))

def fwS3 : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (_ :: _ :: _ :: s :: _)) _, _] => (annotateCStmtAux {} 0 0 s).1
  | _ => .nop

def fwS4 : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (_ :: _ :: _ :: _ :: s :: _)) _, _] => (annotateCStmtAux {} 0 0 s).1
  | _ => .nop

def fwS5 : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (_ :: _ :: _ :: _ :: _ :: s :: _)) _, _] => (annotateCStmtAux {} 0 0 s).1
  | _ => .nop

/-- Read `s->strm->fld` through the `internal_state` and `z_stream` struct views. -/
theorem fw_vcExprR_strm_fld {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m mI : Mem} {os osI : OSState}
    {stBid sb : BlockId} {soff : Int64} {vals valsS : FieldVals} {wS : List String}
    {fld : String} {fd : FieldDesc} {v : Val}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hreg : r.lookup "s" = some (.ptr stBid 0, .ptr defStateCTy))
    (shb : SymHeap1B prog.tags mI osI m os stBid 0 internalStateSchema vals wS)
    (hv_strm : vals "strm" = some (.ptr sb soff))
    (hsS : StructAt prog.tags m sb soff zStreamSchema true valsS)
    (hf : zStreamSchema.field? fld = some fd) (hnonAgg : isNonAggRvalTy fd.ty = true)
    (hvS : valsS fld = some v)
    (hk : K v fd.ty.decay { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] []
      (.arrow (.arrow (.var "s") "strm") fld) K := by
  rw [vcExprR_arrow_mk]
  refine vcExprR_arrow_var_structAt (s := { regs := r, stack := stk, mem := m, os := os }) (x := "s") (pty := .ptr defStateCTy) (sty := defStateCTy) (fld := "strm")
    (schema := internalStateSchema) (mv := []) (mh := [])
    hreg (by decide) (by decide) rfl rfl shb.sh.sAt
    (by deflate_schema_field_tac) (by decide) (by intro _ hp; cases hp) hv_strm ?_
  dsimp only [CTy.decay, CTy.unqual]
  rw [hsS.layoutOK.fieldLayout?_some (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl hf]
  exact hsS.vc_read_match hf hnonAgg (by intro _ hp; cases hp) hvS hk

theorem fw_val_u32_0 :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
  decide

theorem fw_add_bv32 {a : Nat} (b : BitVec 32) (ha : a < 2 ^ 32) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) +
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 b) = BitVec.ofNat IntKind.u32.bits (a + b.toNat) := by
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) + BitVec.ofInt 32 (b.toNat : Int) = BitVec.ofNat 32 (a + b.toNat)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fw_ofNat_toNat32 (bv : BitVec 32) : BitVec.ofNat IntKind.u32.bits bv.toNat = bv := by
  show BitVec.ofNat 32 bv.toNat = bv
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fw_read_vc {prog : Prog} {gEnv : Env} {m0 mI m : Mem} {os0 osI os : OSState}
    {contracts : ContractEnv} {dw : DeflateWitness} {vws vn : Val} {sb : BlockId} {soff : Int64}
    {vals valsS : FieldVals} {wS : List String} {strstart look more availIn : Nat}
    {wblk : Block} {K : ContPost} {r1 : AnnStmt} {rest : List AnnStmt}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_rb : contracts "read_buf" = some (readBufSpec h userExt).spec.toCallContract)
    (shb : SymHeap1B prog.tags mI osI m os dw.stBid 0 internalStateSchema vals wS)
    (hsS : StructAt prog.tags m sb soff zStreamSchema true valsS)
    (hv_strm : vals "strm" = some (.ptr sb soff))
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hvS_ai : valsS "avail_in" = some (.int .u32 (BitVec.ofNat 32 availIn)))
    (hai32 : availIn < 2 ^ 32) (hfit : strstart + look ≤ 65536) (_hmore32 : more < 2 ^ 32)
    (hwb : m.blocks dw.winBid = some wblk) (hwsz : strstart + look ≤ wblk.size)
    (hk_brk : availIn = 0 →
      K.onBreak (SymState.mk (fwRegs vws (.int .u32 (BitVec.ofNat 32 more)) vn dw.stBid) [] m os))
    (hk_rd : availIn ≠ 0 →
      ReadBufPre' prog gEnv m0 os0 m os
        [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          .int .u32 (BitVec.ofNat 32 more)] ∧
      ∀ m' os' (r : BitVec 32),
        FrozenReadBufPost' prog gEnv m0 os0 m os
          [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
            .int .u32 (BitVec.ofNat 32 more)] (.int .u32 r) m' os' →
        m'.blocks dw.stBid = m.blocks dw.stBid ∧
        ∀ mL, SymHeap1B prog.tags m' os' mL os' dw.stBid 0 internalStateSchema
            (vals.set "lookahead" (.int .u32 (BitVec.ofNat 32 (look + r.toNat)))) ["lookahead"] →
          vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
            (SymState.mk (fwRegs vws (.int .u32 (BitVec.ofNat 32 more)) (.int .u32 r) dw.stBid) [] mL os')
            (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
      (SymState.mk (fwRegs vws (.int .u32 (BitVec.ofNat 32 more)) vn dw.stBid) [] m os)
      (fwS3 :: fwS4 :: fwS5 :: r1 :: rest) := by
  dsimp only [fwS3, fwS4, fwS5, deflateTU_fn_fill_window, annotateCStmtAux, annotateCStmtListAux, fwRegs]
  have hss32 : strstart < 2 ^ 32 := by omega
  have hlk32 : look < 2 ^ 32 := by omega
  -- `if (s->strm->avail_in == 0) break;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine fw_vcExprR_strm_fld (by reg_lookup_tac) shb hv_strm hsS (by deflate_schema_field_tac) (by decide) hvS_ai ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, fw_ua_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [fw_valIntNum_u32 hai32, fw_val_u32_0]
  refine fw_branch_ite (fun heq => ?_) (fun hne => ?_)
  · have h0 : availIn = 0 := by simp [Sem.cmpOrd] at heq; omega
    rw [vcStmtGen_breakStmt_mk]
    exact hk_brk h0
  have hne0 : availIn ≠ 0 := by simp [Sem.cmpOrd] at hne; omega
  obtain ⟨hpre_rb, hpost_rb⟩ := hk_rd hne0
  -- `n = read_buf(...)`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  fw_reg_simp
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by not_mem_str_list_tac) (by not_mem_str_list_tac)
    h.prog_fnProtos_read_buf ?_
  dsimp only [CTy.unqual, fnDefSig, deflateTU_fn_read_buf, List.map]
  rw [hctr_rb]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  shb_read_fld shb
  unfold vcCallArgs
  rw [vcExprR_binary_mk, vcExprR_binary_mk]
  shb_read_fld shb
  shb_read_fld shb
  have hadd1 := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
    (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := strstart)
    hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
  have hss_nat : (BitVec.ofNat 32 strstart).toNat = strstart := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32]
  have hlk_nat : (BitVec.ofNat 32 look).toNat = look := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlk32]
  have hoff1 : Int64.ofInt (Int64.toInt 0 + ((strstart : Nat) : Int)) = Int64.ofInt ((strstart : Nat) : Int) := by
    rw [show Int64.toInt 0 = 0 from rfl, Int.zero_add]
  have hoff1_toInt : (Int64.ofInt ((strstart : Nat) : Int)).toInt = ((strstart : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hadd2 := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags)
    (off := Int64.ofInt ((strstart : Nat) : Int))
    (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := look)
    hwb (by rw [hoff1_toInt]; omega) (by rw [hoff1_toInt, Int.toNat_natCast]; omega) rfl
  rw [hoff1_toInt, show ((strstart : Nat) : Int) + ((look : Nat) : Int) = ((strstart + look : Nat) : Int) by omega]
    at hadd2
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, CTy.decay, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    Option.map]
  erw [hss_nat]
  rw [hadd1]
  dsimp only
  rw [hoff1]
  shb_read_fld shb
  simp only [CTy.isPtr, CTy.unqual, CTy.decay, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    Option.map]
  erw [hlk_nat]
  rw [hadd2]
  dsimp only
  unfold vcCallArgs
  fw_reg_read
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append]
  have hco3 : Sem.coerceCallArgs m (readBufSpec h userExt).spec.paramTys (readBufSpec h userExt).spec.variadic
      [(Val.ptr sb soff, CTy.ptr (CTy.typedef "z_stream" (CTy.structTy "z_stream_s"))),
        (Val.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
          CTy.ptr (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8)))),
        (Val.int IntKind.u32 (BitVec.ofNat 32 more), CTy.int IntKind.u32)] =
      some [.ptr sb soff, .ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)),
        .int .u32 (BitVec.ofNat 32 more)] := by
    rw [(readBufSpec h userExt).paramTys_eq, (readBufSpec h userExt).variadic_eq]
    simp [deflateTU_fn_read_buf, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed, valIntNum]
    exact congrArg _ (fw_ofNat_toNat32 _)
  rw [hco3]; dsimp only
  rw [(readBufSpec h userExt).pre_eq, (readBufSpec h userExt).post_eq]
  refine ⟨hpre_rb, fun rv m' os' hpo => ?_⟩
  obtain ⟨r, hret⟩ : ∃ r : BitVec 32, rv = .int .u32 r := by
    rcases hpo with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _, _, _, _, _, _, _, hret, _⟩, _⟩
    exact ⟨r, hret⟩
  subst hret
  obtain ⟨hst_keep, hcont⟩ := hpost_rb m' os' r hpo
  refine ⟨by simp, trivial, ?_⟩
  try fw_reg_simp
  refine ⟨trivial, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (vcPureCast_u32_self _) ?_
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  try fw_reg_simp
  -- `s->lookahead += n;`
  have shb' : SymHeap1B prog.tags m' os' m' os' dw.stBid 0 internalStateSchema vals [] :=
    SymHeap1B.init (shb.sh.sAt.of_blocks_eq hst_keep)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb'
  fw_reg_read
  apply SymHeap1B.vc_assign_compound shb' "lookahead"
    (haddr := by first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_bv32 _ hlk32]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  refine ⟨⟨_, rfl⟩, fun mL shbL => ?_⟩
  exact hcont mL shbL

end Zlib.Proof
