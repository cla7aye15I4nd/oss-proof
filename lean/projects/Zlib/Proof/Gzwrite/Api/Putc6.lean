import Zlib.Proof.Gzwrite.Api.Putc5
import Zlib.Proof.Gzwrite.Wr.SmallB
import Zlib.Proof.Gzwrite.Wr.SmallP
import Zlib.Proof.Gzwrite.Wr.Room
import Zlib.Proof.Gzread.Look.VC.VC20

/-! # `gzputc`, the `size` block, part 1 (`Zlib.Proof.GzwriteApiPutc6`)

`if (state->size) { if (strm->avail_in == 0) strm->next_in = state->in;
have = (unsigned)((strm->next_in + strm->avail_in) - state->in); if (have < state->size && state->x.pos < GZ_OFF_MAX)
{…} }`: `GzwaPutcFastHyp` from the narrowed obligation `GzwaPutcStoreHyp` (the three stores and `return c & 0xff`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_vcBinary_u32_lt {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .i32 (if decide (a < b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have ham : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hbm : ((b : Int) % (4294967296 : Int)).toNat = b := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) <
        ((b : Int) % (4294967296 : Int)).toNat) then 1 else 0)) (.int .i32) ↔ _
  rw [ham, hbm]; by_cases h : a < b <;> simp [h]

theorem gzwa_putc_have {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {k'' : ContPost}
    {gz : BlockId} {c : BitVec 32} {bid : BlockId} {mX : Mem} {os4 : OSState} {gw4 : GzWitness}
    {mA : Mem} {os : OSState} {gw : GzWitness} {ib : BlockId} {inBlk : Block} {sz o a : Nat}
    (F' : FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw mX os4 gw4) (hbid : gw4.gzBid = gz)
    (hb : mX.blocks ib = some inBlk) (h2sz : 2 * sz ≤ inBlk.size)
    (hsz : readNatField? prog.tags mX (.ptr gz 0) "gz_state" "size" = some sz)
    (hin : readField? prog.tags mX (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hav : readNatField? prog.tags mX (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (hni : readField? prog.tags mX (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hoa : o + a ≤ sz) {t : AnnStmt}
    (HT : ∀ xPos, o + a < sz → xPos < 2 ^ 63 - 1 →
      readIntField? prog.tags mX (.ptr gz 0) "gzFile_s" "pos" = some xPos →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k''
        { regs := gzwaPutcRegsH gz c (.int .u32 (BitVec.ofNat 32 (o + a))), stack := [("buf", bid, gzwaPutcBufTy)],
          mem := mX, os := os4 } t)
    (HF : ∀ hv, ContPost.normal k'' (SymState.mk (gzwaPutcRegsH gz c hv) [("buf", bid, gzwaPutcBufTy)] mX os4)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k''
      { regs := gzwaPutcRegs gz c, stack := [("buf", bid, gzwaPutcBufTy)], mem := mX, os := os4 }
      [.expr (.assign .eq (.var "have") (.cast (.int .u32) (.paren (.binary .sub
          (.paren (.binary .add ((CExpr.var "strm").arrow "next_in") ((CExpr.var "strm").arrow "avail_in")))
          ((CExpr.var "state").arrow "in"))))),
        .ifStmt (.logAnd (.binary .lt (.var "have") ((CExpr.var "state").arrow "size"))
          (.binary .lt (((CExpr.var "state").arrow "x").member "pos")
            (.paren (.binary .add (.binary .mul (.paren (.binary .sub (.paren (.binary .shl
              (.cast (.typedef "z_off64_t" (.int .i64)) (.lit 1)) (.paren (.binary .sub (.binary .mul
              (.paren (.sizeOfTy (.typedef "z_off64_t" (.int .i64)))) (.lit 8 .i32 .none .dec (some "CHAR_BIT")))
              (.lit 2))))) (.lit 1))) (.lit 2)) (.lit 1)))))
          t none] := by
  have hpre := gzww_pre_of_post F'.1
  obtain ⟨_, hinv, hmode, _, _, _⟩ := hpre
  obtain ⟨_, hgzb, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, _, xHave, xPos,
    f1, _, _, _, _, _, _, _, _, _, _, f12, f13, _, _, _, _, _, _, _, _, _, hxpos, _⟩ := id hinv
  rw [hbid] at hgzb hpath_f f1 f13 hmode
  have hm : mode = 31153 := by rw [hmode] at f1; cases f1; rfl
  have hx0 : 0 ≤ xPos := hxpos hm
  have hok_g := gzStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  have hsat := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin)
  have hav_lt := readNatField?_u32_lt hok_s rfl (by gz_schema_field_tac) rfl hav
  have hsz_lt := readNatField?_u32_lt hok_g rfl (by gz_schema_field_tac) rfl hsz
  have hav_nat : (BitVec.ofNat IntKind.u32.bits a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hav_lt
  have hel : max 1 (sizeofTy prog.tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_) = 1 := by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .u8)) = 1; rw [sizeofTy_int]; rfl
  have hrfA : readField? prog.tags mX (.ptr gz 136) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) := by
    cases hrf : readField? prog.tags mX (.ptr gz 136) "z_stream_s" "avail_in" with
    | none => unfold readNatField? at hav; rw [hrf] at hav; cases hav
    | some v =>
      have := (readVal_u32_of_readNatField?_schema hok_s rfl (by gz_schema_field_tac) rfl hav).2
      rw [readVal_of_readField?_schema hok_s rfl (by gz_schema_field_tac) hrf] at this; rw [this]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk,
    vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (stTag := "z_stream_s")
    (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
    (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _) (by decide) hni ?_
  refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (stTag := "z_stream_s")
    (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by decide) hrfA ?_
  dsimp only [CTy.decay]
  refine vcBinary_ptr_add_byte_u32 rfl hel hb (by simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]; omega) ?_
  gz_read h, hsat, "in"
  rw [show (Val.ptr ib 0) = Val.ptr ib (Int64.ofNat 0) from rfl]
  refine vcBinary_ptr_sub_byte hel hb (by simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]; omega) (by omega) ?_
  refine gzww_vcCast_i64_u32 rfl ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, gzww_vcCast_u32_u32 rfl ⟨vst_int _, gzww_vcBindVal_u32 fun hv hhv => ?_⟩⟩
  have hhvN : hv.toNat = o + a := by
    rw [hhv]
    simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hav_lt]
    have e1 : (BitVec.ofInt 64 (((o + a : Nat) : Int) - ((0 : Nat) : Int))).toInt = ((o + a : Nat) : Int) := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [e1, BitVec.toNat_ofInt]; omega
  have hvE : hv = BitVec.ofNat 32 (o + a) := BitVec.eq_of_toNat_eq (by
    rw [hhvN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  subst hvE
  dsimp only [RegEnv.set, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, Bool.false_eq_true]
  have hsat2 := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsz).2
  have hok_x := gzFileLayoutOK_of_init h
  have hsx : StructAt prog.tags mX gz 0 gzFileSchema true
      (FieldVals.empty.set "pos" (.int .i64 (BitVec.ofInt 64 xPos))) :=
    (by simpa using gzState_x_member (gzState_to_structAt_empty h hgzb hpath_f) hok_x :
      StructAt prog.tags mX gz 0 gzFileSchema true FieldVals.empty).withField
      (by gz_schema_field_tac) (readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13).2.2
  obtain ⟨hxp_lo, hxp_hi, -⟩ := readVal_i64_of_readIntField?_schema hok_x rfl (by gz_schema_field_tac) rfl f13
  have hpi : (BitVec.ofInt 64 xPos).toInt = xPos := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmax_i : (BitVec.ofInt 64 (2 ^ 63 - 1)).toInt = 2 ^ 63 - 1 := by decide
  rw [vcStmtListGen_singleton_mk]
  refine vcStmt_if_logAnd_none (P := decide (o + a < sz)) (Q := decide (xPos < 2 ^ 63 - 1)) ?_ (fun _ => ?_)
    (fun hP hQ => ?_) (fun _ => ?_)
  · rw [vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    gz_read h, hsat2, "size"
    refine (gzwa_vcBinary_u32_lt (a := o + a) (b := sz) (by omega) hsz_lt).mpr ⟨rfl, rfl⟩
  · rw [vcExprR_binary_mk]
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "pos" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_gz_off_max ?_
    refine vcBinary_i64_cmp (Or.inr (Or.inr (Or.inl rfl))) rfl rfl ?_
    refine ⟨?_, rfl⟩
    rw [hpi, hmax_i]
    simp [Sem.cmpOrd]
  · exact HT xPos (by simpa using hP) (by simpa using hQ) f13
  · exact HF _

/-- The fast-path block `{ state->in[have] = (unsigned char)c; strm->avail_in++; state->x.pos++; return c & 0xff; }`. -/
abbrev gzwaPutcFastBlk : AnnStmt :=
  .block [.expr (.assign .eq (((CExpr.var "state").arrow "in").index (.var "have")) (.cast (.int .u8) (.var "c"))),
    .expr (.incDec .postInc ((CExpr.var "strm").arrow "avail_in")),
    .expr (.incDec .postInc (((CExpr.var "state").arrow "x").member "pos")),
    .returnStmt (some (.binary .bitAnd (.var "c") (.lit 255 .i32 .none .hex)))]

/-- Narrowed obligation: the fast-path block from a write step with `have = o + a < size` and
`x.pos < GZ_OFF_MAX`. -/
def GzwaPutcStoreHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (c : BitVec 32) (k : ContPost) (bid : BlockId) (mA : Mem)
    (mX : Mem) (os4 : OSState) (gw4 : GzWitness) (k' : ContPost) (ib : BlockId) (inBlk : Block) (sz o a : Nat)
    (xPos : Int),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraI32 m os [.ptr gw.gzBid 0, .int .i32 c] →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzputc (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 c]).onReturn →
    StackSlotExt [bid] m mA → GzStateInv prog.tags gEnv mA gw →
    (∃ blk, mA.blocks bid = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧ 1 ≤ blk.size) →
    FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw mX os4 gw4 →
    gw4.in? = some ib → mX.blocks ib = some inBlk → 2 * sz ≤ inBlk.size →
    readNatField? prog.tags mX (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
    readField? prog.tags mX (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
    readNatField? prog.tags mX (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    readField? prog.tags mX (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
    o + a < sz → xPos < 2 ^ 63 - 1 →
    readIntField? prog.tags mX (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
    readIntField? prog.tags mX (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k'.onReturn = k.onReturn →
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k'
      { regs := gzwaPutcRegsH gw.gzBid c (.int .u32 (BitVec.ofNat 32 (o + a))), stack := [("buf", bid, gzwaPutcBufTy)],
        mem := mX, os := os4 } gzwaPutcFastBlk

private theorem gzwa_sARF {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {reqRW : Bool} {vals : FieldVals}
    {st fld : String} {fd : FieldDesc} {v : Val}
    (hs : StructAt tags m b off schema reqRW vals)
    (hty : schema.ty = .structTy st)
    (hf : schema.field? fld = some fd) (hv : vals fld = some v) :
    readField? tags m (.ptr b off) st fld = some v := by
  unfold readField?
  rw [hs.layoutOK.fieldLayout?_some (by rw [hty]) hf]
  exact hs.readField hf hv

private theorem gzwa_readField_u32' {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧ readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

theorem gzwa_putc_fast {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (HS : GzwaPutcStoreHyp prog gEnv m0 os0 contracts) :
    GzwaPutcFastHyp prog gEnv m0 os0 contracts := by
  intro m os gw c k bid mA m4 os4 gw4 hpre hk hslotA hinvA hbufA F hsk hrest4 K
  have hbid4 : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hpre4 := gzww_pre_of_post F.1
  have htight := gzwa_tight_of_rest hpre4.2.1 hpre4.2.2.1 (by rw [hbid4]; exact hrest4)
  have hpre4' := hpre4
  obtain ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩ := hpre4'
  have hinv4' := hinv4
  obtain ⟨_, hgzb, ⟨_, _, _, hpath_f⟩, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩ := hinv4'
  have f3g := f3
  rw [hbid4] at hgzb hpath_f f3 htight
  have hok_g := gzStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  have hsat : StructAt prog.tags m4 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "size" (.int .u32 (BitVec.ofNat IntKind.u32.bits size))) :=
    (gzState_to_structAt_empty h hgzb hpath_f).withField (by gz_schema_field_tac)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have hszlt := (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).1
  dsimp only [gzwaPutcTail, gzwaPutcCfg, gzwriteTU_fn_gzputc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  try simp only [List.elem, List.contains, BEq.beq, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  gz_read h, hsat, "size"
  by_cases hs0 : size = 0
  · subst hs0
    refine vcBranch_int_eq_zero rfl ?_
    exact K .undef m4 os4 gw4 F hrest4
  refine vcBranch_int_ne_zero (by
    intro hz; apply hs0; have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hszlt] at this; exact this) ?_
  have hpos : 0 < size := Nat.pos_of_ne_zero hs0
  obtain ⟨inBid, inBlk, hinw, hinb, h2sz, nI, aI, hni, hav, hcl⟩ := gzww_inClause_of_inv hinv4 hmode4 f3g hpos
  obtain ⟨ib', inBlk', hinw', _, _, hin1⟩ := gzww_in_field hinv4 hmode4 f3g hpos
  rw [hinw] at hinw'; cases hinw'
  rw [hbid4] at hni hav hin1
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have hzS := (by
    have := gzState_strm_member (gzState_to_structAt_empty h hgzb hpath_f) hok_s; rw [h136] at this; exact this :
    StructAt prog.tags m4 gw.gzBid 136 zStreamSchema true FieldVals.empty)
  have hrfA := gzwa_readField_u32' hok_s rfl (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) rfl hav
  have haI_nat : (BitVec.ofNat 32 aI).toNat = aI := Nat.mod_eq_of_lt hrfA.1
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have Kb : ∀ (mY : Mem) (osY : OSState) (gwY : GzWitness), FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw mY osY gwY →
      GzwaRest prog.tags mY gw.gzBid → ∀ hv, vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
        (SymState.exitBlock (SymState.mk (gzwaPutcRegsH gw.gzBid c hv) [("buf", bid, gzwaPutcBufTy)] mY osY)
          (gzwaPutcRegs gw.gzBid c).length 1) ((gzwaPutcTail).drop 1) := fun mY osY gwY FY hrY hv => by
    rw [symState_exitBlock_mk]
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, hfs]
    exact K hv mY osY gwY FY hrY
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_s (x := "strm") (stTag := "z_stream_s")
    (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by decide) hrfA.2 ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit0_eq_c haI_nat rfl (fun ha0 => ?_) (fun ha0 => ?_)
  · subst ha0
    have hsatIn := (gzState_to_structAt_empty h hgzb hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (readVal_of_readField?_schema hok_g rfl (by gz_schema_field_tac) hin1)
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_strmVar h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      rfl rfl (by decide) ?_
    gz_read h, hsatIn, "in"
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := m4, os := os4 }) hzS
      (StructSchema.field?_mem (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)).1 rfl rfl
      (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_ptr_ptr ⟨Or.inr ⟨inBid, 0, rfl⟩, fun m1 _ hz1 hmut1 => ?_⟩
    have hmut : MemMutRange m4 m1 gw4.gzBid 136 144 := by
      have e : (Int64.toInt 136).toNat = 136 := by decide
      simp only [e] at hmut1; rw [hbid4]; exact hmut1
    have hni1 : readField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr inBid 0) :=
      gzwa_sARF hz1 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
    obtain ⟨_, _, _, hS'⟩ := gzww_strm_store h (c' := false) F f3g hpos hmut (by decide) (by decide)
      (fun hcc => by cases hcc)
    have hav1 : readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField? at hav ⊢; rw [← hbid4, hS' "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide)),
        hbid4]; exact hav
    obtain ⟨F1, hG1, _, _⟩ := gzww_strm_store h (c' := true) F f3g hpos hmut (by decide) (by decide)
      (fun _ ib' blk hib' _ => by
        rw [hinw] at hib'; cases hib'
        exact ⟨.ptr inBid 0, 0, by rw [hbid4]; exact hni1, by rw [hbid4]; exact hav1,
          Or.inl ⟨rfl, Or.inr ⟨0, Nat.zero_le _, rfl⟩⟩⟩)
    have hgz_ib : gw4.gzBid ≠ inBid := gzw_ne_in hinv4.1 hinw (by simp [GzWitness.ownedList])
    have hb1 : m1.blocks inBid = some inBlk := by rw [hmut.2.1 _ (fun e => hgz_ib e.symm)]; exact hinb
    have hsz1 : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some size := by
      unfold readNatField? at f3g ⊢; rw [← hbid4, hG1 "size" _ (by gz_schema_field_tac) (by decide)]; exact f3g
    have hin1' : readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) := by
      rw [← hbid4, hG1 "in" _ (by gz_schema_field_tac) (by decide), hbid4]; exact hin1
    exact gzwa_putc_have h F1 hbid4 hb1 h2sz hsz1 hin1' hav1 hni1 (Nat.zero_le _)
      (fun xPos hlt hxl hxr => HS m os gw c k bid mA m1 os4 gw4 _ inBid inBlk size 0 0 xPos hpre hk hslotA hinvA
        hbufA F1 hinw hb1 h2sz hsz1 hin1' hav1 hni1 hlt hxl hxr (by
          unfold readIntField? at hsk ⊢; rw [← hbid4, hG1 "skip" _ (by gz_schema_field_tac) (by decide), hbid4]; exact hsk)
        rfl)
      (fun hv => Kb m1 os4 gw4 F1 (gzwa_rest_of_vals hsz1 hin1' hni1 hav1 (Or.inl ⟨rfl, Or.inr ⟨0, Nat.zero_le _, rfl⟩⟩)) hv)
  · obtain ⟨nT, aT, hnT, haT, hcT⟩ := htight size f3 hpos
    rw [hni] at hnT; cases hnT
    rw [hav] at haT; cases haT
    rcases hcl with ⟨h0, _⟩ | ⟨o, hno, hoa, _⟩
    · exact absurd h0 ha0
    rcases hcT with h0 | ⟨ib2, o2, hno2, hoa2⟩
    · exact absurd h0 ha0
    rw [hno] at hno2
    simp only [Val.ptr.injEq] at hno2
    obtain ⟨rfl, ho⟩ := hno2
    have hsz2 := block_size_lt_2_63 inBlk
    have ho' : o = o2 := by
      have e1 := int64_ofNat_toInt_of_lt (x := o) (by omega)
      have e2 := int64_ofNat_toInt_of_lt (x := o2) (by omega)
      rw [ho] at e1; rw [e1] at e2; exact_mod_cast e2
    subst ho'
    exact gzwa_putc_have h F hbid4 hinb h2sz f3 hin1 hav (by rw [hni, hno]) hoa2
      (fun xPos hlt hxl hxr => HS m os gw c k bid mA m4 os4 gw4 _ inBid inBlk size o aI xPos hpre hk hslotA hinvA
        hbufA F hinw hinb h2sz f3 hin1 hav (by rw [hni, hno]) hlt hxl hxr hsk rfl)
      (fun hv => Kb m4 os4 gw4 F hrest4 hv)

end Zlib.Proof.GzwriteApi
