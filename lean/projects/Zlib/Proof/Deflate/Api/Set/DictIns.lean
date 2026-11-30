import Zlib.Proof.Deflate.Fill.WindowInsWhile

/-!
# `deflateSetDictionary`: one iteration of the inner insert loop (`Zlib.Proof.DeflateApiSetDictIns`)

The body of `do { UPDATE_HASH(s, s->ins_h, s->window[str + MIN_MATCH-1]);
s->prev[str & s->w_mask] = s->head[s->ins_h]; s->head[s->ins_h] = (Pos)str; str++; } while (--n);`
over the register file of `deflateSetDictionary` (`dapiIRegs`, the order of `sdRegsY`), reusing the
`fill_window` insert-step pieces. `dapiI_body_vc` runs the four statements and hands the continuation
the new `ins_h`, the `prev` / `head` writes, and `str + 1`.

The body is taken from `deflateTU_fn_deflateSetDictionary` directly (`dapiIInnerC`), so this file does
not depend on the `DeflateApiSetDict*` chain; with no loop or `if` inside, its annotation does not
depend on the loop configuration.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

local macro "dapiI_reg_simp" : tactic => `(tactic| (
  simp only [RegEnv.lookup_cons, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "dapiI_reg_read" : tactic => `(tactic| (
  unfold vcExprR
  dapiI_reg_simp
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩))

local macro "dapiI_assign_field " shb:ident " , " fld:term " , " hc:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
  focus exact $hc
  focus (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)))

/-- The `while (s->lookahead >= MIN_MATCH)` statement of `deflateSetDictionary` (body index 17). -/
def dapiIWhileC : CStmt :=
  ((match deflateTU_fn_deflateSetDictionary.body with | .block l => l | _ => []).drop 17).headD .nop

/-- The four statements of the inner `do … while (--n)` body. -/
def dapiIInnerC : List CStmt :=
  match dapiIWhileC with
  | .whileStmt _ (.block [_, _, .doWhileStmt (.block l) _, _, _, _]) => l
  | _ => []

def dapiIBody : List AnnStmt := (annotateCStmtListAux {} 0 0 dapiIInnerC).1

/-- The index expression `str + MIN_MATCH - 1` of `UPDATE_HASH`. -/
def dapiIIdx : CExpr :=
  .binary .sub (.binary .add (.var "str") (.lit 3 .i32 .none .dec none)) (.lit 1 .i32 .none .dec none)

/-- Statements 2–4 (`prev` / `head` writes, `str++`). -/
def dapiIRest : List AnnStmt := dapiIBody.drop 1

theorem dapiIBody_eq : dapiIBody = fwUHStmt dapiIIdx :: dapiIRest := rfl

/-- Register file of `deflateSetDictionary` inside the loops (order of `sdRegsY`), `str` as a number. -/
def dapiIRegs (strv : Nat) (stBid : BlockId) (dictV : Val) (dlenV : BitVec IntKind.u32.bits) (strmV : Val)
    (wv : BitVec IntKind.i32.bits) (availV nextV nV : Val) : RegEnv :=
  [("next", nextV, (CTy.int IntKind.u8).const_.ptr),
   ("avail", availV, .int .u32), ("wrap", .int .i32 wv, .int .i32),
   ("n", nV, .typedef "uInt" (.int .u32)),
   ("str", .int .u32 (BitVec.ofNat 32 strv), .typedef "uInt" (.int .u32)),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
   ("dictLength", .int .u32 dlenV, .typedef "uInt" (.int .u32)),
   ("dictionary", dictV, (CTy.typedef "Bytef" (.typedef "Byte" (.int .u8))).const_.ptr),
   ("strm", strmV, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]

variable {dictV : Val} {dlenV : BitVec IntKind.u32.bits} {strmV : Val} {wv : BitVec IntKind.i32.bits}
  {availV nextV nV : Val}

theorem dapiI_idx {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {m : Mem} {os : OSState}
    {strv : Nat} {stBid : BlockId}
    {K' : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : strv + 3 < 2 ^ 32)
    (hK : K' (.int .u32 (BitVec.ofNat 32 (strv + 2))) (.int .u32)
      (SymState.mk (dapiIRegs strv stBid dictV dlenV strmV wv availV nextV nV) [] m os) [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv
      (SymState.mk (dapiIRegs strv stBid dictV dlenV strmV wv availV nextV nV) [] m os) [] [] dapiIIdx K' := by
  dsimp only [dapiIRegs, dapiIIdx] at hK ⊢
  rw [vcExprR_binary_mk, vcExprR_binary_mk]
  dapiI_reg_read
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32_c (c := 3) hs fw_vi32_3]
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_sub_u32_c (c := 1) hs (by omega) fw_vi32_1]
  exact hK

/-- `UPDATE_HASH(s, s->ins_h, s->window[str + MIN_MATCH-1])` (copy of `fw_uh_vc` over `dapiIRegs`). -/
theorem dapiI_uh_vc {prog : Prog} {mI m : Mem} {osI os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {dw : DeflateWitness}
    {vals : FieldVals} {wS : List String} {strv hsh hm : Nat} {ih : BitVec 32}
    {wblk : Block} {K : ContPost} {r1 : AnnStmt} {rest : List AnnStmt}
    (shb : SymHeap1B prog.tags mI osI m os dw.stBid 0 internalStateSchema vals wS)
    (hv_ih : vals "ins_h" = some (.int .u32 ih))
    (hv_sh : vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)))
    (hv_hm : vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hsh16 : hsh ≤ 16) (hm32 : hm < 2 ^ 32) (hj : strv + 2 < 65536)
    (hwb : m.blocks dw.winBid = some wblk) (hwsz : strv + 2 < wblk.size)
    (hwinit : ∃ u : UInt8, wblk.bytes (strv + 2) = .byte u)
    (hk : ∀ m' (H : BitVec 32), H.toNat ≤ hm →
      SymHeap1B prog.tags mI osI m' os dw.stBid 0 internalStateSchema
        (vals.set "ins_h" (.int .u32 H)) ("ins_h" :: wS) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        (SymState.mk (dapiIRegs strv dw.stBid dictV dlenV strmV wv availV nextV nV) [] m' os) (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (dapiIRegs strv dw.stBid dictV dlenV strmV wv availV nextV nV) [] m os)
      (fwUHStmt dapiIIdx :: r1 :: rest) := by
  have hj_nat : (BitVec.ofNat 32 (strv + 2)).toNat = strv + 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haddj := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
    (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := strv + 2)
    hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
  have hoffj : (Int64.ofInt ((0 : Int64).toInt + (((strv + 2 : Nat)) : Int))).toInt = ((strv + 2 : Nat) : Int) := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨bj, hbj⟩ := fw_readVal_u8 (tags := prog.tags) hwb
    (inBounds_iff.mpr ⟨by rw [hoffj]; omega, by rw [hoffj, Int.toNat_natCast]; omega⟩)
    (by rw [hoffj, Int.toNat_natCast]; exact hwinit)
  dsimp only [fwUHStmt, dapiIRegs]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_paren_mk]
  shb_write_lhs shb
  rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk,
    vcExprR_binary_mk, vcExprR_paren_mk]
  shb_read_fld shb
  shb_read_fld shb
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_promote_u32, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨by erw [fw_val_u32_nat (by omega)]; omega, by erw [fw_val_u32_nat (by omega)]; simp [IntKind.bits]; omega⟩, ?_⟩
  rw [vcExprR_paren_mk, vcExprR_index_mk]
  shb_read_fld shb
  refine dapiI_idx (by omega) ?_
  dsimp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [hj_nat]
  rw [haddj]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy]
  rw [hbj]
  refine ⟨rfl, ⟨wblk, hwb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, fw_ua_u32_u8]
  refine ⟨trivial, ?_⟩
  shb_read_fld shb
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨trivial, ?_⟩
  dapiI_assign_field shb , "ins_h" , fw_cast_uInt_self _
  intro m' shb'
  exact hk m' _ (fw_and_le _ hm32) shb'

/-- `s->prev[str & s->w_mask] = s->head[s->ins_h]; s->head[s->ins_h] = (Pos)str; str++;`
(the first three statements of the `fill_window` step `fw_ins_step_vc`, over `dapiIRegs`). -/
theorem dapiI_rest_vc {prog : Prog} {mI m : Mem} {osI os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {dw : DeflateWitness}
    {vals : FieldVals} {wS : List String} {str wk hsize : Nat} {H : BitVec 32}
    {pblk hblk : Block} {K : ContPost}
    (shb : SymHeap1B prog.tags mI osI m os dw.stBid 0 internalStateSchema vals wS)
    (hv_ih : vals "ins_h" = some (.int .u32 H)) (hH : H.toNat < hsize)
    (hv_pv : vals "prev" = some (.ptr dw.prevBid 0))
    (hv_hd : vals "head" = some (.ptr dw.headBid 0))
    (hv_wm : vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wk - 1)))) (hwk : wk ≤ 15)
    (hstr : str + 1 < 65536)
    (hpb : m.blocks dw.prevBid = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * 2 ^ wk ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks dw.headBid = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * hsize ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hhd_rd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))
    (hne_sp : dw.stBid ≠ dw.prevBid) (hne_ph : dw.prevBid ≠ dw.headBid)
    (hk : ∀ (hv : BitVec 16) m1 pblk1 m2 hblk2,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) = some (.int .u16 hv) →
      m1.blocks dw.prevBid = some pblk1 →
      BlockWrittenAt pblk pblk1 (Int64.ofNat (2 * (str % 2 ^ wk))) (Mem.encodeInt .u16 hv) →
      MemMutRange m m1 dw.prevBid (2 * (str % 2 ^ wk)) (2 * (str % 2 ^ wk) + 2) →
      Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * (str % 2 ^ wk))) (.int .u16) = some (.int .u16 hv) →
      (∀ j, j ≠ str % 2 ^ wk → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m dw.prevBid (Int64.ofNat (2 * j)) (.int .u16)) →
      m2.blocks dw.headBid = some hblk2 →
      BlockWrittenAt hblk hblk2 (Int64.ofNat (2 * H.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 str)) →
      MemMutRange m1 m2 dw.headBid (2 * H.toNat) (2 * H.toNat + 2) →
      Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 str)) →
      (∀ j, j ≠ H.toNat → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m1 dw.headBid (Int64.ofNat (2 * j)) (.int .u16)) →
      K.normal (SymState.mk (dapiIRegs (str + 1) dw.stBid dictV dlenV strmV wv availV nextV nV) [] m2 os)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (dapiIRegs str dw.stBid dictV dlenV strmV wv availV nextV nV) [] m os) dapiIRest := by
  have hstr32 : str < 2 ^ 32 := by omega
  have hmod : str % 2 ^ wk < 2 ^ wk := Nat.mod_lt _ (Nat.two_pow_pos wk)
  dsimp only [dapiIRest, dapiIBody, dapiIInnerC, dapiIWhileC, deflateTU_fn_deflateSetDictionary, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.headD, dapiIRegs]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  -- `s->prev[str & s->w_mask] = s->head[s->ins_h];`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprL
  shb_read_fld shb
  rw [vcExprR_binary_mk]
  dapiI_reg_read
  shb_read_fld shb
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨trivial, ?_⟩
  dsimp only [Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [fw_and_val hstr32 (by omega)]
  rw [evalPtrAdd_u16_even hpb (Nat.le_trans (by omega : 2 * (str % 2 ^ wk) ≤ 2 * 2 ^ wk) hpsz) rfl]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_index_mk]
  shb_read_fld shb
  shb_read_fld shb
  dsimp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, uIntCTy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [evalPtrAdd_u16_even hhb (Nat.le_trans (by omega : 2 * H.toNat ≤ 2 * hsize) hhsz) rfl]
  dsimp only
  obtain ⟨hv, hhv⟩ := hhd_rd H.toNat hH
  have hrd0 : Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * H.toNat)) posfCTy = some (.int .u16 hv) := by
    rw [← hhv]; simp [Sem.readVal, posfCTy, posCTy, CTy.unqual]
  unfold vcReadHeapPlace
  dsimp only [posfCTy, posCTy] at hrd0
  dsimp only [CTy.unqual, isNonAggRvalTy]
  erw [hrd0]
  refine ⟨rfl, ⟨hblk, hhb⟩, (fun _ hp => by cases hp), ?_⟩
  obtain ⟨m1, pblk1, hwv1, hb1, hwa1, hmut1, hrd_same1, hrd_oth1⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := posfCTy) (k := str % 2 ^ wk) (val := hv)
      hpb hpp hpev (Nat.le_trans (by omega : 2 * (str % 2 ^ wk) + 2 ≤ 2 * 2 ^ wk) hpsz) rfl rfl
  unfold vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, posfCTy, posCTy, isAggTy, CTy.unqual]
  refine ⟨⟨pblk, hpb⟩, (fun _ hp => by cases hp), ?_⟩
  refine vcCast_of_pure (rv := .int .u16 hv) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only [posfCTy, posCTy] at hwv1
  rw [hwv1]
  refine ⟨⟨_, rfl⟩, ?_⟩
  dsimp only
  -- `s->head[s->ins_h] = (Pos)str;`
  have hm1_st : m1.blocks dw.stBid = m.blocks dw.stBid := hmut1.2.1 dw.stBid hne_sp
  have hm1_hd : m1.blocks dw.headBid = some hblk := (hmut1.2.1 dw.headBid (Ne.symm hne_ph)).trans hhb
  have shb1 : SymHeap1B prog.tags m1 os m1 os dw.stBid 0 internalStateSchema vals [] :=
    SymHeap1B.init (shb.sh.sAt.of_blocks_eq hm1_st)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprL
  shb_read_fld shb1
  shb_read_fld shb1
  dsimp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, uIntCTy]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [evalPtrAdd_u16_even hm1_hd (Nat.le_trans (by omega : 2 * H.toNat ≤ 2 * hsize) hhsz) rfl]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk]
  dapiI_reg_read
  refine vcCast_of_pure (fw_cast_pos (by omega)) ?_
  obtain ⟨m2, hblk2, hwv2, hb2, hwa2, hmut2, hrd_same2, hrd_oth2⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := posfCTy) (k := H.toNat) (val := BitVec.ofNat 16 str)
      hm1_hd hhp hhev (Nat.le_trans (by omega : 2 * H.toNat + 2 ≤ 2 * hsize) hhsz) rfl rfl
  unfold vcAssignPlaceFinish
  dsimp only [Sem.assignOpToBin?, posfCTy, posCTy, isAggTy, CTy.unqual]
  refine ⟨⟨hblk, hm1_hd⟩, (fun _ hp => by cases hp), ?_⟩
  refine vcCast_of_pure (rv := .int .u16 (BitVec.ofNat 16 str)) ?_ ?_
  · simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits, valIntNum,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show ((str : Int) % 65536) = ((str : Nat) : Int) from Int.emod_eq_of_lt (by omega) (by omega),
      BitVec.ofInt_natCast]
  dsimp only [posfCTy, posCTy] at hwv2
  erw [hwv2]
  refine ⟨⟨_, rfl⟩, ?_⟩
  dsimp only
  -- `str++;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  rw [vcExprR_incDec_var_mk]
  dapiI_reg_simp
  dsimp only [vcIncDecVarCont]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32_c (c := 1) (by omega) fw_vi32_1]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  try dapiI_reg_simp
  exact hk hv m1 pblk1 m2 hblk2 hhv hb1 hwa1 hmut1 hrd_same1 hrd_oth1 hb2 hwa2 hmut2 hrd_same2 hrd_oth2

/-- One iteration of the inner insert loop body of `deflateSetDictionary` (the four statements of
`do { … } while (--n)`), from a state view `hs` of `internal_state` at `m`: `UPDATE_HASH` with the window
byte at `str + 2`, the `prev` / `head` writes, and `str++`. The continuation receives the new hash `H`
(`H ≤ hash_mask`), the state view after the `ins_h` write, and the `prev` / `head` write facts. -/
theorem dapiI_body_vc {prog : Prog} {m : Mem} {os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {dw : DeflateWitness}
    {vals : FieldVals} {str hsh hm wk hsize : Nat} {ih : BitVec 32}
    {wblk pblk hblk : Block} {K : ContPost}
    (hs : StructAt prog.tags m dw.stBid 0 internalStateSchema true vals)
    (hv_ih : vals "ins_h" = some (.int .u32 ih))
    (hv_sh : vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)))
    (hv_hm : vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hv_pv : vals "prev" = some (.ptr dw.prevBid 0))
    (hv_hd : vals "head" = some (.ptr dw.headBid 0))
    (hv_wm : vals "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wk - 1)))) (hwk : wk ≤ 15)
    (hsh16 : hsh ≤ 16) (hm32 : hm < 2 ^ 32) (hhm : hm < hsize) (hstr : str + 2 < 65536)
    (hwb : m.blocks dw.winBid = some wblk) (hwsz : str + 2 < wblk.size)
    (hwinit : ∃ u : UInt8, wblk.bytes (str + 2) = .byte u)
    (hpb : m.blocks dw.prevBid = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * 2 ^ wk ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks dw.headBid = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * hsize ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hhd_rd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))
    (hne_sp : dw.stBid ≠ dw.prevBid) (hne_sh : dw.stBid ≠ dw.headBid) (hne_ph : dw.prevBid ≠ dw.headBid)
    (hk : ∀ (H : BitVec 32) (mA : Mem) (hv : BitVec 16) m1 pblk1 m2 hblk2, H.toNat ≤ hm →
      SymHeap1B prog.tags m os mA os dw.stBid 0 internalStateSchema
        (vals.set "ins_h" (.int .u32 H)) ["ins_h"] →
      mA.blocks dw.prevBid = m.blocks dw.prevBid → mA.blocks dw.headBid = m.blocks dw.headBid →
      Sem.readVal prog.tags mA dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) = some (.int .u16 hv) →
      m1.blocks dw.prevBid = some pblk1 →
      BlockWrittenAt pblk pblk1 (Int64.ofNat (2 * (str % 2 ^ wk))) (Mem.encodeInt .u16 hv) →
      MemMutRange mA m1 dw.prevBid (2 * (str % 2 ^ wk)) (2 * (str % 2 ^ wk) + 2) →
      Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * (str % 2 ^ wk))) (.int .u16) = some (.int .u16 hv) →
      (∀ j, j ≠ str % 2 ^ wk → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags mA dw.prevBid (Int64.ofNat (2 * j)) (.int .u16)) →
      m2.blocks dw.headBid = some hblk2 →
      BlockWrittenAt hblk hblk2 (Int64.ofNat (2 * H.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 str)) →
      MemMutRange m1 m2 dw.headBid (2 * H.toNat) (2 * H.toNat + 2) →
      Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * H.toNat)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 str)) →
      (∀ j, j ≠ H.toNat → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m2 dw.headBid (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m1 dw.headBid (Int64.ofNat (2 * j)) (.int .u16)) →
      K.normal (SymState.mk (dapiIRegs (str + 1) dw.stBid dictV dlenV strmV wv availV nextV nV) [] m2 os)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (dapiIRegs str dw.stBid dictV dlenV strmV wv availV nextV nV) [] m os) dapiIBody := by
  have shb0 : SymHeap1B prog.tags m os m os dw.stBid 0 internalStateSchema vals [] := SymHeap1B.init hs
  rw [show dapiIBody = fwUHStmt dapiIIdx :: dapiIRest.headD (.block []) :: dapiIRest.drop 1 from rfl]
  refine dapiI_uh_vc shb0 hv_ih hv_sh hv_hm hv_win hsh16 hm32 hstr hwb hwsz hwinit ?_
  intro mA H hH shbA
  rw [show dapiIRest.headD (.block []) :: dapiIRest.drop 1 = dapiIRest from rfl]
  have hA_pv : mA.blocks dw.prevBid = m.blocks dw.prevBid :=
    shbA.sh.eff_block.2.2.1 dw.prevBid (by simp [hpb]) (touchesBlock_nil _) (fun h => hne_sp h.symm) id
  have hA_hd : mA.blocks dw.headBid = m.blocks dw.headBid :=
    shbA.sh.eff_block.2.2.1 dw.headBid (by simp [hhb]) (touchesBlock_nil _) (fun h => hne_sh h.symm) id
  have hrdA : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags mA dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) := fun i hi => by
    obtain ⟨hv, hrv⟩ := hhd_rd i hi
    exact ⟨hv, (readVal_eq_of_blocks_eq prog.tags hA_hd _ _).trans hrv⟩
  refine dapiI_rest_vc (str := str) (wk := wk) (hsize := hsize) shbA (FieldVals.set_self _ _ _) (by omega)
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_pv)
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_hd)
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_wm) hwk (by omega)
    (hA_pv.trans hpb) hpp hpsz hpev (hA_hd.trans hhb) hhp hhsz hhev hrdA hne_sp hne_ph ?_
  intro hv m1 pblk1 m2 hblk2 hhv hb1 hwa1 hmut1 hrd_same1 hrd_oth1 hb2 hwa2 hmut2 hrd_same2 hrd_oth2
  exact hk H mA hv m1 pblk1 m2 hblk2 hH shbA hA_pv hA_hd hhv hb1 hwa1 hmut1 hrd_same1 hrd_oth1 hb2 hwa2 hmut2
    hrd_same2 hrd_oth2

/-- The loop condition `--n` of the inner `do … while (--n)`, for `1 ≤ n`: value `n - 1`, register `n`
updated to `n - 1`. -/
theorem dapiI_cond_vc {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {m : Mem} {os : OSState}
    {strv n : Nat} {stBid : BlockId}
    {K' : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hn1 : 1 ≤ n) (hn32 : n < 2 ^ 32)
    (hK : K' (.int .u32 (BitVec.ofNat 32 (n - 1))) (.typedef "uInt" (.int .u32))
      (SymState.mk (dapiIRegs strv stBid dictV dlenV strmV wv availV nextV (.int .u32 (BitVec.ofNat 32 (n - 1))))
        [] m os) ["n"] []) :
    vcExprR prog zlibPointerConfig contracts gEnv
      (SymState.mk (dapiIRegs strv stBid dictV dlenV strmV wv availV nextV (.int .u32 (BitVec.ofNat 32 n))) [] m os)
      [] [] (.incDec .preDec (.var "n")) K' := by
  dsimp only [dapiIRegs] at hK ⊢
  rw [vcExprR_incDec_var_mk]
  dapiI_reg_simp
  dsimp only [vcIncDecVarCont]
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_dec_u32 hn32 hn1]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  try dapiI_reg_simp
  exact hK

end Zlib.Proof.DeflateApi
