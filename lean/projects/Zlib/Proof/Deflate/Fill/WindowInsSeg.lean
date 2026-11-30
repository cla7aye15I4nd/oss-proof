import Zlib.Proof.Deflate.Fill.WindowReadSeg

/-!
# `fill_window` loop-body statement 6: the hash-insert block (`Zlib.Proof.DeflateFillWindowInsSeg`)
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

theorem fw_readVal_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64}
    (hb : m.blocks b = some blk) (hin : Mem.inBounds blk off 1 = true)
    (hbyte : ∃ u : UInt8, blk.bytes off.toInt.toNat = .byte u) :
    ∃ v : BitVec 8, Sem.readVal tags m b off (.typedef "Bytef" (.typedef "Byte" (.int .u8))) = some (.int .u8 v) := by
  obtain ⟨u, hu⟩ := hbyte
  have hrb := readBytes_of_bounds hb hin
  have h0 : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, hu] at hrb
  unfold Sem.readVal
  simp [CTy.unqual, CTy.intKind?, hb, hrb, Mem.isAligned, h0, IntKind.align, IntKind.bytes, IntKind.bits, guard,
    Mem.decodeInt, Mem.decodeInt.go, bind, Option.bind, failure, Nat.mod_one]
  exact ⟨_, rfl⟩

theorem fw_cast_u8_uInt (v : BitVec 8) :
    vcPureCast? (.typedef "uInt" (.int .u32)) (.int .u8 v) = some (.int .u32 (BitVec.ofNat 32 v.toNat)) := by
  have hv : v.toNat < 2 ^ 8 := v.isLt
  simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
    valIntNum, BitVec.ofInt_natCast]

theorem fw_val_u32_3 :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3))) = 3 := by
  decide

/-- Apply `shb_vc_assign_eq` for a `uInt` field with an explicit cast proof. -/
local macro "fw_assign_field " shb:ident " , " fld:term " , " hc:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
  focus exact $hc
  focus (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)))

theorem fw_ua_u32_u8 : IntKind.u32.usualArith .u8 = .u32 := rfl
theorem fw_promote_u32 : IntKind.u32.promote = .u32 := rfl

theorem fw_and_le (a : BitVec 32) {hm : Nat} (hm32 : hm < 2 ^ 32) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 a) &&&
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 hm))).toNat ≤ hm := by
  show (BitVec.ofInt 32 (a.toNat : Int) &&& BitVec.ofInt 32 ((BitVec.ofNat 32 hm).toNat : Int)).toNat ≤ hm
  rw [BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm32, Nat.mod_eq_of_lt hm32]
  exact Nat.and_le_right

theorem fw_val_u32_nat {a : Nat} (ha : a < 2 ^ 32) : valIntNum IntKind.u32 (BitVec.ofNat 32 a) = (a : Int) := by
  show ((BitVec.ofNat 32 a).toNat : Int) = a
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

def fwUHStmt (idx : CExpr) : AnnStmt :=
  .expr (.paren (.assign .eq (.arrow (.var "s") "ins_h")
    (.binary .bitAnd
      (.paren (.binary .bitXor
        (.paren (.binary .shl (.paren (.arrow (.var "s") "ins_h")) (.arrow (.var "s") "hash_shift")))
        (.paren (.index (.arrow (.var "s") "window") idx))))
      (.arrow (.var "s") "hash_mask"))))

def fwStrRegs (strv : Nat) (vws vmore vn : Val) (stBid : BlockId) : RegEnv :=
  ("str", .int .u32 (BitVec.ofNat 32 strv), uIntCTy) :: fwRegs vws vmore vn stBid

/-- One `UPDATE_HASH(s, s->ins_h, s->window[idx])` statement. -/
theorem fw_uh_vc {prog : Prog} {mI m : Mem} {osI os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {dw : DeflateWitness} {vws vmore vn : Val}
    {vals : FieldVals} {wS : List String} {strv j hsh hm : Nat} {ih : BitVec 32}
    {wblk : Block} {K : ContPost} {idx : CExpr} {r1 : AnnStmt} {rest : List AnnStmt}
    (shb : SymHeap1B prog.tags mI osI m os dw.stBid 0 internalStateSchema vals wS)
    (hv_ih : vals "ins_h" = some (.int .u32 ih))
    (hv_sh : vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)))
    (hv_hm : vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hsh16 : hsh ≤ 16) (hm32 : hm < 2 ^ 32) (hj : j < 65536)
    (hwb : m.blocks dw.winBid = some wblk) (hwsz : j < wblk.size)
    (hwinit : ∃ u : UInt8, wblk.bytes j = .byte u)
    (hidx : ∀ K', K' (.int .u32 (BitVec.ofNat 32 j)) (.int .u32)
        (SymState.mk (fwStrRegs strv vws vmore vn dw.stBid) [] m os) [] [] →
      vcExprR prog zlibPointerConfig contracts gEnv
        (SymState.mk (fwStrRegs strv vws vmore vn dw.stBid) [] m os) [] [] idx K')
    (hk : ∀ m' (H : BitVec 32), H.toNat ≤ hm →
      SymHeap1B prog.tags mI osI m' os dw.stBid 0 internalStateSchema
        (vals.set "ins_h" (.int .u32 H)) ("ins_h" :: wS) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
        (SymState.mk (fwStrRegs strv vws vmore vn dw.stBid) [] m' os) (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
      (SymState.mk (fwStrRegs strv vws vmore vn dw.stBid) [] m os) (fwUHStmt idx :: r1 :: rest) := by
  have hj_nat : (BitVec.ofNat 32 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh_nat : (BitVec.ofNat 32 hsh).toNat = hsh := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haddj := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
    (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := j)
    hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
  have hoffj : (Int64.ofInt ((0 : Int64).toInt + ((j : Nat) : Int))).toInt = ((j : Nat) : Int) := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨bj, hbj⟩ := fw_readVal_u8 (tags := prog.tags) hwb
    (inBounds_iff.mpr ⟨by rw [hoffj]; omega, by rw [hoffj, Int.toNat_natCast]; omega⟩)
    (by rw [hoffj, Int.toNat_natCast]; exact hwinit)
  dsimp only [fwUHStmt, fwStrRegs, fwRegs]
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
  refine hidx _ ?_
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
  fw_assign_field shb , "ins_h" , fw_cast_uInt_self _
  intro m' shb'
  exact hk m' _ (fw_and_le _ hm32) shb'

theorem fw_vi32_1 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = ((1 : Nat) : Int) := by decide
theorem fw_vi32_3 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3) = ((3 : Nat) : Int) := by decide

theorem fw_add_u32_c {a c : Nat} (ha : a + c < 2 ^ 32) (hv : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) = (c : Int)) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) +
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (c : Int))) =
      BitVec.ofNat IntKind.u32.bits (a + c) := by
  rw [hv]
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) + BitVec.ofInt 32 (c : Int) = BitVec.ofNat 32 (a + c)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.ofNat_add]

theorem fw_sub_u32_c {a c : Nat} (ha : a < 2 ^ 32) (hca : c ≤ a)
    (hv : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) = (c : Int)) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (c : Int))) =
      BitVec.ofNat IntKind.u32.bits (a - c) := by
  rw [hv]
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) - BitVec.ofInt 32 (c : Int) = BitVec.ofNat 32 (a - c)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a - c < 2 ^ 32)]
  omega

theorem fw_idx_add1 {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {m : Mem} {os : OSState}
    {strv : Nat} {vws vmore vn : Val} {stBid : BlockId}
    {K' : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : strv + 1 < 2 ^ 32)
    (hK : K' (.int .u32 (BitVec.ofNat 32 (strv + 1))) (.int .u32)
      (SymState.mk (fwStrRegs strv vws vmore vn stBid) [] m os) [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv (SymState.mk (fwStrRegs strv vws vmore vn stBid) [] m os) [] []
      (.binary .add (.var "str") (.lit 1 .i32 .none .dec none)) K' := by
  dsimp only [fwStrRegs, fwRegs] at hK ⊢
  rw [vcExprR_binary_mk]
  fw_reg_read
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32_c (c := 1) hs fw_vi32_1]
  exact hK

theorem fw_idx_add3sub1 {prog : Prog} {contracts : ContractEnv} {gEnv : Env} {m : Mem} {os : OSState}
    {strv : Nat} {vws vmore vn : Val} {stBid : BlockId}
    {K' : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : strv + 3 < 2 ^ 32)
    (hK : K' (.int .u32 (BitVec.ofNat 32 (strv + 2))) (.int .u32)
      (SymState.mk (fwStrRegs strv vws vmore vn stBid) [] m os) [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv (SymState.mk (fwStrRegs strv vws vmore vn stBid) [] m os) [] []
      (.binary .sub (.binary .add (.var "str") (.lit 3 .i32 .none .dec none)) (.lit 1 .i32 .none .dec none)) K' := by
  dsimp only [fwStrRegs, fwRegs] at hK ⊢
  rw [vcExprR_binary_mk, vcExprR_binary_mk]
  fw_reg_read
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

def fwS6pre : CStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (_ :: _ :: _ :: _ :: _ :: _ :: s :: _)) _, _] => s
  | _ => .nop

/-- The inner `while (s->insert) { ... }` statement. -/
def fwInsWhileC : CStmt :=
  match fwS6pre with
  | .ifStmt _ (.block [_, _, _, w]) none => w
  | _ => .nop

/-- Continuation of a statement list inside a block opened over the four `fill_window` registers. -/
def fwBlkK (K : ContPost) : ContPost where
  normal := fun s' => K.normal (s'.exitBlock 4 0)
  onBreak := fun s' => K.onBreak (s'.exitBlock 4 0)
  onContinue := fun s' => K.onContinue (s'.exitBlock 4 0)
  onReturn := K.onReturn
  onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock 4 0)

/-- Outer `do`-loop invariant: the body runs exactly once (see `fw_loop_once`). -/
def fwOuterInv : SymState → Nat → SymState → Prop := fun s0 n s1 => s1 = s0 ∧ n = 0

/-- Annotation of `fill_window`: loop 0 is the outer `do`-loop, loop 1 the insertion `while`. -/
def fwAnnCfg (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnConfig where
  loops := fun
    | 0 => some { inv := fwOuterInv, meas := fun _ => 0 }
    | 1 => some { inv := inv, meas := meas }
    | _ => none

def fwS6 (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnStmt :=
  (annotateCStmtAux (fwAnnCfg inv meas) 1 1 fwS6pre).1

theorem fw_ins_pre_vc {prog : Prog} {m : Mem} {os : OSState}
    {contracts : ContractEnv} {gEnv : Env} {dw : DeflateWitness} {vws vmore vn : Val}
    {vals : FieldVals} {strstart look ins : Nat}
    {wblk : Block} {K : ContPost} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat} {hsh hm : Nat}
    (hs0 : StructAt prog.tags m dw.stBid 0 internalStateSchema true vals)
    (hv_sh : vals "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)))
    (hv_hm : vals "hash_mask" = some (.int .u32 (BitVec.ofNat 32 hm)))
    (hsh16 : hsh ≤ 16) (hm32 : hm < 2 ^ 32)
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)))
    (hv_lk : vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)))
    (hv_ins : vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hins : ins ≤ strstart) (hfit : strstart + look ≤ 65536)
    (hwb : m.blocks dw.winBid = some wblk) (hwsz : strstart + look ≤ wblk.size)
    (hwinit : ∀ j < strstart + look, ∃ u : UInt8, wblk.bytes j = .byte u)
    (hne : dw.stBid ≠ dw.winBid)
    (hk_skip : look + ins < 3 →
      K.normal (SymState.mk (fwRegs vws vmore vn dw.stBid) [] m os))
    (hloop : 3 ≤ look + ins → ∀ mA (b0 : BitVec 8) (H : BitVec 32), H.toNat ≤ hm →
      SymHeap1B prog.tags m os mA os dw.stBid 0 internalStateSchema
        ((vals.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))).set "ins_h" (.int .u32 H))
        ["ins_h", "ins_h"] →
      vcStmtGen true prog zlibPointerConfig contracts gEnv .void (fwBlkK K)
        (SymState.mk (fwStrRegs (strstart - ins) vws vmore vn dw.stBid) [] mA os)
        (annotateCStmtAux (fwAnnCfg inv meas) 1 1 fwInsWhileC).1) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv .void K
      (SymState.mk (fwRegs vws vmore vn dw.stBid) [] m os) (fwS6 inv meas) := by
  have shb : SymHeap1B prog.tags m os m os dw.stBid 0 internalStateSchema vals [] := SymHeap1B.init hs0
  dsimp only [fwS6, fwAnnCfg, fwS6pre, deflateTU_fn_fill_window, annotateCStmtAux, annotateCStmtListAux, fwRegs]
  try simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  have hss32 : strstart < 2 ^ 32 := by omega
  have hlk32 : look < 2 ^ 32 := by omega
  have hins32 : ins < 2 ^ 32 := by omega
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_binary_mk]
  shb_read_fld shb
  shb_read_fld shb
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_u32, fw_ua_u32_i32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32 hlk32 hins32]
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, Sem.ofIntCast, fw_ua_u32_u32, fw_ua_u32_i32]
  refine ⟨trivial, ?_⟩
  erw [fw_valIntNum_u32 (by omega : look + ins < 2 ^ 32), fw_val_u32_3]
  refine fw_branch_ite (fun hge => ?_) (fun hlt => hk_skip (by simp [Sem.cmpOrd] at hlt; omega))
  have hge' : 3 ≤ look + ins := by simp [Sem.cmpOrd] at hge; omega
  -- `uInt str = s->strstart - s->insert;`
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk,
    vcExprR_binary_mk]
  shb_read_fld shb
  shb_read_fld shb
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_sub_u32 hss32 hins]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  simp only [← sizeofTy_unqual, ← alignofTy_unqual, CTy.unqual, ptrDiffLimit_val, list_lookup_nil]
  refine ⟨by simp only [CTy.unqual, sizeofTy_int]; decide, by simp only [CTy.unqual, alignofTy_int]; decide,
    trivial, ⟨_, rfl⟩, fun str_bv hstr_bv => ?_⟩
  subst hstr_bv
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  -- `s->ins_h = s->window[str];`
  have hstr_nat : (BitVec.ofNat IntKind.u32.bits (strstart - ins)).toNat = strstart - ins := by
    show (BitVec.ofNat 32 (strstart - ins)).toNat = strstart - ins
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd0 := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
    (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := strstart - ins)
    hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
  have hoff0 : (Int64.ofInt ((0 : Int64).toInt + ((strstart - ins : Nat) : Int))).toInt =
      ((strstart - ins : Nat) : Int) := by
    rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]; exact int64_ofInt_toInt (by omega) (by omega)
  obtain ⟨b0, hb0⟩ := fw_readVal_u8 (tags := prog.tags) hwb
    (inBounds_iff.mpr ⟨by rw [hoff0]; omega, by rw [hoff0, Int.toNat_natCast]; omega⟩)
    (by rw [hoff0, Int.toNat_natCast]; exact hwinit _ (by omega))
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb
  rw [vcExprR_index_mk]
  shb_read_fld shb
  fw_reg_read
  dsimp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [hstr_nat]
  rw [hadd0]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy]
  rw [hb0]
  refine ⟨rfl, ⟨wblk, hwb⟩, (fun _ hp => by cases hp), ?_⟩
  fw_assign_field shb , "ins_h" , fw_cast_u8_uInt _
  intro mA shbA
  have hwbA : mA.blocks dw.winBid = some wblk := (shbA.sh.eff_block.2.2.1 dw.winBid (by simp [hwb])
    (touchesBlock_nil _) (Ne.symm hne) id).trans hwb
  have shbA' : SymHeap1B prog.tags m os mA os dw.stBid 0 internalStateSchema
      (vals.set "ins_h" (.int .u32 (BitVec.ofNat 32 b0.toNat))) ["ins_h"] := shbA
  show vcStmtListGen true prog zlibPointerConfig contracts gEnv .void _
    (SymState.mk (fwStrRegs (strstart - ins) vws vmore vn dw.stBid) [] mA os) _
  refine fw_uh_vc (strv := strstart - ins) (j := strstart - ins + 1) (vws := vws) (vmore := vmore) (vn := vn) shbA'
    (FieldVals.set_self _ _ _)
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_sh) (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_hm)
    (by rw [FieldVals.set_ne _ _ (by decide)]; exact hv_win) hsh16 hm32 (by omega) hwbA (by omega)
    (hwinit _ (by omega)) (fun K' hK' => fw_idx_add1 (by omega) hK') ?_
  intro mB H hH shbB
  rw [vcStmtListGen_singleton_mk]
  exact hloop hge' mB b0 H hH shbB

end Zlib.Proof
