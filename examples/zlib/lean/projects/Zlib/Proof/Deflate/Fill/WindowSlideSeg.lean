import Zlib.Proof.Deflate.Fill.WindowEntry

/-!
# `fill_window` loop-body statement 2: the window slide (`Zlib.Proof.DeflateFillWindowSlideSeg`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "fw_reg_simp" : tactic => `(tactic| (
  simp only [RegEnv.lookup_cons, RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]))

local macro "fw_reg_read" : tactic => `(tactic| (
  unfold vcExprR
  fw_reg_simp
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst]
  refine ⟨rfl, by simp, Val.noConfusion, ?_⟩))

def fwS2 : AnnStmt :=
  match deflateTU_fn_fill_window.body with
  | .block [_, _, _, .doWhileStmt (.block (_ :: _ :: s :: _)) _, _] => (annotateCStmtAux {} 0 0 s).1
  | _ => .nop

theorem fw_vcExprR_arrow_paren {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv mh} {e : CExpr} {fld : String} {K} :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.arrow (.paren e) fld) K =
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
      (.arrow e fld) K := by
  conv => lhs; unfold vcExprR
  conv => rhs; unfold vcExprR
  rw [vcExprR_paren_mk]

theorem fw_valIntNum_u32 {a : Nat} (ha : a < 2 ^ 32) :
    valIntNum IntKind.u32 (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a))) = (a : Int) := by
  show ((BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int)).toNat : Int) = a
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt ha]

theorem fw_ua_i32_i32 : IntKind.i32.usualArith .i32 = .i32 := rfl
theorem fw_ua_u32_i32 : IntKind.u32.usualArith .i32 = .u32 := rfl
theorem fw_ua_u32_u32 : IntKind.u32.usualArith .u32 = .u32 := rfl
theorem fw_ua_u64_u64 : IntKind.u64.usualArith .u64 = .u64 := rfl
theorem fw_ua_i64_i64 : IntKind.i64.usualArith .i64 = .i64 := rfl
theorem fw_ua_u64_i32 : IntKind.u64.usualArith .i32 = .u64 := rfl

theorem fw_c262 :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits
      (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 258)) +
        BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)))) +
      BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)))) =
    BitVec.ofNat IntKind.u32.bits 262 := by rfl

theorem fw_sub_u32_262 {a : Nat} (ha : a < 2 ^ 32) (h262 : 262 ≤ a) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) - BitVec.ofNat IntKind.u32.bits 262 =
      BitVec.ofNat IntKind.u32.bits (a - 262) := by
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) - BitVec.ofNat 32 262 = BitVec.ofNat 32 (a - 262)
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 262 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a - 262 < 2 ^ 32)]
  omega

theorem fw_add_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) +
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 b)) = BitVec.ofNat 32 (a + b) := by
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) + BitVec.ofInt 32 ((BitVec.ofNat 32 b).toNat : Int) = _
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.ofNat_add]

theorem fw_sub_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b ≤ a) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 a)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 b)) = BitVec.ofNat IntKind.u32.bits (a - b) := by
  show BitVec.ofInt 32 ((BitVec.ofNat 32 a).toNat : Int) - BitVec.ofInt 32 ((BitVec.ofNat 32 b).toNat : Int) =
    BitVec.ofNat 32 (a - b)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 32)]
  omega

theorem fw_cast_uInt_self (bv : BitVec IntKind.u32.bits) :
    vcPureCast? (.typedef "uInt" (.int .u32)) (.int .u32 bv) = some (.int .u32 bv) := by
  simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
    valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem fw_sub_bv32 (a b : BitVec 32) :
    BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 a) - BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 b) =
      a - b := by
  show BitVec.ofInt 32 (a.toNat : Int) - BitVec.ofInt 32 (b.toNat : Int) = a - b
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem fw_ofNat_sub32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 32)]
  omega

theorem fw_cast_u32_i64 {a : Nat} (ha : a < 2 ^ 32) :
    vcPureCast? (.int .i64) (.int .u32 (BitVec.ofNat 32 a)) = some (.int .i64 (BitVec.ofInt 64 (a : Int))) := by
  simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
    valIntNum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem fw_i64v {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) :
    valIntNum IntKind.i64 (BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt 64 x))) = x := by
  have e : (BitVec.ofInt 64 x).toInt = x := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  show (BitVec.ofInt 64 (BitVec.ofInt 64 x).toInt).toInt = x
  rw [e, e]

theorem fw_i64_bv {x : Int} (_h1 : -(2 ^ 63 : Int) ≤ x) (_h2 : x < 2 ^ 63) :
    BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt 64 x)) = BitVec.ofInt 64 x := by
  show BitVec.ofInt 64 (BitVec.ofInt 64 x).toInt = BitVec.ofInt 64 x
  rw [BitVec.ofInt_toInt]

theorem fw_inRange_i64 {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) : IntKind.i64.inRange x = true := by
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem fw_slide_vc {prog : Prog} {gEnv : Env} {m0 mI m : Mem} {os0 osI os : OSState}
    {contracts : ContractEnv} {dw : DeflateWitness} {vn : Val}
    {vals : FieldVals} {wS : List String} {strstart look wsize ins : Nat} {msv : BitVec 32} {bks : Int}
    {wblk : Block} {K : ContPost} {r1 : AnnStmt} {rest : List AnnStmt}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hctr_mc : contracts "memcpy" = some (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).toCallContract)
    (hctr_sh : contracts "slide_hash" = some (slideHashSpec h userExt).spec.toCallContract)
    (shb : SymHeap1B prog.tags mI osI m os dw.stBid 0 internalStateSchema vals wS)
    (hv_ss : vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)))
    (hv_wsz : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)))
    (hv_win : vals "window" = some (.ptr dw.winBid 0))
    (hv_ms : vals "match_start" = some (.int .u32 msv))
    (hv_bs : vals "block_start" = some (.int .i64 (BitVec.ofInt 64 bks)))
    (hv_ins : vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)))
    (hw_lo : 512 ≤ wsize) (hw_hi : wsize ≤ 32768) (hfit : strstart + look ≤ 2 * wsize)
    (hins : ins ≤ strstart) (hbks : bks ≤ strstart) (hbks_lo : -(2 ^ 40 : Int) ≤ bks)
    (hwb : m.blocks dw.winBid = some wblk) (hwperm : wblk.perm = .rw) (hwsz : 2 * wsize ≤ wblk.size)
    (hne : dw.stBid ≠ dw.winBid)
    (hk_no : strstart < wsize + (wsize - 262) →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
        { regs := fwRegs (.int .u32 (BitVec.ofNat 32 wsize))
            (.int .u32 (BitVec.ofNat 32 (2 * wsize - look - strstart))) vn dw.stBid,
          stack := [], mem := m, os := os } (r1 :: rest))
    (hk_sl : wsize + (wsize - 262) ≤ strstart →
      ∀ m1 wblk1 m2 vals2 w2, m.nextBlock ≤ m1.nextBlock →
      (∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x) →
      m1.blocks dw.winBid = some wblk1 →
      BlockWrittenAt wblk wblk1 0
        ((List.range (strstart + look - wsize)).map fun i => wblk.bytes (wsize + i)) →
      SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2 →
      (∀ f, f ∉ (["match_start", "strstart", "block_start", "insert"] : List String) → vals2 f = vals f) →
      vals2 "match_start" = some (.int .u32 (msv - BitVec.ofNat 32 wsize)) →
      vals2 "strstart" = some (.int .u32 (BitVec.ofNat 32 (strstart - wsize))) →
      vals2 "block_start" = some (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))) →
      vals2 "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (strstart - wsize)))) →
      (∀ x ∈ w2, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String)) →
      SlideHashPre' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] ∧
      ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
        vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
          { regs := fwRegs (.int .u32 (BitVec.ofNat 32 wsize))
              (.int .u32 (BitVec.ofNat 32 (2 * wsize - look - (strstart - wsize)))) vn dw.stBid,
            stack := [], mem := m3, os := os } (r1 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv .void K
      { regs := fwRegs (.int .u32 (BitVec.ofNat 32 wsize))
          (.int .u32 (BitVec.ofNat 32 (2 * wsize - look - strstart))) vn dw.stBid,
        stack := [], mem := m, os := os } (fwS2 :: r1 :: rest) := by
  dsimp only [fwS2, deflateTU_fn_fill_window, annotateCStmtAux, annotateCStmtListAux, fwRegs]
  have hss32 : strstart < 2 ^ 32 := by omega
  have hws32 : wsize < 2 ^ 32 := by omega
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  shb_read_fld shb
  rw [vcExprR_binary_mk]
  fw_reg_read
  rw [vcExprR_paren_mk, vcExprR_binary_mk, fw_vcExprR_arrow_paren]
  shb_read_fld shb
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, fw_ua_i32_i32, fw_ua_u32_i32, fw_ua_u32_u32]
  refine ⟨fun _ => by decide, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, fw_ua_i32_i32, fw_ua_u32_i32, fw_ua_u32_u32]
  refine ⟨fun _ => by decide, ?_⟩
  refine ⟨fun h => absurd h (by decide), ?_⟩
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_i32_i32, fw_ua_u32_i32, fw_ua_u32_u32]
  erw [fw_c262]
  erw [fw_sub_u32_262 hws32 (by omega)]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32 hws32 (by omega)]
  refine ⟨trivial, ?_⟩
  erw [fw_valIntNum_u32 hss32, fw_valIntNum_u32 (by omega)]
  refine fw_branch_ite (fun hsl => ?_) (fun hno => ?_)
  rotate_left
  · have hno' : strstart < wsize + (wsize - 262) := by simp [Sem.cmpOrd] at hno; omega
    exact hk_no hno'
  have hsl' : wsize + (wsize - 262) ≤ strstart := by simp [Sem.cmpOrd] at hsl; omega
  have hmore32 : 2 * wsize - look - strstart < 2 ^ 32 := by omega
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl memcpy_not_global memcpy_not_enum
    h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [hctr_mc]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  shb_read_fld shb
  unfold vcCallArgs
  rw [vcExprR_binary_mk]
  shb_read_fld shb
  fw_reg_read
  have hws_nat : (BitVec.ofNat 32 wsize).toNat = wsize := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hws32]
  have hadd_w := fw_evalPtrAdd_u8 (cfg := zlibPointerConfig) (tags := prog.tags) (off := 0)
    (el := .typedef "Bytef" (.typedef "Byte" (.int .u8))) (k := wsize)
    hwb (by decide) (by rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega) rfl
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl,
    Option.map]
  erw [hws_nat]
  rw [hadd_w]
  dsimp only
  unfold vcCallArgs
  rw [vcExprR_binary_mk, vcExprR_cast_mk]
  fw_reg_read
  refine vcCast_of_pure (vcPureCast_u32_self _) ?_
  fw_reg_read
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, fw_ua_u32_u32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_sub_u32 hws32 (by omega)]
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append]
  have hlen_eq : wsize - (2 * wsize - look - strstart) = strstart + look - wsize := by omega
  have hlen32 : strstart + look - wsize < 2 ^ 32 := by omega
  have hoff_eq : Int64.ofInt (Int64.toInt 0 + ((wsize : Nat) : Int)) = Int64.ofInt ((wsize : Nat) : Int) := by
    rw [show Int64.toInt 0 = 0 from rfl, Int.zero_add]
  have hco : Sem.coerceCallArgs m
      (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).paramTys
      (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic
      [(Val.ptr dw.winBid 0, (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
        (Val.ptr dw.winBid (Int64.ofInt (Int64.toInt 0 + ((wsize : Nat) : Int))),
          (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
        (Val.int IntKind.u32 (BitVec.ofNat IntKind.u32.bits (wsize - (2 * wsize - look - strstart))),
          CTy.int IntKind.u32)] =
      some [.ptr dw.winBid 0, .ptr dw.winBid (Int64.ofInt ((wsize : Nat) : Int)),
        .int .u64 (BitVec.ofNat 64 (strstart + look - wsize))] := by
    have hp_mc : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).paramTys =
      [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
    have hv_mc : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic =
      false := rfl
    rw [hp_mc, hv_mc, hoff_eq, hlen_eq]
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    exact congrArg _ (fw_u32_to_u64 hlen32)
  rw [hco]; dsimp only
  have hoff_toInt : (Int64.ofInt ((wsize : Nat) : Int)).toInt = ((wsize : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hn_nat : (BitVec.ofNat 64 (strstart + look - wsize)).toNat = strstart + look - wsize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin_src : Mem.inBounds wblk (Int64.ofInt ((wsize : Nat) : Int)) (strstart + look - wsize) = true :=
    inBounds_iff.mpr ⟨by rw [hoff_toInt]; omega, by rw [hoff_toInt, Int.toNat_natCast]; omega⟩
  have hrd := readBytes_of_bounds hwb hin_src
  rw [hoff_toInt, Int.toNat_natCast] at hrd
  have hwr : Libc.validWritableRange m dw.winBid 0 (BitVec.ofNat 64 (strstart + look - wsize)).toNat = true := by
    rw [hn_nat, validWritableRange_iff]
    exact ⟨wblk, hwb, hwperm, inBounds_iff.mpr ⟨by decide, by
      rw [show (0 : Int64).toInt.toNat = 0 from rfl]; omega⟩⟩
  have hdisj : Libc.ptrDisjointOrEq dw.winBid 0 dw.winBid (Int64.ofInt ((wsize : Nat) : Int))
      (BitVec.ofNat 64 (strstart + look - wsize)).toNat = true := by
    rw [hn_nat]
    simp only [Libc.ptrDisjointOrEq, hoff_toInt, bne_self_eq_false, Bool.false_or]
    rw [show Int64.toInt 0 = 0 from rfl]
    exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (by omega)))
  refine ⟨⟨dw.winBid, dw.winBid, 0, _, _, _, rfl, hdisj, by rw [hn_nat]; exact hrd, hwr⟩, ?_⟩
  intro rv_mc m1 os1 hpo_mc
  rcases hpo_mc with ⟨bd', bs', od', os', n', hargs_mc, _, hos_mc, hnext1, hother1, hwr1⟩
  subst os1
  injection hargs_mc with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd' od' bs' os' n'
  rw [hn_nat] at hwr1
  obtain ⟨wblk1, hwb1, hwa1⟩ := hwr1 wblk _ hwb hrd
  have hm1_st : m1.blocks dw.stBid = m.blocks dw.stBid := hother1 dw.stBid hne
  have shb1 : SymHeap1B prog.tags m1 os m1 os dw.stBid 0 internalStateSchema vals [] :=
    SymHeap1B.init (shb.sh.sAt.of_blocks_eq hm1_st)
  -- `s->match_start -= wsize;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shb1
  fw_reg_read
  apply SymHeap1B.vc_assign_compound shb1 "match_start"
    (haddr := by first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_sub_bv32]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  refine ⟨⟨_, rfl⟩, fun mA shbA => ?_⟩
  clear shb1
  -- `s->strstart -= wsize;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shbA
  fw_reg_read
  apply SymHeap1B.vc_assign_compound shbA "strstart"
    (haddr := by first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_sub_bv32, fw_ofNat_sub32 hss32 (by omega)]
  refine vcCast_of_pure (fw_cast_uInt_self _) ?_
  refine ⟨⟨_, rfl⟩, fun mB shbB => ?_⟩
  clear shbA
  -- `s->block_start -= (long)wsize;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  shb_write_lhs shbB
  rw [vcExprR_cast_mk]
  fw_reg_read
  refine vcCast_of_pure (fw_cast_u32_i64 hws32) ?_
  apply SymHeap1B.vc_assign_compound shbB "block_start"
    (haddr := by first | rfl | simp only [bv_toInt_zero, Int.zero_add] | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, fw_ua_i64_i64]
  have hb1 : -(2 ^ 63 : Int) ≤ bks := by omega
  have hb2 : bks < 2 ^ 63 := by omega
  rw [fw_i64v hb1 hb2, fw_i64v (by omega) (by omega)]
  refine ⟨fun _ => fw_inRange_i64 (by omega) (by omega), ?_⟩
  rw [fw_i64_bv hb1 hb2, fw_i64_bv (by omega) (by omega)]
  refine vcCast_of_pure (rv := .int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))) (by
    simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed,
      valIntNum, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt]; rfl) ?_
  refine ⟨⟨_, rfl⟩, fun mC shbC => ?_⟩
  clear shbB
  -- `if (s->insert > s->strstart) s->insert = s->strstart;`
  have hsw32 : strstart - wsize < 2 ^ 32 := by omega
  have hins32 : ins < 2 ^ 32 := by omega
  refine vcStmtListGen_if_join (fun s' => ∃ mJ valsJ wJ,
      s' = SymState.mk (fwRegs (.int .u32 (BitVec.ofNat 32 wsize))
        (.int .u32 (BitVec.ofNat 32 (2 * wsize - look - strstart))) vn dw.stBid) [] mJ os ∧
      SymHeap1B prog.tags m1 os mJ os dw.stBid 0 internalStateSchema valsJ wJ ∧
      (∀ f, f ≠ "insert" →
        valsJ f = (((vals.set "match_start" (.int .u32 (msv - BitVec.ofNat 32 wsize))).set "strstart"
          (.int .u32 (BitVec.ofNat 32 (strstart - wsize)))).set "block_start"
          (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int)))) f) ∧
      valsJ "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (strstart - wsize)))) ∧
      (∀ x ∈ wJ, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String))) ?_ ?_
  · rw [vcExprR_binary_mk]
    shb_read_fld shbC
    shb_read_fld shbC
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
    refine ⟨trivial, ?_⟩
    erw [fw_valIntNum_u32 hins32, fw_valIntNum_u32 hsw32]
    refine fw_branch_ite (fun hgt => ?_) (fun hle => ?_)
    · have hgt' : strstart - wsize < ins := by simp [Sem.cmpOrd] at hgt; omega
      rw [vcStmtGen_expr_mk]
      shb_write_lhs shbC
      shb_read_fld shbC
      apply shb_vc_assign_eq shbC "insert"
      focus deflate_schema_field_tac
      focus rfl
      focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
      focus decide
      focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
      focus exact fw_cast_uInt_self _
      focus (simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
      intro mI2 shbI2
      refine ⟨_, _, _, rfl, shbI2, fun f hf => FieldVals.set_ne _ _ hf, ?_, by decide⟩
      rw [FieldVals.set_self, Nat.min_eq_right (by omega)]
    · have hle' : ins ≤ strstart - wsize := by simp [Sem.cmpOrd] at hle; omega
      refine ⟨_, _, _, rfl, shbC, fun f _ => rfl, ?_, by decide⟩
      rw [Nat.min_eq_left hle']
      vc_field_vals_tac
  intro s' ⟨mJ, valsJ, wJ, hs', shbJ, hJ1, hJ2, hJ3⟩
  subst hs'
  dsimp only [fwRegs]
  -- `slide_hash(s);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by not_mem_str_list_tac) (by not_mem_str_list_tac)
    h.prog_fnProtos_slide_hash ?_
  dsimp only [CTy.unqual, fnDefSig, deflateTU_fn_slide_hash, List.map]
  rw [hctr_sh]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold vcCallArgs
  fw_reg_read
  unfold vcCallArgs
  simp only [List.nil_append]
  have hpre_post := hk_sl hsl' m1 wblk1 mJ valsJ wJ hnext1 hother1 hwb1 hwa1 shbJ
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
      obtain ⟨h1, h2, h3, h4⟩ := hf
      rw [hJ1 f h4, FieldVals.set_ne _ _ h3, FieldVals.set_ne _ _ h2, FieldVals.set_ne _ _ h1])
    (by rw [hJ1 _ (by decide)]; vc_field_vals_tac)
    (by rw [hJ1 _ (by decide)]; vc_field_vals_tac)
    (by rw [hJ1 _ (by decide)]; vc_field_vals_tac)
    hJ2 hJ3
  have hco2 : Sem.coerceCallArgs mJ (slideHashSpec h userExt).spec.paramTys (slideHashSpec h userExt).spec.variadic
      [(Val.ptr dw.stBid 0, CTy.ptr defStateCTy)] = some [Val.ptr dw.stBid 0] := by
    rw [(slideHashSpec h userExt).paramTys_eq, (slideHashSpec h userExt).variadic_eq]
    simp [deflateTU_fn_slide_hash, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, defStateCTy, CTy.isVoid,
      CTy.intKind?]
  rw [hco2]; dsimp only
  rw [(slideHashSpec h userExt).pre_eq, (slideHashSpec h userExt).post_eq]
  refine ⟨hpre_post.1, fun rv m3 os3 hpo => ?_⟩
  have hrv : rv = .void := hpo.1.1
  have hos3 : os3 = os := hpo.1.2.1
  subst hrv hos3
  -- `more += wsize;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  fw_reg_simp
  fw_reg_read
  refine ⟨by simp, rfl, trivial, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  try refine ⟨Val.noConfusion, ?_⟩
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, uIntCTy, fw_ua_u32_u32]
  refine ⟨fun h => absurd h (by decide), ?_⟩
  erw [fw_add_u32 hmore32 hws32]
  refine vcCast_of_pure (vcPureCast_u32_self _) ?_
  refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  simp only [symState_exitBlock_mk, List.length, freeStack_nil, List.drop, List.take, List.map,
    Nat.sub_self]
  have hm_eq : 2 * wsize - look - strstart + wsize = 2 * wsize - look - (strstart - wsize) := by omega
  rw [hm_eq]
  exact hpre_post.2 m3 hpo

end Zlib.Proof
