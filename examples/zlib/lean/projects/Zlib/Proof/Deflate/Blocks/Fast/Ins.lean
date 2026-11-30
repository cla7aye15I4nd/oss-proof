import Zlib.Proof.Deflate.Blocks.Fast.Short
import Zlib.Proof.Deflate.Blocks.FieldAssign
import Zlib.Proof.Deflate.WinHelpers

/-!
# `deflate_fast`: `INSERT_STRING(s, s->strstart, hash_head)` pieces (`Zlib.Proof.DeflateBlocksFastIns`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- The `UPDATE_HASH` right-hand side `((ins_h << hash_shift) ^ window[strstart + 2]) & hash_mask`. -/
def fastUHRhs : CExpr :=
  .binary .bitAnd
    (.paren (.binary .bitXor
      (.paren (.binary .shl (.paren ((CExpr.var "s").arrow "ins_h")) ((CExpr.var "s").arrow "hash_shift")))
      (.paren (((CExpr.var "s").arrow "window").index
        (.binary .add (.paren ((CExpr.var "s").arrow "strstart")) (.paren (.binary .sub (.lit 3) (.lit 1))))))))
    ((CExpr.var "s").arrow "hash_mask")

theorem fi_val32 {a : Nat} (ha : a < 2 ^ 32) : valIntNum IntKind.u32 (BitVec.ofNat 32 a) = (a : Int) := by
  show ((BitVec.ofNat 32 a).toNat : Int) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem fi_and_le (a : BitVec IntKind.u32.bits) {hm : Nat} (hm32 : hm < 2 ^ 32) :
    (a &&& BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 hm))).toNat ≤ hm := by
  rw [BitVec.toNat_and, fi_val32 hm32]
  show a.toNat &&& (BitVec.ofInt 32 (hm : Int)).toNat ≤ hm
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm32]
  exact Nat.and_le_right

theorem fast_uh_rhs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {stBid wb : BlockId} {wblk : Block}
    {ih hsh ss hm : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)))
    (r_sh : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hsh))) (hsh16 : hsh ≤ 16)
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_hm : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 hm))) (hm32 : hm < 2 ^ 32)
    (hss : ss + 3 < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : ss + 3 ≤ wblk.size) (hu : ∃ u : UInt8, wblk.bytes (ss + 2) = .byte u)
    (hk : ∀ (W : BitVec 32) t, W.toNat ≤ hm → K (.int .u32 W) t { regs := r, stack := stk, mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := stk, mem := m, os := os } [] [] fastUHRhs K := by
  have hok := internalStateLayoutOK_of_init h
  unfold fastUHRhs
  rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ih ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_sh ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.promote = .u32 from rfl]
  simp only [show IntKind.u32.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [fi_val32 (by omega : hsh < 2 ^ 32)]
  refine ⟨⟨by omega, by simp [IntKind.bits]; omega⟩, ?_⟩
  generalize hX : (BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ih)) <<<
    ((hsh : Nat) : Int).toNat) = X
  rw [vcExprR_paren_mk, vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_win ?_
  rw [vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith IntKind.i32 = .i32 from rfl, show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  rw [fi_val32 (by omega : ss < 2 ^ 32)]
  have e2 : valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)) -
      BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1))) = 2 := by decide
  rw [e2]
  refine ⟨fun _ => by decide, fun hc => absurd hc (by decide), ?_⟩
  have hS : (BitVec.ofInt IntKind.u32.bits (ss : Int) + BitVec.ofInt IntKind.u32.bits 2).toNat = ss + 2 := by
    rw [BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      show (BitVec.ofInt IntKind.u32.bits 2).toNat = 2 from rfl]
    simp only [IntKind.bits]; omega
  simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, hS]
  rw [show (0 : Int64) = Int64.ofNat 0 from rfl,
    hb_evalPtrAdd_u8 (el := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) hwb rfl
      (Nat.zero_le _) (by omega) (by omega)]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨wblk, hwb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hrv⟩ := hb_readVal_u8 (tags := prog.tags)
    (ty := CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) rfl hwb (k := ss + 2) (by omega) hu
  rw [show (((0 : Nat) : Int) + ((ss + 2 : Nat) : Int)).toNat = ss + 2 by omega, hrv]
  dsimp only
  refine ⟨trivial, ?_⟩
  rw [show IntKind.u32.usualArith IntKind.u8 = .u32 from rfl]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_hm ?_
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨trivial, hk _ _ ?_⟩
  exact fi_and_le _ hm32

theorem vc_stField_assign_u32_P
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {rhs : CExpr} {P : BitVec 32 → Prop}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hR : ∀ Kr : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ w t, P w → Kr (.int .u32 w) t s [] []) → vcExprR prog cfg contracts baseEnv s [] [] rhs Kr)
    (hk : ∀ w m', P w → BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 w) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hR _ (fun w t hw => ?_)
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  unfold vcAssignPlaceFinish
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .int .u32 w) (fa_pure_uInt w) ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := off) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) w rfl rfl hsb hsrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by show off % 4 = 0; exact hal)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk w m' hw hbm hrd1

/-- The `INSERT_STRING(s, s->strstart, hash_head)` expression. -/
def fastInsExpr : CExpr :=
  (((CExpr.assign .eq ((CExpr.var "s").arrow "ins_h") fastUHRhs).paren.comma
    (CExpr.assign .eq (CExpr.var "hash_head")
      (CExpr.assign .eq (((CExpr.var "s").arrow "prev").index
          (CExpr.binary .bitAnd ((CExpr.var "s").arrow "strstart").paren ((CExpr.var "s").arrow "w_mask")))
        (((CExpr.var "s").arrow "head").index ((CExpr.var "s").arrow "ins_h"))))).comma
    (CExpr.assign .eq (((CExpr.var "s").arrow "head").index ((CExpr.var "s").arrow "ins_h"))
      (CExpr.cast (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))) ((CExpr.var "s").arrow "strstart").paren))).paren

theorem fastEAT_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEAT prog gEnv m0 os0 insInv insMeas = .block [.expr fastInsExpr] := rfl

theorem fast_ins_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid wb : BlockId} {wblk sblk : Block}
    {ih hsh ss hm : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)))
    (r_sh : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hsh))) (hsh16 : hsh ≤ 16)
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_hm : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 hm))) (hm32 : hm < 2 ^ 32)
    (hss : ss + 3 < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : ss + 3 ≤ wblk.size) (hu : ∃ u : UInt8, wblk.bytes (ss + 2) = .byte u)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ (W : BitVec 32) m1, W.toNat ≤ hm → BlkMut m m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) →
      vcExprDiscard prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m1, os := os } [] []
        ((CExpr.assign .eq (CExpr.var "hash_head")
          (CExpr.assign .eq (((CExpr.var "s").arrow "prev").index
              (CExpr.binary .bitAnd ((CExpr.var "s").arrow "strstart").paren ((CExpr.var "s").arrow "w_mask")))
            (((CExpr.var "s").arrow "head").index ((CExpr.var "s").arrow "ins_h")))))
        (fun s1 _ _ => vcExprDiscard prog zlibPointerConfig contracts gEnv s1 [] []
          (CExpr.assign .eq (((CExpr.var "s").arrow "head").index ((CExpr.var "s").arrow "ins_h"))
            (CExpr.cast (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))) ((CExpr.var "s").arrow "strstart").paren)) K)) :
    vcExprDiscard prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      fastInsExpr K := by
  unfold fastInsExpr
  rw [vcExprDiscard_paren_mk, vcExprDiscard_comma_mk, vcExprDiscard_comma_mk, vcExprDiscard_paren_mk]
  refine vc_stField_assign_u32_P (P := fun W => W.toNat ≤ hm) hs_r (fl_state_bl h (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl)
    (by decide) (by decide) hsb hsrw hssz hsba
    (fun Kr hKr => fast_uh_rhs h hs_r r_ih r_sh hsh16 r_win r_ss r_hm hm32 hss hwb hsz hu (fun W t hW => hKr W t hW))
    (fun W m1 hW hbm hrd => ?_)
  exact hk W m1 hW hbm hrd

theorem fi_bv16_rt (v : BitVec 16) : BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.u16 v) = v := by
  show BitVec.ofInt 16 (v.toNat : Int) = v
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def fastPrevAssign : CExpr :=
  CExpr.assign .eq (CExpr.var "hash_head")
    (CExpr.assign .eq (((CExpr.var "s").arrow "prev").index
        (CExpr.binary .bitAnd ((CExpr.var "s").arrow "strstart").paren ((CExpr.var "s").arrow "w_mask")))
      (((CExpr.var "s").arrow "head").index ((CExpr.var "s").arrow "ins_h")))

theorem fast_prev_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid pb hb : BlockId} {pblk hblk : Block}
    {ss wm W : Nat} {vhh : Val}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (vhh, ipTy))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_wm : readField? prog.tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)))
    (r_pv : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0))
    (r_hd : readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 W)))
    (hss : ss < 2 ^ 32) (hwm : wm < 2 ^ 32) (hW : W < 2 ^ 32)
    (hpb : m.blocks pb = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * wm + 2 ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks hb = some hblk) (hhsz : 2 * W + 2 ≤ hblk.size)
    {oldHv : BitVec 16}
    (hold : Sem.readVal prog.tags m hb (Int64.ofNat (2 * W)) (.int .u16) = some (.int .u16 oldHv))
    (hk : ∀ (I : Nat) m' blk', I = ss &&& wm → m'.blocks pb = some blk' →
      BlockWrittenAt pblk blk' (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) →
      MemMutRange m m' pb (2 * I) (2 * I + 2) →
      Sem.readVal prog.tags m' pb (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv) →
      (∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m' pb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m pb (Int64.ofNat (2 * j)) (.int .u16)) →
      ∀ mv mh, K (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m' os)
        mv mh) :
    vcExprDiscard prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      fastPrevAssign K := by
  have hok := internalStateLayoutOK_of_init h
  unfold fastPrevAssign
  rw [vcExprDiscard_assign_var_mk, hhh, vcDiscardAssignVarCont_some, vcExprR_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_pv ?_
  rw [vcExprR_binary_mk, vcExprR_paren_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_wm ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [fi_val32 hss, fi_val32 hwm]
  generalize hI : (BitVec.ofInt IntKind.u32.bits (ss : Int) &&& BitVec.ofInt IntKind.u32.bits (wm : Int)) = I
  have hIeq : I.toNat = ss &&& wm := by
    subst hI; rw [BitVec.toNat_and]
    show (BitVec.ofInt 32 (ss : Int)).toNat &&& (BitVec.ofInt 32 (wm : Int)).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hss, Nat.mod_eq_of_lt hwm]
  have hIle : I.toNat ≤ wm := by rw [hIeq]; exact Nat.and_le_right
  simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  rw [evalPtrAdd_u16_even hpb (by omega) rfl]
  dsimp only
  rw [vcExprR_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_hd ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ih ?_
  have hW_tn : (BitVec.ofNat 32 W).toNat = W := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW]
  simp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  erw [hW_tn]
  rw [evalPtrAdd_u16_even hhb (by omega) rfl]
  dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual]
  have hold' : Sem.readVal prog.tags m hb (Int64.ofNat (2 * W))
      (CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16)))) = some (.int .u16 oldHv) := by
    simpa [Sem.readVal, CTy.unqual] using hold
  refine ⟨rfl, ⟨hblk, hhb⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [hold']
  dsimp only
  unfold vcAssignPlaceFinish
  refine ⟨⟨pblk, hpb⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .u16) rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [fi_bv16_rt]
  obtain ⟨m', blk', hwr, hblk', hbwa, hmmr, hrd', hoth⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))))
      (val := oldHv) hpb hpp hpev (k := I.toNat) (by omega) rfl rfl
  rw [hwr]
  dsimp only
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  rw [hhh, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .u32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  have e : BitVec.ofInt IntKind.u32.bits (valIntNum IntKind.u16 oldHv) = BitVec.ofNat 32 oldHv.toNat :=
    BitVec.ofInt_natCast _ _
  rw [e]
  exact hk I.toNat m' blk' hIeq hblk' hbwa hmmr hrd' hoth _ _

def fastHeadAssign : CExpr :=
  CExpr.assign .eq (((CExpr.var "s").arrow "head").index ((CExpr.var "s").arrow "ins_h"))
    (CExpr.cast (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))) ((CExpr.var "s").arrow "strstart").paren)

theorem fast_headw_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid hb : BlockId} {hblk : Block}
    {ss W : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_hd : readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 W)))
    (hss : ss < 65536) (hW : W < 2 ^ 32)
    (hhb : m.blocks hb = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * W + 2 ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hk : ∀ m' blk', m'.blocks hb = some blk' →
      BlockWrittenAt hblk blk' (Int64.ofNat (2 * W)) (Mem.encodeInt .u16 (BitVec.ofNat 16 ss)) →
      MemMutRange m m' hb (2 * W) (2 * W + 2) →
      Sem.readVal prog.tags m' hb (Int64.ofNat (2 * W)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 ss)) →
      (∀ j, j ≠ W → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m' hb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m hb (Int64.ofNat (2 * j)) (.int .u16)) →
      ∀ mv mh, K (SymState.mk r [] m' os) mv mh) :
    vcExprDiscard prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      fastHeadAssign K := by
  have hok := internalStateLayoutOK_of_init h
  unfold fastHeadAssign
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_hd ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ih ?_
  have hW_tn : (BitVec.ofNat 32 W).toNat = W := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW]
  simp only [CTy.unqual, CTy.decay, Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  erw [hW_tn]
  rw [evalPtrAdd_u16_even hhb (by omega) rfl]
  dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_paren_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  refine vcCast_int_pure (k2 := .u16) rfl ?_
  rw [show BitVec.ofInt IntKind.u16.bits (valIntNum IntKind.u32 (BitVec.ofNat 32 ss)) = BitVec.ofNat 16 ss from by
    rw [fi_val32 (by omega)]; exact BitVec.ofInt_natCast _ _]
  unfold vcAssignPlaceFinish
  refine ⟨⟨hblk, hhb⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .u16) rfl ⟨⟨_, rfl⟩, ?_⟩
  rw [fi_bv16_rt]
  obtain ⟨m', blk', hwr, hblk', hbwa, hmmr, hrd', hoth⟩ :=
    writeVal_u16_even_spec (tags := prog.tags) (ty := CTy.typedef "Posf" (CTy.typedef "Pos" (CTy.typedef "ush" (CTy.int IntKind.u16))))
      (val := BitVec.ofNat 16 ss) hhb hhp hhev (k := W) (by omega) rfl rfl
  rw [hwr]
  exact hk m' blk' hblk' hbwa hmmr hrd' hoth _ _

theorem insh_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "ins_h") || decide (f.off + f.sz ≤ 128) || decide (132 ≤ f.off)) = true := by
  decide

theorem insh_field_untouched {fld : String} (hnf : fld ≠ "ins_h") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (128 ≤ fd.off + j ∧ fd.off + j < 128 + 4) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp insh_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

/-- The whole `if (lookahead >= MIN_MATCH) { INSERT_STRING }` then-block. -/
theorem fast_insert_stmt_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {K : ContPost}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid wb pb hb : BlockId} {wblk sblk pblk hblk : Block}
    {ih hsh ss hm wm : Nat} {vhh : Val}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (vhh, ipTy))
    (r_ih : readField? prog.tags m (.ptr stBid 0) "internal_state" "ins_h" = some (.int .u32 (BitVec.ofNat 32 ih)))
    (r_sh : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hsh))) (hsh16 : hsh ≤ 16)
    (r_win : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr wb 0))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_hm : readField? prog.tags m (.ptr stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 hm))) (hm32 : hm < 2 ^ 32)
    (r_wm : readField? prog.tags m (.ptr stBid 0) "internal_state" "w_mask" = some (.int .u32 (BitVec.ofNat 32 wm)))
    (r_pv : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev" = some (.ptr pb 0))
    (r_hd : readField? prog.tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hss : ss + 3 < 65536) (hwm : wm < 2 ^ 32)
    (hwb : m.blocks wb = some wblk) (hsz : ss + 3 ≤ wblk.size) (hu : ∃ u : UInt8, wblk.bytes (ss + 2) = .byte u)
    (hsb : m.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hpb : m.blocks pb = some pblk) (hpp : pblk.perm = .rw) (hpsz : 2 * wm + 2 ≤ pblk.size)
    (hpev : pblk.baseAddr.toNat % 2 = 0)
    (hhb : m.blocks hb = some hblk) (hhp : hblk.perm = .rw) (hhsz : 2 * hm + 2 ≤ hblk.size)
    (hhev : hblk.baseAddr.toNat % 2 = 0)
    (hhd_rd : ∀ i ≤ hm, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))
    (hne_sp : stBid ≠ pb) (hne_sh : stBid ≠ hb) (hne_ph : pb ≠ hb)
    (hk : ∀ (W : BitVec 32) (I : Nat) (oldHv : BitVec 16) (m1 m2 m3 : Mem) (blkP blkH : Block),
      W.toNat ≤ hm → BlkMut m m1 stBid (fun i => 128 ≤ i ∧ i < 128 + 4) →
      Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) →
      Sem.readVal prog.tags m hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) →
      I = ss &&& wm → m2.blocks pb = some blkP →
      BlockWrittenAt pblk blkP (Int64.ofNat (2 * I)) (Mem.encodeInt .u16 oldHv) →
      MemMutRange m1 m2 pb (2 * I) (2 * I + 2) →
      Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * I)) (.int .u16) = some (.int .u16 oldHv) →
      (∀ j, j ≠ I → 2 * j + 2 ≤ pblk.size →
        Sem.readVal prog.tags m2 pb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m1 pb (Int64.ofNat (2 * j)) (.int .u16)) →
      m3.blocks hb = some blkH →
      BlockWrittenAt hblk blkH (Int64.ofNat (2 * W.toNat)) (Mem.encodeInt .u16 (BitVec.ofNat 16 ss)) →
      MemMutRange m2 m3 hb (2 * W.toNat) (2 * W.toNat + 2) →
      Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 ss)) →
      (∀ j, j ≠ W.toNat → 2 * j + 2 ≤ hblk.size →
        Sem.readVal prog.tags m3 hb (Int64.ofNat (2 * j)) (.int .u16) =
          Sem.readVal prog.tags m2 hb (Int64.ofNat (2 * j)) (.int .u16)) →
      K.normal (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m3 os)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv huffRetTy K { regs := r, stack := [], mem := m, os := os }
      (fastEAT prog gEnv m0 os0 insInv insMeas) := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  rw [fastEAT_shape, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine fast_ins_vc h hs_r r_ih r_sh hsh16 r_win r_ss r_hm hm32 (by omega) hwb hsz hu hsb hsrw hssz hsba
    (fun W m1 hW hbm hrd => ?_)
  have hun : ∀ fld, fld ≠ "ins_h" → readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr stBid 0) "internal_state" fld := fun fld hf =>
    hbm.readField?_unchanged hok hcs hsb (insh_field_untouched hf)
  have hWlt : W.toNat < 2 ^ 32 := W.isLt
  have hihN := readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
    (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
    (show Sem.readVal prog.tags m1 stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 W.toNat)) by
      rw [hrd, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hWlt
  obtain ⟨_, r_ih1⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hihN
  have hhb1 : m1.blocks hb = some hblk := (hbm.otherEq _ (Ne.symm hne_sh)).trans hhb
  have hpb1 : m1.blocks pb = some pblk := (hbm.otherEq _ (Ne.symm hne_sp)).trans hpb
  obtain ⟨oldHv, hold⟩ := hhd_rd W.toNat hW
  have hold1 : Sem.readVal prog.tags m1 hb (Int64.ofNat (2 * W.toNat)) (.int .u16) = some (.int .u16 oldHv) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hbm.otherEq _ (Ne.symm hne_sh))]; exact hold
  refine fast_prev_vc h hs_r hhh ((hun _ (by decide)).trans r_ss) ((hun _ (by decide)).trans r_wm)
    ((hun _ (by decide)).trans r_pv) ((hun _ (by decide)).trans r_hd) r_ih1 (by omega) hwm hWlt
    hpb1 hpp hpsz hpev hhb1 (by omega) hold1 (fun I m2 blkP hI hpb2 hbwP hmmP hrdP hothP mv mh => ?_)
  have hst2 : ∀ fld, readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld := fun fld =>
    readField?_congr_block _ (hmmP.2.1 _ hne_sp)
  have hhb2 : m2.blocks hb = some hblk := (hmmP.2.1 _ (Ne.symm hne_ph)).trans hhb1
  refine fast_headw_vc h (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hs_r)
    ((hst2 _).trans ((hun _ (by decide)).trans r_ss)) ((hst2 _).trans ((hun _ (by decide)).trans r_hd))
    ((hst2 _).trans r_ih1) (by omega) hWlt hhb2 hhp (by omega) hhev
    (fun m3 blkH hhb3 hbwH hmmH hrdH hothH mv' mh' => ?_)
  show K.normal (SymState.exitBlock (SymState.mk _ [] m3 os) r.length 0)
  rw [SymState.exitBlock_self_bl _ (by simp) (show List.length ([] : Env) = 0 from rfl)]
  exact hk W I oldHv m1 m2 m3 blkP blkH hW hbm hrd hold hI hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH hothH

end Zlib.Proof
