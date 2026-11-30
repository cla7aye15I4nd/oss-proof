import Zlib.Proof.Deflate.Blocks.Rle.Run

/-!
# General `s->fld = rhs` for a `uInt` state field (`Zlib.Proof.DeflateBlocksFieldAssign`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

theorem fa_pure_uInt (w : BitVec 32) :
    vcPureCast? (CTy.typedef "uInt" (CTy.int IntKind.u32)) (.int .u32 w) = some (.int .u32 w) := by
  show some (Val.int .u32 (BitVec.ofInt 32 (w.toNat : Int))) = _
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem vc_stField_assign_u32_gen
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {stBid : BlockId} {sblk : Block} {fld : String} {off : Nat}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop} {rhs : CExpr} {w : BitVec 32}
    (hlook : s.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hfl : fieldLayout? prog.tags (.typedef "deflate_state" (.structTy "internal_state")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hal : off % 4 = 0) (hoff : off + 4 ≤ 5968)
    (hsb : s.mem.blocks stBid = some sblk) (hsrw : sblk.perm = .rw)
    (hssz : 5968 ≤ sblk.size) (hsba : sblk.baseAddr.toNat % 8 = 0)
    (hR : ∀ Kr : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop,
      (∀ t, Kr (.int .u32 w) t s [] []) → vcExprR prog cfg contracts baseEnv s [] [] rhs Kr)
    (hk : ∀ m', BlkMut s.mem m' stBid (fun i => off ≤ i ∧ i < off + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 w) →
      K { s with mem := m' } [] [(stBid, Int64.ofNat off, 4)]) :
    vcExprDiscard prog cfg contracts baseEnv s [] [] (.assign .eq (.arrow (.var "s") fld) rhs) K := by
  rcases s with ⟨r, stk, m, os⟩
  rw [vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hlook, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]; rw [hfl]; dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine hR _ (fun t => ?_)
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
  change Sem.writeVal m stBid (Int64.ofNat off) _ _ = some m' at hwr; rw [hwr]; exact hk m' hbm hrd1


theorem rleMlAssign_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    rleMlAssignS prog gEnv m0 os0 = .expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 258) (.cast (.typedef "uInt" (.int .u32)) (.paren (.binary .sub (.var "strend") (.var "scan")))))) := rfl
theorem rleClamp_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    rleClampS prog gEnv m0 os0 = .ifStmt (.binary .gt ((CExpr.var "s").arrow "match_length") ((CExpr.var "s").arrow "lookahead")) (.expr (.assign .eq ((CExpr.var "s").arrow "match_length") ((CExpr.var "s").arrow "lookahead"))) none := rfl
/-- `strend - scan` on two `Bytef *` into the same block. -/
theorem rl_vcBinary_ptrDiff {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {x y : Nat}
    {K : Val → CTy → Prop} (hb : m.blocks b = some blk) (hx : x ≤ blk.size) (hy : y ≤ blk.size) (hyx : y ≤ x)
    (hk : K (.int .i64 (BitVec.ofInt 64 ((x : Int) - y))) (.int .i64)) :
    vcBinary zlibPointerConfig tags m .sub (.ptr b (Int64.ofNat x)) (.ptr bytefCTy_rl)
      (.ptr b (Int64.ofNat y)) (.ptr bytefCTy_rl) K := by
  have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hxi := rl_ofNat_toInt (n := x) (by omega)
  have hyi := rl_ofNat_toInt (n := y) (by omega)
  have hsz : sizeofTy tags bytefCTy_rl = 1 := by rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u8
  unfold vcBinary
  simp only [CTy.unqual, bytefCTy_rl, CTy.isPtr, Bool.true_or, Bool.or_true]
  simp only [show (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false from rfl, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  unfold Sem.applyBinary Sem.evalPtrDiff
  simp only [CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_self, ↓reduceIte, beq_self_eq_true, guard_true, hb,
    bind, Option.bind, hxi, hyi]
  have hsz' : sizeofTy tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) = 1 := hsz
  have hg : (decide (0 ≤ (x : Int)) && decide ((x : Int) ≤ (blk.size : Int)) && decide (0 ≤ (y : Int)) &&
      decide ((y : Int) ≤ (blk.size : Int))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hm1 : max (1 : Int) ((1 : Nat) : Int) = 1 := rfl
  have hir : IntKind.i64.inRange ((x : Int) - y) = true := i64_inRange_fb (by omega) (by omega)
  simp only [hsz', hg, guard_true, Sem.ofIntExact, IntKind.signed, ↓reduceIte]
  simp only [hm1, Int.emod_one, beq_self_eq_true, guard_true, Int.ediv_one, hir, ↓reduceIte, Option.map_some]
  exact hk
end Zlib.Proof
