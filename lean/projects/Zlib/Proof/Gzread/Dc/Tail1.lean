import Zlib.Proof.Gzread.Dc.Cond
import Zlib.Proof.Gzread.Look.VC.VC22

/-! # `gz_decomp` tail (1): `state->x.have = had - strm->avail_out;` and
`state->x.next = strm->next_out - state->x.have;` (`Zlib.Proof.GzreadDcTail1`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_vcBinary_u32_sub_u32 {cfg tags m} {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a - b))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have hsub : BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hbm : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
    rw [ham, hbm]; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    false_implies, true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 (b : Int))) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a - b))) (.int .u32)
  rw [hsub]


/-- The tail statements after the loop. -/
def gzdTailList : List AnnStmt := (gzrDecompBodyList (fun _ _ _ => True) (fun _ => 0)).drop 5

theorem gzd_tail_eq (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    (gzrDecompBodyList inv meas).drop 5 = gzdTailList := rfl

/-- T1: `state->x.have = had - strm->avail_out;`. -/
theorem gzd_tailHave {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {had ao : Nat} {ret : Val}
    {m : Mem} {os : OSState} {fvals : FieldVals}
    (hao : readField? prog.tags m (.ptr gz gzdZ) "z_stream_s" "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)))
    (hle : ao ≤ had) (hhad : had < 2 ^ 32)
    (hfs : StructAt prog.tags m gz 0 gzFileSchema true fvals)
    (H : ∀ m2, StructAt prog.tags m2 gz 0 gzFileSchema true
        (fvals.set "have" (.int .u32 (BitVec.ofNat 32 (had - ao)))) → MemMutRange m m2 gz 0 4 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 had)) ret, stack := [], mem := m2, os := os }
        (gzdTailList.drop 1)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 had)) ret, stack := [], mem := m, os := os }
      gzdTailList := by
  dsimp only [gzdTailList, gzrDecompBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrDecompCfg,
    gzreadTU_fn_gz_decomp] at H ⊢
  simp only [List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) rfl ?_
  unfold vcExprR
  unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_out") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := gzdZ) (v := .int .u32 (BitVec.ofNat 32 ao)) (zStreamLayoutOK_of_init h) rfl (hrf := hao) (hk := ?_)
  refine (gzd_vcBinary_u32_sub_u32 hle hhad).mpr ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m, os := os }) hfs
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_u32 ⟨vst_int _, fun m2 _ hfs2 hmm => ?_⟩
  try dsimp only
  exact H m2 hfs2 hmm


/-- `ptr - w` on a byte pointer inside its block. -/
theorem gzd_applyBinary_sub {tags : TypeEnv} {m : Mem} {ob : BlockId} {o2 : Int64} {w : Nat} {blk : Block}
    {el t2 : CTy} {k : IntKind} {bv : BitVec IntKind.u32.bits} (hbv : bv.toNat = w) (hel : sizeofTy tags el = 1)
    (ht2 : t2.unqual = .int k)
    (hblk : m.blocks ob = some blk) (hlo : 0 ≤ o2.toInt - w) (hhi : o2.toInt - w ≤ blk.size) :
    Sem.applyBinary zlibPointerConfig tags m .sub (.ptr ob o2) (.ptr el) (.int .u32 bv) t2 =
      some (.ptr ob (Int64.ofInt (o2.toInt - w)), (CTy.ptr el).unqual) := by
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, ht2, Bool.true_or, ↓reduceIte, Bool.and_false, Bool.false_eq_true,
    Sem.valAsInt?, IntKind.signed]
  rw [hbv]
  unfold Sem.evalPtrAdd
  by_cases hw0 : w = 0
  · subst hw0
    simp [zlibPointerConfig]
  · simp only [hblk, hel]
    have h1 : 0 ≤ o2.toInt + -(w : Int) := by omega
    have h2 : o2.toInt + -(w : Int) ≤ (blk.size : Int) := by omega
    simp [hw0, h1, h2, Int64.sub_eq_add_neg]

end Zlib.Proof.GzreadDc
