import Zlib.Proof.Deflate.Main.Gz.XB2

/-!
# `deflate()` EXTRA — `s->gzindex += copy` (`Zlib.Proof.DeflateMainGzXB3`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmg_gzidx_add
    {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {retTy : CTy} {k : ContPost} {s : SymState} {stBid : BlockId} {g : Nat} {vals : FieldVals}
    {cVar : String} {cv : BV64}
    (hsa : StructAt prog.tags s.mem stBid 0 internalStateSchema true vals)
    (hokS : StructLayoutOK prog.tags internalStateSchema)
    (hsVar : s.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))))
    (hcVar : s.regs.lookup cVar = some (.int .u64 cv, .typedef "ulg" (.int .u64)))
    (hg : readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "gzindex" = some g)
    (hgc : g + cv.toNat < 2 ^ 64)
    (hk : ∀ m', MemMutRange s.mem m' stBid 64 72 →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" "gzindex" =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits (g + cv.toNat))) →
      k.normal { s with mem := m' }) :
    vcStmtGen true prog cfg contracts baseEnv retTy k s
      (.expr (.assign .addEq (.arrow (.var "s") "gzindex") (.var cVar))) := by
  have rG := dm_rf_u64 hokS rfl (by deflate_schema_field_tac) rfl hg
  have hsaG := hsa.withField (fld := "gzindex") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hokS rfl (by deflate_schema_field_tac) rG)
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsVar (by decide) List.not_mem_nil rfl rfl hsaG
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_var_mk, hcVar, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine hsaG.vc_compound_write_match (fld := "gzindex") rfl (by deflate_schema_field_tac) (by decide) (by vc_field_vals_tac)
    (fun _ hp => by cases hp) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.isPtr, CTy.intKind?, CTy.decay, CTy.unqual]
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  dsimp only [valIntNum]
  simp only [show IntKind.u64.signed = false from rfl]
  refine ⟨(fun hc => by cases hc), ?_⟩
  have hlt_p : g < 2 ^ 64 := by omega
  have hlt_n : cv.toNat < 2 ^ 64 := by simpa [IntKind.bits] using cv.isLt
  have hsum_bv : Sem.ofIntCast .u64
      (valIntNum .u64
        (BitVec.ofInt IntKind.u64.bits (if false = true then (BitVec.ofNat 64 g).toInt else (BitVec.ofNat 64 g).toNat) +
         BitVec.ofInt IntKind.u64.bits (if false = true then cv.toInt else cv.toNat))) =
      .int .u64 (BitVec.ofNat IntKind.u64.bits (g + cv.toNat)) := by
    dsimp only [Sem.ofIntCast, valIntNum]
    simp only [show IntKind.u64.signed = false from rfl, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Val.int .u64)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_add]
    change (((g % 2 ^ 64) % 2 ^ 64 + cv.toNat % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = (g + cv.toNat) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt hlt_n,
      Nat.mod_eq_of_lt hgc, Nat.mod_eq_of_lt hgc]
  refine ⟨⟨BitVec.ofNat IntKind.u64.bits (g + cv.toNat), by
      dsimp only [vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.valAsInt?, valIntNum]
      exact hsum_bv⟩, fun m' _ hs' hmut' => ?_⟩
  erw [hsum_bv] at hs'
  have hmut_st : MemMutRange s.mem m' stBid 64 72 := by simpa [bv_toInt_zero] using hmut'
  have hrd : readField? prog.tags m' (.ptr stBid 0) "internal_state" "gzindex" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits (g + cv.toNat))) :=
    structAt_readField?_eq hs' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  first
    | exact hk m' hmut_st hrd
    | (vc_steps; exact hk m' hmut_st hrd)

end Zlib.Proof.DeflateMainGz
