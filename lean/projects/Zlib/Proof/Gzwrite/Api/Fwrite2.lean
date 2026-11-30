import Zlib.Proof.Gzwrite.Api.Fwrite
import Zlib.Proof.Gzwrite.Api.Write3

/-! # `gzfwrite` body, segment 3 (`Zlib.Proof.GzwriteApiFwrite2`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- Statements 7.. of the annotated `gzfwrite` body (after `len = nitems * size;`). -/
def gzwaFwriteTail2 : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzfwrite.body with
  | .block ss => ss.drop 7
  | _ => []

/-- Named continuation: `if (size && len / size != nitems) { gz_error(…, "request does not fit in a size_t");
return 0; } return len ? gz_write(state, buf, len) / size : 0;` from `len = nitems * size` (mod `2^64`). -/
def GzwaFwriteIfHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (size nitems : BitVec 64) (k : ContPost) (m3 : Mem),
    GzwaPre prog gEnv m0 os0 3 GzwaExtraFwrite m os [bufPtr, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0] →
    ValScalarTyped (.typedef "voidpc" CTy.void.const_.ptr) bufPtr →
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    LibGlobalsOk prog gEnv m0 os0 m3 os →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzfwrite (GzwaPost prog gEnv m0 os0 3 GzwaRetU64) m os
      [bufPtr, .int .u64 size, .int .u64 nitems, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
          ("len", .int .u64 (nitems * size), .typedef "z_size_t" (.int .u64)),
          ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))),
          ("nitems", .int .u64 nitems, .typedef "z_size_t" (.int .u64)),
          ("size", .int .u64 size, .typedef "z_size_t" (.int .u64)),
          ("buf", bufPtr, .typedef "voidpc" CTy.void.const_.ptr)],
        stack := [], mem := m3, os := os } gzwaFwriteTail2

/-- Segment 3 of `gzfwrite`: `len = nitems * size;`. -/
theorem gzwa_fwrite_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} (HI : GzwaFwriteIfHyp prog gEnv m0 os0 contracts) :
    GzwaFwriteTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw bufPtr size nitems k m3 hpre hbufT hinv0 hmode hlib3 F he hrest3 hk
  dsimp only [gzwaFwriteTail, gzwriteTU_fn_gzfwrite, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBinary
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, vcIntBinOp, valIntNum, Sem.ofIntCast]
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, vcCast_int rfl ?_⟩
  simp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨_, rfl⟩, vcBindVal_u64 fun bv hbv => ?_⟩
  subst hbv
  simp only [string_beq_eq_decide, decide_true, decide_false, ↓reduceIte, RegEnv.set, String.reduceEq,
    Bool.false_eq_true]
  exact HI m os gw bufPtr size nitems k m3 hpre hbufT hinv0 hmode hlib3 F he hrest3 hk

end Zlib.Proof.GzwriteApi
