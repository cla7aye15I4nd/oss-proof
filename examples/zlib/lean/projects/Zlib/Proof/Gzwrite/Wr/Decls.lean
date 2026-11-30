import Zlib.Proof.Gzwrite.Wr.Base
import Zlib.Proof.Gzlib.SeekRew
import Zlib.Proof.Gzwrite.StepLocal

/-! # `gz_write` body, segments 1-2 (`Zlib.Proof.GzwriteWrDecls`)

`gzww_write_vc`: the `vcFn` of `gz_write` against the corrected `GzWritePreT` (W3) / coherent `GzWritePostC` (W1),
for any loop annotation `L` (loop 0 = the small-copy `for (;;)`, loop 1 = the large-write `do … while (len)`), proved
for the declarations `z_size_t put = len; z_off64_t room; int ret;` and `if (len == 0) return 0;` (identity step),
from the named continuation `GzwwRestHyp`: the statements after it (`gzwwRest L`), from the explicit state
`len ≠ 0`, `put = len`, the `GzWritePreT` facts. -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Annotation of `gz_write` with loop annotations `L` (no stack slots, no joins). -/
def gzwwCfg (L : Nat → Option LoopAnn) : AnnConfig := { loops := L }

/-- Statements 4.. of the annotated `gz_write` body (after `if (len == 0) return 0;`). -/
def gzwwRest (L : Nat → Option LoopAnn) : List AnnStmt :=
  match annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body with
  | .block ss => ss.drop 4
  | _ => []

abbrev gzwwStTy : CTy := .typedef "gz_statep" (.ptr gzStateAnonTy)

/-- Registers after the declarations. -/
abbrev gzwwRegs (gz : BlockId) (bufPtr : Val) (len put : BitVec 64) (room ret : Val) : RegEnv :=
  [("ret", ret, .int .i32), ("room", room, .typedef "z_off64_t" (.int .i64)),
    ("put", .int .u64 put, .typedef "z_size_t" (.int .u64)),
    ("len", .int .u64 len, .typedef "z_size_t" (.int .u64)), ("buf", bufPtr, .typedef "voidpc" CTy.void.const_.ptr),
    ("state", .ptr gz 0, gzwwStTy)]

/-- Named continuation: the rest of `gz_write` from the state after `if (len == 0) return 0;`. -/
def GzwwRestHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) (k : ContPost),
    GzWritePreT prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → len ≠ 0 →
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gw.gzBid bufPtr len len .undef .undef, stack := [], mem := m, os := os } (gzwwRest L)

/-- `return 0` without any effect meets the coherent `gz_write` post. -/
theorem gzww_post_zero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gw : GzWitness} {bufPtr : Val} {len : BitVec 64}
    (hstep : GzWriteStepPre prog gEnv m0 os0 m os gw) :
    GzWritePostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] (.int .u64 0) m os := by
  have F := gzw_frozenStep_refl hstep
  refine ⟨⟨⟨gw, bufPtr, len, 0, gw, rfl, rfl, by simp, F.1⟩, gw, bufPtr, len, gw, rfl, F⟩, fun gw1 b1 l1 hargs hs1 => ?_⟩
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hg, rfl, hl⟩ := hargs
  have : gw1 = gw := gzww_gw_unique hs1.2.1 hstep.2.1 hg.symm hs1.2.2.1
  subst this
  exact ⟨gw1, rfl, F, id⟩

theorem gzww_write_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) (L : Nat → Option LoopAnn)
    (HR : GzwwRestHyp prog gEnv m0 os0 specs.toContracts L) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_write (annotateCStmt (gzwwCfg L) gzwriteTU_fn_gz_write.body)
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .typedef "z_size_t" (.int .u64)) rfl rfl rfl]
  rintro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨⟨gw, bufPtr, len, rfl, hstep, _, _⟩, _⟩ := hpre
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gz_write" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gz_write, List.nil_append]
  dsimp only [gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    gzwwCfg]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  gz_only_decls
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  have e : BitVec.ofNat 64 len.toNat = len := by rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq len
  refine ⟨rfl, ⟨_, rfl⟩, vcBindVal_u64 fun bv' hbv' => ?_⟩
  have hbv'' : bv' = len := hbv'.trans e
  subst hbv''
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  try simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  try simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk]
  unfold vcStmtGen; unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩; unfold vcExprR
  dsimp only
  have hua : IntKind.u64.usualArith IntKind.i32 = .u64 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, true_and]
  have h0 : (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt).toNat = 0 := by decide
  rw [h0]
  by_cases hc : cmpOrd BinOp.eq (bv'.toNat : Int) ((0 : Nat) : Int) = true
  · simp only [hc, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    unfold vcStmtGen; rw [vcExprR_lit_mk]
    refine vcReturn_int (k := .u64) rfl ?_
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact gzww_post_zero hstep
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hz : bv' ≠ 0 := fun h => hc (by subst h; decide)
    refine vcBranch_int_eq_zero rfl ?_
    exact HR m os gw bufPtr bv' _ hpre0 hz hstep rfl

end Zlib.Proof.GzwriteWr
