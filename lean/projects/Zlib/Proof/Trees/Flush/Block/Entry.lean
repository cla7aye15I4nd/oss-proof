import Zlib.Proof.Trees.Flush.Block.Arith
import Zlib.Proof.Trees.Flush.Block.Inv

/-!
# `_tr_flush_block`: function entry and local declarations (`Zlib.Proof.TreesFlushBlockEntry`)

`trFlushBlock_vcFn_of_rest` discharges the function entry and the three local declarations
(`opt_lenb`, `static_lenb`, `max_blindex = 0`) and reduces the body VC to `TfbRestObl`: the VC of
the remaining four statements (`if (s->level > 0) … else …`, the three-arm block choice,
`init_block(s)`, `if (last) bi_windup(s)`) from the state `tfbState0` with continuation `tfbK`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxHeartbeats 1600000

/-- Top-level statements of the annotated body. -/
def tfbBody : List AnnStmt :=
  match trFlushBlockAnn with
  | .block ss => ss
  | _ => []

/-- The four statements after the local declarations. -/
def tfbRest : List AnnStmt := tfbBody.drop 2

/-- Parameter registers at function entry. -/
def tfbParamRegs (stBid : BlockId) (bufPtr : Val) (storedLen : BV64) (last : BV32) : RegEnv :=
  [("last", .int .i32 last, .int .i32),
   ("stored_len", .int .u64 storedLen, .typedef "ulg" (.int .u64)),
   ("buf", bufPtr, .ptr (.typedef "charf" (.int .i8))),
   ("s", .ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))]

/-- Registers after the local declarations (`max_blindex = 0`, `opt_lenb`, `static_lenb` undefined). -/
def tfbRegs0 (stBid : BlockId) (bufPtr : Val) (storedLen : BV64) (last : BV32) : RegEnv :=
  ("max_blindex", .int .i32 (BitVec.ofInt IntKind.i32.bits 0), .int .i32) ::
  ("static_lenb", .undef, .typedef "ulg" (.int .u64)) ::
  ("opt_lenb", .undef, .typedef "ulg" (.int .u64)) ::
  tfbParamRegs stBid bufPtr storedLen last

/-- Continuation of the body statements (block exit, then function exit into `post`). -/
def tfbK (post : Val → Mem → OSState → Prop) : ContPost :=
  { normal := fun s' => post .void (s'.exitBlock 4 0).exitFn (s'.exitBlock 4 0).os
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := post
    onGoto := fun _ _ => False }

/-- The VC of the four statements after the declarations. -/
def TfbRestObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m : Mem) (os : OSState) (dw : DeflateWitness) (bufPtr : Val) (storedLen : BV64) (last : BV32),
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbK (FrozenTrFlushBlockPost prog gEnv m0 os0 m os
        [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last]))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbRest

theorem trFlushBlock_vcFn_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hrest : TfbRestObl h userExt) :
    vcFn prog zlibPointerConfig (trFlushBlockSpecEnv h userExt)
      treesTU_fn__tr_flush_block trFlushBlockAnn
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ hwt _ hpre
  have hpre' := hpre
  rcases hpre' with ⟨_, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, _, _, _, _,
    rfl, _, rfl, _⟩
  have hbt : ValScalarTyped (.ptr (.typedef "charf" (.int .i8))) bufPtr :=
    hwt ({ name := "buf", ty := (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr }, bufPtr)
      (by simp [treesTU_fn__tr_flush_block])
  have hr := hrest m os dw bufPtr storedLen last hpre hbt
  dsimp only [treesTU_fn__tr_flush_block, trFlushBlockAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_none_mk]
  refine ⟨by simp; decide, by simp; decide, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨by simp; decide, by simp; decide, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  dsimp only [CTy.stripConst]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide,
    rfl, ⟨_, rfl⟩, fun _ hsx => ?_⟩
  subst hsx; rw [vcDeclList_nil_mk]; dsimp only
  exact hr

end Zlib.Proof.TreesFlushBlock
