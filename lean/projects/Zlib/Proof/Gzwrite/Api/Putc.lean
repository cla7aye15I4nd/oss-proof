import Zlib.Proof.Gzwrite.Api.Setp

/-! # `gzputc` body, segment 1 (`Zlib.Proof.GzwriteApiPutc`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwaPutcCfg : AnnConfig := { stkVars := ["buf"] }

theorem gzwa_putc_sz (tags : TypeEnv) : max 1 (sizeofTy tags ((CTy.int .u8).array (some 1))) < ptrDiffLimit := by
  rw [sizeofTy_array_some, sizeofTy_int, ptrDiffLimit_val]; decide

theorem gzwa_putc_al (tags : TypeEnv) : 0 < max 1 (alignofTy tags ((CTy.int .u8).array (some 1))) := by
  rw [alignofTy_array, alignofTy_int]; decide

/-- Statements 2.. of the annotated `gzputc` body (after `unsigned have; unsigned char buf[1];`). -/
def gzwaPutcRest : List AnnStmt :=
  match annotateCStmt gzwaPutcCfg gzwriteTU_fn_gzputc.body with
  | .block ss => ss.drop 2
  | _ => []

/-- Named continuation: `gzputc` after its first two declarations (the stack slot `buf` at block `bid`). -/
def GzwaPutcRestHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (file : Val) (c : BitVec 32) (k : ContPost)
    (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags ((CTy.int .u8).array (some 1))) = 0),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraI32 m os [file, .int .i32 c] →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzputc (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [file, .int .i32 c]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := [("have", .undef, .int .u32), ("c", .int .i32 c, .int .i32),
          ("file", file, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [("buf", bid, (CTy.int .u8).array (some 1))],
        mem := allocAt m bid hle (max 1 (sizeofTy prog.tags ((CTy.int .u8).array (some 1))))
          (max 1 (alignofTy prog.tags ((CTy.int .u8).array (some 1)))) .rw .stack base (fun _ => .undef)
          (gzwa_putc_sz prog.tags) (gzwa_putc_al prog.tags) hba,
        os := os } gzwaPutcRest

theorem gzwa_putc_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HR : GzwaPutcRestHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzputc (annotateCStmt gzwaPutcCfg gzwriteTU_fn_gzputc.body)
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, file, hfile, hcase⟩ := hpre
  obtain ⟨c, rfl⟩ : ∃ c : BitVec 32, args = [file, .int .i32 c] := by
    rcases hcase with ⟨_, hx⟩ | ⟨_, _, _, _, _, _, hx, _⟩ <;> exact hx
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzputc" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzputc, List.nil_append]
  have HR' := HR m os file c
  unfold gzwaPutcRest at HR'
  dsimp only [gzwriteTU_fn_gzputc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    gzwaPutcCfg] at HR' ⊢
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have e1 : List.elem "have" ["buf"] = false := by decide
  have e2 : List.elem "buf" ["buf"] = true := by decide
  have e3 : List.elem "state" ["buf"] = false := by decide
  have e4 : List.elem "strm" ["buf"] = false := by decide
  simp only [e1, e2, e3, e4, ↓reduceIte, Bool.false_eq_true] at HR' ⊢
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk, vcDeclList_stk_none_mk]
  refine ⟨gzwa_putc_sz prog.tags, gzwa_putc_al prog.tags, rfl, fun bid hle base hba => ?_⟩
  dsimp only
  simp only [vcDeclList_nil_mk]
  simp only [List.drop] at HR'
  exact HR' _ bid hle base hba hpre0 rfl

end Zlib.Proof.GzwriteApi
