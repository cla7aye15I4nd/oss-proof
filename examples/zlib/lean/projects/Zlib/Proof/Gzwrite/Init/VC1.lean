import Zlib.Proof.Gzwrite.Init.Spec
import Zlib.Proof.Gzwrite.Vacate.VC1

/-! # `gz_init`, segment 1: declarations and top-level assembly (`Zlib.Proof.GzwriteInitVC1`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzInitBodyList : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gz_init.body with
  | .block l => l
  | _ => []

abbrev gzInitRegs (gz : BlockId) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("ret", .undef, .int .i32), ("state", .ptr gz 0, gzwStateTy)]

/-- Remaining VC of `gz_init` after the two declarations. -/
def GzInitRestVC (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwKBlk k 1)
    { regs := gzInitRegs gz, stack := [], mem := m, os := os } (gzInitBodyList.drop 2)

theorem gzInit_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : GzInitRestVC prog contracts gEnv k m os gz) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzwriteTU_fn_gz_init m os [.ptr gz 0]) (annotateCStmt {} gzwriteTU_fn_gz_init.body) := by
  dsimp only [gzwriteTU_fn_gz_init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨of_eq_true (decl_sz_int _ _), of_eq_true (decl_al_int _ _), rfl, ?_⟩
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_addrOf_mk, vcExprL_paren_mk,
    vcExprL_arrow_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwStrmTy.stripConst (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
      some (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by rw [← sizeofTy_unqual]; exact of_eq_true (decl_sz_ptr _ _),
    by rw [← alignofTy_unqual]; exact of_eq_true (decl_al_ptr _ _), rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  simp only [vcDeclList_nil_mk]
  exact H

/-- The post-declaration VC of `gz_init`. -/
def GzInitBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzInitPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzInitRestVC prog specs.toContracts gEnv
      (fnEntryPost gzwriteTU_fn_gz_init (FrozenGzInitPostC prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
      m os gw.gzBid

theorem gz_init_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzInitBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gz_init
      (annotateCStmt {} gzwriteTU_fn_gz_init.body)
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0) := by
  rw [vcFn_nonVoid rfl rfl rfl]
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, rfl, _⟩ := hpre
  rw [vcStmt_eq_vcStmtGen, show prog.fnStatics gzwriteTU_fn_gz_init.name = [] from h.prog_fnStatics_gz_init,
    List.nil_append, h.base.globalEnv_eq]
  exact gzInit_decl h (V m os gw hpre0)

/-- `gz_init` from its post-declaration VC. -/
noncomputable def gzInitSpecOfBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzInitBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC prog gEnv m0 os0) :=
  gzInitSpecOfVCC h userExt specs {} (gz_init_vcFn h specs V)

end Zlib.Proof
