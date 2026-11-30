import Zlib.Proof.Gzread.Fetch.Spec
import Zlib.Proof.Gzread.Look.VC.VC1

/-! # `gz_fetch`: annotation config, the two declarations, and the spec from the post-declaration VC
(`Zlib.Proof.GzreadFetchVC1`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrFetchCfg (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnConfig :=
  { loops := fun i => if i = 0 then some ⟨inv, meas⟩ else none }

def gzrFetchBodyList (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match annotateCStmt (gzrFetchCfg inv meas) gzreadTU_fn_gz_fetch.body with
  | .block l => l
  | _ => []

/-- Registers after `unsigned room; z_streamp strm = &(state->strm);`. -/
abbrev gzrFetchRegs (gz : BlockId) (room : Val) : RegEnv :=
  [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
    ("room", room, .int .u32), ("state", .ptr gz 0, gzLookStateTy)]

/-- Remaining VC of `gz_fetch` after the declarations. -/
def GzrFetchRestVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
    { regs := gzrFetchRegs gz .undef, stack := [], mem := m, os := os } ((gzrFetchBodyList inv meas).drop 2)

theorem gzr_fetch_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : GzrFetchRestVC prog strict contracts gEnv inv meas k m os gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzreadTU_fn_gz_fetch m os [.ptr gz 0])
      (annotateCStmt (gzrFetchCfg inv meas) gzreadTU_fn_gz_fetch.body) := by
  unfold GzrFetchRestVC gzrFetchBodyList at H
  dsimp only [gzreadTU_fn_gz_fetch, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrFetchCfg,
    fnEntryState] at H ⊢
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp only [decl_sz_int], by simp only [decl_al_int], rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_addrOf_mk, vcExprL_paren_mk,
    vcExprL_arrow_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  rw [vcCast_ptr]
  have hpc : vcPureCast? (CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr).stripConst
      (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
      some (Val.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
  rw [hpc]
  dsimp only
  have hszp : max 1 (sizeofTy prog.tags gzLookStrmTy) < ptrDiffLimit := by
    rw [← sizeofTy_unqual]; exact of_eq_true (decl_sz_ptr _ _)
  have halp : 0 < max 1 (alignofTy prog.tags gzLookStrmTy) := by
    rw [← alignofTy_unqual]; exact of_eq_true (decl_al_ptr _ _)
  refine ⟨hszp, halp, rfl, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  rw [vcBindVal_ptr]
  intro off' hoff'
  subst hoff'
  simp only [vcDeclList_nil_mk]
  exact H

/-- The post-declaration VC of `gz_fetch` in both modes (against the coherent post); the safe and
the terminating mode may use different loop annotations. -/
structure GzrFetchBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (invS : SymState → Nat → SymState → Prop) (measS : SymState → Nat)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop where
  safe : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzrFetchRestVC prog false specs.toContracts gEnv invS measS
      (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid
  term : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
    GzrFetchRestVC prog true specs.toTermSpecs.toContracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid

theorem gzr_fetch_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    {invS : SymState → Nat → SymState → Prop} {measS : SymState → Nat}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (V : GzrFetchBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs invS measS inv meas) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_fetch
      (annotateCStmt (gzrFetchCfg invS measS) gzreadTU_fn_gz_fetch.body)
      (annotateCStmt (gzrFetchCfg inv meas) gzreadTU_fn_gz_fetch.body)
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, rfl, _⟩ := hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_fetch.name ++ prog.globalEnv) gzreadTU_fn_gz_fetch.retTy _
      (fnEntryState gzreadTU_fn_gz_fetch m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_fetch.name = [] from h.prog_fnStatics_gz_fetch, List.nil_append,
      h.base.globalEnv_eq]
    exact gzr_fetch_decl h (V.safe m os gw hpre0)
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_fetch.name ++ prog.globalEnv) gzreadTU_fn_gz_fetch.retTy _
      (fnEntryState gzreadTU_fn_gz_fetch m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_fetch.name = [] from h.prog_fnStatics_gz_fetch, List.nil_append,
      h.base.globalEnv_eq]
    exact gzr_fetch_decl h (V.term m os gw hpre0 hbud)

/-- Callee environment of `gz_fetch`: `gz_look` against the pre-tied `GzrLookAt`, `gz_decomp` against its coherent post,
`gz_load` against `FrozenGzLoadPostCoh`, `gz_room`, `gz_error`. -/
noncomputable def gzrFetchSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (GzrLookAt prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0))
    (LD : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_room
      (GzRoomPre prog gEnv m0 os0) (GzRoomPost prog)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_look" => some L.spec
  | "gz_decomp" => some D.spec
  | "gz_load" => some LD.spec
  | "gz_room" => some R.spec.toSafeSpec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | _ => none

/-- `gz_fetch` against `FrozenGzFetchPostCoh`, from its post-declaration VC. -/
noncomputable def gzrFetchSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (invS : SymState → Nat → SymState → Prop) (measS : SymState → Nat)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (V : GzrFetchBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs invS measS inv meas) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzrFetchSpecCohOfVC h userExt specs _ _ (gzr_fetch_vcFnSafeSplit h specs V)

end Zlib.Proof.Gzread
