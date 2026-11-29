import Zlib.Proof.GzreadLookSpec

/-! # `gz_look`: callee environment, top-level assembly and the `strm` declaration
(`Zlib.Proof.GzreadLookVC1`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_look`; the inflate entry points come from `FrozenInflateExportSpecs`. -/
noncomputable def gzLookSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_room
      (GzRoomPre prog gEnv m0 os0) (GzRoomPost prog)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "inflateInit2_" => some I2.spec.toSafeSpec
  | "inflateReset" => some hi.inflateReset.spec.toSafeSpec
  | "gz_avail" => some A.spec
  | "gz_room" => some R.spec.toSafeSpec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | "malloc" => some (mallocSpec h.prog_fns_malloc fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | "free" => some (freeSpec h.prog_fns_free fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | "memcpy" => some (memcpySpec h.prog_fns_memcpy fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | _ => none

/-- The statements of the `gz_look` body block (no stack variables, no loops). -/
def gzLookBodyList : List AnnStmt :=
  match annotateCStmt {} gzreadTU_fn_gz_look.body with
  | .block l => l
  | _ => []

/-- Remaining VC of `gz_look` after `z_streamp strm = &(state->strm);`. -/
def GzLookRestVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
    { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
        ("state", .ptr gz 0, gzLookStateTy)],
      stack := [], mem := m, os := os }
    (gzLookBodyList.drop 1)

theorem gzLook_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : GzLookRestVC prog strict contracts gEnv k m os gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzreadTU_fn_gz_look m os [.ptr gz 0]) (annotateCStmt {} gzreadTU_fn_gz_look.body) := by
  dsimp only [gzreadTU_fn_gz_look, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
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

/-- The post-declaration VC of `gz_look` in both modes. -/
structure GzLookBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop where
  safe : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzLookRestVC prog false specs.toContracts gEnv
      (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid
  term : ∀ m os (gw : GzWitness), GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
    GzLookRestVC prog true specs.toTermSpecs.toContracts gEnv
      (fnEntryPost gzreadTU_fn_gz_look (FrozenGzLookPost prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid

theorem gz_look_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : GzLookBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_look
      (annotateCStmt {} gzreadTU_fn_gz_look.body) (annotateCStmt {} gzreadTU_fn_gz_look.body)
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, rfl, _⟩ := hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_look.name ++ prog.globalEnv) gzreadTU_fn_gz_look.retTy _
      (fnEntryState gzreadTU_fn_gz_look m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_look.name = [] from h.prog_fnStatics_gz_look, List.nil_append,
      h.base.globalEnv_eq]
    exact gzLook_decl h (V.safe m os gw hpre0)
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_look.name ++ prog.globalEnv) gzreadTU_fn_gz_look.retTy _
      (fnEntryState gzreadTU_fn_gz_look m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_look.name = [] from h.prog_fnStatics_gz_look, List.nil_append,
      h.base.globalEnv_eq]
    exact gzLook_decl h (V.term m os gw hpre0 hbud)

/-- `gz_look` as the `gz_look` field of `FrozenGzreadSpecs`, from its post-declaration VC. -/
noncomputable def gzLookSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    {P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) P2)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_room
      (GzRoomPre prog gEnv m0 os0) (GzRoomPost prog))
    (V : GzLookBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzLookSpecs h userExt hi I2 A R)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0) :=
  gzLookSpecOfVC h userExt (gzLookSpecs h userExt hi I2 A R) {} {} (gz_look_vcFnSafeSplit h _ V)

end Zlib.Proof
