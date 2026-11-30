import Zlib.Proof.Gzread.DecompSpec
import Zlib.Proof.Gzread.DecompInfl
import Zlib.Proof.Gzread.Look.VC.VC1

/-! # `gz_decomp`: annotation config, the three declarations, and the spec from the post-declaration VC
(`Zlib.Proof.GzreadDecompVC1`) -/

/-! ## Hand-off: proving `GzrDecompBodyVC` (for the `GzreadDc*` agent)

1. Read first: this file (`GzrDecompBodyVC`, `GzrDecompRestVC`, `gzrDecompRegs`, `gzrDecompSpecs`), then
   `GzreadDecompVC2` (`gzr_decomp_had`: `had = strm->avail_out`, reduces `GzrDecompRestVC` to the list after
   the `had` store), `GzreadDecompLoop` (`gzr_decomp_loop`: the `do … while` rule, one iteration `HB` + entry `HI`),
   `GzreadDecompMeas` (`gzrDecompMeas` and `gzr_decompMeas_iter` / `_inflate` / `_read`), `GzreadDecompInfl`
   (`GzrInflatePostL`, `gzr_strmMsgSafe_after_inflate`), and `GzreadPostsCoh` (`FrozenGzDecompPostCoh`).
2. `inv` / `meas` are free in `GzrDecompBodyVC`: instantiate `meas s` as `gzrDecompMeas rb aout ain` read from `s`
   (read budget, `strm.avail_out`, `strm.avail_in`), and `inv s0 n s` as: same register file / empty stack,
   `GzReadStepPre` at `s.mem` for the entry witness with stream `iw'`, `had` = entry `avail_out`,
   `next_out = out + (had - avail_out)`, bytes `[out, next_out)` initialized, `n = meas s` (strict) .
3. One iteration: `gz_avail` (spec `FrozenGzAvailPostE`, take `GzrAvailAt` for the coherent witness), `gz_error`
   (`GzErrorCorePost`), `inflate` against `GzrInflatePostL` (progress: `InflatePost`'s
   `r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut` and the no-flush return-set clause).
4. Statements look sufficient to me; the only delicate point is `Z_DATA_ERROR`'s `gz_error(…, strm->msg)`,
   whose message precondition comes from `InflatePost`'s msg clause (global ro C string) plus the second
   conjunct of `GzrInflatePostL`. -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrDecompCfg (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : AnnConfig :=
  { loops := fun i => if i = 0 then some ⟨inv, meas⟩ else none }

def gzrDecompBodyList (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : List AnnStmt :=
  match annotateCStmt (gzrDecompCfg inv meas) gzreadTU_fn_gz_decomp.body with
  | .block l => l
  | _ => []

/-- Registers after `int ret = Z_OK; unsigned had; z_streamp strm = &(state->strm);`. -/
abbrev gzrDecompRegs (gz : BlockId) (had ret : Val) : RegEnv :=
  [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
    ("had", had, .int .u32), ("ret", ret, .int .i32), ("state", .ptr gz 0, gzLookStateTy)]

/-- Remaining VC of `gz_decomp` after the declarations. -/
def GzrDecompRestVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (k : ContPost)
    (m : Mem) (os : OSState) (gz : BlockId) : Prop :=
  vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
    { regs := gzrDecompRegs gz .undef (.int .i32 0), stack := [], mem := m, os := os } ((gzrDecompBodyList inv meas).drop 3)

theorem gzr_decomp_decl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : GzrDecompRestVC prog strict contracts gEnv inv meas k m os gz) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      (fnEntryState gzreadTU_fn_gz_decomp m os [.ptr gz 0])
      (annotateCStmt (gzrDecompCfg inv meas) gzreadTU_fn_gz_decomp.body) := by
  unfold GzrDecompRestVC gzrDecompBodyList at H
  dsimp only [gzreadTU_fn_gz_decomp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrDecompCfg,
    fnEntryState] at H ⊢
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  dsimp only [CTy.stripConst, List.lookup]
  apply vcCast_i32
  refine ⟨by rw [sizeofTy_int, ptrDiffLimit_val]; decide, by rw [alignofTy_int]; decide, rfl, vst_int _,
    vcBindVal_int_intro ?_⟩
  rw [vcDeclList_nil_mk, contPost_normal_mk]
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

/-- The post-declaration VC of `gz_decomp` in both modes (against the coherent post). -/
structure GzrDecompBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop where
  safe : ∀ m os (gw : GzWitness), GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzrDecompRestVC prog false specs.toContracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid
  term : ∀ m os (gw : GzWitness), GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
    GzrDecompRestVC prog true specs.toTermSpecs.toContracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid

theorem gzr_decomp_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (V : GzrDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs inv meas) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_decomp
      (annotateCStmt (gzrDecompCfg inv meas) gzreadTU_fn_gz_decomp.body)
      (annotateCStmt (gzrDecompCfg inv meas) gzreadTU_fn_gz_decomp.body)
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, _, _, _, rfl, _⟩ := hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_decomp.name ++ prog.globalEnv) gzreadTU_fn_gz_decomp.retTy _
      (fnEntryState gzreadTU_fn_gz_decomp m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_decomp.name = [] from h.prog_fnStatics_gz_decomp, List.nil_append,
      h.base.globalEnv_eq]
    exact gzr_decomp_decl h (V.safe m os gw hpre0)
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_decomp.name ++ prog.globalEnv) gzreadTU_fn_gz_decomp.retTy _
      (fnEntryState gzreadTU_fn_gz_decomp m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_decomp.name = [] from h.prog_fnStatics_gz_decomp, List.nil_append,
      h.base.globalEnv_eq]
    exact gzr_decomp_decl h (V.term m os gw hpre0 hbud)

/-- Callee environment of `gz_decomp`: `gz_avail` (pre-tied), `inflate` against `GzrInflatePostL`, `gz_error`. -/
noncomputable def gzrDecompSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_avail" => some A.spec
  | "inflate" => some Inf.spec.toSafeSpec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | _ => none

/-- `gz_decomp` against `FrozenGzDecompPostCoh`, from its post-declaration VC. -/
noncomputable def gzrDecompSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
    (V : GzrDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs inv meas) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzrDecompSpecCohOfVC h userExt specs _ _ (gzr_decomp_vcFnSafeSplit h specs V)

end Zlib.Proof.Gzread
