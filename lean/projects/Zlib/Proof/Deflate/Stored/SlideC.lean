import Zlib.Proof.Deflate.Stored.SlideB

/-!
# `deflate_stored` C1 slide end: the statements (`Zlib.Proof.DeflateStoredSlideC`)

`if (s->matches < 2) s->matches++; have += s->w_size; if (s->insert > s->strstart) s->insert = s->strstart;`
from `DsSl3` (after the proved slide copy); the block exit is the pure obligation `DsTailSlideBEndOk`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_sz_uInt (tags : TypeEnv) : sizeofTy tags (.typedef "uInt" (.int .u32)) = 4 := by
  rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32

theorem ds_rf_mm32 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m' : Mem} {b : BlockId} {lo hi : Nat} {blk : Block}
    {fld : String} {off : Nat}
    (hf : internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩)
    (hmut : MemMutRange m m' b lo hi) (hb : m.blocks b = some blk) (hsz : off + 4 ≤ blk.size)
    (hdisj : hi ≤ off ∨ off + 4 ≤ lo) :
    readField? prog.tags m' (.ptr b 0) "internal_state" fld = readField? prog.tags m (.ptr b 0) "internal_state" fld :=
  ds_rf_mm h hf hmut hb (by rw [show (⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩ : FieldDesc).ty =
    .typedef "uInt" (.int .u32) from rfl, ds_sz_uInt]; exact hsz)
    (by rw [show (⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩ : FieldDesc).ty =
    .typedef "uInt" (.int .u32) from rfl, ds_sz_uInt]; exact hdisj)

/-- Effect of `if (s->insert > s->strstart) s->insert = s->strstart;` (`iN`, `ssN`: the two fields). -/
def DsInsClamp (tags : TypeEnv) (stBid : BlockId) (iN ssN : Nat) (m1 m2 : Mem) : Prop :=
  (ssN < iN ∧ MemMutRange m1 m2 stBid 5932 5936 ∧
    readNatField? tags m2 (.ptr stBid 0) "internal_state" "insert" = some ssN ∧
    ∀ fld, fld ≠ "insert" → readField? tags m2 (.ptr stBid 0) "internal_state" fld =
      readField? tags m1 (.ptr stBid 0) "internal_state" fld) ∨
  (iN ≤ ssN ∧ m2 = m1)

/-- `have += s->w_size; if (s->insert > s->strstart) s->insert = s->strstart;` -/
theorem ds_slB_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {Q : SymState → Prop}
    {r : RegEnv} {m1 : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64} {hv : BitVec IntKind.u32.bits}
    {wsz iN ssN : Nat}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hH : r.lookup "have" = some (.int .u32 hv, .int .u32))
    (hws : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hins : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "insert" = some iN)
    (hss : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ssN)
    (hsbS : sb ≠ stBid)
    (htcz : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s"))
    (htcs : TypedCell prog.tags m1 (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ m2, DsInsClamp prog.tags stBid iN ssN m1 m2 →
      Q (SymState.mk (r.set "have" (.int .u32 (hv + BitVec.ofNat IntKind.u32.bits wsz)) (.int .u32)) [] m2 os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := Q } (SymState.mk r [] m1 os) [dsSlHv, dsSlIns] := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws
  obtain ⟨hins32, hins_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hins
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  rw [vcStmtListGen_cons_mk]
  unfold dsSlHv
  refine ds_addEq_u32_stmt hH
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hws_rf) rfl ?_
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  unfold dsSlIns
  have hsr' : (r.set "have" (.int .u32 (hv + BitVec.ofNat IntKind.u32.bits wsz)) (.int .u32)).lookup "s" =
      some (.ptr stBid 0, dsSPtrTy) := by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .gt) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (dsEval_arrow_mk hok hsr' (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hins_rf)
      (dsEval_arrow_mk hok hsr' (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
      rfl rfl trivial (ds_v_gt _ _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  have hiT := ds_toNat_ofNat32 iN hins32
  have hsT := ds_toNat_ofNat32 ssN hss32
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    rw [hiT, hsT] at hx
    have zs := TypedCell.to_structAt_empty hokz htcz
    have ss0 := TypedCell.to_structAt_empty hok htcs
    have sh0 := SymHeap2.init (os := os) hsbS zs ss0
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt hsr' (by decide) List.not_mem_nil rfl rfl sh0.s2
      (by deflate_schema_field_tac) (by decide) ?_
    refine vcExprR_arrow_readField?_schema hok hsr' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hss_rf ?_
    refine StructAt.vc_write_match_at (fld := "insert") sh0.s2 (by deflate_schema_field_tac) rfl (by decide)
      (fun _ hp => absurd hp List.not_mem_nil) ?_
    refine vcCast_of_pure rfl ?_
    refine ⟨⟨_, rfl⟩, fun m2 _ hs2 hmut2 => ?_⟩
    have sh2 := sh0.step_writeField2 (fld := "insert") (by deflate_schema_field_tac) hs2 hmut2
    have hrfI := sh2.s2.readField?_eq (fld := "insert") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    refine hk m2 (Or.inl ⟨hx, hmut2, ?_, fun fld hf => sh2.readField?_unchanged2 hcs rfl (by simp [hf])⟩)
    unfold readNatField?; rw [hrfI]
    simp only [bind, Option.bind, ofIntCast]
    exact congrArg some (by rw [ds_u32_cast_toNat, hsT])
  · have hx := ds_ite_eq' hb
    rw [hiT, hsT] at hx
    exact hk m1 (Or.inr ⟨by omega, rfl⟩)

end Zlib.Proof
