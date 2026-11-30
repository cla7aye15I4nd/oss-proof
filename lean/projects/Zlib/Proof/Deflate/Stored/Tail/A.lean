import Zlib.Proof.Deflate.Stored.Tail.Post

/-!
# `deflate_stored` tail segment A2: `if (s->high_water < s->strstart) s->high_water = s->strstart;`
(`Zlib.Proof.DeflateStoredTailA`)

Segment A1 (`if (used) { ... }`) ends in `DsTailA1`: the invariant may be broken only by
`high_water < strstart`, which is expressed by asking for `DsTailB` after the `high_water` fix (`DsHwStep`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsT2 : AnnStmt :=
  .ifStmt (.binary .lt ((CExpr.var "s").arrow "high_water") ((CExpr.var "s").arrow "strstart"))
    (.expr (.assign .eq ((CExpr.var "s").arrow "high_water") ((CExpr.var "s").arrow "strstart"))) none

theorem dsT2_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsTailRest prog gEnv m0 os0).getD 1 .nop = dsT2 := rfl

theorem ds_v_lt_64_32 (x : BitVec IntKind.u64.bits) (y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .lt .u64 x .u32 y).2 = (.int .i32 (if x.toNat < y.toNat then 1 else 0), .int .i32) := by
  have hx : BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x) = x := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hy : (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)).toNat = y.toNat := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (by decide))
  show (Val.int .i32 (if cmpOrd .lt (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x)))
      (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  have hy2 : valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)) = (y.toNat : Int) := by
    show ((BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)).toNat : Int) = _
    rw [hy]
  have hx2 : valIntNum .u64 x = (x.toNat : Int) := rfl
  rw [hx, hy2, hx2]
  simp [cmpOrd]

/-- Effect of `if (s->high_water < s->strstart) s->high_water = s->strstart;` on memory. -/
def DsHwStep (tags : TypeEnv) (stBid : BlockId) (m m' : Mem) : Prop :=
  ∃ hw ss, readNatField? tags m (.ptr stBid 0) "internal_state" "high_water" = some hw ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    ((ss ≤ hw ∧ m' = m) ∨
     (hw < ss ∧ MemMutRange m m' stBid 5952 5960 ∧
      readNatField? tags m' (.ptr stBid 0) "internal_state" "high_water" = some ss ∧
      ∀ fld, fld ≠ "high_water" → readField? tags m' (.ptr stBid 0) "internal_state" fld =
        readField? tags m (.ptr stBid 0) "internal_state" fld))

/-- State after `if (used) { ... }`: `DsTailB` holds once `high_water` is raised to `strstart`. -/
def DsTailA1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  s.stack = [] ∧ s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
  (∃ hw ss, readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "high_water" = some hw ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss) ∧
  (∃ sb soff, sb ≠ stBid ∧ TypedCell prog.tags s.mem (.ptr sb soff) (.structTy "z_stream_s")) ∧
  TypedCell prog.tags s.mem (.ptr stBid 0) (.structTy "internal_state") ∧
  ∀ m', DsHwStep prog.tags stBid s.mem m' → DsTailB prog gEnv m0 os0 s0 stBid flush { s with mem := m' }

/-- Obligation (tail segment A1): `if (used) { ... }`. -/
def DsTailA1VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s3 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailM1 prog gEnv m0 os0 s0 s3 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailA1 prog gEnv m0 os0 s0 stBid flush } s3
      [(dsTailRest prog gEnv m0 os0).getD 0 .nop]

theorem ds_t2_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {s0 s : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hA1 : DsTailA1 prog gEnv m0 os0 s0 stBid flush s) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailB prog gEnv m0 os0 s0 stBid flush } s dsT2 := by
  obtain ⟨hstk, hsr, ⟨hw, ss, hhw, hss⟩, ⟨sb, soff, hsbst, htcz⟩, htcs, hk⟩ := hA1
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hstk hsr hhw hss htcz htcs hk
  subst hstk
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨_, hhw_rf⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hhw
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have hhw64 : (BitVec.ofNat IntKind.u64.bits hw).toNat = hw := by
    obtain ⟨h64, _⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hhw
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h64 (by decide))
  have hss' : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (show ss < 2 ^ IntKind.u32.bits from hss32)
  unfold dsT2
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .lt)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hhw_rf)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
      rfl rfl trivial (ds_v_lt_64_32 _ _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hlt := ds_ite_ne' hb
    rw [hhw64, hss'] at hlt
    have zs := TypedCell.to_structAt_empty hokz htcz
    have ss0 := TypedCell.to_structAt_empty hok htcs
    have sh0 := SymHeap2.init (os := os) hsbst zs ss0
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl ss0
      (by deflate_schema_field_tac) (by decide) ?_
    refine vcExprR_arrow_readField?_schema hok hsr (by decide) List.not_mem_nil rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hss_rf ?_
    refine StructAt.vc_write_match_at (fld := "high_water") ss0 (by deflate_schema_field_tac) rfl (by decide)
      (fun _ hp => absurd hp List.not_mem_nil) ?_
    refine vcCast_of_pure rfl ?_
    refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut => ?_⟩
    have sh1 := sh0.step_writeField2 (fld := "high_water") (by deflate_schema_field_tac) hs' hmut
    have hcs := internalStateSchemaComplete_of_init h
    refine hk m' ⟨hw, ss, hhw, hss, Or.inr ⟨hlt, hmut, ?_, fun fld hf => sh1.readField?_unchanged2 hcs rfl
      (by simp [hf])⟩⟩
    have hrf := hs'.readField?_eq (fld := "high_water") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readNatField?; rw [hrf]
    simp [ofIntCast, IntKind.signed]
    have : ss < 4294967296 := hss32
    omega
  · have hge := ds_ite_eq' hb
    rw [hhw64, hss'] at hge
    exact hk m ⟨hw, ss, hhw, hss, Or.inl ⟨by omega, rfl⟩⟩

theorem dsTailAVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hA1 : DsTailA1VC h userExt) : DsTailAVC h userExt := by
  intro K s0 s3 stBid flush mb used hr0 hs0 hent hm hR
  have e : [(dsTailRest prog gEnv m0 os0).getD 0 .nop, (dsTailRest prog gEnv m0 os0).getD 1 .nop] =
      [(dsTailRest prog gEnv m0 os0).getD 0 .nop] ++ [(dsTailRest prog gEnv m0 os0).getD 1 .nop] := rfl
  rw [e]
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (hA1 K s0 s3 stBid flush mb used hr0 hs0 hent hm hR)
    (fun s' hs' => ?_)
  rw [dsT2_eq]
  obtain ⟨r, stk, m, os⟩ := s'
  have hstk : stk = [] := hs'.1
  subst hstk
  rw [vcStmtListGen_singleton_mk]
  exact ds_t2_vc h userExt hs'

end Zlib.Proof
