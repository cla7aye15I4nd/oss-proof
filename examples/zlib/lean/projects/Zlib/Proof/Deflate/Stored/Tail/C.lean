import Zlib.Proof.Deflate.Stored.Tail.A

/-!
# `deflate_stored` tail segment C: decomposition, second `high_water` update (`Zlib.Proof.DeflateStoredTailC`)

`(dsTailRest).drop 4 = [C0, C1, C2, C3] ++ [dsT2] ++ R`: `C0..C3` are `have = window_size - strstart`, the
second slide, the `have` clamp and `if (have) { read_buf(...); ... }`; `dsT2` is the second `high_water`
update (proved here, as for segment A); `R` is the final section.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Precondition of the `high_water` statement for an arbitrary target predicate `P`. -/
def DsHwPre (prog : Prog) (stBid : BlockId) (P : SymState → Prop) (s : SymState) : Prop :=
  s.stack = [] ∧ s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
  (∃ hw ss, readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "high_water" = some hw ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss) ∧
  (∃ sb soff, sb ≠ stBid ∧ TypedCell prog.tags s.mem (.ptr sb soff) (.structTy "z_stream_s")) ∧
  TypedCell prog.tags s.mem (.ptr stBid 0) (.structTy "internal_state") ∧
  ∀ m', DsHwStep prog.tags stBid s.mem m' → P { s with mem := m' }

theorem ds_t2_vc_gen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {s : SymState}
    {stBid : BlockId} {P : SymState → Prop}
    (hA1 : DsHwPre prog stBid P s) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := P } s dsT2 := by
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


theorem dsTailRestC_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsTailRest prog gEnv m0 os0).drop 4 =
      [(dsTailRest prog gEnv m0 os0).getD 4 .nop, (dsTailRest prog gEnv m0 os0).getD 5 .nop,
       (dsTailRest prog gEnv m0 os0).getD 6 .nop, (dsTailRest prog gEnv m0 os0).getD 7 .nop] ++
      ([dsT2] ++ (dsTailRest prog gEnv m0 os0).drop 9) := rfl

/-- Facts established by the fill section (for the final `if`): input remaining means at least a window's
worth of unemitted bytes, and for a flush other than `Z_NO_FLUSH`/`Z_FINISH` with no input left the window
holds unemitted bytes. -/
def DsFillFacts (prog : Prog) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (m : Mem) : Prop :=
  ∀ sb soff ai ss bs wsz,
    readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz →
    (0 < ai → (wsz : Int) ≤ ss - bs) ∧
    (flush.toInt ≠ 0 → flush.toInt ≠ 4 → ai = 0 → (ss : Int) ≠ bs)

/-- State after the fill section and the second `high_water` update. -/
def DsTailD (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  DsTailB prog gEnv m0 os0 s0 stBid flush s ∧ s.regs.lookup "last" = some (.int .i32 0, .int .i32) ∧
  (∀ x, x ∈ (["have", "min_block", "left", "len"] : List String) →
    ∃ v : Val, s.regs.lookup x = some (v, .int .u32)) ∧
  DsFillFacts prog stBid flush s.mem

/-- Obligation (tail segment C1): the fill section up to the second `high_water` update. -/
def DsTailC1VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailC prog gEnv m0 os0 s0 stBid flush s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsHwPre prog stBid (DsTailD prog gEnv m0 os0 s0 stBid flush) } s
      [(dsTailRest prog gEnv m0 os0).getD 4 .nop, (dsTailRest prog gEnv m0 os0).getD 5 .nop,
       (dsTailRest prog gEnv m0 os0).getD 6 .nop, (dsTailRest prog gEnv m0 os0).getD 7 .nop]

/-- Obligation (tail segment C2): the final section and the return value. -/
def DsTailC2VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailD prog gEnv m0 os0 s0 stBid flush s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s ((dsTailRest prog gEnv m0 os0).drop 9)

theorem dsTailCVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hC1 : DsTailC1VC h userExt) (hC2 : DsTailC2VC h userExt) : DsTailCVC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hc hR
  rw [dsTailRestC_shape]
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (hC1 K s0 s stBid flush mb used hr0 hs0 hent hc hR)
    (fun s' hs' => vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) ?_
      (fun s'' hs'' => hC2 K s0 s'' stBid flush mb used hr0 hs0 hent hs'' hR))
  obtain ⟨r, stk, m, os⟩ := s'
  have hstk : stk = [] := hs'.1
  subst hstk
  rw [vcStmtListGen_singleton_mk]
  exact ds_t2_vc_gen h userExt hs'

end Zlib.Proof
