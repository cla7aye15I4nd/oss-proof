import Zlib.Proof.Deflate.Stored.Tail.G

/-!
# `deflate_stored` tail segment A1: `if (used) { ... }` (`Zlib.Proof.DeflateStoredTailH`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsA1Body (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match (dsTailRest prog gEnv m0 os0).getD 0 .nop with
  | .ifStmt _ b _ => b
  | _ => .nop

def dsA1Inner (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match dsA1Body prog gEnv m0 os0 with
  | .block (i :: _) => i
  | _ => .nop

def dsA1a (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match dsA1Inner prog gEnv m0 os0 with
  | .ifStmt _ a _ => a
  | _ => .nop

def dsA1bc (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match dsA1Inner prog gEnv m0 os0 with
  | .ifStmt _ _ (some b) => b
  | _ => .nop

def dsA1d : AnnStmt := .expr (.assign .eq ((CExpr.var "s").arrow "block_start") ((CExpr.var "s").arrow "strstart"))

theorem dsA1_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsTailRest prog gEnv m0 os0).getD 0 .nop = .ifStmt (.var "used") (dsA1Body prog gEnv m0 os0) none := rfl

theorem dsA1Body_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsA1Body prog gEnv m0 os0 = .block [dsA1Inner prog gEnv m0 os0, dsA1d] := rfl

theorem dsA1Inner_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsA1Inner prog gEnv m0 os0 = .ifStmt (.binary .ge (.var "used") ((CExpr.var "s").arrow "w_size"))
      (dsA1a prog gEnv m0 os0) (some (dsA1bc prog gEnv m0 os0)) := rfl

/-! ## Facts at the tail entry -/

theorem ds_m1_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s3 : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hs0 : s0.stack = [])
    (hm : DsTailM1 prog gEnv m0 os0 s0 s3) :
    s3.stack = [] ∧ s3.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    DsTailSt prog gEnv m0 os0 s0.mem s3.mem s3.os stBid flush := by
  obtain ⟨s2, ⟨⟨_, hstk, hreg, _, _⟩, l, stB, fl, mb', _, _, hs0s, hs0f, _, hL, _⟩, hm3, hos3, hstk3, _,
    hregs3, _⟩ := hm
  have e1 : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have e2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  have hq := hs0s.symm.trans e1
  have hq2 := hs0f.symm.trans e2
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hq
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hq2
  subst hq hq2
  refine ⟨hstk3.trans (hstk.trans hs0), ?_, ?_⟩
  · rw [hregs3 "s" (by decide), hreg "s" (by simp [dsLoopLocals])]; exact e1
  · rw [hm3, hos3]; exact ds_tailSt_of_loop hL

/-! ## State predicates and obligations of segment A1 -/

/-- Entry of the `if (used)` body. -/
def DsA1Pre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (s : SymState)
    (u : BitVec IntKind.u32.bits) : Prop :=
  DsTailM1 prog gEnv m0 os0 s0 s ∧ s.regs.lookup "used" = some (.int .u32 u, .int .u32) ∧ u ≠ 0

/-- The effect of `s->block_start = s->strstart`. -/
def DsBsStep (tags : TypeEnv) (stBid : BlockId) (m m' : Mem) : Prop :=
  ∃ ss, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    MemMutRange m m' stBid 152 160 ∧
    readIntField? tags m' (.ptr stBid 0) "internal_state" "block_start" = some (ss : Int) ∧
    ∀ fld, fld ≠ "block_start" → readField? tags m' (.ptr stBid 0) "internal_state" fld =
      readField? tags m (.ptr stBid 0) "internal_state" fld

/-- State before `s->block_start = s->strstart` (sub-segment d): `DsTailA1` holds after the write. -/
def DsA1Q (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  s.stack = [] ∧ s.regs.length = n ∧ s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
  (∃ ss, readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss) ∧
  (∃ sb soff, sb ≠ stBid ∧ TypedCell prog.tags s.mem (.ptr sb soff) (.structTy "z_stream_s")) ∧
  TypedCell prog.tags s.mem (.ptr stBid 0) (.structTy "internal_state") ∧
  ∀ m', DsBsStep prog.tags stBid s.mem m' → DsTailA1 prog gEnv m0 os0 s0 stBid flush { s with mem := m' }

/-- Obligation (A1, no input used, a pure state implication): `used == 0` leaves the loop-exit state, which
satisfies `DsTailA1`. -/
def DsTailNoUsedOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s3 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailM1 prog gEnv m0 os0 s0 s3 → s3.regs.lookup "used" = some (.int .u32 0, .int .u32) →
    DsTailA1 prog gEnv m0 os0 s0 stBid flush s3

/-- Obligation (A1 sub-segment a): `used >= w_size`: `matches = 2; zmemcpy(window, next_in - w_size, w_size);
strstart = w_size; insert = strstart;`. -/
def DsTailA1aVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used u : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsA1Pre prog gEnv m0 os0 s0 s u →
    (∀ wsz, readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz → wsz ≤ u.toNat) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsA1Q prog gEnv m0 os0 s0 stBid flush s.regs.length } s (dsA1a prog gEnv m0 os0)

/-- Obligation (A1 sub-segments b and c): `used < w_size`: the conditional slide (b), then
`zmemcpy(window + strstart, next_in - used, used); strstart += used; insert += MIN(...)` (c). -/
def DsTailA1bcVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used u : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsA1Pre prog gEnv m0 os0 s0 s u →
    (∀ wsz, readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz → u.toNat < wsz) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsA1Q prog gEnv m0 os0 s0 stBid flush s.regs.length } s (dsA1bc prog gEnv m0 os0)

/-- Obligation (A1 sub-segment d): `s->block_start = s->strstart;` and the block exit. -/
def DsTailA1dVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (n : Nat),
    DsA1Q prog gEnv m0 os0 s0 stBid flush n s →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := fun t => DsTailA1 prog gEnv m0 os0 s0 stBid flush (t.exitBlock n 0) } s dsA1d

/-! ## Assembly -/

/-- The continuation of a block entered with `n` registers and an empty stack (its `normal` is replaced). -/
def dsBlockK (K : ContPost) (n : Nat) : ContPost where
  normal _ := True
  onBreak s' := K.onBreak (s'.exitBlock n 0)
  onContinue s' := K.onContinue (s'.exitBlock n 0)
  onReturn := K.onReturn
  onGoto lbl s' := K.onGoto lbl (s'.exitBlock n 0)

theorem dsTailA1VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (ha : DsTailA1aVC h userExt) (hbc : DsTailA1bcVC h userExt) (hd : DsTailA1dVC h userExt)
    (hno : DsTailNoUsedOk prog gEnv m0 os0) : DsTailA1VC h userExt := by
  intro K s0 s3 stBid flush mb used hr0 hs0 hent hm hR
  obtain ⟨r, stk, m, os⟩ := s3
  have hm' := hm
  obtain ⟨s2, _, _, _, _, _, hregs3, u0, u, aIn, _, hu, _⟩ := hm'
  obtain ⟨hstk, hsr, hT⟩ := ds_m1_facts hr0 hs0 hm
  simp only at hstk hsr hT hu
  subst hstk
  rw [dsA1_shape, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_var_mk (prog := prog) (cfg := zlibPointerConfig) (contracts := (dsSpecs h userExt).toContracts)
      (baseEnv := gEnv) (stk := []) (m := m) (os := os) hu rfl Val.noConfusion)
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · -- the body
    have hpre : DsA1Pre prog gEnv m0 os0 s0 (SymState.mk r [] m os) u := ⟨hm, hu, hb⟩
    obtain ⟨_, dw, sb, soff, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, _, hinv, _⟩ := hT
    obtain ⟨wsz, _, _, _, _, hwz, _, _, _, _, hw15, _, _, _⟩ := ds_inv_win hinv
    rw [← hstd] at hwz
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hwz32, hwz_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hwz
    have eW : (BitVec.ofNat IntKind.u32.bits wsz).toNat = wsz := ds_toNat_ofNat32 wsz hwz32
    rw [dsA1Body_shape, vcStmtGen_block_cons_mk]
    have e2 : [dsA1Inner prog gEnv m0 os0, dsA1d] = [dsA1Inner prog gEnv m0 os0] ++ [dsA1d] := rfl
    rw [e2]
    refine vcStmtListGen_append (J := DsA1Q prog gEnv m0 os0 s0 stBid flush r.length)
      (fun _ => rfl) (fun _ => rfl) (ds_list_single ?_) (fun s' hs' => ds_list_single ?_)
    · rw [dsA1Inner_shape, vcStmtGen_ifStmt_some_mk]
      refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
        (dsEval_bin (op := .ge) (prog := prog) (cfg := zlibPointerConfig)
          (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m os)
          (dsEval_var_mk hu rfl Val.noConfusion)
          (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hwz_rf)
          rfl rfl trivial (ds_v_ge _ _))
      subst hs hmv hmh hv' ht
      unfold vcBranch vcTruthy
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have hx := ds_ite_ne' hc
        rw [eW] at hx
        exact ha _ s0 _ stBid flush mb used u hr0 hs0 hent hpre
          (fun w e => by rw [Option.some.inj (e.symm.trans hwz)]; exact hx) hR
      · have hx := ds_ite_eq' hc
        rw [eW] at hx
        exact hbc _ s0 _ stBid flush mb used u hr0 hs0 hent hpre
          (fun w e => by rw [Option.some.inj (e.symm.trans hwz)]; omega) hR
    · exact hd (dsBlockK K r.length) s0 s' stBid flush r.length hs'
  · have h0 : u = 0 := Classical.byContradiction hb
    subst h0
    exact hno s0 _ stBid flush mb used hr0 hs0 hent hm hu

/-! ## Sub-segment d: `s->block_start = s->strstart;` -/

theorem ds_i64_of_u32 (ss : Nat) (h : ss < 2 ^ 32) :
    (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ss))).toInt = ss := by
  rw [ds_vin_u32_ofNat ss h]
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)

theorem dsTailA1dVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DsTailA1dVC h userExt := by
  intro K s0 s stBid flush n hq
  obtain ⟨r, stk, m, os⟩ := s
  obtain ⟨hstk, hlen, hsr, ⟨ss, hss⟩, ⟨sb, soff, hsbst, htcz⟩, htcs, hk⟩ := hq
  simp only at hstk hlen hsr hss htcz htcs hk
  subst hstk
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have zs := TypedCell.to_structAt_empty hokz htcz
  have ss0 := TypedCell.to_structAt_empty hok htcs
  have sh0 := SymHeap2.init (os := os) hsbst zs ss0
  unfold dsA1d
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl ss0
    (by deflate_schema_field_tac) (by decide) ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) List.not_mem_nil rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  refine StructAt.vc_write_match_at (fld := "block_start") ss0 (by deflate_schema_field_tac) rfl (by decide)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut => ?_⟩
  have sh1 := sh0.step_writeField2 (fld := "block_start") (by deflate_schema_field_tac) hs' hmut
  have hcs := internalStateSchemaComplete_of_init h
  show DsTailA1 prog gEnv m0 os0 s0 stBid flush ((SymState.mk r [] m' os).exitBlock n 0)
  rw [SymState.exitBlock_self_ds (SymState.mk r [] m' os) (S := 0) hlen rfl]
  refine hk m' ⟨ss, hss, hmut, ?_, fun fld hf => sh1.readField?_unchanged2 hcs rfl (by simp [hf])⟩
  have hrf := hs'.readField?_eq (fld := "block_start") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  unfold readIntField?; rw [hrf]
  simp only [bind, Option.bind, ofIntCast]
  rw [ds_i64_of_u32 ss hss32]

end Zlib.Proof
