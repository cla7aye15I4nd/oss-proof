import Zlib.Proof.Deflate.Stored.Tail.F

/-!
# `deflate_stored` tail segment C1: the fill section (`Zlib.Proof.DeflateStoredTailG`)

`have = window_size - strstart; if (avail_in > have && block_start >= w_size) { slide }
if (have > avail_in) have = avail_in; if (have) { read_buf ...; strstart += have; insert += ...; }`

The register statements and the conditions are proved here; the slide body and the fill body are the
narrower obligations `DsTailSlideVC` and `DsTailFillVC`, and the two no-op paths are the pure state
implications `DsTailNoFillOk`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsC4 : AnnStmt := .expr (.assign .eq (.var "have") (.cast (.int .u32)
  (CExpr.binary .sub ((CExpr.var "s").arrow "window_size") ((CExpr.var "s").arrow "strstart")).paren))

def dsC5Cond : CExpr := (CExpr.binary .gt (((CExpr.var "s").arrow "strm").arrow "avail_in") (.var "have")).logAnd
  (CExpr.binary .ge ((CExpr.var "s").arrow "block_start") (.cast (.int .i64) ((CExpr.var "s").arrow "w_size")))

def dsC5Body (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match (dsTailRest prog gEnv m0 os0).getD 5 .nop with
  | .ifStmt _ b _ => b
  | _ => .nop

def dsC6 : AnnStmt := .ifStmt (CExpr.binary .gt (.var "have") (((CExpr.var "s").arrow "strm").arrow "avail_in"))
  (.expr (.assign .eq (.var "have") (((CExpr.var "s").arrow "strm").arrow "avail_in"))) none

def dsC7Body (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match (dsTailRest prog gEnv m0 os0).getD 7 .nop with
  | .ifStmt _ b _ => b
  | _ => .nop

theorem dsC1_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    [(dsTailRest prog gEnv m0 os0).getD 4 .nop, (dsTailRest prog gEnv m0 os0).getD 5 .nop,
       (dsTailRest prog gEnv m0 os0).getD 6 .nop, (dsTailRest prog gEnv m0 os0).getD 7 .nop] =
      [dsC4] ++ ([.ifStmt dsC5Cond (dsC5Body prog gEnv m0 os0) none] ++
        ([dsC6] ++ [.ifStmt (.var "have") (dsC7Body prog gEnv m0 os0) none])) := rfl

/-! ## Register-only changes -/

/-- `DsTailC` after `have = v`. -/
theorem ds_tailC_setHave {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 : SymState} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    (hc : DsTailC prog gEnv m0 os0 s0 stBid flush (SymState.mk r stk m os)) (v : BitVec IntKind.u32.bits) :
    DsTailC prog gEnv m0 os0 s0 stBid flush
      (SymState.mk (r.set "have" (.int .u32 v) (.int .u32)) stk m os) := by
  obtain ⟨hb, hl, hf⟩ := hc
  have hpres := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨ds_tailB_regs hb (fun y a _ _ => RegEnv.lookup_set_ne _ _ _ (Ne.symm a)) (fun x hx => ?_),
    (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hl, hf⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨vh, hvh⟩ := hpres "have" (by simp)
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, RegEnv.lookup_set_eq _ hvh⟩
  · obtain ⟨w, hw⟩ := hpres "min_block" (by simp)
    exact ⟨w, (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hw⟩
  · obtain ⟨w, hw⟩ := hpres "left" (by simp)
    exact ⟨w, (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hw⟩

theorem ds_list_single {strict : Bool} {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState} {st : AnnStmt}
    (h : vcStmtGen strict prog cfg contracts baseEnv retTy k s st) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s [st] := by
  obtain ⟨r, stk, m, os⟩ := s
  rw [vcStmtListGen_singleton_mk]; exact h

/-! ## State predicates of the fill section -/

/-- After `have = window_size - strstart`. -/
def DsC1A (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  DsTailC prog gEnv m0 os0 s0 stBid flush s ∧
  ∃ (hv : BitVec IntKind.u32.bits) (ws ss : Nat), s.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "window_size" = some ws ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    hv.toNat = ws - ss

/-- The slide condition `avail_in > have && block_start >= w_size` at a state. -/
def DsC5At (prog : Prog) (stBid : BlockId) (b : Bool) (s : SymState) : Prop :=
  ∀ (hv : BitVec IntKind.u32.bits) sb soff ai (bs : Int) wsz,
    s.regs.lookup "have" = some (.int .u32 hv, .int .u32) →
    readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
    readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bs →
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz →
    ((hv.toNat < ai ∧ (wsz : Int) ≤ bs) ↔ b = true)

/-- After the (possible) slide: `have = window_size - strstart`, and input exceeding `have` means
`block_start < w_size`. -/
def DsC1B (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  DsTailC prog gEnv m0 os0 s0 stBid flush s ∧
  ∃ (hv : BitVec IntKind.u32.bits) (ws ss : Nat), s.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "window_size" = some ws ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    hv.toNat = ws - ss ∧
    ∀ sb soff ai (bs : Int) wsz,
      readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
      readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bs →
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz →
      hv.toNat < ai → bs ≤ wsz

/-- After `if (have > avail_in) have = avail_in;`. -/
def DsC1C (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  DsTailC prog gEnv m0 os0 s0 stBid flush s ∧
  ∃ (hv : BitVec IntKind.u32.bits) (ws ss : Nat), s.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "window_size" = some ws ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    ∀ sb soff ai (bs : Int) wsz,
      readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai →
      readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bs →
      readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz →
      hv.toNat = min (ws - ss) ai ∧ (ws - ss < ai → bs ≤ wsz)

/-! ## Obligations -/

/-- Obligation (C1 slide): the body of `if (avail_in > have && block_start >= w_size)`. -/
def DsTailSlideVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsC1A prog gEnv m0 os0 s0 stBid flush s → DsC5At prog stBid true s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsC1B prog gEnv m0 os0 s0 stBid flush } s (dsC5Body prog gEnv m0 os0)

/-- Obligation (C1 fill): the body of `if (have)` (`read_buf`, `strstart += have`, `insert += ...`). -/
def DsTailFillVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (hv : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsC1C prog gEnv m0 os0 s0 stBid flush s →
    s.regs.lookup "have" = some (.int .u32 hv, .int .u32) → hv ≠ 0 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsHwPre prog stBid (DsTailD prog gEnv m0 os0 s0 stBid flush) } s
      (dsC7Body prog gEnv m0 os0)

/-- Obligation (C1 no fill, a pure state implication): with `have == 0` the state is ready for the
`high_water` update. -/
def DsTailNoFillOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsC1C prog gEnv m0 os0 s0 stBid flush s →
    s.regs.lookup "have" = some (.int .u32 0, .int .u32) →
    DsHwPre prog stBid (DsTailD prog gEnv m0 os0 s0 stBid flush) s

/-! ## Fact extraction -/

theorem ds_tailC_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 : SymState} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    (hc : DsTailC prog gEnv m0 os0 s0 stBid flush (SymState.mk r stk m os)) :
    stk = [] ∧ r.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    (∃ v : Val, r.lookup "have" = some (v, .int .u32)) ∧
    ∃ dw sb soff ai, stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some ai ∧
      TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧ sb ∉ dw.ownedList := by
  obtain ⟨⟨hstk, _, hsr, _, _, _, _, hT, _, _, _, _, _, hpres, _⟩, _, _⟩ := hc
  obtain ⟨_, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut', hstd, _, _, _, _, _, _, htc,
    hinvm, _, aiR, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT
  exact ⟨hstk, hsr, hpres "have" (by simp), dw, sbL, soffL, aIn, hstd, hinvm, hinvm.1.2.2.2.2.2.2.2.1, aiR,
    htc, hsbo⟩

theorem ds_inv_win {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw) :
    ∃ (wsz ws ss look : Nat) (bs : Int),
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsz ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "window_size" = some ws ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      ws = 2 * wsz ∧ wsz ≤ 32768 ∧ ss + look ≤ ws ∧ 0 ≤ (ss : Int) - bs ∧ (ss : Int) - bs ≤ 2 ^ 30 := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsz, _, winSize, _, w2, _, w4, _, w6, w7, _, w9,
    _, _, _, _, _, _, _, bsS, _, _, _, ssS, _, look, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5,
    _, _, _, _, _, _, _, _, _, _, _, l2, _, _, e5, e6, _⟩
  have hw15 : wsz ≤ 32768 := by
    rw [w7]; exact Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) w6) (by decide)
  exact ⟨wsz, winSize, ssS, look, bsS, w2, w4, q5, q1, w9, hw15, l2, e5, e6⟩

theorem ds_v_ge_i64 (a b : BitVec IntKind.i64.bits) :
    (vcIntBinOp .ge .i64 a .i64 b).2 = (.int .i32 (if b.toInt ≤ a.toInt then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .ge (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 a)))
      (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 b))) then 1 else 0), CTy.int .i32) = _
  simp [valIntNum, IntKind.signed, cmpOrd, BitVec.ofInt_toInt]

/-! ## Statement 4: `have = (unsigned)(s->window_size - s->strstart);` -/

theorem ds_c4_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {s0 s : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hc : DsTailC prog gEnv m0 os0 s0 stBid flush s) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsC1A prog gEnv m0 os0 s0 stBid flush } s dsC4 := by
  obtain ⟨r, stk, m, os⟩ := s
  obtain ⟨hstk, hsr, ⟨v0, hhave⟩, dw, sb, soff, ai, hstd, hinv, _, _⟩ := ds_tailC_facts hc
  subst hstk hstd
  obtain ⟨wsz, ws, ss, look, bs, _, hws, hss, _, e1, e2, e3, _, _⟩ := ds_inv_win hinv
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hws64, hws_rf⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hws
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have hwsT : (BitVec.ofNat IntKind.u64.bits ws).toNat = ws := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hws64
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hle : (BitVec.ofNat IntKind.u32.bits ss).toNat ≤ (BitVec.ofNat IntKind.u64.bits ws).toNat := by
    rw [hwsT, hssT]; omega
  unfold dsC4
  refine ds_assign_u32_q hhave (dsEval_cast_int (tk := .u32) (dsEval_paren (dsEval_bin (op := .sub)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hws_rf)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
    rfl rfl (ds_s_sub_64_32 _ _) (ds_v_sub_64_32 _ _ hle)))) ?_
  intro w hw
  have hdT : (BitVec.ofNat IntKind.u64.bits ((BitVec.ofNat IntKind.u64.bits ws).toNat -
      (BitVec.ofNat IntKind.u32.bits ss).toNat)).toNat = ws - ss := by
    rw [hwsT, hssT, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨ds_tailC_setHave hc w, w, ws, ss, RegEnv.lookup_set_eq _ hhave, hws, hss, ?_⟩
  rw [hw, ds_cast_u64_u32_small _ (by rw [hdT]; omega), hdT]

/-! ## Statement 5: the slide condition -/

theorem ds_c5_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler} (hS : DsTailSlideVC h userExt)
    {K : ContPost} {s0 s : SymState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hs0 : s0.stack = [])
    (hent : DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used)
    (h1 : DsC1A prog gEnv m0 os0 s0 stBid flush s)
    (hR : ∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsC1B prog gEnv m0 os0 s0 stBid flush } s
      (.ifStmt dsC5Cond (dsC5Body prog gEnv m0 os0) none) := by
  obtain ⟨r, stk, m, os⟩ := s
  have h1' := h1
  obtain ⟨hc, hv, ws, ss, hH, hws, hss, hhv⟩ := h1'
  obtain ⟨hstk, hsr, _, dw, sb, soff, ai, hstd, hinv, hstrm, hai, _⟩ := ds_tailC_facts hc
  simp only at hH hws hss
  subst hstk hstd
  obtain ⟨wsz, _, _, _, bs, hwz, _, _, hbs, _, hw15, _, _, _⟩ := ds_inv_win hinv
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hai
  obtain ⟨hwz32, hwz_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hwz
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64 hok rfl (by deflate_schema_field_tac) rfl hbs
  have eAi : (BitVec.ofNat IntKind.u32.bits ai).toNat = ai := ds_toNat_ofNat32 ai hai32
  have eA : (BitVec.ofInt IntKind.i64.bits bs).toInt = bs := BitVec.toInt_ofInt_eq_self (by decide) hb1 hb2
  have eB : (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits wsz))).toInt = wsz := by
    rw [ds_vin_u32_ofNat wsz hwz32]
    have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
    exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [vcStmtGen_ifStmt_none_mk]
  have hc5 := dsEval_logAnd_dec (prog := prog) (cfg := zlibPointerConfig)
    (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m os)
    (dsEval_bin (op := .gt) (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hai_rf)
      (dsEval_var_mk hH rfl Val.noConfusion) rfl rfl trivial (ds_v_gt _ _))
    (fun _ => dsEval_bin (op := .ge)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hbs_rf)
      (dsEval_cast_int (tk := .i64)
        (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hwz_rf))
      rfl rfl trivial (ds_v_ge_i64 _ _))
  unfold dsC5Cond
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_) hc5
  subst hs hmv hmh hv' ht
  have uniq : ∀ (hv' : BitVec IntKind.u32.bits) sb' soff' ai' (bs' : Int) wsz',
      r.lookup "have" = some (.int .u32 hv', .int .u32) →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags m (.ptr sb' soff') "z_stream_s" "avail_in" = some ai' →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs' →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsz' →
      hv' = hv ∧ ai' = ai ∧ bs' = bs ∧ wsz' = wsz := by
    intro hv' sb' soff' ai' bs' wsz' e1 e2 e3 e4 e5
    have es := e2.symm.trans hstrm
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    exact ⟨ds_reg_u32_uniq e1 hH, Option.some.inj (e3.symm.trans hai), Option.some.inj (e4.symm.trans hbs),
      Option.some.inj (e5.symm.trans hwz)⟩
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    rw [eAi, eA, eB] at hx
    refine hS K s0 _ dw.stBid flush mb used hr0 hs0 hent h1 ?_ hR
    intro hv' sb' soff' ai' bs' wsz' e1 e2 e3 e4 e5
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniq hv' sb' soff' ai' bs' wsz' e1 e2 e3 e4 e5
    exact ⟨fun _ => rfl, fun _ => hx⟩
  · have hx := ds_ite_eq' hb
    rw [eAi, eA, eB] at hx
    refine ⟨hc, hv, ws, ss, hH, hws, hss, hhv, fun sb' soff' ai' bs' wsz' e2 e3 e4 e5 hlt => ?_⟩
    obtain ⟨_, rfl, rfl, rfl⟩ := uniq hv sb' soff' ai' bs' wsz' hH e2 e3 e4 e5
    exact Int.le_of_lt (Int.not_le.mp (fun hle => hx ⟨hlt, hle⟩))

/-! ## Statement 6: `if (have > s->strm->avail_in) have = s->strm->avail_in;` -/

theorem ds_c6_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {s0 s : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (h2 : DsC1B prog gEnv m0 os0 s0 stBid flush s) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsC1C prog gEnv m0 os0 s0 stBid flush } s dsC6 := by
  obtain ⟨r, stk, m, os⟩ := s
  obtain ⟨hc, hv, ws, ss, hH, hws, hss, hhv, hlt⟩ := h2
  obtain ⟨hstk, hsr, _, dw, sb, soff, ai, hstd, _, hstrm, hai, _⟩ := ds_tailC_facts hc
  simp only at hH hws hss hlt
  subst hstk hstd
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hai
  have eAi : (BitVec.ofNat IntKind.u32.bits ai).toNat = ai := ds_toNat_ofNat32 ai hai32
  have uniq : ∀ sb' soff' ai',
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags m (.ptr sb' soff') "z_stream_s" "avail_in" = some ai' →
      sb' = sb ∧ soff' = soff ∧ ai' = ai := by
    intro sb' soff' ai' e2 e3
    have es := e2.symm.trans hstrm
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    exact ⟨rfl, rfl, Option.some.inj (e3.symm.trans hai)⟩
  unfold dsC6
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .gt) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m os)
      (dsEval_var_mk hH rfl Val.noConfusion) (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hai_rf)
      rfl rfl trivial (ds_v_gt _ _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    rw [eAi] at hx
    refine ds_assign_u32_q hH (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hai_rf) ?_
    intro w hw
    have ew : w.toNat = ai := by rw [hw, ds_u32_cast_toNat, eAi]
    refine ⟨ds_tailC_setHave hc w, w, ws, ss, RegEnv.lookup_set_eq _ hH, hws, hss,
      fun sb' soff' ai' bs' wsz' e2 e3 e4 e5 => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := uniq sb' soff' ai' e2 e3
    refine ⟨by rw [ew]; omega, fun hl => hlt sb' soff' ai' bs' wsz' e2 e3 e4 e5 (by omega)⟩
  · have hx := ds_ite_eq' hb
    rw [eAi] at hx
    refine ⟨hc, hv, ws, ss, hH, hws, hss, fun sb' soff' ai' bs' wsz' e2 e3 e4 e5 => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := uniq sb' soff' ai' e2 e3
    refine ⟨by omega, fun hl => hlt sb' soff' ai' bs' wsz' e2 e3 e4 e5 (by omega)⟩

/-! ## Statement 7: `if (have) { ... }` -/

theorem ds_c7_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hF : DsTailFillVC h userExt) (hN : DsTailNoFillOk prog gEnv m0 os0)
    {K : ContPost} {s0 s : SymState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hs0 : s0.stack = [])
    (hent : DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used)
    (h3 : DsC1C prog gEnv m0 os0 s0 stBid flush s)
    (hR : ∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsHwPre prog stBid (DsTailD prog gEnv m0 os0 s0 stBid flush) } s
      (.ifStmt (.var "have") (dsC7Body prog gEnv m0 os0) none) := by
  obtain ⟨r, stk, m, os⟩ := s
  have h3' := h3
  obtain ⟨hc, hv, _, _, hH, _⟩ := h3'
  have hstk := (ds_tailC_facts hc).1
  simp only at hH
  subst hstk
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_var_mk (prog := prog) (cfg := zlibPointerConfig) (contracts := (dsSpecs h userExt).toContracts)
      (baseEnv := gEnv) (stk := []) (m := m) (os := os) hH rfl Val.noConfusion)
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => hF K s0 _ stBid flush mb used hv hr0 hs0 hent h3 hH hb hR, fun hb => ?_⟩
  have h0 : hv = 0 := Classical.byContradiction hb
  subst h0
  exact hN s0 _ stBid flush mb used hr0 hs0 hent h3 hH

/-- Segment C1 from the slide and fill obligations and the no-fill implication. -/
theorem dsTailC1VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hS : DsTailSlideVC h userExt) (hF : DsTailFillVC h userExt) (hN : DsTailNoFillOk prog gEnv m0 os0) :
    DsTailC1VC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hc hR
  rw [dsC1_shape]
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (ds_list_single (ds_c4_vc h userExt hc))
    (fun s1 h1 => vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
      (ds_list_single (ds_c5_vc hS hr0 hs0 hent h1 hR))
      (fun s2 h2 => vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
        (ds_list_single (ds_c6_vc h userExt h2))
        (fun s3 h3 => ds_list_single (ds_c7_vc hF hN hr0 hs0 hent h3 hR))))

end Zlib.Proof
