import Zlib.Proof.Deflate.Stored.Tail.H

/-!
# `deflate_stored` tail segment C2b-then: `len = MIN(left, have); last = ...;` (`Zlib.Proof.DeflateStoredTailI`)

The two register statements of the final block are proved; `_tr_stored_block(...); s->block_start += len;
flush_pending(s->strm);` is the narrower obligation `DsTailEmitVC` from the state `DsTailG`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsT13Len : AnnStmt := .expr (.assign .eq (.var "len")
  (CExpr.cond (.binary .gt (CExpr.var "left").paren (CExpr.var "have").paren)
    (CExpr.var "have").paren (CExpr.var "left").paren).paren)

def dsT13Last : AnnStmt := .expr (.assign .eq (.var "last")
  ((((CExpr.binary .eq (.var "flush") (.lit 4)).logAnd
      (CExpr.binary .eq (((CExpr.var "s").arrow "strm").arrow "avail_in") (.lit 0))).logAnd
    (CExpr.binary .eq (.var "len") (.var "left"))).cond (.lit 1) (.lit 0)))

def dsT13Rest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match dsT13Body prog gEnv m0 os0 with
  | .block (_ :: _ :: t) => t
  | _ => []

theorem dsT13Body_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsT13Body prog gEnv m0 os0 = .block (dsT13Len :: dsT13Last :: dsT13Rest prog gEnv m0 os0) := rfl

theorem ds_last_val (X : Prop) [Decidable X] :
    (if (if X then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 then BitVec.ofInt IntKind.i32.bits 1
      else BitVec.ofInt IntKind.i32.bits 0) = if X then 1 else 0 := by
  by_cases hx : X
  · simp only [hx, ↓reduceIte]; decide
  · simp only [hx, ↓reduceIte]; decide

/-- State after `len = MIN(left, have); last = ...;` (`n`: the register count at the block entry). -/
def DsTailG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ (r0 : RegEnv) (lenv lft hv lastv : BitVec IntKind.u32.bits) (ai : Nat),
    DsTailF prog gEnv m0 os0 s0 stBid flush (SymState.mk r0 [] s.mem s.os) ∧
    DsT13At prog stBid flush true (SymState.mk r0 [] s.mem s.os) ∧
    s.stack = [] ∧ r0.length = n ∧
    s.regs = (r0.set "len" (.int .u32 lenv) (.int .u32)).set "last" (.int .i32 lastv) (.int .i32) ∧
    r0.lookup "left" = some (.int .u32 lft, .int .u32) ∧ r0.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    (∃ sb soff, readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai) ∧
    lenv.toNat = min lft.toNat hv.toNat ∧
    lastv = if (flush.toInt = 4 ∧ ai = 0) ∧ lenv.toNat = lft.toNat then 1 else 0

/-- Obligation (C2b emit): `_tr_stored_block(s, (charf *)s->window + s->block_start, len, last);
s->block_start += len; flush_pending(s->strm);` and the block exit, ending in `DsTailE`. -/
def DsTailEmitVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailG prog gEnv m0 os0 s0 stBid flush n s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := fun t => DsTailE prog gEnv m0 os0 s0 stBid flush (t.exitBlock n 0) } s
      (dsT13Rest prog gEnv m0 os0)

theorem dsTailThenVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hEm : DsTailEmitVC h userExt) : DsTailThenVC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hf hc hR
  obtain ⟨r, stk, m, os⟩ := s
  have hf0 := hf
  obtain ⟨hd, hv, mbk, lft, hH, hM, hL, _⟩ := hf
  obtain ⟨⟨hstk, _, hsr, hfr, _, _, _, hst, _, _, _, _, _, _⟩, hlast0, hregs, _⟩ := hd
  simp only at hstk hsr hfr hst hH hM hL hlast0 hregs
  subst hstk
  obtain ⟨_, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut', hstd, _, _, _, _, _, _, _,
    hinvm, _, aiR, _⟩ := hst
  subst hstd
  have hstrm_m := hinvm.1.2.2.2.2.2.2.2.1
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl aiR
  have hAt : (BitVec.ofNat IntKind.u32.bits aIn).toNat = aIn := ds_toNat_ofNat32 aIn hai32
  rw [dsT13Body_shape, vcStmtGen_block_cons_mk]
  have e : dsT13Len :: dsT13Last :: dsT13Rest prog gEnv m0 os0 =
      [dsT13Len, dsT13Last] ++ dsT13Rest prog gEnv m0 os0 := rfl
  rw [e]
  refine vcStmtListGen_append (J := DsTailG prog gEnv m0 os0 s0 dw.stBid flush r.length)
    (fun _ => rfl) (fun _ => rfl) ?_
    (fun s' hs' => hEm (dsBlockK K r.length) s0 s' dw.stBid flush mb used r.length hr0 hs0 hent hs' hR)
  rw [vcStmtListGen_cons_mk]
  obtain ⟨vlen, hlen0⟩ := hregs "len" (by simp)
  -- statement `last = ...`, for any value of `len`
  have hrest : ∀ lenv : BitVec IntKind.u32.bits, lenv.toNat = min lft.toNat hv.toNat →
      vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
        { dsBlockK K r.length with normal := DsTailG prog gEnv m0 os0 s0 dw.stBid flush r.length }
        (SymState.mk (r.set "len" (.int .u32 lenv) (.int .u32)) [] m os) [dsT13Last] := by
    intro lenv elen
    rw [vcStmtListGen_singleton_mk]
    have l_last : (r.set "len" (.int .u32 lenv) (.int .u32)).lookup "last" = some (.int .i32 0, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlast0
    have l_fl : (r.set "len" (.int .u32 lenv) (.int .u32)).lookup "flush" = some (.int .i32 flush, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hfr
    have l_s : (r.set "len" (.int .u32 lenv) (.int .u32)).lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
    have l_len : (r.set "len" (.int .u32 lenv) (.int .u32)).lookup "len" = some (.int .u32 lenv, .int .u32) :=
      RegEnv.lookup_set_eq _ hlen0
    have l_left : (r.set "len" (.int .u32 lenv) (.int .u32)).lookup "left" = some (.int .u32 lft, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hL
    unfold dsT13Last
    refine ds_assign_i32_q l_last (dsEval_cond (dsEval_logAnd_dec (dsEval_logAnd_dec
      (dsEval_bin (op := .eq) (dsEval_var_mk l_fl rfl Val.noConfusion) (dsEval_lit (n := 4)) rfl rfl trivial
        (ds_v_eq_i32 flush 4 (by decide) (by decide)))
      (fun _ => dsEval_bin (op := .eq) (dsEval_arrow_strm_mk h l_s hstrm_m rfl (by decide) hai_rf)
        (dsEval_lit (n := 0)) rfl rfl trivial (ds_v_eq0 _)))
      (fun _ => dsEval_bin (op := .eq) (dsEval_var_mk l_len rfl Val.noConfusion)
        (dsEval_var_mk l_left rfl Val.noConfusion) rfl rfl trivial (ds_v_eq _ _))) dsEval_lit dsEval_lit) ?_
    intro w hw
    rw [ds_i32_cast_id] at hw
    refine ⟨r, lenv, lft, hv, w, aIn, hf0, hc, rfl, rfl, rfl, hL, hH, ⟨sbL, soffL, hstrm_m, aiR⟩, elen, ?_⟩
    rw [hw, ds_last_val]
    split <;> split <;> first | rfl | (exfalso; rw [hAt] at *; simp_all)
  -- statement `len = MIN(left, have);`
  have hgt := dsEval_bin (op := .gt) (prog := prog) (cfg := zlibPointerConfig)
    (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m os)
    (dsEval_paren (dsEval_var_mk hL rfl Val.noConfusion)) (dsEval_paren (dsEval_var_mk hH rfl Val.noConfusion))
    rfl rfl trivial (ds_v_gt _ _)
  unfold dsT13Len
  by_cases hcl : hv.toNat < lft.toNat
  · refine ds_assign_u32_q hlen0 (dsEval_paren (dsEval_cond_t hgt (ds_ite01_ne hcl)
      (dsEval_paren (dsEval_var_mk hH rfl Val.noConfusion)))) ?_
    intro w hw
    exact hrest w (by rw [hw, ds_u32_cast_toNat]; omega)
  · refine ds_assign_u32_q hlen0 (dsEval_paren (dsEval_cond_f hgt (ds_ite01_eq hcl)
      (dsEval_paren (dsEval_var_mk hL rfl Val.noConfusion)))) ?_
    intro w hw
    exact hrest w (by rw [hw, ds_u32_cast_toNat]; omega)

end Zlib.Proof
