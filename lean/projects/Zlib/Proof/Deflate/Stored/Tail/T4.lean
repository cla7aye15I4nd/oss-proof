import Zlib.Proof.Deflate.Stored.Tail.B
import Zlib.Proof.Deflate.Stored.Body.A3P

/-!
# `deflate_stored` tail: the `flush` early return `return block_done;` (`Zlib.Proof.DeflateStoredTailT4`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_v_eq_i64 (a b : BitVec IntKind.i64.bits) :
    (vcIntBinOp .eq .i64 a .i64 b).2 = (.int .i32 (if a.toInt = b.toInt then 1 else 0), .int .i32) := by
  show (Val.int .i32 (if cmpOrd .eq (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 a)))
      (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 b))) then 1 else 0), CTy.int .i32) = _
  simp [valIntNum, IntKind.signed, cmpOrd, BitVec.ofInt_toInt]

/-- Obligation: the block post of the `block_done` return. -/
def DsBlockDoneVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailB prog gEnv m0 os0 s0 stBid flush s →
    s.regs.lookup "last" = some (.int .i32 0, .int .i32) →
    flush.toInt ≠ 0 → flush.toInt ≠ 4 →
    (∀ sb soff, readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
      ∀ bks ss, readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some bks →
        readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ss → bks = ss) →
    FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] (.int .u32 1) s.mem s.os

theorem dsTailT4VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hP : DsBlockDoneVC h) : DsTailT4VC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hB hl0 hR
  have hB' := hB
  obtain ⟨hstk, hos, hsr, hfl, _, hbd, _, hT, _⟩ := hB'
  obtain ⟨_, dw, sb, soff, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, htc, hinv, _, rai, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT
  subst hstd
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hstk hos hsr hfl hbd rai htc hinv hl0
  subst hstk
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl rai
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl q5
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64b hok rfl (by deflate_schema_field_tac) rfl q1
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have hssv : (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ssS))).toInt = ssS := by
    have : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits ssS) = (ssS : Int) := by
      show ((BitVec.ofNat 32 ssS).toNat : Int) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss32]
    rw [this]; exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have hbsv : (BitVec.ofInt IntKind.i64.bits bsS).toInt = bsS :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  unfold dsT4 dsT4cond
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_logAnd_dec (dsEval_logAnd_dec (dsEval_logAnd_dec
      (dsEval_bin (op := .ne) (dsEval_var_mk hfl rfl Val.noConfusion) (dsEval_lit (n := 0)) rfl rfl trivial
        (ds_v_ne_i32 flush 0 (by decide) (by decide)))
      (fun _ => dsEval_bin (op := .ne) (dsEval_var_mk hfl rfl Val.noConfusion) (dsEval_lit (n := 4)) rfl rfl trivial
        (ds_v_ne_i32 flush 4 (by decide) (by decide))))
      (fun _ => dsEval_bin (op := .eq) (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hai_rf)
        (dsEval_lit (n := 0)) rfl rfl trivial (ds_v_eq0 _)))
      (fun _ => dsEval_bin (op := .eq)
        (dsEval_cast_int (tk := .i64) (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac)
          (by decide) hss_rf))
        (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hbs_rf)
        rfl rfl trivial (ds_v_eq_i64 _ _)))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨⟨⟨hf0, hf4⟩, hai0⟩, hseq⟩ := ds_ite_ne' hb
    rw [hssv, hbsv] at hseq
    have hai0' : ssS = ssS := rfl
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hbd rfl (by decide) enumConst_block_done ?_
    simp only [show dsRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine hR _ _ _ ?_
    refine hP s0 _ _ flush mb used hr0 hs0 hent hB hl0 hf0 hf4 (fun sb' soff' hs' => ?_)
    have es := Option.some.inj (hs'.symm.trans hstrm)
    simp only [Val.ptr.injEq] at es
    obtain ⟨rfl, rfl⟩ := es
    have hz : (BitVec.ofNat IntKind.u32.bits _).toNat = 0 := hai0
    refine ⟨?_, fun bks ss h1 h2 => ?_⟩
    · rw [rai]; congr 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ IntKind.u32.bits from hai32)] at hz; exact hz
    · have e1 := Option.some.inj (h1.symm.trans q1)
      have e2 := Option.some.inj (h2.symm.trans q5)
      subst e1 e2; omega
  · have hnP := ds_ite_eq' hb
    refine ⟨hB, hl0, ?_⟩
    by_cases hf0 : flush.toInt = 0
    · exact Or.inl hf0
    by_cases hf4 : flush.toInt = 4
    · exact Or.inr (Or.inl hf4)
    refine Or.inr (Or.inr fun sb' soff' hs' ai ss bks h1 h2 h3 => ?_)
    have es := Option.some.inj (hs'.symm.trans hstrm)
    simp only [Val.ptr.injEq] at es
    obtain ⟨rfl, rfl⟩ := es
    have e1 := Option.some.inj (h1.symm.trans rai)
    have e2 := Option.some.inj (h2.symm.trans q5)
    have e3 := Option.some.inj (h3.symm.trans q1)
    subst e1 e2 e3
    by_cases ha : ai = 0
    · right
      intro hss
      apply hnP
      refine ⟨⟨⟨hf0, hf4⟩, ?_⟩, ?_⟩
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ IntKind.u32.bits from hai32)]; exact ha
      · rw [hssv, hbsv]; exact hss
    · exact Or.inl ha

end Zlib.Proof
