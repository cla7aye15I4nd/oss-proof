import Zlib.Proof.Deflate.Stored.Body.A

/-!
# `deflate_stored` segment 2a-i: statements 1-3 of the first loop (`Zlib.Proof.DeflateStoredBodyA1`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem ds_lt_u32_iff (x y : BitVec IntKind.u32.bits) :
    (if cmpOrd .lt (valIntNum (IntKind.usualArith .u32 .u32)
        (BitVec.ofInt (IntKind.usualArith .u32 .u32).bits (valIntNum .u32 x)))
      (valIntNum (IntKind.usualArith .u32 .u32)
        (BitVec.ofInt (IntKind.usualArith .u32 .u32).bits (valIntNum .u32 y))) = true
      then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 ↔ x.toNat < y.toNat := by
  show (if cmpOrd .lt (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x)))
      (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y))) = true
      then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 ↔ _
  rw [show BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) = x from
      BitVec.eq_of_toNat_eq (ds_u32_cast_toNat x),
    show BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y) = y from
      BitVec.eq_of_toNat_eq (ds_u32_cast_toNat y)]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, cmpOrd, decide_eq_true_eq]
  constructor
  · intro h
    split at h
    · next hc => omega
    · exact absurd rfl h
  · intro hlt
    split
    · decide
    · next hc => omega

theorem storedLoopMeas_congr {tags : TypeEnv} {s1 s2 : SymState}
    (hs : s2.regs.lookup "s" = s1.regs.lookup "s") (hm : s2.mem = s1.mem) :
    storedLoopMeas tags s2 = storedLoopMeas tags s1 := by
  unfold storedLoopMeas; rw [hs, hm]

/-- Statement 3: `if (s->strm->avail_out < have) break;`. -/
theorem ds_s3_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {r2 : RegEnv} {stk : Env} {m : Mem} {os : OSState} {Kc : ContPost} {stBid sb : BlockId} {soff : Int64}
    {hv : BitVec IntKind.u32.bits} {aOut H : Nat}
    (hhv : r2.lookup "have" = some (.int .u32 hv, .int .u32))
    (hhvN : hv.toNat = H)
    (hsr : r2.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hao : readField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits aOut)))
    (hao32 : aOut < 2 ^ 32)
    (hT : aOut < H → Kc.onBreak (SymState.mk r2 stk m os))
    (hF : H ≤ aOut → Kc.normal (SymState.mk r2 stk m os)) :
    vcStmtGen true prog zlibPointerConfig contracts baseEnv retTy Kc (SymState.mk r2 stk m os)
      (.ifStmt (.binary .lt (((CExpr.var "s").arrow "strm").arrow "avail_out") (.var "have")) .breakStmt none) := by
  have hrt : (BitVec.ofNat IntKind.u32.bits aOut).toNat = aOut := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hao32
  refine ds_if_break_stmt (dsEval_binary_int (op := .lt) (dsEval_arrow_strm_mk h hsr hstrm rfl (by decide) hao)
    (dsEval_var_mk hhv rfl Val.noConfusion) rfl rfl trivial) (fun hc => hT ?_) (fun hc => hF ?_)
  · have := (ds_lt_u32_iff (BitVec.ofNat IntKind.u32.bits aOut) hv).1 hc
    omega
  · have h' : ¬ ((BitVec.ofNat IntKind.u32.bits aOut).toNat < hv.toNat) := fun hlt =>
      (ds_lt_u32_iff _ _).2 hlt hc
    omega

/-- Statements 1-3 of the loop body, given the remaining statements 4-10 (`DsBodyA2VC`). -/
theorem dsBodyAVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hA2 : DsBodyA2VC h userExt) : DsBodyAVC h userExt := by
  intro K s0 s1 n stBid flush mb used hr0 hs0 hent hinv hN hB
  obtain ⟨r, stk, m, os⟩ := s1
  obtain ⟨hos, hstk, hregs, hlast, hloc, hall, stBid', flush', hs', hf', hst, hsx, hk⟩ := id hinv
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have hs0f : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  have hs0mb : s0.regs.lookup "min_block" = some (.int .u32 mb, .int .u32) := by rw [hr0]; rfl
  rw [hs0s] at hs'; rw [hs0f] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, and_true,
    true_and] at hs' hf'
  obtain ⟨hs'', -⟩ := hs'
  subst hs'' hf'
  have hst0 := hst
  obtain ⟨_, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, _, _, _, _, _, _, _,
    hinvm, _, _, _, _, _, _, rai, _, rao, _⟩ := hst0
  subst hstd
  have core := hinvm.1
  have hstrm_m := core.2.2.2.2.2.2.2.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, biValid, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, k7, k8, _⟩
  have hbvN := readNatField?_of_readIntField?_nonneg r13 k7
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨_, hbv_rf⟩ := ds_rf_i32_nat hok rfl (by deflate_schema_field_tac) rfl hbvN
  obtain ⟨hao32, hao_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl rao
  have hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := (hregs "s" (by decide)).trans hs0s
  rw [dsBodyA_shape, vcStmtListGen_cons_mk]
  unfold dsS2Expr dsS3Cond
  -- statement 1: `len = MAX_STORED;`
  obtain ⟨vlen, hlen⟩ := hloc "len" (by simp)
  refine ds_assign_u32_stmt hlen dsEval_lit ?_
  dsimp only
  rw [vcStmtListGen_cons_mk]
  -- statement 2: `have = ((unsigned)s->bi_valid + 42) >> 3;`
  obtain ⟨vhave, hhave⟩ := hloc "have" (by simp)
  have hsr1 : (r.set "len" (.int .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 65535)))) (.int .u32)).lookup "s" =
      some (.ptr dw.stBid 0, dsSPtrTy) := by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
  refine ds_assign_u32_stmt (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhave)
    (dsEval_binary_int (op := .shr) (dsEval_paren (dsEval_binary_int (op := .add) (dsEval_cast_int (tk := .u32)
      (dsEval_arrow_mk hok hsr1 (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hbv_rf))
      (dsEval_lit (n := 42)) rfl rfl (fun hc => absurd hc (by decide)))) (dsEval_lit (n := 3)) rfl rfl
      (by exact (⟨by decide, by decide⟩ : (0 : Int) ≤ valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) ∧
        valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 3) <
          (((IntKind.u32.usualArith .i32).promote).bits : Int)))) ?_
  dsimp only
  have hdrop : (dsBodyATl prog gEnv m0 os0).drop 2 =
      (dsBodyATl prog gEnv m0 os0).getD 2 .nop :: (dsBodyATl prog gEnv m0 os0).drop 3 := rfl
  rw [hdrop, vcStmtListGen_cons_mk, ← hdrop]
  obtain ⟨vleft, hleft⟩ := hloc "left" (by simp)
  have hne : ∀ x, x ∉ dsLoopLocals → x ≠ "len" ∧ x ≠ "have" := fun x hx =>
    ⟨fun e => hx (by simp [dsLoopLocals, e]), fun e => hx (by simp [dsLoopLocals, e])⟩
  refine ds_s3_vc h (RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhave))
    (ds_hdr_val biValid.toNat (by omega))
    (by rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr)
    hstrm_m hao_rf hao32 (fun hlt => ?_) (fun hle => ?_)
  · refine hB _ (by simp) rfl ⟨⟨hos, hstk, fun x hx => ?_, fun x hx => ?_, ?_⟩, 0, dw.stBid, flush, mb, ?_,
      Or.inl rfl, hs0s, hs0f, hs0mb, hst, fun h1 => absurd h1 (by decide), fun _ => hsx,
      fun _ => ⟨sb, soff, biValid.toNat, aIn, aOut, ssS, bsS, hstrm_m, hbvN, rai, rao, q5, q1, Or.inl hlt⟩⟩
    · rw [RegEnv.lookup_set_ne _ _ _ (hne x hx).2.symm, RegEnv.lookup_set_ne _ _ _ (hne x hx).1.symm]
      exact hregs x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact RegEnv.lookup_set_eq _ hlen⟩
      · exact ⟨_, by rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hleft⟩
      · exact ⟨_, RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhave)⟩
    · obtain ⟨va, hva⟩ := hall
      exact ⟨va, by rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hva⟩
    · rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlast
  · refine hA2 K s0 _ n dw.stBid flush mb used hr0 hs0 hent
      ⟨hos, hstk, fun x hx => ?_, ?_, ?_, ?_, dw.stBid, flush, sb, soff, _, biValid.toNat, aOut, hs0s, hs0f,
        ?_, RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhave), hst, hsx, ?_,
        hstrm_m, hbvN, rao, ds_hdr_val biValid.toNat (by omega), ?_⟩
      (fun s3 hl hs hm => hN s3 (by rw [hl]; simp) hs hm) (fun s3 hl hs hx => hB s3 (by rw [hl]; simp) hs hx)
    · rw [RegEnv.lookup_set_ne _ _ _ (hne x hx).2.symm, RegEnv.lookup_set_ne _ _ _ (hne x hx).1.symm]
      exact hregs x hx
    · rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlast
    · exact ⟨_, by rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hleft⟩
    · obtain ⟨va, hva⟩ := hall
      exact ⟨va, by rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hva⟩
    · have e65 : BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 65535)) =
          65535 := by decide
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_eq _ hlen, e65]
    · rw [hk]; unfold storedLoopMeas; dsimp only
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]
    · exact Nat.le_trans (Nat.le_of_eq (ds_hdr_val biValid.toNat (by omega))) hle

end Zlib.Proof
