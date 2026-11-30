import Zlib.Proof.Deflate.Stored.Body.A3

/-!
# `deflate_stored` segment 2a-iii proof: statements 5-10 (`Zlib.Proof.DeflateStoredBodyA3P`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-! ## Decidable-proposition forms of the logical operators -/

theorem dsEval_logAnd_dec {prog cfg contracts baseEnv} {s : SymState} {e1 e2 : CExpr} {t1 t2 : CTy}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int .i32 (if P then 1 else 0)) t1)
    (h2 : P → DsEval prog cfg contracts baseEnv s e2 (.int .i32 (if Q then 1 else 0)) t2) :
    DsEval prog cfg contracts baseEnv s (.logAnd e1 e2) (.int .i32 (if P ∧ Q then 1 else 0)) (.int .i32) := by
  refine dsEval_congr (dsEval_logAnd (c := decide (P ∧ Q)) h1 (fun ha => ⟨_, _, h2 (ds_ite_ne' ha), ?_⟩)
    (fun ha0 => ?_)) (by by_cases hpq : P ∧ Q <;> simp [hpq]) rfl
  · have hp := ds_ite_ne' ha
    by_cases hq : Q
    · simp only [hq, ↓reduceIte, hp, and_self, decide_true]
      constructor <;> intro <;> first | trivial | rfl | decide
    · simp only [hq, ↓reduceIte, and_false, decide_false]
      exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
  · have hnp : ¬ P := fun hp => by simp only [hp, ↓reduceIte] at ha0; exact absurd ha0 (by decide)
    simp [hnp]

theorem dsEval_logOr_dec {prog cfg contracts baseEnv} {s : SymState} {e1 e2 : CExpr} {t1 t2 : CTy}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (h1 : DsEval prog cfg contracts baseEnv s e1 (.int .i32 (if P then 1 else 0)) t1)
    (h2 : ¬ P → DsEval prog cfg contracts baseEnv s e2 (.int .i32 (if Q then 1 else 0)) t2) :
    DsEval prog cfg contracts baseEnv s (.logOr e1 e2) (.int .i32 (if P ∨ Q then 1 else 0)) (.int .i32) := by
  refine dsEval_congr (dsEval_logOr (c := decide (P ∨ Q)) h1 (fun ha => ?_)
    (fun ha0 => ⟨_, _, h2 ?_, ?_⟩)) (by by_cases hpq : P ∨ Q <;> simp [hpq]) rfl
  · simp [ds_ite_ne' ha]
  · intro hp; simp only [hp, ↓reduceIte] at ha0; exact absurd ha0 (by decide)
  · have hnp : ¬ P := fun hp => by simp only [hp, ↓reduceIte] at ha0; exact absurd ha0 (by decide)
    by_cases hq : Q
    · simp only [hq, ↓reduceIte, or_true, decide_true]
      constructor <;> intro <;> first | trivial | rfl | decide
    · simp only [hq, ↓reduceIte, hnp, or_self, decide_false]
      exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩

theorem dsEval_logNot_dec {prog cfg contracts baseEnv} {s : SymState} {e : CExpr} {t : CTy}
    {P : Prop} [Decidable P]
    (h : DsEval prog cfg contracts baseEnv s e (.int .i32 (if P then 1 else 0)) t) :
    DsEval prog cfg contracts baseEnv s (.unary .logNot e) (.int .i32 (if ¬ P then 1 else 0)) (.int .i32) :=
  dsEval_congr (dsEval_logNot h) (by by_cases hp : P <;> simp [hp]) rfl

theorem ds_toNat_sub (x y : BitVec IntKind.u32.bits) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  rw [show 2 ^ IntKind.u32.bits - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ IntKind.u32.bits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ds_toNat_add (x y : BitVec IntKind.u32.bits) (h : x.toNat + y.toNat < 2 ^ IntKind.u32.bits) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem ds_toNat_ofNat32 (a : Nat) (h : a < 2 ^ 32) : (BitVec.ofNat IntKind.u32.bits a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ds_last_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if Q ∧ P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0 then BitVec.ofInt IntKind.i32.bits 1
      else BitVec.ofInt IntKind.i32.bits 0) =
      if Q ∧ (if P then (1 : BitVec IntKind.i32.bits) else 0) = 1 then 1 else 0 := by
  by_cases hq : Q <;> by_cases hp : P <;> simp [hq, hp] <;> decide

/-! ## Statements 5-10 -/

theorem dsBodyA3VC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DsBodyA3VC h userExt := by
  intro K s0 s2 n stBid flush mb used hr0 hs0 hent hmid hN hB
  obtain ⟨r, stk, m, os⟩ := s2
  obtain ⟨hos, hstk, hregs, hlast, ⟨vl, hleft⟩, ⟨va, hall⟩, stB2, fl2, sb, soff, hout, bv, aOut, hs', hf', hlen,
    hhave, hst, hsx, hmeas, hstrm, hbvN, rao, hle, hhout⟩ := hmid
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have hs0f : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  have hs0mb : s0.regs.lookup "min_block" = some (.int .u32 mb, .int .u32) := by rw [hr0]; rfl
  rw [hs0s] at hs'; rw [hs0f] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, and_true,
    true_and] at hs' hf'
  subst hs' hf'
  have hst0 := hst
  obtain ⟨_, dw, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut', hstd, _, _, _, _, _, _, _,
    hinvm, _, _, _, _, _, _, rai, _, _, _, _, _, _, _, _, _, _, hfz, _⟩ := hst0
  subst hstd
  have core := hinvm.1
  have hstrm_m := core.2.2.2.2.2.2.2.1
  have esb := hstrm.symm.trans hstrm_m
  simp only [Option.some.injEq, Val.ptr.injEq] at esb
  obtain ⟨rfl, rfl⟩ := esb
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsz, _, _, _, w2, _, _, _, w6, w7, _, _, _, _, _, _, _, _, _,
    bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, e5, e6, _⟩
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl q5
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64 hok rfl (by deflate_schema_field_tac) rfl q1
  obtain ⟨hai32, hai_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl rai
  -- `min_block ≤ w_size ≤ 32768`
  obtain ⟨_, _, _, pbs, wsize, _, _, _, hws, _, hmbv, _⟩ := hent
  have hwsE : wsz = wsize := by
    have : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" =
        readNatField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "w_size" := by
      unfold readNatField?; rw [hfz "w_size" (by decide)]
    rw [this, hws] at w2; exact (Option.some.inj w2).symm
  have hw15 : wsz ≤ 32768 := by
    rw [w7]; exact Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) w6) (by decide)
  have hM : mb.toNat ≤ 32768 := by omega
  -- register facts
  have n_ll : ("left" : String) ≠ "len" := by decide
  have hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := (hregs "s" (by decide)).trans hs0s
  have hfr : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hs0f
  have hmbr : r.lookup "min_block" = some (.int .u32 mb, .int .u32) :=
    (hregs "min_block" (by decide)).trans hs0mb
  rw [dsBodyA3_shape, vcStmtListGen_cons_mk]
  unfold dsS5
  refine ds_assign_u32_q hleft (dsEval_cast_int (tk := .u32) (dsEval_paren (dsEval_bin (op := .sub)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hbs_rf)
    rfl rfl (ds_s5_side ssS bsS hss32 hb1 hb2 e5 e6) (ds_v_sub_ui64 ssS bsS hss32 hb1 hb2 e5 e6)))) ?_
  intro lft hlft
  have hL : (lft.toNat : Int) = ssS - bsS := by rw [hlft]; exact ds_s5_toNat _ e5 e6
  have hAt : (BitVec.ofNat IntKind.u32.bits aIn).toNat = aIn := ds_toNat_ofNat32 aIn hai32
  have l1_left : (r.set "left" (.int .u32 lft) (.int .u32)).lookup "left" = some (.int .u32 lft, .int .u32) :=
    RegEnv.lookup_set_eq _ hleft
  have l1_len : (r.set "left" (.int .u32 lft) (.int .u32)).lookup "len" = some (.int .u32 65535, .int .u32) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen
  -- statements 8-10, for any values of `len` after statements 6 and 7
  have hrest8 : ∀ len1 len2 : BitVec IntKind.u32.bits,
      len2.toNat = min (if lft.toNat < 65535 ∧ aIn < 65535 - lft.toNat then lft.toNat + aIn else 65535)
        hout.toNat →
      vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy K
        (SymState.mk ((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)).set
          "len" (.int .u32 len2) (.int .u32))) stk m os)
        [dsS8, .ifStmt dsS9Cond .breakStmt none, dsS10] := by
    intro len1 len2 hL2
    have r3_len : ((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)).set
        "len" (.int .u32 len2) (.int .u32))).lookup "len" = some (.int .u32 len2, .int .u32) :=
      RegEnv.lookup_set_eq _ (RegEnv.lookup_set_eq _ l1_len)
    have r3_left : ((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)).set
        "len" (.int .u32 len2) (.int .u32))).lookup "left" = some (.int .u32 lft, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact l1_left
    have r3_all : ((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)).set
        "len" (.int .u32 len2) (.int .u32))).lookup "all" = some (va, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide),
        RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hall
    have r3_s : ((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)).set
        "len" (.int .u32 len2) (.int .u32))).lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide),
        RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
    rw [vcStmtListGen_cons_mk]
    unfold dsS8
    refine ds_assign_i32_q r3_all (dsEval_logAnd_dec
      (dsEval_bin (op := .ge) (dsEval_var_mk r3_len rfl Val.noConfusion) (dsEval_var_mk r3_left rfl Val.noConfusion)
        rfl rfl trivial (ds_v_ge len2 lft))
      (fun _ => dsEval_bin (op := .eq) (dsEval_bin (op := .sub) (dsEval_var_mk r3_len rfl Val.noConfusion)
          (dsEval_var_mk r3_left rfl Val.noConfusion) rfl rfl (ds_s_u32 _ _ _ (Or.inl rfl)) (ds_v_sub _ _))
        (dsEval_arrow_strm_mk h r3_s hstrm rfl (by decide) hai_rf) rfl rfl trivial (ds_v_eq _ _))) ?_
    intro allv hallv
    rw [ds_i32_cast_id] at hallv
    have hallP : (lft.toNat ≤ len2.toNat ∧
        (len2 - lft).toNat = (BitVec.ofNat IntKind.u32.bits aIn).toNat) ↔
        (lft.toNat ≤ len2.toNat ∧ len2.toNat - lft.toNat = aIn) :=
      ⟨fun ⟨a, b⟩ => ⟨a, by rw [ds_toNat_sub _ _ a, hAt] at b; exact b⟩,
       fun ⟨a, b⟩ => ⟨a, by rw [ds_toNat_sub _ _ a, hAt]; exact b⟩⟩
    have r4_len := (RegEnv.lookup_set_ne _ (.int .i32 allv) (.int .i32) (show ("all" : String) ≠ "len" by decide)).trans r3_len
    have r4_left := (RegEnv.lookup_set_ne _ (.int .i32 allv) (.int .i32) (show ("all" : String) ≠ "left" by decide)).trans r3_left
    have r4_all0 := RegEnv.lookup_set_eq (nty := CTy.int .i32) (Val.int .i32 allv) r3_all
    have hR4 : ∀ y, y ∉ dsLoopLocals → (((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1)
        (.int .u32)).set "len" (.int .u32 len2) (.int .u32)).set "all" (.int .i32 allv) (.int .i32))).lookup y =
        r.lookup y := by
      intro y hy
      have hxl : ∀ z ∈ dsLoopLocals, z ≠ y := fun z hz e => hy (e ▸ hz)
      rw [RegEnv.lookup_set_ne _ _ _ (hxl "all" (by decide)), RegEnv.lookup_set_ne _ _ _ (hxl "len" (by decide)),
        RegEnv.lookup_set_ne _ _ _ (hxl "len" (by decide)), RegEnv.lookup_set_ne _ _ _ (hxl "left" (by decide))]
    have r4_have : (((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1)
        (.int .u32)).set "len" (.int .u32 len2) (.int .u32)).set "all" (.int .i32 allv) (.int .i32))).lookup "have" =
        some (.int .u32 hout, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide),
        RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhave
    have r4_last : (((((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1)
        (.int .u32)).set "len" (.int .u32 len2) (.int .u32)).set "all" (.int .i32 allv) (.int .i32))).lookup "last" =
        some (.int .i32 0, .int .i32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide),
        RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlast
    have r4_mb := (hR4 "min_block" (by decide)).trans hmbr
    have r4_fl := (hR4 "flush" (by decide)).trans hfr
    have r4_s := (hR4 "s" (by decide)).trans hsr
    dsimp only
    rw [vcStmtListGen_cons_mk]
    unfold dsS9Cond
    refine ds_if_break_stmt (dsEval_logAnd_dec
      (dsEval_bin (op := .lt) (dsEval_var_mk r4_len rfl Val.noConfusion) (dsEval_var_mk r4_mb rfl Val.noConfusion)
        rfl rfl trivial (ds_v_lt len2 mb))
      (fun _ => dsEval_paren (dsEval_logOr_dec
        (dsEval_logOr_dec (dsEval_paren (dsEval_logAnd_dec
            (dsEval_bin (op := .eq) (dsEval_var_mk r4_len rfl Val.noConfusion) (dsEval_lit (n := 0)) rfl rfl trivial
              (ds_v_eq0 len2))
            (fun _ => dsEval_bin (op := .ne) (dsEval_var_mk r4_fl rfl Val.noConfusion) (dsEval_lit (n := 4)) rfl rfl
              trivial (ds_v_ne_i32 flush 4 (by decide) (by decide)))))
          (fun _ => dsEval_bin (op := .eq) (dsEval_var_mk r4_fl rfl Val.noConfusion) (dsEval_lit (n := 0)) rfl rfl
            trivial (ds_v_eq_i32 flush 0 (by decide) (by decide))))
        (fun _ => dsEval_logNot_dec (dsEval_congr (dsEval_var_mk r4_all0 rfl Val.noConfusion) (by rw [hallv]) rfl)))))
      (fun hb => ?_) (fun hb => ?_)
    · -- second `break`
      obtain ⟨hp1, hp2⟩ := ds_ite_ne' hb
      rw [hL2] at hp1 hp2 hallP
      refine hB _ (by simp) rfl ⟨⟨hos, hstk, fun x hx => (hR4 x hx).trans (hregs x hx), fun x hx => ?_,
        ⟨_, r4_all0⟩⟩, 0, dw.stBid, flush, mb, r4_last, Or.inl rfl, hs0s, hs0f, hs0mb, hst,
        fun h1 => absurd h1 (by decide), fun _ => hsx,
        fun _ => ⟨sb, soff, bv, aIn, aOut, ssS, bsS, hstrm, hbvN, rai, rao, q5, q1, ?_⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨_, r4_len⟩
        · exact ⟨_, r4_left⟩
        · exact ⟨_, r4_have⟩
      · rcases ds_break_arith lft.toNat aIn hout.toNat mb.toNat aOut ((bv + 42) / 8) (flush.toInt = 0)
          (flush.toInt = 4) hhout hle hM hp1 (by
            rcases hp2 with (h | h) | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (fun hq => h (hallP.2 hq))) with h | ⟨h0, h1 | h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h0, Or.inl (by omega)⟩)
        · exact Or.inr (Or.inl ⟨h0, Or.inr h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h0, by omega⟩))
    · -- statement 10
      have hnb := ds_ite_eq' (fun h' => h' hb)
      dsimp only
      rw [vcStmtListGen_singleton_mk]
      unfold dsS10
      refine ds_assign_i32_q r4_last (dsEval_cond (dsEval_logAnd_dec
        (dsEval_bin (op := .eq) (dsEval_var_mk r4_fl rfl Val.noConfusion) (dsEval_lit (n := 4)) rfl rfl trivial
          (ds_v_eq_i32 flush 4 (by decide) (by decide)))
        (fun _ => dsEval_congr (dsEval_var_mk r4_all0 rfl Val.noConfusion) (by rw [hallv]) rfl)) dsEval_lit dsEval_lit) ?_
      intro lastv hlastv
      rw [ds_i32_cast_id] at hlastv
      refine hN _ (by simp) rfl ⟨hos, hstk, fun x hx => ?_, dw.stBid, flush, mb, sb, soff, len2, lft, hout, allv, lastv,
        bv, aIn, aOut, ssS, bsS, hs0s, hs0f, hs0mb, ?_, ?_, ?_, ?_, RegEnv.lookup_set_eq _ r4_last, hst, ?_,
        hstrm, hbvN, rai, rao, q5, q1, hle, hhout, hL, hL2, ?_, ?_, ?_, ?_⟩
      · rw [RegEnv.lookup_set_ne _ _ _ (fun e => hx (by rw [← e]; decide))]
        exact (hR4 x hx).trans (hregs x hx)
      · rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact r4_len
      · rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact r4_left
      · rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact r4_have
      · rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact r4_all0
      · rw [← hmeas]; unfold storedLoopMeas; dsimp only
        rw [RegEnv.lookup_set_ne _ _ _ (by decide), hR4 "s" (by decide)]
      · rw [hallv]
        by_cases hp : (lft.toNat ≤ len2.toNat ∧ (len2 - lft).toNat = (BitVec.ofNat IntKind.u32.bits aIn).toNat)
        · right; simp only [hp, and_self, ↓reduceIte]
        · left; simp only [hp, ↓reduceIte]
      · rw [hallv]
        by_cases hp : (lft.toNat ≤ len2.toNat ∧ (len2 - lft).toNat = (BitVec.ofNat IntKind.u32.bits aIn).toNat)
        · refine ⟨fun _ => hallP.1 hp, fun _ => ?_⟩; simp only [hp, and_self, ↓reduceIte]
        · simp only [hp, ↓reduceIte]
          exact ⟨fun h => absurd h (by decide), fun h => absurd (hallP.2 h) hp⟩
      · rintro ⟨h1, h2⟩
        apply hnb ⟨h1, ?_⟩
        rcases h2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · refine Or.inr (fun hp => ?_)
          rw [hallv] at h
          simp only [hp, and_self, ↓reduceIte] at h; exact absurd h (by decide)
      · rw [hlastv, hallv]; exact ds_last_eq _ _
  -- statement 7, for any value of `len` after statement 6
  have l1_s : (r.set "left" (.int .u32 lft) (.int .u32)).lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
    rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
  have hrest7 : ∀ len1 : BitVec IntKind.u32.bits,
      len1.toNat = (if lft.toNat < 65535 ∧ aIn < 65535 - lft.toNat then lft.toNat + aIn else 65535) →
      vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy K
        (SymState.mk ((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)) stk m os)
        [dsS7, dsS8, .ifStmt dsS9Cond .breakStmt none, dsS10] := by
    intro len1 hL1
    have r2_len := RegEnv.lookup_set_eq (nty := .int .u32) (.int .u32 len1) l1_len
    have r2_have : ((r.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 len1) (.int .u32)).lookup
        "have" = some (.int .u32 hout, .int .u32) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hhave
    rw [vcStmtListGen_cons_mk]
    unfold dsS7
    refine ds_if_assign_u32_q r2_len (dsEval_bin (op := .gt) (dsEval_var_mk r2_len rfl Val.noConfusion)
      (dsEval_var_mk r2_have rfl Val.noConfusion) rfl rfl trivial (ds_v_gt len1 hout))
      (fun hb => ⟨_, _, _, dsEval_var_mk r2_have rfl Val.noConfusion, fun w hw => hrest8 len1 w ?_⟩)
      (fun hb => hrest8 len1 len1 ?_)
    · rw [hw, ds_u32_cast_id]; have := ds_ite_ne' hb; omega
    · have := ds_ite_eq' (fun h' => h' hb); omega
  -- statement 6
  have e65 : (65535 : BitVec IntKind.u32.bits).toNat = 65535 := rfl
  have e32 : (2 : Nat) ^ IntKind.u32.bits = 4294967296 := rfl
  dsimp only
  rw [vcStmtListGen_cons_mk]
  unfold dsS6
  refine ds_if_assign_u32_q l1_len (dsEval_logAnd_dec
    (dsEval_bin (op := .lt) (dsEval_var_mk l1_left rfl Val.noConfusion) (dsEval_var_mk l1_len rfl Val.noConfusion)
      rfl rfl trivial (ds_v_lt lft 65535))
    (fun _ => dsEval_bin (op := .lt) (dsEval_arrow_strm_mk h l1_s hstrm rfl (by decide) hai_rf)
      (dsEval_bin (op := .sub) (dsEval_var_mk l1_len rfl Val.noConfusion) (dsEval_var_mk l1_left rfl Val.noConfusion)
        rfl rfl (ds_s_u32 _ _ _ (Or.inl rfl)) (ds_v_sub _ _)) rfl rfl trivial (ds_v_lt _ _)))
    (fun hb => ⟨_, _, _, dsEval_bin (op := .add) (dsEval_var_mk l1_left rfl Val.noConfusion)
      (dsEval_arrow_strm_mk h l1_s hstrm rfl (by decide) hai_rf) rfl rfl (ds_s_u32 _ _ _ (Or.inr rfl))
      (ds_v_add _ _), fun w hw => hrest7 w ?_⟩)
    (fun hb => hrest7 65535 ?_)
  · obtain ⟨h1, h2⟩ := ds_ite_ne' hb
    rw [e65] at h1
    rw [ds_toNat_sub _ _ (by rw [e65]; omega), e65, hAt] at h2
    rw [hw, ds_u32_cast_id, ds_toNat_add _ _ (by rw [hAt, e32]; omega), hAt]
    simp only [h1, h2, and_self, ↓reduceIte]
  · have hn := ds_ite_eq' (fun h' => h' hb)
    have hn' : ¬ (lft.toNat < 65535 ∧ aIn < 65535 - lft.toNat) := fun ⟨a, b⟩ =>
      hn ⟨by rw [e65]; exact a, by rw [ds_toNat_sub _ _ (by rw [e65]; omega), e65, hAt]; exact b⟩
    rw [e65]; simp only [hn', ↓reduceIte]

end Zlib.Proof
