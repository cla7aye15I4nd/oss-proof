import Zlib.Proof.Deflate.Stored.Body.B6

/-!
# `deflate_stored` segment 2b-vii: statement 17, `if (left) { ... }` (`Zlib.Proof.DeflateStoredBodyB7`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsS17a : AnnStmt := .ifStmt (.binary .gt (.var "left") (.var "len"))
  (.expr (.assign .eq (.var "left") (.var "len"))) none

def dsS17 : AnnStmt := .ifStmt (.var "left")
  (.block [dsS17a, dsS17b, dsS17c, dsS17d, dsS17e, dsS17f, dsS17g]) none

def dsS18 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  (dsBodyB prog gEnv m0 os0).getD 7 .nop

theorem dsBodyB4_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsBodyB prog gEnv m0 os0).drop 6 = [dsS17, dsS18 prog gEnv m0 os0] := rfl

/-- Raw effect of statement 17. -/
def DsCopyWin (prog : Prog) (s4 s5 : SymState) : Prop :=
  ∃ lft0 : BitVec IntKind.u32.bits, s4.regs.lookup "left" = some (.int .u32 lft0, .int .u32) ∧
    ((lft0 = 0 ∧ s5 = s4) ∨
     (lft0 ≠ 0 ∧ ∃ (lft len : BitVec IntKind.u32.bits) (m_mc : Mem) (ob winBid sb stBid : BlockId)
        (ooff soff : Int64) (bks : Int) (aO to_ : Nat) (cvA cvT cvB : Val),
        s4.regs.lookup "len" = some (.int .u32 len, .int .u32) ∧
        s4.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
        readField? prog.tags s4.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readField? prog.tags s4.mem (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
        readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) ∧
        readIntField? prog.tags s4.mem (.ptr stBid 0) "internal_state" "block_start" = some bks ∧
        readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
        lft.toNat = min lft0.toNat len.toNat ∧
        s5.regs = (s4.regs.set "left" (.int .u32 lft) (.int .u32)).set "len" (.int .u32 (len - lft)) (.int .u32) ∧
        s5.stack = s4.stack ∧ s5.os = s4.os ∧
        MemcpyPost s4.mem s4.os [.ptr ob ooff, .ptr winBid (Int64.ofNat bks.toNat),
          .int .u64 (BitVec.ofNat 64 lft.toNat)] (.ptr ob ooff) m_mc s4.os ∧
        MemMutRange s4.mem m_mc ob ooff.toInt.toNat (ooff.toInt.toNat + lft.toNat) ∧
        Readable m_mc (.ptr ob ooff) lft.toNat ∧ (∃ w, cvT = .int .u64 w) ∧
        SymHeap2 prog.tags m_mc s4.os s5.mem s4.os sb soff zStreamSchema
          ((((((FieldVals.empty.set "next_out" (.ptr ob ooff)).set "avail_out"
              (.int .u32 (BitVec.ofNat IntKind.u32.bits aO))).set "total_out"
              (.int .u64 (BitVec.ofNat IntKind.u64.bits to_))).set "next_out"
              (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat)))).set "avail_out" cvA).set "total_out" cvT)
          ["total_out", "avail_out", "next_out"]
          stBid 0 internalStateSchema
          (((FieldVals.empty.set "strm" (.ptr sb soff)).set "block_start"
            (.int .i64 (BitVec.ofInt IntKind.i64.bits bks))).set "block_start" cvB) ["block_start"] ∧
        (∃ m3, (∀ x, x ≠ sb → m3.blocks x = m_mc.blocks x) ∧ MemMutRange m3 s5.mem stBid 152 160) ∧
        cvA = .int .u32 (BitVec.ofNat IntKind.u32.bits aO - lft) ∧
        cvB = .int .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64
          (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks)) +
            BitVec.ofInt IntKind.i64.bits (valIntNum .u32 lft))))))

/-- State after statement 17. -/
def DsMidB4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s5 : SymState) : Prop :=
  ∃ s4 : SymState, DsMidB3 prog gEnv m0 os0 s0 n s4 ∧ s5.regs.length = s4.regs.length ∧
    s5.stack = s4.stack ∧ DsCopyWin prog s4 s5

/-- Obligation (segment 2b-viii): statement 18 (`if (len) { read_buf(...); ... }`) and `StoredIterEnd`. -/
def DsBodyB5VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s5 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB4 prog gEnv m0 os0 s0 n s5 →
    (∀ s6, s6.regs.length = s5.regs.length → s6.stack.length = s5.stack.length →
      StoredIterEnd prog gEnv m0 os0 s0 n s6 → K.normal s6) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s5 [dsS18 prog gEnv m0 os0]

theorem ds_ite_ne7 {P : Prop} [Decidable P] (h : (if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h; exact absurd rfl h

theorem ds_ite_eq7 {P : Prop} [Decidable P] (h : ¬ (if P then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) : ¬ P := by
  intro hp; simp only [hp, ↓reduceIte] at h; exact h (by decide)

theorem ds_stack_nil_B3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s4 : SymState} {n : Nat}
    (hs0 : s0.stack = []) (hmid : DsMidB3 prog gEnv m0 os0 s0 n s4) : s4.stack = [] := by
  obtain ⟨s3, ⟨s2, ⟨sh, ⟨_, hstA, _⟩, _, hst2, _⟩, _, hst3, _⟩, _, hst4, _⟩ := hmid
  exact hst4.trans (hst3.trans (hst2.trans (hstA.trans hs0)))

/-- Statements b-g of the `if (left)` block (after the `left` clamp). -/
theorem ds_s17_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {m : Mem} {os : OSState} {Kc : ContPost} {dw : DeflateWitness}
    {sb ob : BlockId} {soff ooff : Int64} {lft len : BitVec IntKind.u32.bits} {bks : Int} {aO to_ : Nat}
    {wblk : Block}
    (hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy))
    (hleft : r.lookup "left" = some (.int .u32 lft, .int .u32))
    (hlen : r.lookup "len" = some (.int .u32 len, .int .u32))
    (hregmc : r.lookup "memcpy" = none)
    (hinvC : DeflateStateInvCore prog.tags gEnv m (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hstrm : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hno : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff))
    (hao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hto : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to_)
    (hwin : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0))
    (hbks : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (hbks0 : 0 ≤ bks) (hbks1 : bks < 2 ^ 62) (hwb : m.blocks dw.winBid = some wblk)
    (hbks_sz : bks ≤ (wblk.size : Int))
    (hread : Readable m (.ptr dw.winBid (Int64.ofNat bks.toNat)) lft.toNat)
    (hwrit : Writable m (.ptr ob ooff) lft.toNat)
    (hob : ¬ (ob ∈ dw.ownedList ∨ ob = sb))
    (hk : ∀ m_mc m' cvA cvT cvB,
      MemcpyPost m os [.ptr ob ooff, .ptr dw.winBid (Int64.ofNat bks.toNat),
        .int .u64 (BitVec.ofNat 64 lft.toNat)] (.ptr ob ooff) m_mc os →
      MemMutRange m m_mc ob ooff.toInt.toNat (ooff.toInt.toNat + lft.toNat) →
      Readable m_mc (.ptr ob ooff) lft.toNat →
      SymHeap2 prog.tags m_mc os m' os sb soff zStreamSchema
          ((((((FieldVals.empty.set "next_out" (.ptr ob ooff)).set "avail_out"
              (.int .u32 (BitVec.ofNat IntKind.u32.bits aO))).set "total_out"
              (.int .u64 (BitVec.ofNat IntKind.u64.bits to_))).set "next_out"
              (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat)))).set "avail_out" cvA).set "total_out" cvT)
          ["total_out", "avail_out", "next_out"]
          dw.stBid 0 internalStateSchema
          (((FieldVals.empty.set "strm" (.ptr sb soff)).set "block_start"
            (.int .i64 (BitVec.ofInt IntKind.i64.bits bks))).set "block_start" cvB) ["block_start"] →
      (∃ m3, (∀ x, x ≠ sb → m3.blocks x = m_mc.blocks x) ∧ MemMutRange m3 m' dw.stBid 152 160) →
      (∃ w, cvT = .int .u64 w) →
      cvA = .int .u32 (BitVec.ofNat IntKind.u32.bits aO - lft) →
      cvB = .int .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64
        (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bks)) +
          BitVec.ofInt IntKind.i64.bits (valIntNum .u32 lft)))) →
      Kc.normal (SymState.mk (r.set "len" (.int .u32 (len - lft)) (.int .u32)) [] m' os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r [] m os) [dsS17b, dsS17c, dsS17d, dsS17e, dsS17f, dsS17g] := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hne : dw.winBid ≠ ob := fun e => hob (Or.inl (by simp [e, DeflateWitness.ownedList]))
  have hsb_ne : sb ≠ ob := fun e => hob (Or.inr e.symm)
  have hn64 : (BitVec.ofNat 64 lft.toNat).toNat = lft.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lft.isLt (by decide))
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, hlen_bytes, hconcr_bytes, _⟩ :=
    memcpy_pre_of_readable_writable (os := os) hread (Nat.le_refl _) hwrit hne hn64
  rw [vcStmtListGen_cons_mk]
  refine ds_memcpy_win_stmt h userExt hsr hleft hregmc rfl hstrm hno hwin hbks hbks0 hwb hbks_sz hread hwrit hne
    (fun m2 hpost => ?_)
  dsimp only
  have hpost' := hpost
  obtain ⟨bd, bs, od, os_, nn, hargs_mc, _, _, hnext2, hother2, hwr2⟩ := hpost'
  injection hargs_mc with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1 t2; injection e1 with e_bs e_os
  injection t2 with e2 _; have e_n := eq_of_heq (Val.int.inj e2).2
  subst bd od bs os_ nn
  obtain ⟨bblk2, hbb2, hwa2⟩ := hwr2 bblk1 bytes hbb1 hrd_mc
  obtain ⟨hmm2, hread_dst2, _⟩ := memcpy_post_facts hlen_bytes hconcr_bytes hbb1 hin_b1 hnext2 hother2 hbb2 hwa2
  have hsbE : m2.blocks sb = m.blocks sb := hother2 sb hsb_ne
  have hownE : ∀ b, b ∈ dw.ownedList → m2.blocks b = m.blocks b := fun b hb =>
    hother2 b (fun e => hob (Or.inl (e ▸ hb)))
  have hstE := hownE dw.stBid (by simp [DeflateWitness.ownedList])
  have hinvC2 : DeflateStateInvCore prog.tags gEnv m2 (.ptr sb soff) dw :=
    DeflateStateInvCore.congr_blocks hownE
      ⟨readField?_congr_block _ hsbE, readField?_congr_block _ hsbE, readField?_congr_block _ hsbE,
       readField?_congr_block _ hsbE, readField?_congr_block _ hsbE⟩ hinvC
  obtain ⟨hao32, hao_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl ((readNatField?_congr_block _ hsbE).trans hao)
  obtain ⟨_, hto_rf⟩ := ds_rf_u64 hokz rfl (by deflate_schema_field_tac) rfl ((readNatField?_congr_block _ hsbE).trans hto)
  obtain ⟨_, _, hbs_rf⟩ := ds_rf_i64b hok rfl (by deflate_schema_field_tac) rfl ((readIntField?_congr_block _ hstE).trans hbks)
  have zs := (((TypedCell.to_structAt_empty hokz (ds_typedCell_congr hsbE htc)).withField (fld := "next_out")
      (by deflate_schema_field_tac) (readVal_of_readField?_schema hokz rfl (by deflate_schema_field_tac)
        ((readField?_congr_block _ hsbE).trans hno))).withField (fld := "avail_out") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hokz rfl (by deflate_schema_field_tac) hao_rf)).withField (fld := "total_out")
      (by deflate_schema_field_tac) (readVal_of_readField?_schema hokz rfl (by deflate_schema_field_tac) hto_rf)
  have ss := ((TreesCore.DeflateStateInvCore.to_structAt_empty h hinvC2).withField (fld := "strm")
      (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac)
        ((readField?_congr_block _ hstE).trans hstrm))).withField (fld := "block_start") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hbs_rf)
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss
  refine ds_copy_updates h userExt hsr hleft hlen sh0
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)];
        exact FieldVals.set_self _ _ _)
    (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    (FieldVals.set_self _ _ _) (FieldVals.set_self _ _ _) hread_dst2 hbks0 hbks1
    (fun m' cvA cvT cvB sh' hm3 hT hA hB => hk m2 m' cvA cvT cvB hpost hmm2 hread_dst2 sh' hm3 hT hA hB)

theorem dsBodyB4VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hB5 : DsBodyB5VC h userExt) : DsBodyB4VC h userExt := by
  intro K s0 s4 n stBid flush mb used hr0 hs0 hent hmid hN hR
  have hstk0 := ds_stack_nil_B3 hs0 hmid
  obtain ⟨dw, sb, soff, lft0, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, hL, hlenle, haO, hstrm, hinv, _,
    hsbo, hss, hbks, hno, hao, hwr, hdis, hbks0, htc, hacc, hwin, ⟨wblk, hwb, hsswb, hwbytes⟩, _, _⟩ := ds_postflush hr0 hmid
  have hmid' := hmid
  obtain ⟨s3, ⟨s2, ⟨sh, ⟨_, _, hregsA, _⟩, hr2, _⟩, hr3, _⟩, hr4, _⟩ := hmid'
  obtain ⟨r, stk, m, os⟩ := s4
  simp only at hstk0 hsr hleft hlen hstrm hinv hbks hno hao hwr htc hacc hwin hwb hss hr4
  subst hstk0
  rw [dsBodyB4_shape, vcStmtListGen_cons_mk]
  unfold dsS17
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_var_mk (prog := prog) (cfg := zlibPointerConfig) (contracts := (dsSpecs h userExt).toContracts)
      (baseEnv := gEnv) (stk := []) (m := m) (os := os) hleft rfl Val.noConfusion)
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · have hnz' : lft0 ≠ 0 := hnz
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hss32, _⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
    obtain ⟨ob, ooff, wblkO, hnO, hwbO, hpermO, hinO⟩ := hwr
    subst hnO
    have hob := hdis ob rfl
    have hregmc : r.lookup "memcpy" = none := by
      rw [hr4, hr3, hr2, hregsA _ (by decide), hr0]; rfl
    obtain ⟨to_, hto⟩ := hacc.2.1
    have hbks_sz : bks ≤ (wblk.size : Int) := by omega
    have hbks1 : bks < 2 ^ 62 := by omega
    have hto64 := int64_ofNat_toInt_dw (n := bks.toNat) (by omega)
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    unfold dsS17a
    refine ds_if_assign_u32_q hleft (dsEval_bin (op := .gt) (dsEval_var_mk hleft rfl Val.noConfusion)
      (dsEval_var_mk hlen rfl Val.noConfusion) rfl rfl trivial (ds_v_gt lft0 len))
      (fun hb => ⟨_, _, _, dsEval_var_mk hlen rfl Val.noConfusion, fun w hw => ?_⟩) (fun hb => ?_)
    · have hwm : w.toNat = min lft0.toNat len.toNat := by
        have := ds_ite_ne7 hb; rw [hw, ds_u32_cast_id]; omega
      have hwle : w.toNat ≤ lft0.toNat := by omega
      refine ds_s17_rest h userExt (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr)
        (RegEnv.lookup_set_eq _ hleft)
        (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)
        (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hregmc) hinv.1 hsbo htc hstrm hno hao hto hwin hbks
        hbks0 hbks1 hwb hbks_sz
        ⟨dw.winBid, _, wblk, rfl, hwb, inBounds_iff.mpr ⟨by rw [hto64]; omega, by
          rw [hto64, Int.toNat_natCast]; omega⟩,
          fun i hi => by rw [hto64, Int.toNat_natCast]; exact hwbytes _ (by omega)⟩
        ⟨ob, ooff, wblkO, rfl, hwbO, hpermO, inBounds_mono hinO (by omega)⟩ hob
        (fun m_mc m' cvA cvT cvB hpost hmm hrdm sh' hm3 hT hA hB => ?_)
      dsimp only
      rw [SymState.exitBlock_self_ds _ (by simp) rfl]
      exact hB5 K s0 _ n stBid flush mb used hr0 hs0 hent
        ⟨SymState.mk r [] m os, hmid, by simp, rfl, lft0, hleft, Or.inr ⟨hnz', w, len, m_mc, ob, dw.winBid, sb,
          dw.stBid, ooff, soff, bks, aO, to_, cvA, cvT, cvB, hlen, hsr, hstrm, hwin, hno, hbks, hao, hwm, rfl, rfl, rfl, hpost, hmm, hrdm, hT, sh', hm3, hA, hB⟩⟩
          (fun s6 h1 h2 => hN s6 (by simpa using h1) (by simpa using h2)) hR
    · have hwm0 : lft0.toNat = min lft0.toNat len.toNat := by have := ds_ite_eq7 (not_not_intro hb); omega
      obtain ⟨w, hw', hwm⟩ : ∃ w, lft0 = w ∧ w.toNat = min lft0.toNat len.toNat := ⟨lft0, rfl, hwm0⟩
      rw [hw']
      have hwle : w.toNat ≤ lft0.toNat := by omega
      refine ds_s17_rest h userExt (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr)
        (RegEnv.lookup_set_eq _ hleft)
        (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)
        (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hregmc) hinv.1 hsbo htc hstrm hno hao hto hwin hbks
        hbks0 hbks1 hwb hbks_sz
        ⟨dw.winBid, _, wblk, rfl, hwb, inBounds_iff.mpr ⟨by rw [hto64]; omega, by
          rw [hto64, Int.toNat_natCast]; omega⟩,
          fun i hi => by rw [hto64, Int.toNat_natCast]; exact hwbytes _ (by omega)⟩
        ⟨ob, ooff, wblkO, rfl, hwbO, hpermO, inBounds_mono hinO (by omega)⟩ hob
        (fun m_mc m' cvA cvT cvB hpost hmm hrdm sh' hm3 hT hA hB => ?_)
      dsimp only
      rw [SymState.exitBlock_self_ds _ (by simp) rfl]
      exact hB5 K s0 _ n stBid flush mb used hr0 hs0 hent
        ⟨SymState.mk r [] m os, hmid, by simp, rfl, lft0, hleft, Or.inr ⟨hnz', w, len, m_mc, ob, dw.winBid, sb,
          dw.stBid, ooff, soff, bks, aO, to_, cvA, cvT, cvB, hlen, hsr, hstrm, hwin, hno, hbks, hao, hwm, rfl, rfl, rfl, hpost, hmm, hrdm, hT, sh', hm3, hA, hB⟩⟩
          (fun s6 h1 h2 => hN s6 (by simpa using h1) (by simpa using h2)) hR
  · have hz' : lft0 = 0 := Classical.byContradiction hz
    exact hB5 K s0 _ n stBid flush mb used hr0 hs0 hent
      ⟨_, hmid, rfl, rfl, lft0, hleft, Or.inl ⟨hz', rfl⟩⟩ hN hR

end Zlib.Proof
