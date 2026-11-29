import Zlib.Proof.DeflateBlocksFrozenTopSlow
import Zlib.Proof.DeflateBlocksM18

/-!
# `deflate_slow`: the `longest_match` call's pre and post obligations (`Zlib.Proof.DeflateBlocksSlowLmPP`)

Discharges `dbQ5_SlowLmPostObl` (under D3's M18 clause `dbM18_LmByteFrame`) and `dbQ5_SlowLmPreObl`
of the slow top theorem.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

private theorem dbG2_fd2 :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["match_length", "match_start"] : List String)) ||
      ((decide (f.off + f.sz ≤ 160) || decide (164 ≤ f.off)) &&
        (decide (f.off + f.sz ≤ 176) || decide (180 ≤ f.off)))) = true := by
  decide

private theorem dbG2_untouched2 {fld : String}
    (hnf : fld ∉ (["match_length", "match_start"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((160 ≤ fd.off + j ∧ fd.off + j < 164) ∨ (176 ≤ fd.off + j ∧ fd.off + j < 180)) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbG2_fd2 fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨h1 | h1, h2 | h2⟩
  · exact hnf h
  all_goals omega

private theorem dbG2_i32_of_int {tags : TypeEnv} {m : Mem} {b : BlockId} {fld : String} {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags internalStateSchema) (hf : internalStateSchema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .i32)
    (hri : readIntField? tags m (.ptr b 0) "internal_state" fld = some z) :
    readField? tags m (.ptr b 0) "internal_state" fld = some (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) := by
  obtain ⟨_, _, hrv⟩ := readVal_i32_of_readIntField?_schema hok rfl hf hfty hri
  cases hrf : readField? tags m (.ptr b 0) "internal_state" fld with
  | none => unfold readIntField? at hri; rw [hrf] at hri; cases hri
  | some v => rw [readVal_of_readField?_schema hok rfl hf hrf] at hrv; rw [hrv]

/-- The post-block facts of the slow `longest_match` block (B4/Q5's `dbQ5_SlowLmPostObl`), under the
M18 byte-frame clause. -/
theorem dbG2_lmPost_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hBF : DeflateBlocks.dbM18_LmByteFrame prog gEnv m0 os0) :
    dbQ5_SlowLmPostObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hc v m4 m5' m6 ml6 hpost hbm hrd hadj
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hbm54 : BlkMut m5 m4 stBid (fun i => 176 ≤ i ∧ i < 180) := hBF m5 os stBid _ v m4 hpost
  obtain ⟨sb, soff, dw, sblk, s5, hst, hinv, hsb0, hs5, hme, hhv32, hrf, hrv⟩ := dbC3_ctx_frame h hc
  subst hst
  obtain ⟨hl1, _, _, _, _, hmid, hlk, hss, hml, _, _, _, _, _, _, hrd184, _, hrd160, _⟩ := hc
  obtain ⟨_, _, _, _, stB, _, hl1', _, _, _, ⟨look', hlk', hlk1, -⟩, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  have el : look' = look := Option.some.inj (hlk'.symm.trans hlk)
  subst look'
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsS, _, _, _, r2, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, mlS, _, maS, ssS, msS, lkS, _, _, mlzS, _, _, _, _, _, _,
    _, q2, _, q4, q5, q6, q7, _, _, q10, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cml, _⟩
  have e1 : mlS = ml := Option.some.inj (q2.symm.trans hml)
  have e2 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e3 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst mlS ssS lkS
  obtain ⟨hlk32, _⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl q7
  have r_ma := dbG2_i32_of_int hok (fd := ⟨"match_available", 168, .int .i32, 4, 4⟩) (by deflate_schema_field_tac) rfl q4
  have hu32 : ∀ j < sizeofTy prog.tags (.int .u32), j < 4 := fun j hj => by
    rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; exact hj
  obtain ⟨sblkS, hsbS, _, hrwS, hszS, _⟩ := hinv.1.2.1
  rw [hsb0, Option.some.injEq] at hsbS; subst hsbS
  have hba0 : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have rd172 : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    simpa [Sem.readVal, CTy.unqual] using h1
  have rd180 : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7
    simpa [Sem.readVal, CTy.unqual] using h1
  -- the callee post
  obtain ⟨⟨_, _, sPtr, curMatch, strmPtr, dw', wsize, strstart, lookahead, prevLen, ms', rr, hargs, hsp, hret, _,
    _, _, _, _, hlkP, _, hms', hrlk, hr258, _, _, _⟩, _⟩ := hpost
  have esp : sPtr = .ptr dw.stBid 0 := by
    simp only [List.cons.injEq] at hargs; exact hargs.1.symm
  subst esp
  have erv : v = rr := by cases hret; rfl
  subst erv
  have elk : lookahead = look := by
    rw [show readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "lookahead" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" by
        unfold readNatField?; rw [hrf _ (by decide)]] at hlkP
    exact Option.some.inj (hlkP.symm.trans hlk)
  subst elk
  -- the adjustment
  have hadj' : BlkMut m5' m6 dw.stBid (fun i => 160 ≤ i ∧ i < 160 + 4) ∧
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) ∧
      (3 ≤ ml6 → ml6 ≤ lookahead) ∧ ml6 ≤ 258 := by
    rcases hadj with ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩
    · refine ⟨(BlkMut.refl _ _).mono (fun _ h => h.elim), ?_, fun _ => hrlk, hr258⟩
      rw [hrd]; congr 2; apply BitVec.eq_of_toNat_eq; simp
    · exact ⟨h1, h2, fun h3 => absurd h3 (by decide), by decide⟩
  obtain ⟨hB6, hR6, hml6a, hml6b⟩ := hadj'
  have T : BlkMut m5 m6 dw.stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) :=
    ((hbm54.trans hbm).trans hB6).mono (fun i hi => by rcases hi with (h1 | h1) | h1 <;> omega)
  obtain ⟨s6, hs6, hme6, _⟩ := T.blkRel s5 hs5
  have hrv6 : ∀ (off : Nat), off < 2 ^ 63 → (off + 4 ≤ 160 ∨ 164 ≤ off) → (off + 4 ≤ 176 ∨ 180 ≤ off) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat off) (.int .u32) := fun off h1 h2 h3 =>
    T.readVal_nat_unchanged hs5 h1 (fun j hj hP => by have := hu32 j hj; omega)
  have hrf6 : ∀ fld, fld ∉ (["match_length", "match_start"] : List String) →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    T.readField?_unchanged hok hcs hs5 (dbG2_untouched2 hf)
  -- `match_start` at `m6`
  have rd176 : ∃ ms6, Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 176) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ms6)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hms'
    have h4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 176) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ms')) := by simpa [Sem.readVal, CTy.unqual] using h1
    obtain ⟨s4, hs4, _⟩ := hbm54.blkRel s5 hs5
    refine ⟨ms', ?_⟩
    rw [(hbm.trans hB6).readVal_nat_unchanged hs4 (by omega) (fun j hj hP => by
      have := hu32 j hj; rcases hP with h1 | h1 <;> omega)]
    exact h4
  -- field reads at `m6`
  have hplN := readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
    (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
    ((hrv6 184 (by omega) (by omega) (by omega)).trans hrd184) (by omega)
  obtain ⟨_, r_pl⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hplN
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hR6 (by omega)
  obtain ⟨_, r_ml⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  exact ⟨BitVec.ofInt IntKind.i32.bits maS, T, hR6, rd176, hml6a, hml6b, cml, r_ml, r_pl,
    (hrf6 _ (by decide)).trans ((hrf _ (by decide)).trans r_ma),
    ⟨s6, hs6, hme6.2.2.1.trans (hme.2.2.1.trans hrwS), by rw [hme6.1, hme.1]; exact hszS,
      by rw [hme6.2.2.2.2, hme.2.2.2.2]; exact hba0⟩,
    (hrv6 172 (by omega) (by omega) (by omega)).trans
      ((hrv 172 _ (by omega) (fun j hj hP => by have := hu32 j hj; omega)).trans rd172),
    (hrv6 180 (by omega) (by omega) (by omega)).trans
      ((hrv 180 _ (by omega) (fun j hj hP => by have := hu32 j hj; omega)).trans rd180),
    hlk1, hlk32⟩

/-- G7: the `longest_match` distance carried past the slow `longest_match` block (only when the
result beats `prev_length`, exactly the frozen post's `prevLen < r` clause). -/
def dbG7_LmDist (prog : Prog) (m m6 : Mem) (stBid : BlockId) (ss ml ml6 : Nat) : Prop :=
  ∀ ms6, Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) →
    3 ≤ ml6 → ml < ml6 →
    ∀ ws, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ≤ ws - 262

theorem dbG7_bvdist {ss ms : Nat} (h1 : ms < ss) (h2 : ss + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms).toNat = ss - ms := by
  have h3 : BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms = BitVec.ofNat 32 (ss - ms) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [h3, BitVec.toNat_ofNat]
  omega

/-- `dbQ5_SlowLmPostObl` with the distance (`dbG7_LmDist`) added to its conclusion. -/
def dbG7_SlowLmPostOblD (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    ∀ (v : BitVec 32) (m4 m5' m6 : Mem) (ml6 : Nat),
    FrozenLongestMatchPost prog gEnv m0 os0 m5 os [.ptr stBid 0, .int .u32 (BitVec.ofNat 32 hv)] (.int .u32 v) m4 os →
    BlkMut m4 m5' stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m5' stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) →
    ((m6 = m5' ∧ ml6 = v.toNat) ∨
      (BlkMut m5' m6 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) ∧
        Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) ∧
        ml6 = 2)) →
    ∃ ma6, dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 ∧ dbG7_LmDist prog m m6 stBid ss ml ml6

theorem dbG7_lmPostD_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hBF : DeflateBlocks.dbM18_LmByteFrame prog gEnv m0 os0) :
    dbG7_SlowLmPostOblD prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hc v m4 m5' m6 ml6 hpost hbm hrd hadj
  obtain ⟨ma6, hpl⟩ := dbG2_lmPost_holds h hBF K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hc
    v m4 m5' m6 ml6 hpost hbm hrd hadj
  refine ⟨ma6, hpl, ?_⟩
  intro ms6 r176 h3 hlt ws hws
  have hok := internalStateLayoutOK_of_init h
  have hbm54 : BlkMut m5 m4 stBid (fun i => 176 ≤ i ∧ i < 180) := hBF m5 os stBid _ v m4 hpost
  obtain ⟨sb, soff, dw, sblk, s5, hst, hinv, hsb0, hs5, hme, hhv32, hrf, hrv⟩ := dbC3_ctx_frame h hc
  subst hst
  obtain ⟨_, _, _, _, _, _, hlk, hss, hml, _, _, _, _, _, _, hrd184, _, _, _⟩ := hc
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, r1, r2, r3, r4, b1, b2, b3, b4, b5,
    r5, hwh, r6, hpbR, hpba, _, hhash, _, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, hwS, wblk,
    _, _, _, _, q5, _, q7, _, _, _, _, _, _, _, q15, _, c2, c3, c4, _⟩
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst ssS lkS
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) b2
  have ews : ws = wsize := Option.some.inj (hws.symm.trans r2)
  subst ws
  have hmlb : ml ≤ 258 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, mlS, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, q2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cml, _⟩
    have := Option.some.inj (q2.symm.trans hml); subst this; exact cml
  -- the callee post
  obtain ⟨⟨_, _, sPtr, curMatch, strmPtr, dw', wsizeP, strstartP, lookahead, prevLen, ms', rr, hargs, hsp, hret, _,
    _, _, hwsP, hssP, _, hplP, hms', _, _, hdistP, _⟩, _⟩ := hpost
  have esp : sPtr = .ptr dw.stBid 0 := by
    simp only [List.cons.injEq] at hargs; exact hargs.1.symm
  subst esp
  have erv : v = rr := by cases hret; rfl
  subst erv
  have hnat : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hrf fld hf]
  have ewP : wsizeP = wsize := Option.some.inj (hwsP.symm.trans ((hnat _ (by decide)).trans r2))
  have esP : strstartP = ss := Option.some.inj (hssP.symm.trans ((hnat _ (by decide)).trans hss))
  subst ewP esP
  have hplN := readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
    (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd184 (by omega)
  have epl : prevLen = ml := Option.some.inj (hplP.symm.trans hplN)
  subst epl
  -- the adjustment: `3 ≤ ml6` forces the no-adjust branch, `ml6 = rr`
  rcases hadj with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨hd1, hd2⟩ := hdistP hlt
    -- `match_start` at `m6 = m5'`
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hms'
    have h4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 176) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ms')) := by simpa [Sem.readVal, CTy.unqual] using h1
    obtain ⟨s4, hs4, _⟩ := hbm54.blkRel s5 hs5
    have h5 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 176) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ms')) := by
      rw [hbm.readVal_nat_unchanged hs4 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
      exact h4
    have ebv : BitVec.ofNat 32 ms6 = BitVec.ofNat 32 ms' := by
      exact eq_of_heq (Val.int.inj (Option.some.inj (r176.symm.trans h5))).2
    rw [ebv, dbG7_bvdist (by omega) (by omega)]
    exact ⟨hd1, hd2⟩
  · exact absurd h3 (by decide)

/-- `dbP6_SlowLmBlockVCS` whose continuation also receives `dbG7_LmDist`. -/
def dbG7_SlowLmBlockVCSD (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    (∀ m6 ml6 ma6, dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → dbG7_LmDist prog m m6 stBid ss ml ml6 →
      vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
        (dbP6_KB K L) (SymState.mk r' [] m6 os) [slowBodyAt 6 prog gEnv m0 os0 insInv insMeas]) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      (dbP6_KB K L) (SymState.mk r' [] m5 os)
      [slowBodyAt 5 prog gEnv m0 os0 insInv insMeas, slowBodyAt 6 prog gEnv m0 os0 insInv insMeas]

theorem dbG7_slowLmBlockD_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hF : dbQ5_SlowLmFacts prog gEnv m0 os0) (hP : dbQ5_SlowLmPreObl prog gEnv m0 os0)
    (hQ : dbG7_SlowLmPostOblD prog gEnv m0 os0) (hR : dbB4_SlowLmMidReads prog gEnv m0 os0) :
    dbG7_SlowLmBlockVCSD prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx hpost
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨ws, mlz, stg, r_ss, r_ws, r_mlz, r_pl, r_stg, hss, hws, hhv, ma6, hskip⟩ :=
    hF K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx
  have hctx' := hctx
  obtain ⟨hl1, _, hr0, _, _, hmid, _, _, _, _, _, _, hhh, hr', _⟩ := hctx'
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  have hlm : r'.lookup "longest_match" = none :=
    (hr' _ (by decide)).trans ((hmid.2.2.1 _ (by decide)).trans (by rw [hr0]; rfl))
  rw [vcStmtListGen_cons_mk, dbQ5_shape5, vcStmtGen_ifStmt_none_mk]
  refine dbB4_guard_vc h hs_r' hhh r_ss r_ws r_pl r_mlz hss hws hhv (fun b hb => ?_)
  refine vcBranch_ite_fb (fun hbt => ?_) (fun _ => ?_)
  · obtain ⟨hv0, hg⟩ := hb hbt
    rw [vcStmtGen_block_cons_mk]
    refine dbQ5_lm_call_vc h ffw ftfb ffp flm hs_r' hhh hlm
      (hP K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv ws hctx hv0 r_ws hg)
      (fun v m4 hpo m5' sblk hsb hrw hsz hba hbm hrd => ?_)
    obtain ⟨msv, stg', r_stg', r_ss', r_ms'⟩ :=
      hR K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx v m4 m5' hpo hbm hrd
    have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
      (show Sem.readVal prog.tags m5' stBid (Int64.ofNat 160) (.int .u32) =
          some (.int .u32 (BitVec.ofNat 32 v.toNat)) by rw [hrd, BitVec.ofNat_toNat, BitVec.setWidth_eq]) v.isLt
    obtain ⟨_, r_ml'⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
    obtain ⟨s1, hs1, hmeta, _⟩ := hbm.blkRel sblk hsb
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
    refine dbQ5_adjCond_vc h hs_r' r_ml' r_stg' r_ss' r_ms' (fun b2 => ?_)
    refine vcBranch_ite_fb (fun _ => ?_) (fun _ => ?_)
    · unfold dbQ5_adjSet
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
      refine vc_stField_assign_gen (fld := "match_length") (tn := "uInt") (off := 160) (w := BitVec.ofNat 32 2)
        (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 2)) hs_r'
        (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
        hs1 (hmeta.2.2.1.trans hrw) (by rw [hmeta.1]; exact hsz) (by rw [hmeta.2.2.2.2]; exact hba)
        (by first | rfl | decide)
        (fun Kr hKr => by
          rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
          dsimp only [Sem.ofIntCast]
          exact vcBin_i32_arith (a := 3) (b := 1) (res := 2) (Or.inr (Or.inl ⟨rfl, by decide⟩)) rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (hKr _))
        (fun m6 hbm6 hrd6 => ?_)
      obtain ⟨ma6', hpl, hd⟩ := hQ K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx v m4 m5' m6 2 hpo hbm hrd
        (Or.inr ⟨hbm6, hrd6, rfl⟩)
      try dsimp only
      rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
      try dsimp only
      rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
      exact hpost m6 2 ma6' hpl hd
    · obtain ⟨ma6', hpl, hd⟩ := hQ K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx v m4 m5' m5' v.toNat
        hpo hbm hrd (Or.inl ⟨rfl, rfl⟩)
      try dsimp only
      rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
      exact hpost m5' v.toNat ma6' hpl hd
  · exact hpost m5 2 ma6 hskip (fun _ _ h3 => absurd h3 (by decide))


theorem dbG2_coreInsLazy {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {ss : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hstr : DeflateStrictHeadExtra tags m1 dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hpbE : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hprvB : ∀ pblk, m1.blocks dw.prevBid = some pblk → ∃ pblk', m2.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhdB : ∀ hblk, m1.blocks dw.headBid = some hblk → ∃ hblk', m2.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hpnp2 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      NonPtrBytes m2 dw.prevBid (2 * ws))
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrvS : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy tags ty, ¬ ((128 ≤ off + j ∧ off + j < 132) ∨ (160 ≤ off + j ∧ off + j < 168) ∨ (184 ≤ off + j ∧ off + j < 188))) →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    {look : Nat} (hlk : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk1 : 1 ≤ look)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    {hix ih' : Nat} {oldHv : BitVec 16}
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → hix < hs ∧ ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hold_rd : Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 ss)))
    {HB : Nat} (hHB : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → 2 * hs ≤ HB)
    (hoth_hd : ∀ i, i ≠ hix → 2 * i + 2 ≤ HB → Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hpv : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * (ss % ws))) (.int .u16) = some (.int .u16 oldHv) ∧
      ∀ j < ws, j ≠ ss % ws → Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16))
    {plv pmv : Nat}
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some 2)
    (hpm2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_match" = some pmv)
    (hpl2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_length" = some plv)
    (hplb : plv ≤ 258) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
  have hssb : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      ss < 2 * ws ∧ ss < 65536 ∧ 0 < ws := by
    intro ws hws
    obtain ⟨wbX, wsX, _, wzX, _, r2X, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e := Option.some.inj (r2X.symm.trans hws); subst e
    have e5' : ssX = ss := Option.some.inj (q5'.symm.trans hss1)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    have hp0 : 0 < 2 ^ wbX := Nat.two_pow_pos _
    omega
  have hn : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR : ∀ off ty, 188 ≤ off → off < 2 ^ 63 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off ty h1 h2 => hrvS off ty h2 (fun j _ hP => by omega)
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by rw [hR _ _ (by omega) (by omega), hR _ _ (by omega) (by omega)]; exact hlt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega), hR _ _ (by omega) (by omega)]; exact hdt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega), hR _ _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hdep i hi',
    ?_, ?_⟩
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, e1, r3, r4, l1, l2, r5, l3, l4⟩
    exact ⟨a1, a2, a3, a4, a5, (hn "gzindex" (by decide)).trans r1, (hn "method" (by decide)).trans r2, e1,
      (hi "last_flush" (by decide)).trans r3, (hi "level" (by decide)).trans r4, l1, l2,
      (hi "strategy" (by decide)).trans r5, l3, l4⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwh, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (hn "w_bits" (by decide)).trans r1, (hn "w_size" (by decide)).trans r2,
      (hn "w_mask" (by decide)).trans r3, (hn "window_size" (by decide)).trans r4,
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, hwh.congr_blocks hwin,
      (hrf "prev" (by decide)).trans r6, ?_, ?_, hpnp2 ws r2, ?_, ?_⟩
    · obtain ⟨pb, hpb1, hpk, hpp, hpsz, hpal⟩ := hpb
      obtain ⟨pb', hpb2', hme⟩ := hprvB pb hpb1
      exact ⟨pb', hpb2', hme.2.2.2.1.trans hpk, hme.2.2.1.trans hpp, by rw [hme.1]; exact hpsz,
        by rw [hme.2.1]; exact hpal⟩
    · intro pb' hpb'
      obtain ⟨pb, hpb1, _⟩ := hpb
      obtain ⟨pb2, hpb2', hme⟩ := hprvB pb hpb1
      rw [hpb2', Option.some.injEq] at hpb'; subst hpb'
      rw [hme.2.2.2.2]; exact hpba pb hpb1
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      obtain ⟨hblk', hmb', hme⟩ := hhdB hblk hmb
      obtain ⟨hlt1, hlt2⟩ := hhs hs f3
      obtain ⟨hss2w, hss16, _⟩ := hssb ws r2
      refine ⟨ih', hb, hs, hm, hsh, hblk', hih2, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, hlt2,
        (hrf "head" (by decide)).trans f6, hmb', hme.2.2.2.1.trans k1, hme.2.2.1.trans k2,
        by rw [hme.1]; exact k3, by rw [hme.2.1]; exact k4, by rw [hme.2.2.2.2]; exact k5, fun i hi' => ?_⟩
      by_cases hih : i = hix
      · subst hih
        refine ⟨BitVec.ofNat 16 ss, hnew_hd, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]; exact hss2w
      · obtain ⟨hv, hrv, hlt⟩ := hrd i hi'
        exact ⟨hv, by rw [hoth_hd i hih (by have := hHB _ f3; omega)]; exact hrv, hlt⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      exact ⟨p1, 2, pmv, p4, p5, p6, p7, plv, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        hpm2, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, hpl2,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, c5, c6, c7, c8, hplb, by decide, c11, fun hc => absurd hc.2 (by decide), hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, pb2, pb3, pb4, pb5, pb6, pb7⟩
    exact ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      (hn "sym_next" (by decide)).trans r7, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbE ▸ hmpb, pb2, pb3, pb4, pb5, pb6, pb7⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hR 2904 _ (by omega) (by omega)).trans d1, (hR 2920 _ (by omega) (by omega)).trans d2,
      (hR 2928 _ (by omega) (by omega)).trans d3, (hR 2944 _ (by omega) (by omega)).trans d4,
      (hR 2952 _ (by omega) (by omega)).trans d5, (hR 2968 _ (by omega) (by omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hR 2912 _ (by omega) (by omega)).trans v1, (hR 2936 _ (by omega) (by omega)).trans v2,
      (hR 2960 _ (by omega) (by omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hn "strstart" (by decide)] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj (hss1.symm.trans f6); subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    obtain ⟨c2, _⟩ := hchain lvl mt ws hs ss ins f1 f2 f4 f5 hss1 f7
    obtain ⟨hh1, _⟩ := hstr.1 lvl mt hs ws ss ins f1 f2 f5 f4 hss1 f7
    have ei := Option.some.inj (hins0.symm.trans f7); subst ei
    refine ⟨fun ho => ?_, fun ha => absurd ha.1 hlvl0⟩
    obtain ⟨_, hss16, hwpos⟩ := hssb ws f4
    obtain ⟨hlt1, _⟩ := hhs hs f5
    obtain ⟨hnew_pv, hoth_pv⟩ := hpv ws f4
    exact dbQ2_vpc_insert_at hlt1 hwpos hss16 hold_rd hnew_hd
      (fun i hi0 hne => hoth_hd i hne (by have := hHB _ f5; omega)) hnew_pv hoth_pv (c2 ho)
      (fun i hi' => hh1 ho i hi')
  · rcases hsym with ⟨lb, sn, ol, sl, pblk, r1, r2, r3, r4, hpb1, e1, e2, e3, hd, hl, hdd, hbl⟩
    exact ⟨lb, sn, ol, sl, pblk, (hn "lit_bufsize" (by decide)).trans r1, (hn "sym_next" (by decide)).trans r2,
      (hn "opt_len" (by decide)).trans r3, (hn "static_len" (by decide)).trans r4, hpbE ▸ hpb1, e1, e2, e3, hd,
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hl i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hdd i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hbl i hi'⟩


theorem dbG2_baseRestLazy {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {ml1 : Nat}
    (hrf : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some 2)
    (h : DeflateBaseRestExtra tags m1 dw) : DeflateBaseRestExtra tags m2 dw := by
  have hn : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  rcases h with ⟨hbi, hgz, hmatch⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st bv h1 h2; rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
  · intro hgn st h1; rw [hrf "gzhead" (by decide)] at hgn; rw [hi "status" (by decide)] at h1; exact hgz hgn st h1
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    have e := Option.some.inj (f1.symm.trans hml2); subst e
    rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "strstart" (by decide)] at f8
    rw [hn "insert" (by decide)] at f9
    have := hmatch ml1 ma lk lv sg lf bs ss ins hml1 f2 f3 f4 f5 f6 f7 f8 f9
    exact ⟨fun h3 => absurd h3 (by decide), this.2.1, this.2.2⟩

theorem dbG2_idleLazy {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hrf : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (h : DeflateIdleLookExtra tags m1 dw) : DeflateIdleLookExtra tags m2 dw := by
  have hn : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  intro lk lv lf bs ss f1 f2 f3 f4 f5
  rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
  rw [hi "last_flush" (by decide)] at f3; rw [hi "block_start" (by decide)] at f4
  rw [hn "strstart" (by decide)] at f5
  exact h lk lv lf bs ss f1 f2 f3 f4 f5

theorem dbG2_readNat_ipos {tags : TypeEnv} {m : Mem} {b : BlockId} {fld : String}
    {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags internalStateSchema)
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : fd.ty = .typedef "IPos" (.int .u32))
    (hrv : Sem.readVal tags m b (Int64.ofNat fd.off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hn : n < 2 ^ 32) :
    readNatField? tags m (.ptr b 0) "internal_state" fld = some n := by
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readNatField? readField?
  rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
  simp only [bind, Option.bind, i64_ofInt_zero_add_bl, hfty]
  have : Sem.readVal tags m b (Int64.ofNat fd.off) (.typedef "IPos" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 n)) := by simpa [Sem.readVal, CTy.unqual] using hrv
  rw [this]
  have hn' : n % 4294967296 = n := Nat.mod_eq_of_lt hn
  simp [IntKind.signed, hn']


private theorem dbG2_fields3 :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["match_length", "prev_match", "prev_length"] : List String)) ||
      ((decide (f.off + f.sz ≤ 160) || decide (168 ≤ f.off)) &&
        (decide (f.off + f.sz ≤ 184) || decide (188 ≤ f.off)))) = true := by
  decide

private theorem dbG2_untouched3 {fld : String}
    (hnf : fld ∉ (["match_length", "prev_match", "prev_length"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz,
      ¬ ((184 ≤ fd.off + j ∧ fd.off + j < 188) ∨ (164 ≤ fd.off + j ∧ fd.off + j < 168) ∨
        (160 ≤ fd.off + j ∧ fd.off + j < 164)) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbG2_fields3 fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨h1 | h1, h2 | h2⟩
  · exact hnf h
  all_goals omega

/-- `LongestMatchPre2` at the slow call (B4/Q5's `dbQ5_SlowLmPreObl`). -/
theorem dbG2_lmPre_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbQ5_SlowLmPreObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 os n stBid flush lookC ssC ml ms hv ws hctx hz hws5 hguard
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨sbC, soffC, dwC, sblkC, s5C, hstC, hinvC, hsb0C, hs5C, hmeC, _, hrfC, hrvC⟩ := dbC3_ctx_frame h hctx
  obtain ⟨hl1, hl2, _, _, _, hmid, hlkC, hssC, hmlC, _, hins, _, _, _, hbm35, hrd184, hrd164, hrd160, _⟩ := hctx
  rcases hins with ⟨_, _, hz0⟩ | ⟨h3', oldHv, hvE, hpost⟩
  · exact absurd hz0 hz
  subst hvE
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨lookM, hlkM, hlk1, -⟩, hmeas, hhw,
    htyM, _⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlkM hmeas hhw
  have eL : lookM = lookC := Option.some.inj (hlkM.symm.trans hlkC)
  subst lookM
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = lookC := Option.some.inj (q7.symm.trans hlkC)
  subst lkS
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ssC := Option.some.inj (q5.symm.trans hssC)
  subst ess
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS lookC levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3'
    rw [← this]; exact q13
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, _, hpnp, hhash, _⟩
  have hpbR0 := hpbR
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
  subst hblkS
  have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
  have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
  subst ewm ehm
  obtain ⟨pblkR, hpbR', _, _, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, hm5, _⟩ := hbm35.blkRel sA hsA
  have h53 : ∀ b, b ≠ dw.stBid → m5.blocks b = m3.blocks b := hbm35.otherEq
  have hpv32 : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
  have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
  have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
  have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
  have hpv53 : m5.blocks dw.prevBid = m3.blocks dw.prevBid := h53 _ (Ne.symm hne_sp)
  have hhd53 : m5.blocks dw.headBid = m3.blocks dw.headBid := h53 _ (Ne.symm hne_sh)
  have hImod : I = ssS % wsize := by
    rw [hI, wb4, wb3]
    first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
  have hss16 : ssS < 65536 := by
    obtain ⟨wbX, wsX, _, wzX, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = lookC := Option.some.inj (q7'.symm.trans hlkC)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  have hW32 : W.toNat < 2 ^ 32 := W.isLt
  have hih3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h") (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hW32
    rw [readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)), hrd1,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hih5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
    unfold readNatField?
    rw [hbm35.readField?_unchanged hok hcs hsA (dbG2_untouched3 (by decide))]
    exact hih3
  have hne_spb := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hst5 : HeapRwBlock m5 dw.stBid 5968 8 :=
    ⟨s5, hs5, hm5.2.2.2.1.trans (hmA.2.2.2.1.trans hk0), hm5.2.2.1.trans (hmA.2.2.1.trans hrw0),
      by rw [hm5.1, hmA.1]; exact hsz0, by rw [hm5.2.1, hmA.2.1]; exact hal0⟩
  -- the new lazy-field reads at `m5`
  have cml : mlS ≤ 258 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, mlX, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, q2X, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cmlX, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := Option.some.inj (q2X.symm.trans q2); subst this; exact cmlX
  have emlC : mlS = ml := Option.some.inj (q2.symm.trans hmlC)
  subst emlC
  have hml5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "match_length" = some 2 :=
    readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl (by rw [hrd160]; rfl) (by decide)
  have hpl5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "prev_length" = some mlS :=
    readNatField?_of_readVal_u32_bl hok (fld := "prev_length")
      (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hrd184 (by omega)
  have hpm5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "prev_match" = some (ms % 2 ^ 32) :=
    dbG2_readNat_ipos hok (fld := "prev_match") (fd := ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩) rfl rfl
      (by rw [hrd164]; congr 2; apply BitVec.eq_of_toNat_eq; simp) (Nat.mod_lt _ (by decide))
  have hcore : DeflateStateInvCore prog.tags gEnv m5 (.ptr sb soff) dw := by
    refine dbG2_coreInsLazy (lvl := lvl) hinv.1 hinv.2.2.1
      ((h53 sb hsb'.1).trans (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1))
      ((h53 _ (Ne.symm hnd.1.1)).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1))
      ((h53 _ hne_spb.symm).trans (hfr.1 _ (Ne.symm hne_spb) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)))
      (fun pblk' hp' => by
        rw [← hpv10] at hp'
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hp'
        exact ⟨b', by rw [hpv53, hpv32]; exact hb', hme⟩)
      (fun hblk' hh' => by
        rw [← hhd10, ← hhd21] at hh'
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hh'
        exact ⟨b', by rw [hhd53]; exact hb', hme⟩)
      (fun ws' hws'' => by
        have e := Option.some.inj (rws.symm.trans hws''); subst e
        have h1 : NonPtrBytes m1 dw.prevBid (2 * wsize) := hpnp.congr_block hpv10
        have h2 : NonPtrBytes m2 dw.prevBid (2 * wsize) :=
          fw_nonPtr_mut (by rw [hpv10]; exact hpb)
            (by rw [hImod]; have := Nat.mod_lt ssS (show 0 < wsize by omega); omega)
            hmmP ⟨_, hrdP⟩ h1
        exact h2.congr_block (hpv53.trans hpv32))
      hst5 hrfC hrvC q5 hlkC hlk1
      hlvl (by omega) (hix := W.toNat) (ih' := W.toNat) (oldHv := oldHv) hins0
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; omega) hih5 hold
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd53]; exact hrdH)
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd53, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (fun ws' hws'' => by
        have e := Option.some.inj (rws.symm.trans hws''); subst e
        refine ⟨by rw [readVal_eq_of_blocks_eq prog.tags (hpv53.trans hpv32), ← hImod]; exact hrdP,
          fun j hj hjne => ?_⟩
        rw [readVal_eq_of_blocks_eq prog.tags (hpv53.trans hpv32), hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
      hml5 hpm5 hpl5 cml
  have hmatch : DeflateMatchInv prog.tags gEnv m5 (.ptr sb soff) dw :=
    ⟨hcore, dbG2_baseRestLazy hrfC q2 hml5 hinv.2.1, dbG2_idleLazy hrfC hinv.2.2.2⟩
  -- `LibGlobalsOk` at `m5`
  obtain ⟨pblkR, hpbR', hpkR, _, hpszR, _⟩ := hpbR0
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hlib1 := hbm.libGlobalsOk hsb0 hk0 hlibm
  have hlib2 := (dbB1_mmr_blkMut hmmP).libGlobalsOk (by rw [hpv10]; exact hpb) hpkR hlib1
  have hlib3 := (dbB1_mmr_blkMut hmmH).libGlobalsOk (by rw [hhd21, hhd10]; exact hhb) k1 hlib2
  have hlib5 := hbm35.libGlobalsOk hsA (hmA.2.2.2.1.trans hk0) hlib3
  -- high water
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwS, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, q15, _⟩ :=
    hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hwv, hhwv, hhs1, hhs2, hhwle⟩ := hhw
  have e1 : hwv = ssS := Option.some.inj (hhs1.symm.trans q5)
  have e2 : hhwv = hwS := Option.some.inj (hhs2.symm.trans q15)
  subst hwv hhwv
  -- strict head: the old entry is below `strstart`
  have hold_lt : oldHv.toNat < ssS := by
    obtain ⟨mt, rmt⟩ : ∃ mt, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
      rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, rmt, _⟩
      exact ⟨mt, rmt⟩
    obtain ⟨hh1, _⟩ := hinv.2.2.1.1 lvl mt hsS wsize ssS 0 hlvl rmt f3 rws q5 hins0
    obtain ⟨hv, hrv, hb⟩ := hh1 (Or.inl (by omega)) W.toNat (by omega)
    rw [hold] at hrv; injection hrv with h1; injection h1 with _ h2; subst h2
    rcases hb with hb | hb
    · exact absurd (by simpa using hb) hz
    · omega
  have hws512 : 2 ^ 9 ≤ wsize := by rw [wb3]; exact Nat.pow_le_pow_right (by decide) (by omega)
  -- the guard's `w_size` is the invariant's
  have hws_rf : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "w_size" =
      some (.int .u32 (BitVec.ofNat 32 wsize)) := by
    rw [hrfC _ (by decide)]
    exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl rws).2
  have hBV : BitVec.ofNat 32 ws = BitVec.ofNat 32 wsize := by
    have := hws5.symm.trans hws_rf
    simp only [Option.some.injEq] at this
    exact eq_of_heq (Val.int.inj this).2
  have hdist : ssS - oldHv.toNat ≤ wsize - 262 := by
    have := hguard
    unfold fastDistGuard at this
    rw [hBV, dbB1_sub32 (by omega) (by omega), dbB1_sub32 (by omega) (by omega)] at this
    exact this
  have hz0 : 0 < oldHv.toNat := by
    rcases Nat.eq_zero_or_pos oldHv.toNat with h0 | h0
    · exact absurd h0 hz
    · exact h0
  have hss_nat : (BitVec.ofNat 16 ssS).toNat = ssS := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]
  have hcm : (BitVec.ofNat 32 oldHv.toNat).toNat = oldHv.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpr1 : PrevReachable prog.tags m3 dw.headBid dw.prevBid hsS wsize ssS ssS := by
    have := PrevReachable.head (tags := prog.tags) (m := m3) (headBid := dw.headBid) (prevBid := dw.prevBid)
      (hsize := hsS) (wsize := wsize) (bound := ssS) (i := W.toNat) (hv := BitVec.ofNat 16 ssS)
      (by omega) (by omega) (by omega) (by omega) hrdH
    rwa [hss_nat] at this
  have hprv3 : Sem.readVal prog.tags m3 dw.prevBid (Int64.ofNat (2 * (ssS % wsize))) (.int .u16) =
      some (.int .u16 oldHv) := by rw [readVal_eq_of_blocks_eq prog.tags hpv32, ← hImod]; exact hrdP
  have hpr2 : PrevReachable prog.tags m3 dw.headBid dw.prevBid hsS wsize ssS oldHv.toNat :=
    PrevReachable.step hpr1 hz0 (by omega) (by omega) hprv3
  have hpr5 := hpr2.congr_blocks hhd53 hpv53
  have hn5 : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfC fld hf]
  have hi5 : ∀ fld, fld ∉ (["match_length", "prev_match", "prev_length", "ins_h"] : List String) →
      readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfC fld hf]
  refine ⟨hlib5, .ptr dw.stBid 0, BitVec.ofNat 32 oldHv.toNat, .ptr sb soff, dw, lvl, wsize, hsS, ssS, lookC, mlS,
    hwS, rfl, rfl, hmatch, (hi5 _ (by decide)).trans hlvl, by omega,
    (hn5 _ (by decide)).trans rws, (hn5 _ (by decide)).trans f3, (hn5 _ (by decide)).trans q5,
    (hn5 _ (by decide)).trans hlkC, hpl5, (hn5 _ (by decide)).trans q15,
    by erw [hcm]; exact hpr5, fun ma ml' _ hml' _ => ?_, by erw [hcm]; exact hz0, by erw [hcm]; exact hold_lt,
    by erw [hcm]; exact hdist, h3', cml, hhwle, ⟨sb, soff, rfl, hsb⟩⟩
  have := Option.some.inj (hml'.symm.trans hml5)
  omega

/-- `deflate_slow` against the frozen types with the `longest_match` pre/post obligations discharged
(`hLmEff` is D3's M18 clause, proposed for the next spec pass). -/
noncomputable def dbG2_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM : SlowElseMemObl prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbD1_deflateSlowSpec h userExt insInv insMeas hH hfw (dbG2_lmPre_holds h)
    (dbG2_lmPost_holds h (DeflateBlocks.dbM18_byteFrame_of_clause hLmEff)) hPrev hMa hShort hM hB hA2 hEI

def dbG2_SlowElseChainW (prog : Prog) (m m6 : Mem) (stBid : BlockId) (look ss : Nat) : Prop :=
  ∃ (hv : Nat) (m3 m5 : Mem) (pl pm ml6 ms6 : Nat),
    SlowInsRel prog m stBid look ss hv m3 ∧
    BlkMut m3 m5 stBid (fun i => (160 ≤ i ∧ i < 168) ∨ (184 ≤ i ∧ i < 188)) ∧
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pl)) ∧
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pm)) ∧
    BlkMut m5 m6 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) ∧
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) ∧
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) ∧
    (3 ≤ ml6 → ml6 ≤ look) ∧
    pl ≤ 258 ∧ ml6 ≤ 258 ∧
    (3 ≤ ml6 → ∀ ws, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms6).toNat ≤ ws - 262) ∧
    (3 ≤ pl → pl < ml6) ∧
    readField? prog.tags m6 (.ptr stBid 0) "internal_state" "match_available" = some (.int .i32 0)

/-- The precise pre-state of the else arm. -/
def dbG2_SlowElsePre2W (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat) : Prop :=
  SlowElsePre prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss ∧
  (∃ v, r'.lookup "hash_head" = some (v, ipTy)) ∧ (∃ v0, s0.regs.lookup "hash_head" = some (v0, ipTy)) ∧
  dbG2_SlowElseChainW prog m m6 stBid look ss

/-- Narrowed: the memory-level invariant re-establishment after the else arm. -/
def dbG2_SlowElseMemOblW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 m7 : Mem) (os : OSState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    BlkMut m6 m7 stBid (fun i => (168 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 1) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
    SlowElseStep prog gEnv m0 os0 m m7 os stBid flush look

/-- `SlowElseGlue` with the precise pre-state. -/
def dbG2_SlowElseGlue2W (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 m7 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    BlkMut m6 m7 stBid (fun i => (168 ≤ i ∧ i < 172) ∨ (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 1) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss + 1))) →
    Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look - 1))) →
    blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os } < n ∧
    slowLoopInvS prog gEnv m0 os0 s0 (blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os })
      { regs := r', stack := [], mem := m7, os := os }

theorem dbG2_slowElseGlue2W_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hM : dbG2_SlowElseMemOblW prog gEnv m0 os0) : dbG2_SlowElseGlue2W prog gEnv m0 os0 := by
  intro s0 n r r' m m6 m7 os stBid look ss hl1 hpre2 hbm hrd1 hrd2 hrd3
  obtain ⟨hpre, ⟨vh, hhr'⟩, ⟨vh0, hh0⟩, _⟩ := id hpre2
  obtain ⟨hmid, hlk, _, hlen, hr', _, _, _, _, hlk1, _⟩ := hpre
  obtain ⟨hos, hstk, hregs, ⟨vbf, hbf⟩, stBid', flush, hl1', hl2, hpreM, hcomp, _, hmeas, _, hty, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hos hstk hregs hbf hpreM hcomp hmeas hty
  obtain ⟨hpre7, hstep, hlk7, hstrm7, hext7⟩ := hM s0 n r r' m m6 m7 os stBid flush look ss hl1 hl2 hpre2 hbm hrd1 hrd2 hrd3
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  -- the measure
  have hpreM0 := hpreM
  rcases hpreM with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, _, _, _, _, _, _, r_ai, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  obtain ⟨hstrm7', hai7⟩ := hstrm7 sb soff hstrm
  have hmeasE : blockLoopMeas prog.tags { regs := r, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm r_ai
  have hmeas7 : blockLoopMeas prog.tags { regs := r', stack := [], mem := m7, os := os } = (look - 1) + aI :=
    blockLoopMeas_eq hs_r' hlk7 hstrm7' (hai7.trans r_ai)
  refine ⟨by omega, hos, hstk, fun x hx => ?_, ⟨vbf, ?_⟩, dw.stBid, flush, hl1, hl2, hpre7,
    slowBlockPostComposes_step hcomp (hos ▸ hpreM0) (hos ▸ hstep), rfl, fun x hx => ?_, hext7⟩
  · by_cases hxh : x = "hash_head"
    · subst hxh; exact absurd (by decide) hx
    · exact (hr' x hxh).trans (hregs x hx)
  · exact (hr' "bflush" (by decide)).trans hbf
  · simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨v, t, v0, h1, h2⟩ := hty "bflush" (by decide)
      exact ⟨v, t, v0, (hr' _ (by decide)).trans h1, h2⟩
    · exact ⟨vh, ipTy, vh0, hhr', hh0⟩


theorem dbG2_slowArms_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hLm : dbG7_SlowLmBlockVCSD prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hM : dbG2_SlowElseMemOblW prog gEnv m0 os0) :
    SlowArmsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hl1 hl2 hr0 hs0 hL hmid hlk hss hml hms hins
    hL' hhh hr' hbm35 hpl5 hpm5 hml5 hN hC hB hR
  have hctx : dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv :=
    ⟨hl1, hl2, hr0, hs0, hL, hmid, hlk, hss, hml, hms, hins, hL', hhh, hr', hbm35, hpl5, hpm5, hml5, hN, hC, hB, hR⟩
  have hok := internalStateLayoutOK_of_init h
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  refine hLm K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx (fun m6 ml6 ma6 hpost hdist => ?_)
  have hpost0 := hpost
  obtain ⟨hbm56, hml6, ⟨ms6, hms6⟩, hml6b, hml6258, hml258, hml6f, hplf, hmaf, ⟨sblk, hsb, hrw, hsz, hba⟩,
    hss6, hlk6, hlk1, hlk32⟩ := hpost
  -- the else-of-else: `match_available` test, then pending-literal arm or else arm
  have helse : ¬ (3 ≤ ml ∧ ml6 ≤ ml) →
      vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
        (dbP6_KB K L) (SymState.mk r' [] m6 os)
        (.ifStmt ((CExpr.var "s").arrow "match_available") (slowArmMaT prog gEnv m0 os0 insInv insMeas)
          (some slowElseBlk)) := by
    intro hnp
    rw [vcStmtGen_ifStmt_some_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hmaf ?_
    unfold vcBranch vcTruthy
    refine ⟨fun hne => hMa K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost0 hnp hne,
      fun hz => ?_⟩
    have hz' : ma6 = 0 := Decidable.of_not_not hz
    subst hz'
    have hchain : dbG2_SlowElseChainW prog m m6 stBid look ss :=
      ⟨hv, m3, m5, ml, ms, ml6, ms6, hins,
        hbm35.mono (fun i hi => by rcases hi with h1 | h1 | h1 <;> omega), hpl5, hpm5, hbm56, hml6, hms6,
        hml6b, hml258, hml6258, fun h3 ws hws => hdist ms6 hms6 h3 (Nat.lt_of_not_le fun h' => hnp ⟨by omega, h'⟩) ws hws,
        fun h3 => Nat.lt_of_not_le fun h' => hnp ⟨h3, h'⟩, hmaf⟩
    have hh0 : ∃ v0, s0.regs.lookup "hash_head" = some (v0, ipTy) := ⟨.undef, by rw [hr0]; rfl⟩
    have hpre2 : dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss :=
      ⟨⟨hmid, hlk, hss, by rw [hL, hL'], hr', ⟨hv, m3, hins⟩, ⟨sblk, hsb, hrw, hsz, hba⟩, hss6, hlk6, hlk1, hlk32⟩,
        ⟨_, hhh⟩, hh0, hchain⟩
    refine slow_else_vc h hs_r' hsb hrw hsz hba hss6 hlk6 hlk1 hlk32 (fun m7 hbm hrd1 hrd2 hrd3 => ?_)
    obtain ⟨hlt, hinv⟩ := dbG2_slowElseGlue2W_of hM s0 n r r' m m6 m7 os stBid look ss hl1 hpre2 hbm hrd1 hrd2 hrd3
    show K.normal (SymState.exitBlock (SymState.mk r' [] m7 os) L 0)
    rw [SymState.exitBlock_self_bl _ hL' (show List.length ([] : Env) = 0 from rfl)]
    exact hN _ hlt hinv
  -- the arm split
  rw [vcStmtListGen_singleton_mk, slowArms_shape, vcStmtGen_ifStmt_some_mk]
  show vcExprR _ _ _ _ _ _ _ (.logAnd (.binary .ge ((CExpr.var "s").arrow "prev_length") (.lit 3))
    (.binary .le ((CExpr.var "s").arrow "match_length") ((CExpr.var "s").arrow "prev_length"))) _
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hplf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  erw [u32_rt_bl ml (by omega)]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ ml := by unfold Sem.cmpOrd at hc; simp at hc; omega
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hml6f ?_
    refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hplf ?_
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    erw [u32_rt_bl ml6 (by omega), u32_rt_bl ml (by omega)]
    refine vcBranch_ite_fb (fun hc2 => vcBranch_one_fb ?_) (fun hc2 => vcBranch_zero_fb ?_)
    · have h4 : ml6 ≤ ml := by unfold Sem.cmpOrd at hc2; simp at hc2; omega
      exact hPrev K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost0 h3 h4
    · have h4 : ¬ ml6 ≤ ml := by unfold Sem.cmpOrd at hc2; simp at hc2; omega
      exact helse (fun ⟨_, h⟩ => h4 h)
  · have h3 : ¬ 3 ≤ ml := by unfold Sem.cmpOrd at hc; simp at hc; omega
    exact vcBranch_zero_fb (helse (fun ⟨h, _⟩ => h3 h))


/-- `deflate_slow` against the frozen types: `longest_match` block proved (pre/post here, under the M18
clause `hLmEff`), the else arm for all lookahead values via the weakened chain (M20, `hM`). -/
noncomputable def dbG2_deflateSlowSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hM : dbG2_SlowElseMemOblW prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbD1_toFrozenPreSlow h hEI
    (deflateSlowSpec_closedS7 h userExt insInv insMeas hH hfw
      (dbG2_slowArms_of h userExt _ _ _ _
        (dbG7_slowLmBlockD_of h userExt _ _ _ _ (dbC3_lmFacts_holds h) (dbG2_lmPre_holds h)
          (dbG7_lmPostD_holds h (DeflateBlocks.dbM18_byteFrame_of_clause hLmEff)) (dbC3_midReads_holds h))
        hPrev hMa hM) hB
      (dbP5_slowPendingFull_of h userExt _ _ _ _ hB hA2) hA2)

end Zlib.Proof
