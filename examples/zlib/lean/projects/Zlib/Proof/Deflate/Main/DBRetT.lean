import Zlib.Proof.Deflate.Main.DBRet

/-!
# `deflate()` — the emit-tuple clause at the `need_more` return (`Zlib.Proof.DeflateMainDBRetT`)

`dm_blk_t`: the emit-tuple facts of a block post. `dmDBRetMeas2_of`: `DMDBRetMeas2` from `DMDBRetMeas3`, which
keeps the emit-tuple clause only for `finish_started`.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxHeartbeats 3200000

theorem dm_blk_t {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1) :
    ∃ aIm aOm aI1 aO1, readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aIm ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aOm ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 ∧ aO1 ≤ aOm ∧
      (0 ≤ flush.toInt → flush.toInt ≤ 5 → bs.toInt = 0 →
        Tuple5Le (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt) (deflateEmitTuple prog.tags mm dw aIm flush.toInt) ∧
        (aO1 < aOm → aO1 = 0 → aOm ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt)
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt))) ∧
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "last_flush" ∧
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "status" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ∧
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, hinvB, _, _, _, s_ai, _, s_ao, _, t_ai, _, t_ao, _, _, _, _, haO, _, _, _, _, _, _, _, _, _, _, _, _, _,
    htup, hflds, _⟩, _⟩ := hbp
  subst hsp hsP
  injection hargs with e1 e2
  injection e2 with e2 _
  injection e2 with _ e2
  subst e2
  injection hret with _ e3
  subst e3
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e1, hs1] at hs2
  simp only [Option.some.injEq, Val.ptr.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  have e4 := deflateStateInv_unique_de hinv hinvA
  subst e4
  refine ⟨aI, aO, aI', aO', s_ai, s_ao, t_ai, t_ao, haO, fun f0 f5 hr => ?_, hflds "last_flush" (by simp),
    hflds "status" (by simp), hinvB⟩
  have := (htup f0 f5).2.1 (Or.inl hr)
  exact this

theorem dm_t5_need (t1 tm t3 t3' : Nat × Nat × Nat × Nat × Nat) (aO aOm aO1 aO' : Nat)
    (hLe : Tuple5Le t1 tm) (hLt : aO1 < aOm → aO1 = 0 → aOm ≥ 8 → Tuple5Lt t1 tm)
    (h15 : t1.2.2.2.2 = 0) (hm4 : tm.2.2.2.1 = 0) (hm5 : tm.2.2.2.2 = 0) (h35 : t3.2.2.2.2 = 0)
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hO : aO1 ≤ aOm) (hOm : aOm ≤ aO) (hO' : aO' = aO1)
    (h3' : aO1 ≠ 0 → t3' = t1)
    (h4 : t3'.1 = t1.1 ∧ t3'.2.1 = t1.2.1 ∧ t3'.2.2.1 = t1.2.2.1 ∧ t3'.2.2.2.1 = t1.2.2.2.1)
    (hlt : aO' < aO) :
    (aO' > 0 → Tuple5Le t3' t3) ∧ (aO' = 0 → aO ≥ 8 → Tuple5Lt t3' t3) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t1
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  obtain ⟨d1, d2, d3, d4, d5⟩ := t3'
  simp only [Tuple5Le, Tuple5Lt, dmLex3Le, Prod.mk.injEq] at *
  subst hO'
  refine ⟨fun hpos => ?_, fun hz h8 => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3' (by omega)
    rcases Nat.lt_or_ge aOm aO with hl | hl
    · have := hpg hl; omega
    · have := hlex (by omega); omega
  · rcases Nat.lt_or_ge aOm aO with hl | hl
    · have := hpg hl; omega
    · have := hlex (by omega); have := hLt (by omega) hz (by omega); omega

/-- Named hypothesis (narrower than `DMDBRetMeas2`): the emit-tuple clause only for `finish_started`. -/
def DMDBRetMeas3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    (bs.toNat = 2 → ∀ aI aI' aO aO' hd0,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 →
      hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      (aO' > 0 → Tuple5Le (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt)) ∧
      (aO' = 0 → aO ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt))) ∧
    DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3' ∧
    DeflateMain.DeflatePendingDrained prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3'

theorem dmDBRetMeas2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hM : DMDBRetMeas3 B) :
    DMDBRetMeas2 B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hT2, hP, hD⟩ := hM m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  refine ⟨fun aI aI' aO aO' hd0 s_ai t_ai s_ao t_ao hgz hn f0 f5 hlt => ?_, hP, hD⟩
  by_cases e2 : bs.toNat = 2
  · exact hT2 e2 aI aI' aO aO' hd0 s_ai t_ai s_ao t_ao hgz hn f0 f5 hlt
  have e0 : bs.toNat = 0 := by omega
  obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, _, _, _⟩, _, hpdm, hlex, _⟩ := hd
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os1 := by
    obtain ⟨c, hc, hpo'⟩ := hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, hO1m, htb, hlf1, _, hinv1⟩ := dm_blk_t hinvm hbp
  have hr0 : bs.toInt = 0 := by have := dm_u32_toInt e0 (by decide); simpa using this
  obtain ⟨htLe, htLt⟩ := htb f0 f5 hr0
  have e21 : m2 = m1 := by
    rcases h2 with ⟨hh, _⟩ | ⟨_, e⟩
    · omega
    · exact e
  subst e21
  have ea : a = aO1 := by rw [r_ao1] at ha; exact (Option.some.inj ha).symm
  subst a
  -- `aO_mm ≤ aO`
  have hOm : aOm ≤ aO := by
    rcases hpo with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
    cases hargs
    rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, _, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _, _,
      _, _, _, s_aox, _, _, _, s_ao1x, _, haO1x, _⟩
    · cases hbad
    cases e
    rw [s_ao] at s_aox; injection s_aox with s_aox; subst s_aox
    rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
    exact haO1x
  -- `last_flush` facts
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  have hlf1' : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField? at hlfm ⊢; rw [hlf1]; exact hlfm
  have hT5 : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.2 = 0 := by
    intro x a' hx; unfold deflateEmitTuple; simp [hx]
  have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      deflateFlushMeasure prog.tags x dw a' flush.toInt =
        ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
    intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
  have hm4 : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1 = 0 := by
    unfold deflateEmitTuple; simp [hpdm]
  -- `m2 → m3'`
  have hst : (aO1 ≠ 0 → m3' = m2) ∧ readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.1 =
        (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.1 =
        (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.2.1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.2.1 =
        (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.2.2.1 := by
    rcases hlf with ⟨h0, hmut, _⟩ | ⟨h0, rfl⟩
    · have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
      obtain ⟨stblk, hstb, _, _⟩ := hinv1.owned_heap dw.stBid hstO
      have hTl := dm_lf_rf h hmut hstb hne
      have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
      have hS := hmut.2.1 sb hsbne
      have hN : ∀ fld, fld ≠ "last_flush" → readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        unfold readNatField?; rw [hTl fld hf]
      have hI : ∀ fld, fld ≠ "last_flush" → readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        unfold readIntField?; rw [hTl fld hf]
      refine ⟨fun hh => absurd h0 hh, (readNatField?_congr_block _ hS).trans r_ai1,
        (readNatField?_congr_block _ hS).trans r_ao1, ?_, ?_, ?_, ?_⟩ <;> unfold deflateEmitTuple <;>
        simp only [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
          hN "strstart" (by decide), hI "block_start" (by decide), hN "sym_next" (by decide),
          hI "status" (by decide), hI "wrap" (by decide), hN "pending" (by decide)]
    · exact ⟨fun _ => rfl, r_ai1, r_ao1, rfl, rfl, rfl, rfl⟩
  obtain ⟨h3e, v_ai, v_ao, q1, q2, q3, q4⟩ := hst
  rw [v_ai] at t_ai; injection t_ai with t_ai; subst t_ai
  rw [v_ao] at t_ao; injection t_ao with t_ao; subst t_ao
  have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by
    rw [hgz, hn]
  refine dm_t5_need _ _ _ _ aO aOm aO1 aO1 htLe htLt (hT5 _ _ hlf1') hm4 (hT5 _ _ hlfm) (hT5 _ _ hlf3)
    (fun e => hlex hgzn aI aIm aO s_ai r_aim s_ao (by rw [← e]; exact r_aom)) (fun hl => ?_) hO1m hOm rfl
    (fun hne0 => by rw [h3e hne0]) ⟨q1, q2, q3, q4⟩ hlt
  have := hprogG sb soff dw flush aI aIm aO aOm rfl hinv3 hgzn f0 f5 s_ai r_aim s_ao r_aom hl
    (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
  rwa [hM _ _ hlfm, hM _ _ hlf3] at this

theorem dm_t5_prog (t1 tm t3 t3' u w : Nat × Nat × Nat × Nat × Nat) (aO aOm aO1 : Nat)
    (hLe : Tuple5Le t1 tm) (hLt : aO1 < aOm → aO1 = 0 → aOm ≥ 8 → Tuple5Lt t1 tm)
    (h15 : t1.2.2.2.2 = 0) (hm4 : tm.2.2.2.1 = 0) (hm5 : tm.2.2.2.2 = 0) (h35 : t3.2.2.2.2 = 0)
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (_hO : aO1 ≤ aOm) (hOm : aOm ≤ aO)
    (h4 : t3'.1 = t1.1 ∧ t3'.2.1 = t1.2.1 ∧ t3'.2.2.1 = t1.2.2.1 ∧ t3'.2.2.2.1 = t1.2.2.2.1)
    (hu : u.1 = t3'.1 ∧ u.2.1 = t3'.2.1 ∧ u.2.2.1 = t3'.2.2.1 ∧ u.2.2.2.1 = t3'.2.2.2.1)
    (hw : w = (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (_hlt : aO1 < aO) (hc : ¬ (aOm = aO ∧ ¬ (aO1 = 0 ∧ 8 ≤ aO))) : Tuple5Lt u w := by
  subst hw
  obtain ⟨a1, a2, a3, a4, a5⟩ := t1
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  obtain ⟨d1, d2, d3, d4, d5⟩ := t3'
  obtain ⟨e1, e2, e3, e4, e5⟩ := u
  simp only [Tuple5Le, Tuple5Lt, dmLex3Le, Prod.mk.injEq] at *
  rcases Nat.lt_or_ge aOm aO with hl | hl
  · have := hpg hl; omega
  · have h1 := hlex (by omega)
    have h2 : aO1 = 0 ∧ 8 ≤ aO := by
      by_cases hh : aO1 = 0 ∧ 8 ≤ aO
      · exact hh
      · exact absurd ⟨by omega, hh⟩ hc
    have := hLt (by omega) h2.1 (by omega)
    omega

/-- Named hypothesis (narrower than `DMDBRetMeas3`): the emit-tuple clause at `finish_started`, the progress clause
at `finish_started` and at a `need_more` return with no output before the block call and not
(`avail_out' = 0` with `avail_out ≥ 8`) (correction 23), and `DeflatePendingDrained` (correction 21). -/
def DMDBRetMeas4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    (bs.toNat = 2 → ∀ aI aI' aO aO' hd0,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 →
      hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      (aO' > 0 → Tuple5Le (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt)) ∧
      (aO' = 0 → aO ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt))) ∧
    (∀ aI aI' aO aO',
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      (bs.toNat = 2 ∨ (readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
        ¬ (aO' = 0 ∧ 8 ≤ aO))) →
      Tuple5Lt (deflateFlushMeasure prog.tags m3' dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt)) ∧
    DeflateMain.DeflatePendingDrained prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3'

theorem dmDBRetMeas3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hM : DMDBRetMeas4 B) :
    DMDBRetMeas3 B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hT2, hP4, hD⟩ := hM m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  refine ⟨hT2, fun sb' soff' dw' fl aI aI' aO aO' hargs' hi hgzn f0 f5 s_ai t_ai s_ao t_ao hlt _ => ?_, hD⟩
  obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj hargs'
  have e := deflateStateInv_unique_de E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi
  subst e
  by_cases e2 : bs.toNat = 2
  · exact hP4 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt (Or.inl e2)
  have e0 : bs.toNat = 0 := by omega
  obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, _, _, _⟩, _, hpdm, hlex, _⟩ := hd
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os1 := by
    obtain ⟨c, hc, hpo'⟩ := hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, hO1m, htb, hlf1, _, hinv1⟩ := dm_blk_t hinvm hbp
  have hr0 : bs.toInt = 0 := by have := dm_u32_toInt e0 (by decide); simpa using this
  obtain ⟨htLe, htLt⟩ := htb f0 f5 hr0
  have e21 : m2 = m1 := by
    rcases h2 with ⟨hh, _⟩ | ⟨_, e⟩
    · omega
    · exact e
  subst e21
  have ea : a = aO1 := by rw [r_ao1] at ha; exact (Option.some.inj ha).symm
  subst a
  -- `aO_mm ≤ aO`
  have hOm : aOm ≤ aO := by
    rcases hpo with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
    cases hargs
    rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, _, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _, _,
      _, _, _, s_aox, _, _, _, s_ao1x, _, haO1x, _⟩
    · cases hbad
    cases e
    rw [s_ao] at s_aox; injection s_aox with s_aox; subst s_aox
    rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
    exact haO1x
  -- `last_flush` facts
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  have hlf1' : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField? at hlfm ⊢; rw [hlf1]; exact hlfm
  have hT5 : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.2 = 0 := by
    intro x a' hx; unfold deflateEmitTuple; simp [hx]
  have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      deflateFlushMeasure prog.tags x dw a' flush.toInt =
        ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
    intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
  have hm4 : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1 = 0 := by
    unfold deflateEmitTuple; simp [hpdm]
  -- `m2 → m3'`
  have hst : (aO1 ≠ 0 → m3' = m2) ∧ readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.1 =
        (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.1 =
        (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.2.1 ∧
      (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.2.1 =
        (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.2.2.1 := by
    rcases hlf with ⟨h0, hmut, _⟩ | ⟨h0, rfl⟩
    · have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
      obtain ⟨stblk, hstb, _, _⟩ := hinv1.owned_heap dw.stBid hstO
      have hTl := dm_lf_rf h hmut hstb hne
      have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
      have hS := hmut.2.1 sb hsbne
      have hN : ∀ fld, fld ≠ "last_flush" → readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        unfold readNatField?; rw [hTl fld hf]
      have hI : ∀ fld, fld ≠ "last_flush" → readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        unfold readIntField?; rw [hTl fld hf]
      refine ⟨fun hh => absurd h0 hh, (readNatField?_congr_block _ hS).trans r_ai1,
        (readNatField?_congr_block _ hS).trans r_ao1, ?_, ?_, ?_, ?_⟩ <;> unfold deflateEmitTuple <;>
        simp only [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
          hN "strstart" (by decide), hI "block_start" (by decide), hN "sym_next" (by decide),
          hI "status" (by decide), hI "wrap" (by decide), hN "pending" (by decide)]
    · exact ⟨fun _ => rfl, r_ai1, r_ao1, rfl, rfl, rfl, rfl⟩
  obtain ⟨h3e, v_ai, v_ao, q1, q2, q3, q4⟩ := hst
  rw [v_ai] at t_ai; injection t_ai with t_ai; subst t_ai
  rw [v_ao] at t_ao; injection t_ao with t_ao; subst t_ao
  have hlf3' : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∨
      readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
    rcases hlf with ⟨_, _, hr⟩ | ⟨_, rfl⟩
    · right; unfold readIntField?; rw [hr]; rfl
    · exact Or.inl hlf1'
  have hM' : ∀ x a', (readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∨
      readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1)) →
      (deflateFlushMeasure prog.tags x dw a' flush.toInt).1 = (deflateEmitTuple prog.tags x dw a' flush.toInt).1 ∧
      (deflateFlushMeasure prog.tags x dw a' flush.toInt).2.1 = (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1 ∧
      (deflateFlushMeasure prog.tags x dw a' flush.toInt).2.2.1 =
        (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1 ∧
      (deflateFlushMeasure prog.tags x dw a' flush.toInt).2.2.2.1 =
        (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1 := by
    rintro x a' (hx | hx) <;> unfold deflateFlushMeasure deflateEmitTuple <;> simp [hx]
  by_cases hc : aOm = aO ∧ ¬ (aO1 = 0 ∧ 8 ≤ aO)
  · exact hP4 aI aI1 aO aO1 s_ai v_ai s_ao v_ao hgzn f0 f5 hlt (Or.inr ⟨by rw [← hc.1]; exact r_aom, hc.2⟩)
  refine dm_t5_prog _ _ _ _ _ _ aO aOm aO1 htLe htLt (hT5 _ _ hlf1') hm4 (hT5 _ _ hlfm) (hT5 _ _ hlf3)
    (fun e => hlex hgzn aI aIm aO s_ai r_aim s_ao (by rw [← e]; exact r_aom)) (fun hl => ?_) hO1m hOm
    ⟨q1, q2, q3, q4⟩ (hM' _ _ hlf3') (hM _ _ hlf3) hlt hc
  have := hprogG sb soff dw flush aI aIm aO aOm rfl hinv3 hgzn f0 f5 s_ai r_aim s_ao r_aom hl
    (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
  rwa [hM _ _ hlfm, hM _ _ hlf3] at this

theorem dm_blk_t2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1) :
    ∃ aIm aI1, readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aIm ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
      (0 ≤ flush.toInt → flush.toInt ≤ 5 →
        (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).1 < (deflateEmitTuple prog.tags mm dw aIm flush.toInt).1 ∨
        ((deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags mm dw aIm flush.toInt).1 ∧
         (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.1 ≤
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1)) ∧
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "wrap" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "wrap" := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, _, _, _, _, s_ai, _, _, _, t_ai, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    htup, hflds, _⟩, _⟩ := hbp
  subst hsp hsP
  injection hargs with e1 e2
  injection e2 with e2 _
  injection e2 with _ e2
  subst e2
  injection hret with _ e3
  subst e3
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e1, hs1] at hs2
  simp only [Option.some.injEq, Val.ptr.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  have e4 := deflateStateInv_unique_de hinv hinvA
  subst e4
  exact ⟨aI, aI', s_ai, t_ai, fun f0 f5 => (htup f0 f5).1, hflds "wrap" (by simp)⟩

theorem dm_t5_fin (t1 tm t3 t3' u w : Nat × Nat × Nat × Nat × Nat) (aO aOm : Nat)
    (hb : t1.1 < tm.1 ∨ (t1.1 = tm.1 ∧ t1.2.1 ≤ tm.2.1))
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hOm : aOm ≤ aO) (h1 : t3'.1 = t1.1) (h2 : t3'.2.1 = t1.2.1) (h3 : t3'.2.2.1 < tm.2.2.1)
    (hu : u.1 = t3'.1 ∧ u.2.1 = t3'.2.1 ∧ u.2.2.1 = t3'.2.2.1)
    (hw : w.1 = t3.1 ∧ w.2.1 = t3.2.1 ∧ w.2.2.1 = t3.2.2.1) : Tuple5Lt u w := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t1
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  obtain ⟨d1, d2, d3, d4, d5⟩ := t3'
  obtain ⟨e1, e2, e3, e4, e5⟩ := u
  obtain ⟨f1, f2, f3, f4, f5⟩ := w
  simp only [Tuple5Lt, dmLex3Le] at *
  rcases Nat.lt_or_ge aOm aO with hl | hl
  · have := hpg hl; omega
  · have := hlex (by omega); omega

/-- Named hypothesis (narrower than `DMDBRetMeas4`): `finish_started` only when `FINISH_STATE` was already set
before the block call (correction 22); the `need_more` progress residue (correction 23);
`DeflatePendingDrained` (correction 21). -/
def DMDBRetMeas5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    (bs.toNat = 2 → readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
      ∀ aI aI' aO aO' hd0,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 →
      hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      (aO' > 0 → Tuple5Le (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt)) ∧
      (aO' = 0 → aO ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt))) ∧
    (∀ aI aI' aO aO',
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      ((bs.toNat = 2 ∧ readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666) ∨
        (readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧ ¬ (aO' = 0 ∧ 8 ≤ aO))) →
      Tuple5Lt (deflateFlushMeasure prog.tags m3' dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt)) ∧
    DeflateMain.DeflatePendingDrained prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3'

theorem dmDBRetMeas4_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hM : DMDBRetMeas5 B) :
    DMDBRetMeas4 B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  obtain ⟨hT5, hP5, hD⟩ := hM m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  have hstat : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 :=
    E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have key : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 →
      bs.toNat = 2 → ∀ aI aI' aO aO',
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt) ∧
      Tuple5Lt (deflateFlushMeasure prog.tags m3' dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt) := by
    intro hs113 e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 _
    obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
    subst hdw
    obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, _, _, _⟩, _, hpdm, hlex, _⟩ := hd
    have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
        m1 os1 := by
      obtain ⟨c, hc, hpo'⟩ := hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [B.stored.post_eq] at hpo'; exact hpo'
      · rw [B.huff.post_eq] at hpo'; exact hpo'
      · rw [B.rle.post_eq] at hpo'; exact hpo'
      · rw [B.fast.post_eq] at hpo'; exact hpo'
      · rw [B.slow.post_eq] at hpo'; exact hpo'
    obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, _, _, _, _, hinv1⟩ := dm_blk_t hinvm hbp
    obtain ⟨aIm', aI1', r_aim', r_ai1', hb2, hwr1⟩ := dm_blk_t2 hinvm hbp
    rw [r_aim] at r_aim'; injection r_aim' with r_aim'; subst r_aim'
    rw [r_ai1] at r_ai1'; injection r_ai1' with r_ai1'; subst r_ai1'
    obtain ⟨aI1'', aO1'', _, u_ao, _, rb2⟩ := dm_blk_r hinvm hbp
    rw [r_ao1] at u_ao; injection u_ao with u_ao; subst u_ao
    have hr2 : bs.toInt = 2 := by have := dm_u32_toInt e2 (by decide); simpa using this
    have hO10 : aO1 = 0 := rb2 hr2
    have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
    obtain ⟨hmut12, hst2⟩ : MemMutRange m1 m2 dw.stBid 8 12 ∧
        readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      rcases h2 with ⟨_, hm, hs⟩ | ⟨hh, _⟩
      · exact ⟨hm, hs⟩
      · exact absurd (Or.inl e2) hh
    have ha0 : a = 0 := by
      rw [readNatField?_congr_block _ (hmut12.2.1 sb hsbne), r_ao1] at ha
      injection ha with ha; omega
    obtain ⟨hmut23, _⟩ : MemMutRange m2 m3' dw.stBid 76 80 ∧ True := by
      rcases hlf with ⟨_, hm, _⟩ | ⟨hh, _⟩
      · exact ⟨hm, trivial⟩
      · exact absurd ha0 hh
    obtain ⟨stblk1, hstb1, _, _⟩ := hinv1.owned_heap dw.stBid hstO
    obtain ⟨stblk2, hstb2, _⟩ := hmut12.2.2 _ hstb1
    have hTs := dm_st_rf h hmut12 hstb1 hne
    have hTl := dm_lf_rf h hmut23 hstb2 hne
    have hS : m3'.blocks sb = m1.blocks sb := (hmut23.2.1 sb hsbne).trans (hmut12.2.1 sb hsbne)
    rw [(readNatField?_congr_block _ hS).trans r_ai1] at t_ai; injection t_ai with t_ai; subst t_ai
    have hN : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
        readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
      unfold readNatField?; rw [hTl fld g2, hTs fld g1]
    have hI : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
        readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
      unfold readIntField?; rw [hTl fld g2, hTs fld g1]
    have hst3' : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      have := hst2; unfold readIntField? at this ⊢; rw [hTl _ (by decide)]; exact this
    have hOm : aOm ≤ aO := by
      rcases hpo with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
      cases hargs
      rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, _, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _,
        _, _, _, _, s_aox, _, _, _, s_ao1x, _, haO1x, _⟩
      · cases hbad
      cases e
      rw [s_ao] at s_aox; injection s_aox with s_aox; subst s_aox
      rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
      exact haO1x
    have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      unfold readIntField?; rw [hrd]; rfl
    have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
        deflateFlushMeasure prog.tags x dw a' flush.toInt =
          ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
      intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
    have hlexA : aOm = aO → dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt) :=
      fun e => hlex hgzn aI aIm aO s_ai r_aim s_ao (by rw [← e]; exact r_aom)
    have hpgA : aOm < aO → Tuple5Lt
        ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1, 0)
        ((deflateEmitTuple prog.tags m3 dw aI flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.2.2.1, 0) := by
      intro hl
      have := hprogG sb soff dw flush aI aIm aO aOm rfl hinv3 hgzn f0 f5 s_ai r_aim s_ao r_aom hl
        (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
      rwa [hM _ _ hlfm, hM _ _ hlf3] at this
    have q1 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).1 := by
      unfold deflateEmitTuple
      simp only [hN "lookahead" (by decide) (by decide), hN "match_available" (by decide) (by decide),
        hI "level" (by decide) (by decide), hN "strstart" (by decide) (by decide),
        hI "block_start" (by decide) (by decide)]
    have q2 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.1 =
        (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.1 := by
      unfold deflateEmitTuple; simp only [hN "sym_next" (by decide) (by decide)]
    have q3 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.1 <
        (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1 := by
      unfold deflateEmitTuple; simp only [hst3', hs113, Option.getD_some]
      simp only [deflatePhaseRank]; split <;> omega
    exact ⟨dm_t5_fin _ _ _ _ _ _ aO aOm (hb2 f0 f5) hlexA hpgA hOm q1 q2 q3 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩,
      dm_t5_fin _ _ _ _ _ _ aO aOm (hb2 f0 f5) hlexA hpgA hOm q1 q2 q3 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩⟩
  refine ⟨fun e2 aI aI' aO aO' hd0 s_ai t_ai s_ao t_ao hgz hn f0 f5 hlt => ?_,
    fun aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt hcase => ?_, hD⟩
  · rcases hstat with hs | hs
    · have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by
        rw [hgz, hn]
      have := (key hs e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt).1
      exact ⟨fun _ => Or.inr this, fun _ _ => this⟩
    · exact hT5 e2 hs aI aI' aO aO' hd0 s_ai t_ai s_ao t_ao hgz hn f0 f5 hlt
  · by_cases e2 : bs.toNat = 2
    · rcases hstat with hs | hs
      · exact (key hs e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt).2
      · exact hP5 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt (Or.inl ⟨e2, hs⟩)
    · exact hP5 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt (Or.inr (hcase.resolve_left e2))

theorem dm_t5_strict (t1 tm t3 t3' u w : Nat × Nat × Nat × Nat × Nat) (aO aOm : Nat)
    (hLt : Tuple5Lt t1 tm) (z1 : t1.2.2.2.2 = 0) (z2 : tm.2.2.2.2 = 0)
    (hlex : aOm = aO → dmLex3Le tm t3)
    (hpg : aOm < aO → Tuple5Lt (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, 0) (t3.1, t3.2.1, t3.2.2.1, t3.2.2.2.1, 0))
    (hOm : aOm ≤ aO)
    (h4 : t3'.1 = t1.1 ∧ t3'.2.1 = t1.2.1 ∧ t3'.2.2.1 = t1.2.2.1 ∧ t3'.2.2.2.1 = t1.2.2.2.1)
    (hu : u.1 = t3'.1 ∧ u.2.1 = t3'.2.1 ∧ u.2.2.1 = t3'.2.2.1 ∧ u.2.2.2.1 = t3'.2.2.2.1)
    (hw : w.1 = t3.1 ∧ w.2.1 = t3.2.1 ∧ w.2.2.1 = t3.2.2.1 ∧ w.2.2.2.1 = t3.2.2.2.1)
    (hpend : aOm = aO → tm.2.2.2.1 = 0) : Tuple5Lt u w := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := t1
  obtain ⟨b1, b2, b3, b4, b5⟩ := tm
  obtain ⟨c1, c2, c3, c4, c5⟩ := t3
  obtain ⟨d1, d2, d3, d4, d5⟩ := t3'
  obtain ⟨e1, e2, e3, e4, e5⟩ := u
  obtain ⟨f1, f2, f3, f4, f5⟩ := w
  simp only [Tuple5Lt, dmLex3Le] at *
  rcases Nat.lt_or_ge aOm aO with hl | hl
  · have := hpg hl; omega
  · have := hlex (by omega); have := hpend (by omega); omega

/-- Block-post clauses requested for the spec pass (corrections 21–23), as a named hypothesis. -/
def DMBlockPostX (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (dw : DeflateWitness) (flush : BitVec IntKind.i32.bits) (r : BitVec IntKind.u32.bits) m' os'
    (sb : BlockId) (soff : Int64),
    FrozenDeflateBlockPost prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 r) m' os' →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ aI aO aI' aO', readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      (r.toInt = 0 → aO' ≠ 0 → readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some 0) ∧
      (0 ≤ flush.toInt → flush.toInt ≤ 5 → r.toInt = 2 →
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
        Tuple5Lt (deflateEmitTuple prog.tags m' dw aI' flush.toInt) (deflateEmitTuple prog.tags m dw aI flush.toInt)) ∧
      (0 ≤ flush.toInt → flush.toInt ≤ 5 → (r.toInt = 0 ∨ r.toInt = 1) → aO' < aO →
        Tuple5Lt (deflateEmitTuple prog.tags m' dw aI' flush.toInt) (deflateEmitTuple prog.tags m dw aI flush.toInt))


theorem dmDBRetMeas4_ofX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hX : DMBlockPostX prog gEnv m0 os0) : DMDBRetMeas4 B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3' E hco h2 hb02 ha hlf
  have hstat : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 ∨
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 :=
    E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have key : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 113 →
      bs.toNat = 2 → ∀ aI aI' aO aO',
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt) ∧
      Tuple5Lt (deflateFlushMeasure prog.tags m3' dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt) := by
    intro hs113 e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 _
    obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
    subst hdw
    obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, _, _, _⟩, _, hpdm, hlex, _⟩ := hd
    have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
        m1 os1 := by
      obtain ⟨c, hc, hpo'⟩ := hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [B.stored.post_eq] at hpo'; exact hpo'
      · rw [B.huff.post_eq] at hpo'; exact hpo'
      · rw [B.rle.post_eq] at hpo'; exact hpo'
      · rw [B.fast.post_eq] at hpo'; exact hpo'
      · rw [B.slow.post_eq] at hpo'; exact hpo'
    obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, _, _, _, _, hinv1⟩ := dm_blk_t hinvm hbp
    obtain ⟨aIm', aI1', r_aim', r_ai1', hb2, hwr1⟩ := dm_blk_t2 hinvm hbp
    rw [r_aim] at r_aim'; injection r_aim' with r_aim'; subst r_aim'
    rw [r_ai1] at r_ai1'; injection r_ai1' with r_ai1'; subst r_ai1'
    obtain ⟨aI1'', aO1'', _, u_ao, _, rb2⟩ := dm_blk_r hinvm hbp
    rw [r_ao1] at u_ao; injection u_ao with u_ao; subst u_ao
    have hr2 : bs.toInt = 2 := by have := dm_u32_toInt e2 (by decide); simpa using this
    have hO10 : aO1 = 0 := rb2 hr2
    have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
    obtain ⟨hmut12, hst2⟩ : MemMutRange m1 m2 dw.stBid 8 12 ∧
        readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      rcases h2 with ⟨_, hm, hs⟩ | ⟨hh, _⟩
      · exact ⟨hm, hs⟩
      · exact absurd (Or.inl e2) hh
    have ha0 : a = 0 := by
      rw [readNatField?_congr_block _ (hmut12.2.1 sb hsbne), r_ao1] at ha
      injection ha with ha; omega
    obtain ⟨hmut23, _⟩ : MemMutRange m2 m3' dw.stBid 76 80 ∧ True := by
      rcases hlf with ⟨_, hm, _⟩ | ⟨hh, _⟩
      · exact ⟨hm, trivial⟩
      · exact absurd ha0 hh
    obtain ⟨stblk1, hstb1, _, _⟩ := hinv1.owned_heap dw.stBid hstO
    obtain ⟨stblk2, hstb2, _⟩ := hmut12.2.2 _ hstb1
    have hTs := dm_st_rf h hmut12 hstb1 hne
    have hTl := dm_lf_rf h hmut23 hstb2 hne
    have hS : m3'.blocks sb = m1.blocks sb := (hmut23.2.1 sb hsbne).trans (hmut12.2.1 sb hsbne)
    rw [(readNatField?_congr_block _ hS).trans r_ai1] at t_ai; injection t_ai with t_ai; subst t_ai
    have hN : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
        readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
      unfold readNatField?; rw [hTl fld g2, hTs fld g1]
    have hI : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
        readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
      unfold readIntField?; rw [hTl fld g2, hTs fld g1]
    have hst3' : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      have := hst2; unfold readIntField? at this ⊢; rw [hTl _ (by decide)]; exact this
    have hOm : aOm ≤ aO := by
      rcases hpo with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
      cases hargs
      rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, _, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _,
        _, _, _, _, s_aox, _, _, _, s_ao1x, _, haO1x, _⟩
      · cases hbad
      cases e
      rw [s_ao] at s_aox; injection s_aox with s_aox; subst s_aox
      rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
      exact haO1x
    have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      unfold readIntField?; rw [hrd]; rfl
    have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
        deflateFlushMeasure prog.tags x dw a' flush.toInt =
          ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
      intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
    have hlexA : aOm = aO → dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt) :=
      fun e => hlex hgzn aI aIm aO s_ai r_aim s_ao (by rw [← e]; exact r_aom)
    have hpgA : aOm < aO → Tuple5Lt
        ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1, 0)
        ((deflateEmitTuple prog.tags m3 dw aI flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.2.2.1, 0) := by
      intro hl
      have := hprogG sb soff dw flush aI aIm aO aOm rfl hinv3 hgzn f0 f5 s_ai r_aim s_ao r_aom hl
        (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
      rwa [hM _ _ hlfm, hM _ _ hlf3] at this
    have q1 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).1 := by
      unfold deflateEmitTuple
      simp only [hN "lookahead" (by decide) (by decide), hN "match_available" (by decide) (by decide),
        hI "level" (by decide) (by decide), hN "strstart" (by decide) (by decide),
        hI "block_start" (by decide) (by decide)]
    have q2 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.1 =
        (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.1 := by
      unfold deflateEmitTuple; simp only [hN "sym_next" (by decide) (by decide)]
    have q3 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.1 <
        (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1 := by
      unfold deflateEmitTuple; simp only [hst3', hs113, Option.getD_some]
      simp only [deflatePhaseRank]; split <;> omega
    exact ⟨dm_t5_fin _ _ _ _ _ _ aO aOm (hb2 f0 f5) hlexA hpgA hOm q1 q2 q3 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩,
      dm_t5_fin _ _ _ _ _ _ aO aOm (hb2 f0 f5) hlexA hpgA hOm q1 q2 q3 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩⟩
  have key666 : readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666 →
      bs.toNat = 2 → ∀ aI aI' aO aO',
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      Tuple5Lt (deflateEmitTuple prog.tags m3' dw aI' flush.toInt) (deflateEmitTuple prog.tags m3 dw aI flush.toInt) ∧
      Tuple5Lt (deflateFlushMeasure prog.tags m3' dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt) := by
    intro hs666 e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 _
    obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
    subst hdw
    obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, _, _, _⟩, _, hpdm, hlex, _⟩ := hd
    have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
        m1 os1 := by
      obtain ⟨c, hc, hpo'⟩ := hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [B.stored.post_eq] at hpo'; exact hpo'
      · rw [B.huff.post_eq] at hpo'; exact hpo'
      · rw [B.rle.post_eq] at hpo'; exact hpo'
      · rw [B.fast.post_eq] at hpo'; exact hpo'
      · rw [B.slow.post_eq] at hpo'; exact hpo'
    obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, _, _, hlf1, hst1, hinv1⟩ := dm_blk_t hinvm hbp
    obtain ⟨aIm', aI1', r_aim', r_ai1', hb2, hwr1⟩ := dm_blk_t2 hinvm hbp
    rw [r_aim] at r_aim'; injection r_aim' with r_aim'; subst r_aim'
    rw [r_ai1] at r_ai1'; injection r_ai1' with r_ai1'; subst r_ai1'
    obtain ⟨aI1'', aO1'', _, u_ao, _, rb2⟩ := dm_blk_r hinvm hbp
    rw [r_ao1] at u_ao; injection u_ao with u_ao; subst u_ao
    have hr2 : bs.toInt = 2 := by have := dm_u32_toInt e2 (by decide); simpa using this
    have hO10 : aO1 = 0 := rb2 hr2
    have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
    obtain ⟨hmut12, hst2⟩ : MemMutRange m1 m2 dw.stBid 8 12 ∧
        readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      rcases h2 with ⟨_, hm, hs⟩ | ⟨hh, _⟩
      · exact ⟨hm, hs⟩
      · exact absurd (Or.inl e2) hh
    have ha0 : a = 0 := by
      rw [readNatField?_congr_block _ (hmut12.2.1 sb hsbne), r_ao1] at ha
      injection ha with ha; omega
    obtain ⟨hmut23, hrd23⟩ : MemMutRange m2 m3' dw.stBid 76 80 ∧
        readField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) := by
      rcases hlf with ⟨_, hm, hr⟩ | ⟨hh, _⟩
      · exact ⟨hm, hr⟩
      · exact absurd ha0 hh
    obtain ⟨stblk1, hstb1, _, _⟩ := hinv1.owned_heap dw.stBid hstO
    obtain ⟨stblk2, hstb2, _⟩ := hmut12.2.2 _ hstb1
    have hTs := dm_st_rf h hmut12 hstb1 hne
    have hTl := dm_lf_rf h hmut23 hstb2 hne
    have hS : m3'.blocks sb = m1.blocks sb := (hmut23.2.1 sb hsbne).trans (hmut12.2.1 sb hsbne)
    rw [(readNatField?_congr_block _ hS).trans r_ai1] at t_ai; injection t_ai with t_ai; subst t_ai
    have hN : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
        readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
      unfold readNatField?; rw [hTl fld g2, hTs fld g1]
    have hI : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
        readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
          readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
      unfold readIntField?; rw [hTl fld g2, hTs fld g1]
    have hst3' : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      have := hst2; unfold readIntField? at this ⊢; rw [hTl _ (by decide)]; exact this
    have hOm : aOm ≤ aO := by
      rcases hpo with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
      cases hargs
      rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, _, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _,
        _, _, _, _, s_aox, _, _, _, s_ao1x, _, haO1x, _⟩
      · cases hbad
      cases e
      rw [s_ao] at s_aox; injection s_aox with s_aox; subst s_aox
      rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
      exact haO1x
    have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      unfold readIntField?; rw [hrd]; rfl
    have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
        deflateFlushMeasure prog.tags x dw a' flush.toInt =
          ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
      intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
    have hlexA : aOm = aO → dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI flush.toInt) :=
      fun e => hlex hgzn aI aIm aO s_ai r_aim s_ao (by rw [← e]; exact r_aom)
    have hpgA : aOm < aO → Tuple5Lt
        ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1, 0)
        ((deflateEmitTuple prog.tags m3 dw aI flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags m3 dw aI flush.toInt).2.2.2.1, 0) := by
      intro hl
      have := hprogG sb soff dw flush aI aIm aO aOm rfl hinv3 hgzn f0 f5 s_ai r_aim s_ao r_aom hl
        (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
      rwa [hM _ _ hlfm, hM _ _ hlf3] at this
    have q1 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).1 := by
      unfold deflateEmitTuple
      simp only [hN "lookahead" (by decide) (by decide), hN "match_available" (by decide) (by decide),
        hI "level" (by decide) (by decide), hN "strstart" (by decide) (by decide),
        hI "block_start" (by decide) (by decide)]
    have q2 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.1 =
        (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.1 := by
      unfold deflateEmitTuple; simp only [hN "sym_next" (by decide) (by decide)]
    have hst1' : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "status" = some 666 := by
      have := hs666; unfold readIntField? at this ⊢; rw [hst1]; exact this
    have q3 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.1 =
        (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.2.1 := by
      unfold deflateEmitTuple
      simp only [hst3', hst1', hI "wrap" (by decide) (by decide)]
    have q4 : (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.2.1 =
        (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.2.2.1 := by
      unfold deflateEmitTuple; simp only [hN "pending" (by decide) (by decide)]
    have hlf1' : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      unfold readIntField? at hlfm ⊢; rw [hlf1]; exact hlfm
    have hlf3' : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
      unfold readIntField?; rw [hrd23]; rfl
    have hm4 : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1 = 0 := by
      unfold deflateEmitTuple; simp [hpdm]
    have hX' := (hX mm os dw flush bs m1 os1 sb soff hbp hinvm aIm aOm aI1 aO1 r_aim r_aom r_ai1 r_ao1).2.1 f0 f5 hr2
      hs666
    have z1 : (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt).2.2.2.2 = 0 := by
      unfold deflateEmitTuple; simp [hlf1']
    have z2 : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.2 = 0 := by
      unfold deflateEmitTuple; simp [hlfm]
    have hM3 : (deflateFlushMeasure prog.tags m3' dw aI1 flush.toInt).2.2.2.1 =
        (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.2.1 := by
      unfold deflateFlushMeasure deflateEmitTuple; simp [hlf3']
    exact ⟨dm_t5_strict _ _ _ _ _ _ aO aOm hX' z1 z2 hlexA hpgA hOm ⟨q1, q2, q3, q4⟩ ⟨rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl⟩ (fun _ => hm4),
      dm_t5_strict _ _ _ _ _ _ aO aOm hX' z1 z2 hlexA hpgA hOm ⟨q1, q2, q3, q4⟩ ⟨rfl, rfl, rfl, hM3⟩
        (by rw [hM _ _ hlf3]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun _ => hm4)⟩
  have key0 : bs.toNat = 0 → ∀ aI aI' aO aO',
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      0 ≤ flush.toInt → flush.toInt ≤ 5 → aO' < aO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      Tuple5Lt (deflateFlushMeasure prog.tags m3' dw aI' flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw aI flush.toInt) := by
    intro e0 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt hmmao
    obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
    subst hdw
    obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, _, _, _⟩, _, hpdm, hlex, _⟩ := hd
    have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
        m1 os1 := by
      obtain ⟨c, hc, hpo'⟩ := hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [B.stored.post_eq] at hpo'; exact hpo'
      · rw [B.huff.post_eq] at hpo'; exact hpo'
      · rw [B.rle.post_eq] at hpo'; exact hpo'
      · rw [B.fast.post_eq] at hpo'; exact hpo'
      · rw [B.slow.post_eq] at hpo'; exact hpo'
    obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, hO1m, htb, hlf1, _, hinv1⟩ := dm_blk_t hinvm hbp
    have hr0 : bs.toInt = 0 := by have := dm_u32_toInt e0 (by decide); simpa using this
    obtain ⟨htLe, htLt⟩ := htb f0 f5 hr0
    have e21 : m2 = m1 := by
      rcases h2 with ⟨hh, _⟩ | ⟨_, e⟩
      · omega
      · exact e
    subst e21
    have ea : a = aO1 := by rw [r_ao1] at ha; exact (Option.some.inj ha).symm
    subst a
    -- `aO_mm ≤ aO`
    have hOm : aOm ≤ aO := by
      rcases hpo with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
      cases hargs
      rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, _, aOx, aO1x, _, _, e, hinvA, _, _, _, _, _, _,
        _, _, _, s_aox, _, _, _, s_ao1x, _, haO1x, _⟩
      · cases hbad
      cases e
      rw [s_ao] at s_aox; injection s_aox with s_aox; subst s_aox
      rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
      exact haO1x
    -- `last_flush` facts
    have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      unfold readIntField?; rw [hrd]; rfl
    have hlf1' : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
      unfold readIntField? at hlfm ⊢; rw [hlf1]; exact hlfm
    have hT5 : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
        (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.2 = 0 := by
      intro x a' hx; unfold deflateEmitTuple; simp [hx]
    have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
        deflateFlushMeasure prog.tags x dw a' flush.toInt =
          ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
            (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
      intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
    have hm4 : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1 = 0 := by
      unfold deflateEmitTuple; simp [hpdm]
    -- `m2 → m3'`
    have hst : (aO1 ≠ 0 → m3' = m2) ∧ readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
        readNatField? prog.tags m3' (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 ∧
        (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).1 = (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).1 ∧
        (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.1 =
          (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.1 ∧
        (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.1 =
          (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.2.1 ∧
        (deflateEmitTuple prog.tags m3' dw aI1 flush.toInt).2.2.2.1 =
          (deflateEmitTuple prog.tags m2 dw aI1 flush.toInt).2.2.2.1 := by
      rcases hlf with ⟨h0, hmut, _⟩ | ⟨h0, rfl⟩
      · have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
        obtain ⟨stblk, hstb, _, _⟩ := hinv1.owned_heap dw.stBid hstO
        have hTl := dm_lf_rf h hmut hstb hne
        have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
        have hS := hmut.2.1 sb hsbne
        have hN : ∀ fld, fld ≠ "last_flush" → readNatField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
            readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
          unfold readNatField?; rw [hTl fld hf]
        have hI : ∀ fld, fld ≠ "last_flush" → readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" fld =
            readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
          unfold readIntField?; rw [hTl fld hf]
        refine ⟨fun hh => absurd h0 hh, (readNatField?_congr_block _ hS).trans r_ai1,
          (readNatField?_congr_block _ hS).trans r_ao1, ?_, ?_, ?_, ?_⟩ <;> unfold deflateEmitTuple <;>
          simp only [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
            hN "strstart" (by decide), hI "block_start" (by decide), hN "sym_next" (by decide),
            hI "status" (by decide), hI "wrap" (by decide), hN "pending" (by decide)]
      · exact ⟨fun _ => rfl, r_ai1, r_ao1, rfl, rfl, rfl, rfl⟩
    obtain ⟨h3e, v_ai, v_ao, q1, q2, q3, q4⟩ := hst
    rw [v_ai] at t_ai; injection t_ai with t_ai; subst t_ai
    rw [v_ao] at t_ao; injection t_ao with t_ao; subst t_ao
    have hlf3' : readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∨
        readIntField? prog.tags m3' (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
      rcases hlf with ⟨_, _, hr⟩ | ⟨_, rfl⟩
      · right; unfold readIntField?; rw [hr]; rfl
      · exact Or.inl hlf1'
    have hM' : ∀ x a', (readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt ∨
        readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1)) →
        (deflateFlushMeasure prog.tags x dw a' flush.toInt).1 = (deflateEmitTuple prog.tags x dw a' flush.toInt).1 ∧
        (deflateFlushMeasure prog.tags x dw a' flush.toInt).2.1 = (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1 ∧
        (deflateFlushMeasure prog.tags x dw a' flush.toInt).2.2.1 =
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1 ∧
        (deflateFlushMeasure prog.tags x dw a' flush.toInt).2.2.2.1 =
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1 := by
      rintro x a' (hx | hx) <;> unfold deflateFlushMeasure deflateEmitTuple <;> simp [hx]
    have eO : aOm = aO := by rw [hmmao] at r_aom; injection r_aom with r_aom; exact r_aom.symm
    have hX' := (hX mm os dw flush bs m2 os1 sb soff hbp hinvm aIm aOm aI1 aO1 r_aim r_aom r_ai1 r_ao1).2.2 f0 f5
      (Or.inl hr0) (by omega)
    exact dm_t5_strict _ _ _ _ (deflateFlushMeasure prog.tags m3' dw aI1 flush.toInt)
      (deflateFlushMeasure prog.tags m3 dw aI flush.toInt) aO aOm hX' (hT5 _ _ hlf1') (hT5 _ _ hlfm)
      (fun e => hlex hgzn aI aIm aO s_ai r_aim s_ao (by rw [← e]; exact r_aom)) (fun hl => absurd hl (by omega))
      (by omega) ⟨q1, q2, q3, q4⟩ (hM' _ _ hlf3') (by rw [hM _ _ hlf3]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun _ => hm4)
  have hinv3E := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pd : DeflateMain.DeflatePendingDrained prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m3' := by
    intro sb' soff' fl r dw' aO' p' ha' _ _ hi h1 h3 h4
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3E hi; subst e
    obtain ⟨hsbo, hne, _, _, _, _, _, _, _⟩ := dm_db_m3 E
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdw, _, _, hd, _⟩ := E
    subst hdw
    obtain ⟨⟨_, _, hinvm, _, _, _, _, _⟩, _, _, _⟩ := hd
    have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
        m1 os1 := by
      obtain ⟨c, hc, hpo'⟩ := hco
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · rw [B.stored.post_eq] at hpo'; exact hpo'
      · rw [B.huff.post_eq] at hpo'; exact hpo'
      · rw [B.rle.post_eq] at hpo'; exact hpo'
      · rw [B.fast.post_eq] at hpo'; exact hpo'
      · rw [B.slow.post_eq] at hpo'; exact hpo'
    obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, _, _, _, _, hinv1⟩ := dm_blk_t hinvm hbp
    obtain ⟨_, aO1', _, u_ao, _, rb2⟩ := dm_blk_r hinvm hbp
    rw [r_ao1] at u_ao; injection u_ao with u_ao; subst u_ao
    have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
    have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
    have hS12 : m2.blocks sb = m1.blocks sb := by
      rcases h2 with ⟨_, hm, _⟩ | ⟨_, e⟩
      · exact hm.2.1 sb hsbne
      · rw [e]
    have hao2 : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 :=
      (readNatField?_congr_block _ hS12).trans r_ao1
    rw [hao2] at ha; injection ha with ha; subst ha
    rcases hlf with ⟨h0, hm, _⟩ | ⟨h0, e32⟩
    · rw [(readNatField?_congr_block _ (hm.2.1 sb hsbne)).trans hao2] at h1
      injection h1 with h1; omega
    · rw [e32] at h1 h4
      rw [hao2] at h1; injection h1 with h1; subst h1
      rcases hb02 with e0 | e2
      · have hr0 : bs.toInt = 0 := by have := dm_u32_toInt e0 (by decide); simpa using this
        have e21 : m2 = m1 := by
          rcases h2 with ⟨hh, _⟩ | ⟨_, e⟩
          · omega
          · exact e
        rw [e21] at h4
        have := (hX mm os dw flush bs m1 os1 sb soff hbp hinvm aIm aOm aI1 aO1 r_aim r_aom r_ai1 r_ao1).1 hr0 h0
        rw [this] at h4; injection h4 with h4; exact h4.symm
      · have hr2 : bs.toInt = 2 := by have := dm_u32_toInt e2 (by decide); simpa using this
        exact absurd (rb2 hr2) h0
  refine ⟨fun e2 aI aI' aO aO' hd0 s_ai t_ai s_ao t_ao hgz hn f0 f5 hlt => ?_,
    fun aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt hcase => ?_, pd⟩
  · have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by
      rw [hgz, hn]
    rcases hstat with hs | hs
    · have := (key hs e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt).1
      exact ⟨fun _ => Or.inr this, fun _ _ => this⟩
    · have := (key666 hs e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt).1
      exact ⟨fun _ => Or.inr this, fun _ _ => this⟩
  · by_cases e2 : bs.toNat = 2
    · rcases hstat with hs | hs
      · exact (key hs e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt).2
      · exact (key666 hs e2 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt).2
    · have e0 : bs.toNat = 0 := by omega
      obtain ⟨hcm, _⟩ := hcase.resolve_left e2
      exact key0 e0 aI aI' aO aO' s_ai t_ai s_ao t_ao hgzn f0 f5 hlt hcm

end Zlib.Proof.DeflateMain
