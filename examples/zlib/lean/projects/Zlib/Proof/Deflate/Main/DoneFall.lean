import Zlib.Proof.Deflate.Main.DoneStep
import Zlib.Proof.Deflate.Main.DoneMeas
import Zlib.Proof.Deflate.Main.GapsP1

/-!
# `deflate()` — `block_done` fall-through (`Zlib.Proof.DeflateMainDoneFall`)

`DMBlkDoneFlush` (spec-pass block-post clause): a block function returns `block_done` only for
`flush ∉ {Z_NO_FLUSH, Z_FINISH}`. `dm_blk_t1`: the block post's emit-tuple clauses for `block_done`.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

/-- Named gap (spec pass, block post): `block_done` only for `flush ∉ {Z_NO_FLUSH, Z_FINISH}`. -/
def DMBlkDoneFlush (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ mm os (dw : DeflateWitness) (flush : BitVec IntKind.i32.bits) (r : BitVec IntKind.u32.bits) m1 os1,
    FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 r) m1 os1 →
    r.toInt = 1 → flush.toInt ≠ 0 ∧ flush.toInt ≠ 4

/-- The block post's emit-tuple clauses for `block_done`. -/
theorem dm_blk_t1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m1 : Mem} {os os1 : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits}
    {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs) m1 os1)
    (hb1 : bs.toInt = 1) :
    ∃ aIm aOm aI1 aO1, readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some aIm ∧
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aOm ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some aI1 ∧
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO1 ∧ aO1 ≤ aOm ∧
      (0 ≤ flush.toInt → flush.toInt ≤ 5 →
        Tuple5Le (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt) (deflateEmitTuple prog.tags mm dw aIm flush.toInt) ∧
        (aO1 < aOm → aO1 = 0 → aOm ≥ 8 → Tuple5Lt (deflateEmitTuple prog.tags m1 dw aI1 flush.toInt)
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt))) ∧
      (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld) := by
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r, hargs, hsP,
    hsp, hret, _, hinvA, _, _, _, _, s_ai, _, s_ao, _, t_ai, _, t_ao, _, _, _, _, haO, _, _, _, _, _, _, _, _, _, _, _, _, _,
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
  exact ⟨aI, aO, aI', aO', s_ai, s_ao, t_ai, t_ao, haO, fun f0 f5 => (htup f0 f5).2.1 (Or.inr hb1), hflds⟩

/-- The emit tuple of an idle `block_done` state. -/
theorem dm_emit_shape {tags : TypeEnv} {m mm : Mem} {dw : DeflateWitness} {f : Int} {lv : Int} (aIm : Nat)
    (hlk : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (hmv : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlv : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lv)
    (hbk : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" =
        (readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast)
    (hsn : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hst : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "status")
    (hwr : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "wrap" =
      readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "wrap")
    (hpd : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hlf : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some f) :
    (deflateEmitTuple tags m dw 0 f).1 = 0 ∧ (deflateEmitTuple tags m dw 0 f).2.1 = 0 ∧
    (deflateEmitTuple tags m dw 0 f).2.2.1 = (deflateEmitTuple tags mm dw aIm f).2.2.1 ∧
    (deflateEmitTuple tags m dw 0 f).2.2.2.1 = 0 ∧ (deflateEmitTuple tags m dw 0 f).2.2.2.2 = 0 := by
  refine ⟨dm_t1_zero hlk hmv hlv hbk, ?_, ?_, ?_, ?_⟩ <;> unfold deflateEmitTuple
  · simp [hsn]
  · simp only [hst, hwr]
  · simp [hpd]
  · simp [hlf]

theorem dm_fp_lt {pend pend' a aO1 aOm aO3 : Nat} (hp1 : 1 ≤ pend) (hA : a = aO1 - min pend aO1)
    (hB : pend' = pend - min pend aO1) (h0 : pend' = 0) (h1 : aO1 ≤ aOm) (h2 : aOm ≤ aO3) : a < aO3 := by
  omega

theorem dm_min_facts {x p q : Nat} (hA : 0 = x - min p x) (hB : q = p - min p x) : x ≤ p ∧ q = p - x := by
  omega

set_option maxHeartbeats 1600000 in
/-- The fall-through facts: everything at `m4` (after `flush_pending`, `avail_out ≠ 0`). -/
theorem dm_done_fall_core {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gbd : DMBlkDoneFlush prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm m1 : Mem} {os1 : OSState} {bs : BitVec IntKind.u32.bits} {m2 : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm)
    (hco : DMDBCallOut B mm os st flush m1 os1 bs) (h2 : DMDBSt2 prog m1 m2 st bs) (h1 : bs.toNat = 1)
    {m' : Mem} {os' : OSState} (ho : dmDoneOut prog gEnv m0 os0 m2 os sb soff dw flush m' os')
    {m4 : Mem} {a : Nat} (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os')
    (ha4 : readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some a) (ha0 : a ≠ 0) :
    DMTrlPre prog gEnv m0 os0 m3 m4 os sb soff flush dw lf := by
  have E0 := E
  obtain ⟨hos, S, C2, hsbo, hlib2, hinv2, hsn2, _, hmv2⟩ := dm_done_m2 h B E hco h2 h1
  subst os1
  obtain ⟨_, hne, hfresh, hsbp3, hwr3, hin3, hrd3, hin3', hao3⟩ := dm_db_m3 E
  obtain ⟨_, hx, f0, f5, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, hidle, h7, h8, hmid9⟩, hstat, hpdm, hlex, hacc⟩ := hd
  obtain ⟨hsbpm, hobw, hdO, hdI⟩ := dm_mm_facts hpo hinv3 hsbp3 hwr3 hin3'
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os := by
    obtain ⟨c, hc, hpo'⟩ := hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  have hb1 : bs.toInt = 1 := by have := dm_u32_toInt h1 (by decide); simpa using this
  have hf4 : flush.toInt ≠ 4 := (gbd mm os dw flush bs m1 os hbp hb1).2
  have hf0 : flush.toInt ≠ 0 := (gbd mm os dw flush bs m1 os hbp hb1).1
  obtain ⟨_, _, hr13, _⟩ := dm_blk_r3 hinvm hbp
  obtain ⟨p0, ai0, lk0, mv0, hbk⟩ := hr13 (Or.inl hb1)
  have em : m2 = m1 := by
    rcases h2 with ⟨hb, _⟩ | ⟨_, e⟩
    · omega
    · exact e
  subst em
  obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, hO1m, htup, hflds⟩ := dm_blk_t1 hinvm hbp hb1
  rw [r_ai1] at ai0; injection ai0 with ai0; subst ai0
  obtain ⟨hos', hlibA, hinvA, CA, hsnA, hloc, hkeep, hbvA, hpendA, _⟩ := ho
  subst os'
  have hLH : DMLocalH prog gEnv m0 os0 m2 m' os sb soff dw := by
    rcases hloc with ⟨hl, _⟩ | ⟨m'', hl, _, hch, C'', hsn'', hmv'', hbv''⟩
    · exact DMLocal.toH hl
    · exact dm_ch_localH h hl C'' hsbo hsn'' hmv'' hbv'' hch
  have hbvN : ∀ b, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, bvz, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rbvz, _, _, _, _, _, _, _,
      hbv0, _⟩ := hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e := readNatField?_of_readIntField?_nonneg rbvz hbv0
    rw [e] at hb; injection hb with hb; subst hb; have := hbvA bvz rbvz; omega
  -- `flush_pending`
  have hfp0 := hfp
  obtain ⟨⟨_, _, hlib4, sp, sbF, soffF, dwF, nO7, nO8, aO7, aO8, pend, pend', bv, bv', hargs, hpt, hinvF, hinv4, _,
    hsf, hstf, s_no7, s_ao7, s_no8, s_ao8, hpd7, hpd8, hbv7r, hbv8r, hbvE, _, hlenA, hlenB, _⟩, _⟩ := hfp0
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinvA hinvF; subst e5
  have hbv7 := hbvN _ hbv7r
  have h16 : ¬ bv = 16 := by omega
  have h8' : ¬ 8 ≤ bv := by omega
  simp only [h16, h8', ↓reduceIte, Nat.add_zero] at hlenA hlenB hbvE
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  -- the stream block across `m1 → m'`
  have hS1' : m'.blocks sb = m2.blocks sb := by
    obtain ⟨Ctc, _, _, _⟩ := C2
    obtain ⟨b0, o0, blk0, hp0, hb0, _⟩ := Ctc
    injection hp0 with e6 _; subst e6
    exact dm_localH_blk hLH (by simp [hb0]) (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))
      (fun e => hsbo (e ▸ hhdO))
  have s_ao7' : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO7 :=
    (readNatField?_congr_block _ hS1').symm.trans s_ao7
  rw [r_ao1] at s_ao7'; injection s_ao7' with e7; subst e7
  rw [ha4] at s_ao8; injection s_ao8 with e8; subst e8
  have hpend0 : pend' = 0 := by omega
  -- the `DMStep` `m2 → m4`
  have S0 := S
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heffS, _⟩ := S0
  have hsbrw : ∃ blk, m2.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨sblk, hsb, hsbp⟩ := hsbpm
    obtain ⟨sblk1, hsb1, hp1⟩ := dm_le_perm heffS hsb
    exact ⟨sblk1, hsb1, hp1.trans hsbp⟩
  obtain ⟨_, _, Cout, nOc, aOc, hnoc, haoc⟩ := C2
  have hdisj : ∀ nO, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := fun nO hn => (Cout nO aOc hn haoc).1
  have hobrw : ∀ nO aO ob, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, m2.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob hn ha hne0 hpb
    rcases (Cout nO aO hn ha).2 with h0 | ⟨b, o, blk, rfl, hb, hp, _⟩
    · exact absurd h0 hne0
    · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk, hb, hp⟩
  have hsl' := hLH.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bvz, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rbvz, _⟩ :=
    hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl4 : DeflateRestSlack prog.tags m4 dw :=
    dm_slack_ffp hsl' (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | exact absurd rfl h2)) ⟨_, rbvz⟩ hbv8r (by omega)
  have hStep : DMStep prog gEnv m0 os0 m2 m4 os sb soff dw :=
    dm_step_hfl hinv2 hsbo hsbrw hdisj hobrw hLH hbvN hfp (dmt_local_refl hlib4 hinv4 hsl4)
  -- reads at `m2` and `m4`
  have rN : ∀ x y fld, readField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld →
      readNatField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld :=
    fun x y fld e => by unfold readNatField?; rw [e]
  have rI : ∀ x y fld, readField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld →
      readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld :=
    fun x y fld e => by unfold readIntField?; rw [e]
  have rd4 : ∀ fld, fld ∉ dmDoneW → fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld g1 g2 => (hstf fld g2).trans (hkeep fld g1)
  obtain ⟨_, _, _, lv2, _, _, _, _, _, r_lv2, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hlf2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    rw [rI _ _ _ (hflds "last_flush" (by simp))]; exact hlfm
  have hstE2 := rI _ _ _ (hflds "status" (by simp))
  have hwrE2 := rI _ _ _ (hflds "wrap" (by simp))
  have eT2 := dm_emit_shape (f := flush.toInt) aIm lk0 mv0 r_lv2 hbk hsn2 hstE2 hwrE2 p0 hlf2
  have hbk4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" =
        (readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast := by
    intro hl0
    rw [rI _ _ _ (hstf "block_start" (by decide)), rN _ _ _ (hstf "strstart" (by decide))]
    rw [rI _ _ _ (rd4 "level" (by decide) (by decide))] at hl0
    rcases hloc with ⟨_, hk⟩ | ⟨m'', _, hk'', hch, _, _, _, _⟩
    · rw [rI _ _ _ (hk "block_start" (by decide)), rN _ _ _ (hk "strstart" (by decide))]; exact hbk hl0
    · obtain ⟨_, _, _, W, _, _, _, _, shb, _, hcase⟩ := hch
      rcases hcase with ⟨_, _, z_ss, z_bs, _⟩ | ⟨_, hlkne⟩
      · rw [z_ss, z_bs]; rfl
      · exact absurd ((rN _ _ _ (hk'' "lookahead" (by decide))).trans lk0) (fun e => hlkne 0 e rfl)
  have hpd4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
    rw [hpd8, hpend0]
  have hlf4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    (rI _ _ _ (rd4 "last_flush" (by decide) (by decide))).trans hlf2
  have eT4 := dm_emit_shape (f := flush.toInt) aIm
    ((rN _ _ _ (rd4 "lookahead" (by decide) (by decide))).trans lk0)
    ((rN _ _ _ (rd4 "match_available" (by decide) (by decide))).trans mv0)
    ((rI _ _ _ (rd4 "level" (by decide) (by decide))).trans r_lv2) hbk4
    ((rN _ _ _ (rd4 "sym_next" (by decide) (by decide))).trans hsn2)
    ((rI _ _ _ (rd4 "status" (by decide) (by decide))).trans hstE2)
    ((rI _ _ _ (rd4 "wrap" (by decide) (by decide))).trans hwrE2) hpd4 hlf4
  -- `avail` bounds `m3 → mm`
  obtain ⟨aI3, aO3, s_ai3, s_ao3, hIm, hOm⟩ : ∃ aI3 aO3,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI3 ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 ∧ aIm ≤ aI3 ∧ aOm ≤ aO3 := by
    have hpo' := hpo
    rcases hpo' with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
    cases hargs
    rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, aI1x, aOx, aO1x, _, _, e, hinvA', _, _, _, _, _,
      _, _, s_aix, _, s_aox, _, s_ai1x, _, s_ao1x, haI1x, haO1x, _⟩
    · cases hbad
    cases e
    rw [r_aim] at s_ai1x; injection s_ai1x with s_ai1x; subst s_ai1x
    rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
    exact ⟨aIx, aOx, s_aix, s_aox, haI1x, haO1x⟩
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      deflateFlushMeasure prog.tags x dw a' flush.toInt =
        ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
    intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
  have hmm : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1 = 0 ∧
      (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.2 = 0 := by
    constructor <;> unfold deflateEmitTuple <;> simp [hpdm, hlfm]
  have h35 : (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.2.2 = 0 := by
    unfold deflateEmitTuple; simp [hlf3]
  have hchain : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      (aOm = aO3 → dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt)) ∧
      (aOm < aO3 → Tuple5Lt
        ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1, 0)
        ((deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.2.1, 0)) := by
    intro hgzn
    refine ⟨fun e => hlex hgzn aI3 aIm aO3 s_ai3 r_aim s_ao3 (by rw [← e]; exact r_aom), fun hl => ?_⟩
    have := hprogG sb soff dw flush aI3 aIm aO3 aOm rfl hinv3 hgzn f0 f5 s_ai3 r_aim s_ao3 r_aom hl
      (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
    rwa [hM _ _ hlfm, hM _ _ hlf3] at this
  have hL2 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      Tuple5Le (deflateEmitTuple prog.tags m2 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) ∧
      dmLex3Le (deflateEmitTuple prog.tags m2 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) :=
    fun hgzn => dm_done_le _ _ _ aO3 aOm eT2 hmm h35 (hchain hgzn).1 (hchain hgzn).2 hOm
  have hL4 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      Tuple5Le (deflateEmitTuple prog.tags m4 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) ∧
      dmLex3Le (deflateEmitTuple prog.tags m4 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) :=
    fun hgzn => dm_done_le _ _ _ aO3 aOm eT4 hmm h35 (hchain hgzn).1 (hchain hgzn).2 hOm
  have hC2 : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m2 os := by
    refine dm_compose_in (-2) hpo hinv3 hwr3 hin3 hrd3 S ?_
    intro aI0 aI' aO0 aO' _ hd0 s_ai s_ao t_ai t_ao _ hgz
    rw [r_ai1] at t_ai; injection t_ai with t_ai; subst t_ai
    rw [s_ai3] at s_ai; injection s_ai with s_ai; subst s_ai
    rw [s_ao3] at s_ao; injection s_ao with s_ao; subst s_ao
    rw [r_ao1] at t_ao; injection t_ao with t_ao; subst t_ao
    refine ⟨fun h0 => absurd h0 (hao3 _ s_ao3), fun _ _ _ _ _ hr => absurd hr (by decide),
      fun hn f0' f5' hlt => ⟨fun _ => (hL2 (by rw [hgz, hn])).1, fun h0 h8 => ?_⟩, fun _ _ _ _ hr => absurd rfl hr⟩
    have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by rw [hgz, hn]
    exact dm_done_lt _ _ _ aO3 aOm aO1 eT2 hmm h35 (hchain hgzn).1 (hchain hgzn).2 ((htup f0' f5').2) hOm h0 h8
  have r_ai4 : readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField?; rw [hsf "avail_in" (by simp), readField?_congr_block _ hS1']
    unfold readNatField? at r_ai1; exact r_ai1
  have hC4 : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m4 os := by
    refine dmt_compose (-2) hC2 hinv3 hwr3 hin3 hStep ?_
    intro aI0 aI' aO0 aO' _ hd0 s_ai s_ao t_ai t_ao _ hgz
    rw [r_ai4] at t_ai; injection t_ai with t_ai; subst t_ai
    rw [ha4] at t_ao; injection t_ao with t_ao; subst t_ao
    rw [s_ai3] at s_ai; injection s_ai with s_ai; subst s_ai
    refine ⟨fun h0 => absurd h0 (hao3 _ s_ao), fun _ _ _ _ _ hr => absurd hr (by decide),
      fun hn _ _ _ => ⟨fun _ => (hL4 (by rw [hgz, hn])).1, fun h0 => absurd h0 ha0⟩, fun _ _ _ _ hr => absurd rfl hr⟩
  -- the pieces of `DMTrlPre`
  obtain ⟨_, _, _, pd3, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" :=
    (rI _ _ _ (rd4 "status" (by decide) (by decide))).trans hstE2
  have hsn4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 :=
    (rN _ _ _ (rd4 "sym_next" (by decide) (by decide))).trans hsn2
  have hprog : DeflateProgressGL prog gEnv m3 [.ptr sb soff, .int .i32 flush] m4 lf := by
    intro sb' soff' dw' fl aI aI' aO aO' ha hi hg f0' f5' h1 h2' h3 h4 hlt _ _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [s_ai3] at h1; injection h1 with h1; subst h1
    rw [r_ai4] at h2'; injection h2' with h2'; subst h2'
    have eFM4 : deflateFlushMeasure prog.tags m4 dw 0 flush.toInt =
        ((deflateEmitTuple prog.tags m4 dw 0 flush.toInt).1, (deflateEmitTuple prog.tags m4 dw 0 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m4 dw 0 flush.toInt).2.2.1, 0, 0) := by
      unfold deflateFlushMeasure; simp [hlf4, hpd4]; omega
    have eFML : deflateFlushMeasureL prog.tags m3 dw aI3 flush.toInt lf =
        ((deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.1,
          pd3 + (if lf = flush.toInt ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0) := by
      unfold deflateFlushMeasureL; simp [rpd3]
    rw [eFM4, eFML]
    have hlx := (hL4 hg).2
    simp only [dmLex3Le] at hlx
    refine dm_done_fall_meas _ _ _ _ _ _ pd3 lf flush.toInt hlx (fun hlf' hp0 => ?_)
    rw [eT4.1]
    rcases Nat.eq_zero_or_pos (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1 with h0 | h0
    · exfalso
      have haI : aI3 = 0 := by unfold deflateEmitTuple at h0; simp only at h0; omega
      subst haI; subst hp0
      exact hidle s_ai3 hlf' hf4 rpd3
    · exact Or.inl h0
  have hextra : DMExtra prog gEnv m0 m4 [.ptr sb soff, .int .i32 flush] := by
    refine ⟨hx.zerr, fun sb' soff' fl' dw' ha hi sn se ss bs' lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      fun sb' soff' fl' dw' ha hi lf' hlf' => ?_, fun sb' soff' fl' dw' ha hi hp => ?_,
      fun sb' soff' fl' dw' ha hi lvl mt hl hm hc => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv4 hi; subst e
      exact dm_slack_st6 hi hsl4 sn se ss bs' lvl bv r1 r2 r3 r4 r5 r6
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv4 hi; subst e
      rw [hlf4] at hlf'; injection hlf' with e; subst e; omega
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv4 hi; subst e
      obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
        _, _, _, _, k9, _⟩ := hinv4.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
      have epo : pOut = 0 := k9 epd
      subst epo; simpa using r4
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv4 hi; subst e
      exact dm_m11_of_inv hi hl hm hc
  have hkeepS : DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
      DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m4 := by
    intro _ sb' soff' fl' dw' sn ha hi g1 g2
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hsn4] at g1; injection g1 with g1; exact absurd g1.symm g2
  refine ⟨⟨hC4, hprog, hinv4, hextra, hlf4, hidle, fun _ hs6 => h7 (hst4 ▸ hs6), h8, hkeepS,
    fun he => hStep.errno (S.errno (hmid9.2 he))⟩,
    by rw [hst4]; exact hstat, fun h4' => absurd h4' hf4, ?_,
    fun aI' aO' h1 _ _ => (by rw [r_ai4] at h1; injection h1 with h1; exact h1.symm),
    fun aO' p' _ _ hp => (by rw [hpd4] at hp; injection hp with hp; exact hp.symm),
    fun h4' => absurd h4' hf4, fun h4' => absurd h4' hf4, hkeepS⟩
  intro aI aI' aO aO' _ r1 r2 r3 r4 _ _ _ hlt4 _ _
  rw [r_ai4] at r2; injection r2 with r2; subst r2
  rw [ha4] at r4; injection r4 with r4; subst r4
  rw [s_ao3] at r3; injection r3 with r3; subst r3
  rcases Nat.eq_zero_or_pos aI with h0 | h0
  · right
    have hp1 := hpendA (by omega) pend hpd7
    exact dm_fp_lt hp1 hlenA hlenB hpend0 hO1m hOm
  · left; exact h0

set_option maxHeartbeats 1600000 in
/-- The `avail_out == 0` return: `last_flush = -1; return Z_OK;` with `DeflatePostWFCL`. -/
theorem dm_done_ret_core {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gbd : DMBlkDoneFlush prog gEnv m0 os0)
    (hX : DMBlockPostX prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm m1 : Mem} {os1 : OSState} {bs : BitVec IntKind.u32.bits} {m2 : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm)
    (hco : DMDBCallOut B mm os st flush m1 os1 bs) (h2 : DMDBSt2 prog m1 m2 st bs) (h1 : bs.toNat = 1)
    {m' : Mem} {os' : OSState} (ho : dmDoneOut prog gEnv m0 os0 m2 os sb soff dw flush m' os')
    {m4 : Mem} (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os')
    (ha4 : readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0)
    {m5 : Mem} (hm5 : MemMutRange m4 m5 st 76 80)
    (hrd5 : readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) :
    (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) m5 os' := by
  have E0 := E
  obtain ⟨hos, S, C2, hsbo, hlib2, hinv2, hsn2, _, hmv2⟩ := dm_done_m2 h B E hco h2 h1
  subst os1
  obtain ⟨_, hne, hfresh, hsbp3, hwr3, hin3, hrd3, hin3', hao3⟩ := dm_db_m3 E
  obtain ⟨_, hx, f0, f5, _, _, _, _, _, _, _, hrd, hdw, _, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨hpo, hprogG, hinvm, _, hlfm, hidle, h7, h8, hmid9⟩, hstat, hpdm, hlex, hacc⟩ := hd
  obtain ⟨hsbpm, hobw, hdO, hdI⟩ := dm_mm_facts hpo hinv3 hsbp3 hwr3 hin3'
  have hbp : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os := by
    obtain ⟨c, hc, hpo'⟩ := hco
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo'; exact hpo'
    · rw [B.huff.post_eq] at hpo'; exact hpo'
    · rw [B.rle.post_eq] at hpo'; exact hpo'
    · rw [B.fast.post_eq] at hpo'; exact hpo'
    · rw [B.slow.post_eq] at hpo'; exact hpo'
  have hb1 : bs.toInt = 1 := by have := dm_u32_toInt h1 (by decide); simpa using this
  have hf4 : flush.toInt ≠ 4 := (gbd mm os dw flush bs m1 os hbp hb1).2
  have hf0 : flush.toInt ≠ 0 := (gbd mm os dw flush bs m1 os hbp hb1).1
  obtain ⟨_, _, hr13, _⟩ := dm_blk_r3 hinvm hbp
  obtain ⟨p0, ai0, lk0, mv0, hbk⟩ := hr13 (Or.inl hb1)
  have em : m2 = m1 := by
    rcases h2 with ⟨hb, _⟩ | ⟨_, e⟩
    · omega
    · exact e
  subst em
  obtain ⟨aIm, aOm, aI1, aO1, r_aim, r_aom, r_ai1, r_ao1, hO1m, htup, hflds⟩ := dm_blk_t1 hinvm hbp hb1
  rw [r_ai1] at ai0; injection ai0 with ai0; subst ai0
  obtain ⟨hos', hlibA, hinvA, CA, hsnA, hloc, hkeep, hbvA, hpendA, hp6A⟩ := ho
  subst os'
  have hLH : DMLocalH prog gEnv m0 os0 m2 m' os sb soff dw := by
    rcases hloc with ⟨hl, _⟩ | ⟨m'', hl, _, hch, C'', hsn'', hmv'', hbv''⟩
    · exact DMLocal.toH hl
    · exact dm_ch_localH h hl C'' hsbo hsn'' hmv'' hbv'' hch
  have hbvN : ∀ b, readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some b → b < 8 := by
    intro b hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, bvz, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rbvz, _, _, _, _, _, _, _,
      hbv0, _⟩ := hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e := readNatField?_of_readIntField?_nonneg rbvz hbv0
    rw [e] at hb; injection hb with hb; subst hb; have := hbvA bvz rbvz; omega
  -- `flush_pending`
  have hfp0 := hfp
  obtain ⟨⟨_, _, hlib4, sp, sbF, soffF, dwF, nO7, nO8, aO7, aO8, pend, pend', bv, bv', hargs, hpt, hinvF, hinv4, _,
    hsf, hstf, s_no7, s_ao7, s_no8, s_ao8, hpd7, hpd8, hbv7r, hbv8r, hbvE, _, hlenA, hlenB, _⟩, _⟩ := hfp0
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinvA hinvF; subst e5
  have hbv7 := hbvN _ hbv7r
  have h16 : ¬ bv = 16 := by omega
  have h8' : ¬ 8 ≤ bv := by omega
  simp only [h16, h8', ↓reduceIte, Nat.add_zero] at hlenA hlenB hbvE
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  -- the stream block across `m1 → m'`
  have hS1' : m'.blocks sb = m2.blocks sb := by
    obtain ⟨Ctc, _, _, _⟩ := C2
    obtain ⟨b0, o0, blk0, hp0, hb0, _⟩ := Ctc
    injection hp0 with e6 _; subst e6
    exact dm_localH_blk hLH (by simp [hb0]) (fun e => hsbo (e ▸ hstO)) (fun e => hsbo (e ▸ hpbO))
      (fun e => hsbo (e ▸ hhdO))
  have s_ao7' : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO7 :=
    (readNatField?_congr_block _ hS1').symm.trans s_ao7
  rw [r_ao1] at s_ao7'; injection s_ao7' with e7; subst e7
  rw [ha4] at s_ao8; injection s_ao8 with e8; subst e8
  -- the `DMStep` `m2 → m4`
  have S0 := S
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heffS, _⟩ := S0
  have hsbrw : ∃ blk, m2.blocks sb = some blk ∧ blk.perm = .rw := by
    obtain ⟨sblk, hsb, hsbp⟩ := hsbpm
    obtain ⟨sblk1, hsb1, hp1⟩ := dm_le_perm heffS hsb
    exact ⟨sblk1, hsb1, hp1.trans hsbp⟩
  obtain ⟨_, _, Cout, nOc, aOc, hnoc, haoc⟩ := C2
  have hdisj : ∀ nO, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := fun nO hn => (Cout nO aOc hn haoc).1
  have hobrw : ∀ nO aO ob, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, m2.blocks ob = some blk ∧ blk.perm = .rw := by
    intro nO aO ob hn ha hne0 hpb
    rcases (Cout nO aO hn ha).2 with h0 | ⟨b, o, blk, rfl, hb, hp, _⟩
    · exact absurd h0 hne0
    · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact ⟨blk, hb, hp⟩
  have hsl' := hLH.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bvz, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rbvz, _⟩ :=
    hinvA.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl4 : DeflateRestSlack prog.tags m4 dw :=
    dm_slack_ffp hsl' (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | exact absurd rfl h2)) ⟨_, rbvz⟩ hbv8r (by omega)
  have hstb4 : ∃ b, m4.blocks dw.stBid = some b := by
    obtain ⟨b, hb, _⟩ := hinv4.owned_heap _ hstO; exact ⟨b, hb⟩
  obtain ⟨stb4, hstb4'⟩ := hstb4
  have hT45 := dm_lf_rf h hm5 hstb4' hne
  have hrd5I : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-1) := by
    unfold readIntField?; rw [hrd5]; decide
  have hinv5 := dm_inv_after_lastFlush h hinv4 hsbo hne hm5 hrd5I (by decide)
  have hl45 : DMLocal prog gEnv m0 os0 m4 m5 os sb soff dw :=
    dm_local_mut' "last_flush" hlib4 hinv4 hfresh hm5 hinv5 hT45 (dm_slack_lf hinv4 hT45 (dm_lf_new1 hrd5) hsl4)
      (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hT45 _ (by decide)]; exact hw, hw0⟩)
  have hStep5 : DMStep prog gEnv m0 os0 m2 m5 os sb soff dw :=
    dm_step_hfl hinv2 hsbo hsbrw hdisj hobrw hLH hbvN hfp hl45
  -- reads at `m2` and `m4`
  have rN : ∀ x y fld, readField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld →
      readNatField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld :=
    fun x y fld e => by unfold readNatField?; rw [e]
  have rI : ∀ x y fld, readField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld →
      readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags y (.ptr dw.stBid 0) "internal_state" fld :=
    fun x y fld e => by unfold readIntField?; rw [e]
  have rd4 : ∀ fld, fld ∉ dmDoneW → fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld g1 g2 => (hstf fld g2).trans (hkeep fld g1)
  obtain ⟨_, _, _, lv2, _, _, _, _, _, r_lv2, _⟩ := hinv2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hlf2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    rw [rI _ _ _ (hflds "last_flush" (by simp))]; exact hlfm
  have hstE2 := rI _ _ _ (hflds "status" (by simp))
  have hwrE2 := rI _ _ _ (hflds "wrap" (by simp))
  have eT2 := dm_emit_shape (f := flush.toInt) aIm lk0 mv0 r_lv2 hbk hsn2 hstE2 hwrE2 p0 hlf2
  have hbk4 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" =
        (readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast := by
    intro hl0
    rw [rI _ _ _ (hstf "block_start" (by decide)), rN _ _ _ (hstf "strstart" (by decide))]
    rw [rI _ _ _ (rd4 "level" (by decide) (by decide))] at hl0
    rcases hloc with ⟨_, hk⟩ | ⟨m'', _, hk'', hch, _, _, _, _⟩
    · rw [rI _ _ _ (hk "block_start" (by decide)), rN _ _ _ (hk "strstart" (by decide))]; exact hbk hl0
    · obtain ⟨_, _, _, W, _, _, _, _, shb, _, hcase⟩ := hch
      rcases hcase with ⟨_, _, z_ss, z_bs, _⟩ | ⟨_, hlkne⟩
      · rw [z_ss, z_bs]; rfl
      · exact absurd ((rN _ _ _ (hk'' "lookahead" (by decide))).trans lk0) (fun e => hlkne 0 e rfl)
  -- `avail` bounds `m3 → mm`
  obtain ⟨aI3, aO3, s_ai3, s_ao3, hIm, hOm⟩ : ∃ aI3 aO3,
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI3 ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3 ∧ aIm ≤ aI3 ∧ aOm ≤ aO3 := by
    have hpo' := hpo
    rcases hpo' with ⟨⟨_, _, _, _, _, hargs, _, hor⟩, _⟩
    cases hargs
    rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aIx, aI1x, aOx, aO1x, _, _, e, hinvA', _, _, _, _, _,
      _, _, s_aix, _, s_aox, _, s_ai1x, _, s_ao1x, haI1x, haO1x, _⟩
    · cases hbad
    cases e
    rw [r_aim] at s_ai1x; injection s_ai1x with s_ai1x; subst s_ai1x
    rw [r_aom] at s_ao1x; injection s_ao1x with s_ao1x; subst s_ao1x
    exact ⟨aIx, aOx, s_aix, s_aox, haI1x, haO1x⟩
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  have hM : ∀ x a', readIntField? prog.tags x (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt →
      deflateFlushMeasure prog.tags x dw a' flush.toInt =
        ((deflateEmitTuple prog.tags x dw a' flush.toInt).1, (deflateEmitTuple prog.tags x dw a' flush.toInt).2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags x dw a' flush.toInt).2.2.2.1, 0) := by
    intro x a' hx; unfold deflateFlushMeasure deflateEmitTuple; simp [hx] <;> omega
  have hmm : (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1 = 0 ∧
      (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.2 = 0 := by
    constructor <;> unfold deflateEmitTuple <;> simp [hpdm, hlfm]
  have h35 : (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.2.2 = 0 := by
    unfold deflateEmitTuple; simp [hlf3]
  have hchain : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      (aOm = aO3 → dmLex3Le (deflateEmitTuple prog.tags mm dw aIm flush.toInt)
        (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt)) ∧
      (aOm < aO3 → Tuple5Lt
        ((deflateEmitTuple prog.tags mm dw aIm flush.toInt).1, (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.2.1, 0)
        ((deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.2.1, 0)) := by
    intro hgzn
    refine ⟨fun e => hlex hgzn aI3 aIm aO3 s_ai3 r_aim s_ao3 (by rw [← e]; exact r_aom), fun hl => ?_⟩
    have := hprogG sb soff dw flush aI3 aIm aO3 aOm rfl hinv3 hgzn f0 f5 s_ai3 r_aim s_ao3 r_aom hl
      (fun h' => by rw [hlf3] at h'; injection h' with h'; omega)
    rwa [hM _ _ hlfm, hM _ _ hlf3] at this
  have hL2 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      Tuple5Le (deflateEmitTuple prog.tags m2 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) ∧
      dmLex3Le (deflateEmitTuple prog.tags m2 dw 0 flush.toInt) (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt) :=
    fun hgzn => dm_done_le _ _ _ aO3 aOm eT2 hmm h35 (hchain hgzn).1 (hchain hgzn).2 hOm
  have hC2 : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m2 os := by
    refine dm_compose_in (-2) hpo hinv3 hwr3 hin3 hrd3 S ?_
    intro aI0 aI' aO0 aO' _ hd0 s_ai s_ao t_ai t_ao _ hgz
    rw [r_ai1] at t_ai; injection t_ai with t_ai; subst t_ai
    rw [s_ai3] at s_ai; injection s_ai with s_ai; subst s_ai
    rw [s_ao3] at s_ao; injection s_ao with s_ao; subst s_ao
    rw [r_ao1] at t_ao; injection t_ao with t_ao; subst t_ao
    refine ⟨fun h0 => absurd h0 (hao3 _ s_ao3), fun _ _ _ _ _ hr => absurd hr (by decide),
      fun hn f0' f5' hlt => ⟨fun _ => (hL2 (by rw [hgz, hn])).1, fun h0 h8 => ?_⟩, fun _ _ _ _ hr => absurd rfl hr⟩
    have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by rw [hgz, hn]
    exact dm_done_lt _ _ _ aO3 aOm aO1 eT2 hmm h35 (hchain hgzn).1 (hchain hgzn).2 ((htup f0' f5').2) hOm h0 h8
  have r_ai4 : readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField?; rw [hsf "avail_in" (by simp), readField?_congr_block _ hS1']
    unfold readNatField? at r_ai1; exact r_ai1
  -- reads at `m5`
  have rd5 : ∀ fld, fld ∉ dmDoneW → fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      fld ≠ "last_flush" → readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld g1 g2 g3 => (hT45 fld g3).trans (rd4 fld g1 g2)
  have hsbst : sb ≠ dw.stBid := fun e => hsbo (e ▸ hstO)
  have r_ai5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 := by
    rw [readNatField?_congr_block _ (hm5.2.1 sb hsbst)]
    unfold readNatField?; rw [hsf "avail_in" (by simp), readField?_congr_block _ hS1']
    unfold readNatField? at r_ai1; exact r_ai1
  have r_ao5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
    rw [readNatField?_congr_block _ (hm5.2.1 sb hsbst)]; exact ha4
  have hbk5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
      readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "block_start" =
        (readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast := by
    intro hl0
    rw [rI _ _ _ (hT45 "block_start" (by decide)), rN _ _ _ (hT45 "strstart" (by decide))]
    exact hbk4 (by rw [← rI _ _ _ (hT45 "level" (by decide))]; exact hl0)
  have hpd5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending" = some pend' :=
    (rN _ _ _ (hT45 "pending" (by decide))).trans hpd8
  have e51 : (deflateEmitTuple prog.tags m5 dw 0 flush.toInt).1 = 0 :=
    dm_t1_zero ((rN _ _ _ (rd5 "lookahead" (by decide) (by decide) (by decide))).trans lk0)
      ((rN _ _ _ (rd5 "match_available" (by decide) (by decide) (by decide))).trans mv0)
      ((rI _ _ _ (rd5 "level" (by decide) (by decide) (by decide))).trans r_lv2) hbk5
  have e52 : (deflateEmitTuple prog.tags m5 dw 0 flush.toInt).2.1 = 0 := by
    unfold deflateEmitTuple; simp [(rN _ _ _ (rd5 "sym_next" (by decide) (by decide) (by decide))).trans hsn2]
  have e53 : (deflateEmitTuple prog.tags m5 dw 0 flush.toInt).2.2.1 =
      (deflateEmitTuple prog.tags mm dw aIm flush.toInt).2.2.1 := by
    unfold deflateEmitTuple
    simp only [(rI _ _ _ (rd5 "status" (by decide) (by decide) (by decide))).trans hstE2,
      (rI _ _ _ (rd5 "wrap" (by decide) (by decide) (by decide))).trans hwrE2]
  have e54 : (deflateEmitTuple prog.tags m5 dw 0 flush.toInt).2.2.2.1 = pend' := by
    unfold deflateEmitTuple; simp [hpd5]
  have e55 : (deflateEmitTuple prog.tags m5 dw 0 flush.toInt).2.2.2.2 = 1 := by
    unfold deflateEmitTuple; simp [hrd5I]; omega
  have eT5 : deflateEmitTuple prog.tags m5 dw 0 flush.toInt =
      ((deflateEmitTuple prog.tags m2 dw 0 flush.toInt).1, (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).2.1,
        (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).2.2.1, pend', 1) := by
    obtain ⟨q1, q2, q3, _, _⟩ := eT2
    exact Prod.ext (e51.trans q1.symm) (Prod.ext (e52.trans q2.symm) (Prod.ext (e53.trans q3.symm)
      (Prod.ext e54 e55)))
  -- the pending bounds
  have hp6 : pend ≤ 6 := by have := hp6A 0 pend p0 hpd7; exact this
  obtain ⟨hq1, hq⟩ := dm_min_facts hlenA hlenB
  obtain ⟨_, _, _, pd3, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e34 : (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.2.1 = pd3 := by
    unfold deflateEmitTuple; simp [rpd3]
  have hsplit : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null → _ :=
    fun hgzn => dm_done_ret_split _ _ _ aO3 aOm aO1 eT2 hmm h35 (hchain hgzn).1 (hchain hgzn).2
      (fun hlt => by
        have := (hX mm os dw flush bs m2 os sb soff hbp hinvm aIm aOm 0 aO1 r_aim r_aom r_ai1 r_ao1).2.2 f0 f5
          (Or.inr hb1) hlt
        exact this)
      (by rw [e34]; exact hacc aI3 aIm aO3 aOm pd3 s_ai3 r_aim s_ao3 r_aom rpd3 hgzn)
      hO1m hOm
  -- the post
  have hC5 : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) m5 os := by
    refine dmt_compose 0 hC2 hinv3 hwr3 hin3 hStep5 ?_
    intro aI0 aI' aO0 aO' _ hd0 s_ai s_ao t_ai t_ao _ hgz
    rw [r_ai5] at t_ai; injection t_ai with t_ai; subst t_ai
    rw [r_ao5] at t_ao; injection t_ao with t_ao; subst t_ao
    rw [s_ai3] at s_ai; injection s_ai with s_ai; subst s_ai
    rw [s_ao3] at s_ao; injection s_ao with s_ao; subst s_ao
    have hA3 := hao3 _ s_ao3
    refine ⟨fun h0 => absurd h0 hA3, fun _ _ _ _ _ _ => Or.inr (by omega),
      fun hn _ _ _ => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun _ h8 => ?_⟩,
      fun _ _ _ _ _ heq _ => absurd heq (by omega)⟩
    have hgzn : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null := by rw [hgz, hn]
    have hs := hsplit hgzn
    rw [eT5]
    exact dm_done_ret_fin _ _ pend' pend aO1 aOm aO3 hs hq hp6 hq1 h8
  have hst5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
      readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" :=
    (rI _ _ _ (rd5 "status" (by decide) (by decide) (by decide))).trans hstE2
  have hsn5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 :=
    (rN _ _ _ (rd5 "sym_next" (by decide) (by decide) (by decide))).trans hsn2
  have hprog : DeflateProgressGL prog gEnv m3 [.ptr sb soff, .int .i32 flush] m5 lf := by
    intro sb' soff' dw' fl aI aI' aO aO' ha hi hg f0' f5' h1 h2' h3 h4 hlt hg8 hg34
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [s_ai3] at h1; injection h1 with h1; subst h1
    rw [r_ai5] at h2'; injection h2' with h2'; subst h2'
    rw [s_ao3] at h3; injection h3 with h3; subst h3
    have eFM5 : deflateFlushMeasure prog.tags m5 dw 0 flush.toInt =
        ((deflateEmitTuple prog.tags m2 dw 0 flush.toInt).1, (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m2 dw 0 flush.toInt).2.2.1, pend' + 0, 1) := by
      unfold deflateFlushMeasure; rw [eT5]; simp [hrd5I, hpd5]
    have eFML : deflateFlushMeasureL prog.tags m3 dw aI3 flush.toInt lf =
        ((deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1, (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.1,
          (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).2.2.1,
          pd3 + (if lf = flush.toInt ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0) := by
      unfold deflateFlushMeasureL; simp [rpd3]
    rw [eFM5, eFML, ← e34]
    refine dm_done_ret_gl _ _ pend' pend aO1 aOm aO3 lf flush.toInt (hsplit hg) hq hp6 hq1 (fun he hl => ?_)
    rcases hl with hl | hl
    · exact hg8 hl
    · refine hg34 hl hf0 hf4 pd3 rpd3 (fun hp0 => ?_)
      have h0 : (deflateEmitTuple prog.tags m3 dw aI3 flush.toInt).1 = 0 := by rw [← he.1, eT2.1]
      have haI : aI3 = 0 := by unfold deflateEmitTuple at h0; simp only at h0; omega
      subst haI; subst hp0
      exact hidle s_ai3 hl hf4 rpd3
  refine ⟨⟨hC5, ?_, hprog, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun he => hStep5.errno (S.errno (hmid9.2 he))⟩
  · intro _ _ _ _ _ aO' ha _ _ _ _ _ h2' h3
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [r_ao5] at h2'; injection h2' with e; exact absurd e.symm h3
  · intro _ _ _ dw' aO ha hi _ _ f4 hlf' hai hpd _ _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    exact (hidle hai hlf' f4 hpd).elim
  · intro _ _ _ _ _ aO' _ ha _ _ _ h1 h2' _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [r_ao5] at h1; injection h1 with e; exact absurd e.symm h2'
  · intro _ _ _ _ _ aO' ha _ _ _ h1 h2'
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [r_ao5] at h1; injection h1 with e; exact absurd e.symm h2'
  · intro hf _ _ _ _ dw' ha _ _ hf4' hi
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    intro h6
    rw [hst5] at h6
    exact hf4' (hf _ _ _ dw rfl hinv3 (h7 h6))
  · intro _ _ _ _ _ _ _ _ sn ha hi g1 g2
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hsn5] at g1; injection g1 with g1; exact absurd g1.symm g2

/-- The `avail_out == 0` return of the `block_done` branch (remaining obligation). -/
def DMDBDoneRet {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    ∀ m' os', dmDoneOut prog gEnv m0 os0 m2 os sb soff dw flush m' os' →
      ∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
        readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
        ∀ m5, MemMutRange m4 m5 st 76 80 →
        readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) m5 os'

theorem dmDBDoneRet_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gbd : DMBlkDoneFlush prog gEnv m0 os0)
    (hX : DMBlockPostX prog gEnv m0 os0) : DMDBDoneRet h userExt B :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E hco h2 h1 _ _ ho _ hfp ha4 _ hm5 hrd5 =>
    dm_done_ret_core h B gbd hX E hco h2 h1 ho hfp ha4 hm5 hrd5

theorem dmDBDoneRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (B : DeflateBlockFns prog gEnv m0 os0 userExt) (gbd : DMBlkDoneFlush prog gEnv m0 os0)
    (hret : DMDBDoneRet h userExt B) : DMDBDoneRest h userExt B :=
  fun m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1 m' os' ho =>
    ⟨hret m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1 m' os' ho,
      fun _ _ hfp ha ha0 => dm_done_fall_core h B gbd E hco h2 h1 ho hfp ha ha0⟩

theorem dm_blkDoneFlush_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DMBlkDoneFlush prog gEnv m0 os0 := by
  intro mm os dw flush r m1 os1 hbp hr
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r', hargs, hsP,
    hsp, hret, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r1, _⟩, _⟩ := hbp
  injection hargs with _ e2
  injection e2 with e2 _
  injection e2 with _ e2
  subst e2
  injection hret with _ e3
  subst e3
  exact r1 hr

theorem dm_blockPostX_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DMBlockPostX prog gEnv m0 os0 := by
  intro mm os dw flush r m1 os1 sb soff hbp hinv aI aO aI' aO' h1 h2 h3 h4
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aIx, aIx', aOx, aOx', lk, mv, pd, r', hargs, hsP,
    hsp, hret, _, hinvA, _, _, _, _, s_ai, _, s_ao, _, t_ai, _, t_ao, _, _, t_pd, _, _, _, _, _, _, _, _, _,
    c21, c22, c23, _⟩, _⟩ := hbp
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
  rw [s_ai] at h1; injection h1 with h1; subst h1
  rw [s_ao] at h2; injection h2 with h2; subst h2
  rw [t_ai] at h3; injection h3 with h3; subst h3
  rw [t_ao] at h4; injection h4 with h4; subst h4
  refine ⟨fun h0 hA => ?_, c22, c23⟩
  rw [t_pd, c21 h0 hA]

end Zlib.Proof.DeflateMain
