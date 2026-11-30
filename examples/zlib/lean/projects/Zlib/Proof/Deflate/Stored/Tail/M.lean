import Zlib.Proof.Deflate.Stored.Tail.L

/-!
# `deflate_stored` tail: `DeflateRestSlack` at `need_more` (`Zlib.Proof.DeflateStoredTailM`)

With `sym_next = 0`, `0 <= block_start`, `bi_valid < 8` and the invariant, `DeflateRestSlack` holds
(`strstart <= window_size <= 65536`, `sym_end <= 3 * 32767`). This proves the slack half of
`DsTailElseReadyOk`; the progress-tuple half is the narrower obligation `DsTailElseTupleOk`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_slack_arith (ss look ws wsz lb se : Nat) (bs : Int) (h1 : ss + look ≤ ws) (h2 : ws = 2 * wsz)
    (h3 : wsz ≤ 32768) (h4 : 128 ≤ lb) (h5 : lb ≤ 32768) (h6 : se = (lb - 1) * 3) (h7 : 0 ≤ bs) :
    0 + 3 ≤ se ∧ (ss : Int) - bs + 86 * ((se : Int) - (0 : Nat)) ≤ 1073741824 := by
  omega

theorem ds_restSlack_bs0 {tags : TypeEnv} {gEnv : Env} {m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hsym : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hbs : ∃ bs, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧ 0 ≤ bs)
    (hbv : ∃ bv, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8)
    (hx : DsRestX tags m dw.stBid) :
    DeflateRestSlack tags m dw := by
  intro sn se ss bs lv bv ma pl ml st lf h1 h2 h3 h4 _ h6 h7 h8 _ h10 h11
  obtain ⟨hma, hpl, hlf1, hlf2⟩ := hx.1 ma pl lf h7 h8 h11
  have hst := hx.2 st h10
  subst hma
  have e1 := Option.some.inj (h1.symm.trans hsym)
  subst e1
  obtain ⟨bs0, hbs0, hbsnn⟩ := hbs
  have e2 := Option.some.inj (h4.symm.trans hbs0)
  subst e2
  obtain ⟨bv0, hbv0, hlt⟩ := hbv
  have e3 := Option.some.inj (h6.symm.trans hbv0)
  subst e3
  obtain ⟨wsz, ws, ss', look, _, _, _, hss', _, w9, w15, l2, _, _⟩ := ds_inv_win hinv
  have e5 := Option.some.inj (h3.symm.trans hss')
  subst e5
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, _, _, _, _, seI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r8, _,
    _, _, _, _, _, k1, k2, _, k4, _⟩
  have e4 := Option.some.inj (h2.symm.trans r8)
  subst se
  obtain ⟨a1, a2⟩ := ds_slack_arith ss look ws wsz lb seI bs l2 w9 w15 k1 k2 k4 hbsnn
  exact ⟨a1, by omega, fun _ => rfl, hlt, fun h => absurd rfl h, fun h => absurd h (by decide), fun _ => rfl,
    fun _ => hpl, fun h => absurd h (by decide), ⟨hlf1, hlf2⟩, fun h => absurd h (by omega), fun h => absurd h hst.2⟩

/-- Obligation (C2b-else progress accounting): the progress tuple at the `need_more` return. -/
def DsTailElseTupleOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailF prog gEnv m0 os0 s0 stBid flush s → DsT13At prog stBid flush false s →
    ∀ (dw : DeflateWitness) sb soff aInE aIn aOE aOut, stBid = dw.stBid →
      readField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
      readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
      readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
      readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
      DsTupleNM prog s0.mem s.mem dw aInE aIn aOE aOut flush

theorem dsTailElseReadyOk_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hTup : DsTailElseTupleOk prog gEnv m0 os0) : DsTailElseReadyOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used hr0 hs0 hent hf hcf
  refine ⟨fun dw hst => ?_, hTup s0 s stBid flush mb used hr0 hs0 hent hf hcf⟩
  obtain ⟨⟨⟨_, _, _, _, _, _, _, hT, _, hsym, _, _, hbv, _, _, _, _, hbs, _⟩, _⟩, _⟩ := hf
  have hx := ds_restX_of_tailSt hT
  obtain ⟨_, dw', sb, soff, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, _, hinv, _⟩ := hT
  subst hstd
  exact ds_restSlack_stBid hst (ds_restSlack_bs0 hinv hsym hbs hbv hx)

end Zlib.Proof
