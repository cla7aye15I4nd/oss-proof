import Zlib.Proof.Deflate.Api.Set.Dict14

/-!
# `deflateSetDictionary`: input / accounting facts of the outer loop (`Zlib.Proof.DeflateApiSetDictPX`)

`sdPX`: at a loop head (or at a `fill_window` call) `total_in` is readable, `match_available = 0`, the input
`next_in` / `avail_in` is readable and disjoint from the stream state, and the accounting bound
`strstart − block_start + lookahead + avail_in ≤ 2^15` holds. `sdPX_fill`: `fill_window`'s strong post keeps it.
`sdPX_m4`: it holds at the first `fill_window` call, from the entry being idle (`sd_entry_idle`: `wrap = 0` guard +
I5 / I6; `status ∈ {INIT_STATE, FINISH_STATE}` I11). `SDNegWrap` is the one invariant fact not available: a
negative `wrap` comes with `status = FINISH_STATE` (or `INIT_STATE`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapiS_ma01 {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw) {ma : Int}
    (hma : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma) :
    ma = 0 ∨ ma = 1 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwinf, _⟩
  rcases hwinf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨_, _, _, ma', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma', _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, h01, _⟩
  rw [hma] at hma'; injection hma' with e; subst e; exact h01

theorem dapiS_wrap_range {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw) {w : Int}
    (hw : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some w) : -2 ≤ w ∧ w ≤ 2 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, ⟨w', hw', h1, h2, _⟩, _⟩
  rw [hw] at hw'; injection hw' with e; subst e; exact ⟨h1, h2⟩

/-- The entry state is idle (`match_available = 0`, `block_start = strstart`, `sym_next = 0`) for every
guard-admitted `wrap`: `0` (guard + I5 / I6), `1` (`status = INIT_STATE`, I11), and `wrap < 0` when
`status ∈ {INIT_STATE, FINISH_STATE}` (I11). The last premise is the one fact the invariant does not give:
zlib only stores a negative `wrap` together with `status = FINISH_STATE`. -/
theorem sd_entry_idle {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness} {w : Int}
    (hcore : DeflateStateInvCore tags gEnv m strmPtr dw) (hslk : DeflateRestSlack tags m dw)
    (hg : SDGuardOK tags m dw.stBid w)
    (hw : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some w)
    (hneg : w < 0 → readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some 42 ∨
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666) :
    ∃ ss : Nat, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
  obtain ⟨sn, se, ss, bs, lv, bv, ma, pl, ml, st, lf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
    dapiW_core_reads hcore
  obtain ⟨_, _, _, _, hI5, hI6, _, _, _, _, hI11, _⟩ :=
    hslk sn se ss bs lv bv ma pl ml st lf r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  have hwr := dapiS_wrap_range hcore hw
  have hidle : (st = 42 ∨ st = 666) → ∃ ss : Nat, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some ss ∧
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := fun hst => by
    obtain ⟨e1, e2, e3⟩ := hI11 hst
    subst e1 e3
    exact ⟨ss, r3, by rw [r4, e2]; rfl, r7, r1⟩
  rcases (show w < 0 ∨ w = 0 ∨ w = 1 ∨ w = 2 by omega) with hlt | rfl | rfl | rfl
  · rcases hneg hlt with h42 | h666
    · exact hidle (Or.inl (Option.some.inj (r10.symm.trans h42)))
    · exact hidle (Or.inr (Option.some.inj (r10.symm.trans h666)))
  · obtain ⟨ss', e1, e2⟩ := hg.2.2.2 rfl
    have a : ss = ss' := Option.some.inj (r3.symm.trans e1)
    have b : bs = ss' := Option.some.inj (r4.symm.trans e2)
    subst a b
    have hsn : sn = 0 := by
      rcases Nat.eq_zero_or_pos sn with h0 | hpos
      · exact h0
      · exact absurd (hI5 (by omega)) (by omega)
    have hma : ma = 0 := by
      rcases dapiS_ma01 hcore r7 with h0 | h1
      · exact h0
      · exact absurd (hI6 h1) (by omega)
    subst hsn hma
    exact ⟨ss, r3, r4, r7, r1⟩
  · exact hidle (Or.inl (Option.some.inj (r10.symm.trans (hg.2.1 rfl))))
  · exact absurd rfl hg.1


theorem dapiS_ws_le {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness} {ws : Nat}
    (h : DeflateStateInvCore tags gEnv m strmPtr dw)
    (hws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws) : ws ≤ 32768 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwinf, _⟩
  rcases hwinf with ⟨wb, ws', _, _, _, hws', _, _, _, hb2, hb3, _⟩
  rw [hws] at hws'; injection hws' with e; subst e
  have : 2 ^ wb ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hb2
  omega

/-- A negative `wrap` comes with `status ∈ {INIT_STATE, FINISH_STATE}` (zlib negates `wrap` only when it writes the
trailer, together with `status = FINISH_STATE`). Not part of the invariant. -/
def SDNegWrap (prog : Prog) (gEnv : Env) : Prop :=
  ∀ (m : Mem) (strmPtr : Val) (dw : DeflateWitness) (w : Int),
    DeflateStateInv prog.tags gEnv m strmPtr dw →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w < 0 →
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 42 ∨
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some 666

/-- Input and accounting facts at a loop head / `fill_window` call. -/
def sdPX (prog : Prog) (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (m : Mem) : Prop :=
  (∃ ti, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_in" = some ti) ∧
  readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 ∧
  ∃ (nI : Val) (aI ss la : Nat) (bs : Int),
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
    (aI = 0 ∨ (Readable m nI aI ∧ DisjointFrom nI (fun b => b = sb ∨ b ∈ dw.ownedList))) ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la ∧
    (ss : Int) - bs + la + aI ≤ 32768

set_option maxHeartbeats 8000000 in
theorem sdPX_fill {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hx : sdPX prog dw sb soff m) (hw : DeflateWindowInv prog.tags gEnv m (.ptr sb soff) dw)
    (hpo : FrozenFillWindowPost prog gEnv m0 os0 m os [.ptr dw.stBid 0] .void m' os) :
    sdPX prog dw sb soff m' := by
  obtain ⟨⟨hbase, _⟩, _⟩ := hpo
  obtain ⟨_, _, _, sP, strmP, sbB, soffB, dwB, nI, nI', aI, aI', lk, lk', hargsB, hspB, hstrmB, hwinB, _,
    _, _, hniB, haiB, hniB', haiB', hlkB, hlkB', hle, hsum, heqIn, hltIn, _, hfs, hbsc, _, _, hframe, _,
    ⟨_, hti'⟩⟩ := hbase
  subst hstrmB
  have eB : sP = .ptr dw.stBid 0 := (List.cons.inj hargsB).1.symm
  subst eB
  have eSt : dwB.stBid = dw.stBid := by injection hspB with e; exact e.symm
  have := DeflateWitness.unique_of_alloc eSt hwinB.1.toAllocInv hw.1.toAllocInv
  subst this
  have e1 := hwinB.1.2.2.2.2.2.2.2.1
  rw [hw.1.2.2.2.2.2.2.2.1] at e1
  simp only [Option.some.injEq, Val.ptr.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨⟨ti, hti⟩, hma, nI0, aI0, ss0, la0, bs0, hni0, hai0, hrd0, hss0, hbs0, hla0, hacc⟩ := hx
  have e2 : nI0 = nI := Option.some.inj (hni0.symm.trans hniB)
  have e3 : aI0 = aI := Option.some.inj (hai0.symm.trans haiB)
  have e4 : la0 = lk := Option.some.inj (hla0.symm.trans hlkB)
  subst e2 e3 e4
  obtain ⟨str1, bks1, hs1, hb1, hdiff⟩ := hbsc ss0 bs0 hss0 hbs0
  refine ⟨hti' ⟨ti, hti⟩, (dapiW_int_of_eq (hfs "match_available" (by decide))).trans hma, nI', aI', str1, lk', bks1,
    hniB', haiB', ?_, hs1, hb1, hlkB', by omega⟩
  rcases Nat.eq_zero_or_pos aI' with h0 | hpos
  · exact Or.inl h0
  right
  rcases Nat.lt_or_ge aI' aI0 with hlt | hge
  · obtain ⟨ib, ioff, rfl, rfl, hr⟩ := hltIn hlt
    obtain ⟨_, hd⟩ := hrd0.resolve_left (by omega)
    refine ⟨hr.resolve_left (by omega), fun b hb => hd b ?_⟩
    simp only [PtrBlock, Option.some.injEq] at hb ⊢
    exact hb
  · have heq : aI' = aI0 := by omega
    rw [heqIn heq, heq]
    obtain ⟨hr, hd⟩ := hrd0.resolve_left (by omega)
    refine ⟨?_, hd⟩
    obtain ⟨b, off, blk, rfl, hb, hin, hby⟩ := hr
    refine ⟨b, off, blk, rfl, ?_, hin, hby⟩
    rw [hframe.1 b (by rw [hb]; rfl) ?_]
    · exact hb
    · intro hall
      apply hd b rfl
      rcases hall with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      all_goals (right; rw [h1]; simp [DeflateWitness.ownedList])

set_option maxHeartbeats 8000000 in
/-- `sdPX` at the first `fill_window` call (and the window invariant there). -/
theorem sdPX_m4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv)
    {mc : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {dictB : BlockId} {dictOff : Int64} {dlen : BitVec IntKind.u32.bits} {w : Int} {mR m1 m2 m3 : Mem}
    {dictOff' : Int64} {dlen' : BitVec IntKind.u32.bits} {wsize hsize : Nat} {mA m4 m5 : Mem} {av : Nat} {nv : Val}
    (hp : SDLPrem prog gEnv m0 os0 mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize
      mA m4 m5 av nv) :
    sdPX prog dw sb soff m4 ∧ DeflateWindowInv prog.tags gEnv m4 (.ptr sb soff) dw := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _, _,
    a23, a24, a25, _, _⟩ := hp
  obtain ⟨_, hw, _, hlk4, hti4, hni4, hai4, hrd4, hdisj4, hma4, hssbs4⟩ := dapiW_sdWinInv2 h mc os sb soff dw dictB
    dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
    a17 a18 a19 a20 mA m4 a23 a24 a25
  obtain ⟨ssc, hssc, hbsc, hmac, _⟩ := sd_entry_idle a3.1 a4.2 a12 a11 (hneg mc _ dw w a3 a11)
  have hws := dapiS_ws_le a3.1 a18
  have hdl : dlen'.toNat ≤ 32768 := by
    rcases a20 with ⟨hlt, _, _, e⟩ | ⟨_, e, _, _⟩
    · subst e; omega
    · subst e; have := Nat.mod_le wsize (2 ^ 32); simp only [BitVec.toNat_ofNat, IntKind.bits] at *; omega
  have hss4 : ∃ s4 : Nat, readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some s4 ∧
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" = some (s4 : Int) := by
    rcases hssbs4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨ssc, e1.trans hssc, e2.trans hbsc⟩
    · exact ⟨0, e1, e2⟩
  obtain ⟨s4, hs4, hb4⟩ := hss4
  refine ⟨⟨hti4, hma4.trans hmac, .ptr dictB dictOff', dlen'.toNat, s4, 0, s4, hni4, hai4,
    Or.inr ⟨hrd4, hdisj4⟩, hs4, hb4, hlk4, by omega⟩, hw⟩

end Zlib.Proof.DeflateApi
