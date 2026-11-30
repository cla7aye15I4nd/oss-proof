import Zlib.Proof.Deflate.Stored.Tail.J

/-!
# `deflate_stored` tail segment C2b-else (`Zlib.Proof.DeflateStoredTailK`)

With the final condition false, `need_more` is returned unchanged. The structural facts and the `need_more`
clause of `DsRetFacts` (`avail_out == 0 || (avail_in == 0 && flush == Z_NO_FLUSH)`, from the fill facts and
the false condition) are proved here; the `DeflateRestSlack` and progress-tuple accounting is the narrower
obligation `DsTailElseReadyOk`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The progress-tuple part of `DsRetFacts` for `r = need_more`. -/
def DsTupleNM (prog : Prog) (m m' : Mem) (dw : DeflateWitness) (availIn availIn' availOut availOut' : Nat)
    (flush : BitVec 32) : Prop :=
  0 ≤ flush.toInt → flush.toInt ≤ 5 →
    let t0 := deflateEmitTuple prog.tags m dw availIn flush.toInt
    let t1 := deflateEmitTuple prog.tags m' dw availIn' flush.toInt
    (t1.1 < t0.1 ∨ (t1.1 = t0.1 ∧ t1.2.1 ≤ t0.2.1)) ∧
    (Tuple5Le t1 t0 ∧ (availOut' < availOut → Tuple5Lt t1 t0))

/-- Accounting facts needed at the `need_more` return. -/
def DsElseReady (prog : Prog) (s0 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (s : SymState) : Prop :=
  (∀ dw : DeflateWitness, stBid = dw.stBid → DeflateRestSlack prog.tags s.mem dw) ∧
  ∀ (dw : DeflateWitness) sb soff aInE aIn aOE aOut, stBid = dw.stBid →
    readField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
    readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
    DsTupleNM prog s0.mem s.mem dw aInE aIn aOE aOut flush

/-- Obligation (C2b-else accounting): `DeflateRestSlack` and the progress tuple at the `need_more` return. -/
def DsTailElseReadyOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailF prog gEnv m0 os0 s0 stBid flush s → DsT13At prog stBid flush false s →
    DsElseReady prog s0 stBid flush s

theorem dsTailElseOk_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hRd : DsTailElseReadyOk prog gEnv m0 os0) : DsTailElseOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used hr0 hs0 hent hf hcf
  obtain ⟨hslk, htup⟩ := hRd s0 s stBid flush mb used hr0 hs0 hent hf hcf
  obtain ⟨r, stk, m, os⟩ := s
  obtain ⟨⟨⟨hstk, hos, hsr, _, _, _, _, hT, hpend, _, _, _, _, _, hfs, hnm, _⟩, hlast0, _, hfill⟩,
    hv, mbk, lft, hH, hM, hL, bv, pbs, wsz, ss, bs, _, _, rwz, rss, rbs, _, embk, elft⟩ := hf
  simp only at hstk hos hsr hfs hnm hlast0 hT hpend hfill hH hM hL rwz rss rbs
  refine ⟨hstk, hos, hsr, hfs, hnm, 0, hlast0, Or.inl rfl, hT, hslk, ?_⟩
  intro dw sb soff aInE aIn aOE aOut look mav hstd hinv hstrmE haiE haoE hai hao _ _
  subst hstd
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  refine ⟨0, hpend, ?_⟩
  have e0 : (if (0 : BitVec IntKind.i32.bits) = 1 then (2 : BitVec 32) else 0) = 0 := by decide
  rw [e0]
  have ht := htup dw sb soff aInE aIn aOE aOut rfl hstrmE haiE haoE hai hao
  refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ _ => rfl, fun _ _ h => absurd h (by decide), fun h0 h5 _ hlt => (ht h0 h5).2.2 hlt,
    fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ => ?_, fun h0 h5 => ⟨(ht h0 h5).1,
      fun _ => ⟨(ht h0 h5).2.1, fun hlt _ _ => (ht h0 h5).2.2 hlt⟩,
    fun _ h => absurd h (by decide)⟩⟩
  -- `need_more`: no input left and `flush == Z_NO_FLUSH`
  have key := hcf hv mbk lft sb soff aIn hH hM hL hstrm_m hai
  have hnc : ¬ DsT13CondP lft mbk hv flush aIn := fun hp => absurd (key.1 hp) (by decide)
  unfold DsT13CondP at hnc
  obtain ⟨F1, F2⟩ := hfill sb soff aIn ss bs wsz hstrm_m hai rss rbs rwz
  have hmb1 : mbk.toNat ≤ hv.toNat := by rw [embk]; exact Nat.min_le_left _ _
  have hmb2 : mbk.toNat ≤ wsz := by rw [embk]; exact Nat.min_le_right _ _
  have ai0 : aIn = 0 := Classical.byContradiction fun hne => by
    have h1 := F1 (by omega)
    exact hnc (Or.inl (by omega))
  have fl0 : flush.toInt = 0 := Classical.byContradiction fun hf0 => by
    have hle : lft.toNat ≤ hv.toNat := Nat.le_of_not_lt fun hlt => hnc (Or.inl (by omega))
    have hl : lft ≠ 0 ∨ flush.toInt = 4 := by
      by_cases h4 : flush.toInt = 4
      · exact Or.inr h4
      · left
        intro hz
        have hne := F2 hf0 h4 ai0
        have hz' : (lft.toNat : Int) = 0 := by rw [hz]; rfl
        omega
    exact hnc (Or.inr ⟨⟨⟨hl, hf0⟩, ai0⟩, hle⟩)
  exact Or.inr ⟨ai0, fl0⟩

end Zlib.Proof
