import Zlib.Proof.Deflate.Main.PsmPre

/-!
# `deflate()` — chaining `putShortMSB` calls (`Zlib.Proof.DeflateMainPsmStep`)

`dmPsmPre_step`: after a `putShortMSB` call, `PutShortMSBPre` holds again for any next value, given two
more bytes of room (`pending + 4 ≤ pending_buf_size`, and the `lit_bufsize` side condition). This is the
step needed for the preset-dictionary pair in INIT_STATE (`DMInitRest2`) and the gzip header states.
The state witness is recovered from the `strm` back pointer, since `PutShortMSBPost` quantifies the stream.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dm_inv_strm {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m p dw) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" "strm" = some p := by
  obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := hinv.1
  exact hs

theorem dmPsmPre_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m5 m6 : Mem} {os : OSState}
    {st : BlockId} {hv : BitVec IntKind.u32.bits}
    (hpre : PutShortMSBPre prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv])
    (hpo : FrozenPutShortMSBPost prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] .void m6 os)
    (hroom : ∀ p q, readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending" = some p →
      readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending_buf_size" = some q → p + 4 ≤ q)
    (hlit : ∀ p, readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending" = some p →
      readNatField? prog.tags m5 (.ptr st 0) "internal_state" "sym_next" = some 0 ∨
      ∃ lb, readNatField? prog.tags m5 (.ptr st 0) "internal_state" "lit_bufsize" = some lb ∧ p + 4 ≤ lb)
    (hv' : BitVec IntKind.u32.bits) :
    PutShortMSBPre prog gEnv m0 os0 m6 os [.ptr st 0, .int .u32 hv'] ∧
    (∀ p, readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending" = some p →
      readNatField? prog.tags m6 (.ptr st 0) "internal_state" "pending" = some (p + 2)) ∧
    (∀ fld, fld ≠ "pending" → readField? prog.tags m6 (.ptr st 0) "internal_state" fld =
      readField? prog.tags m5 (.ptr st 0) "internal_state" fld) := by
  obtain ⟨_, sPtr, bval, strmPtr, sb, soff, dw, pend, pbsz, bv, hargs, hsp, hstrm, hinv, hsbo, hpout, hpd, hpbs,
    _, hbv, hbv8, _⟩ := hpre
  injection hargs with e1 _; subst e1
  injection hsp with e2 _; subst hstrm
  obtain ⟨⟨_, _, hlib6, sPtr', bval', strmPtr', dw', pend', hargs', hsp', hinvA, hinvB, hpdA, hpdB, hT, _⟩, _⟩ := hpo
  injection hargs' with e3 _; subst e3
  injection hsp' with e4 _
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e2] at hs1; rw [← e4] at hs2
  rw [hs1] at hs2; injection hs2 with e5; subst e5
  have e6 := deflateStateInv_unique_de hinv hinvA; subst e6
  rw [hpd] at hpdA; injection hpdA with e7; subst e7
  have hN : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m6 (.ptr st 0) "internal_state" fld =
      readNatField? prog.tags m5 (.ptr st 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT fld hf]
  have hpbs' : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "pending_buf_size" = some pbsz := by
    exact hpbs
  have hbv' : readNatField? prog.tags m5 (.ptr st 0) "internal_state" "bi_valid" = some bv := by
    exact hbv
  have hpout' : readField? prog.tags m5 (.ptr st 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) := by
    exact hpout
  have hr := hroom _ _ hpd hpbs'
  refine ⟨⟨hlib6, .ptr st 0, hv', .ptr sb soff, sb, soff, dw, pend + 2, pbsz, bv, rfl, by rw [e2], rfl, hinvB,
    hsbo, (hT _ (by decide)).trans hpout', hpdB,
    by rw [hN _ (by decide)]; exact hpbs', by omega, by rw [hN _ (by decide)]; exact hbv', hbv8, ?_⟩,
    fun p hp => by rw [hpd] at hp; injection hp with hp; subst hp; exact hpdB, hT⟩
  rw [hN _ (by decide), hN _ (by decide)]
  rcases hlit _ hpd with h0 | ⟨lb, hlb, hle⟩
  · exact Or.inl h0
  · exact Or.inr ⟨lb, hlb, by omega⟩

theorem dm_blk_of_readVal_int {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {ty : CTy} {k : IntKind}
    {v : Val} (hk : ty.unqual = .int k) (h : Sem.readVal tags m b off ty = some v) : (m.blocks b).isSome := by
  unfold Sem.readVal at h
  simp only [hk] at h
  cases hb : m.blocks b with
  | none => simp [hb, bind, Option.bind, CTy.intKind?, CTy.unqual] at h
  | some _ => rfl

/-- A `putShortMSB` call leaves `strm->adler` alone. -/
theorem dm_psm_adler {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m5 m6 : Mem} {os : OSState}
    {st : BlockId} {hv : BitVec IntKind.u32.bits} {sb : BlockId} {soff : Int64} {ad : Nat}
    (hok_s : StructLayoutOK prog.tags zStreamSchema)
    (hpre : PutShortMSBPre prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv])
    (hpo : FrozenPutShortMSBPost prog gEnv m0 os0 m5 os [.ptr st 0, .int .u32 hv] .void m6 os)
    (hstrm : readField? prog.tags m5 (.ptr st 0) "internal_state" "strm" = some (.ptr sb soff))
    (had : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "adler" = some ad) :
    readNatField? prog.tags m6 (.ptr sb soff) "z_stream_s" "adler" = some ad := by
  obtain ⟨_, sPtr, bval, strmPtr, sb0, soff0, dw, pend, pbsz, bv, hargs, hsp, hstrm0, hinv, hsbo, _⟩ := hpre
  injection hargs with e1 _; subst e1
  injection hsp with e2 _; subst hstrm0
  obtain ⟨⟨_, _, _, sPtr', bval', strmPtr', dw', pend', hargs', hsp', hinvA, _, _, _, _, hfp, _⟩, _⟩ := hpo
  injection hargs' with e3 _; subst e3
  injection hsp' with e4 _
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e2] at hs1; rw [← e4] at hs2
  rw [hs1] at hs2; injection hs2 with e5; subst e5
  have e6 := deflateStateInv_unique_de hinv hinvA; subst e6
  rw [hs1] at hstrm; injection hstrm with e7; injection e7 with e8 e9; subst e8 e9
  obtain ⟨_, hrv⟩ := readVal_u64_of_readNatField?_dw hok_s rfl (by deflate_schema_field_tac) rfl had
  have hsome := dm_blk_of_readVal_int rfl hrv
  have hne : ¬ (sb0 = dw.stBid ∨ sb0 = dw.pbufBid) := by
    rintro (e | e) <;> exact hsbo (by rw [e]; simp [DeflateWitness.ownedList])
  rw [readNatField?_congr_block _ (hfp.1 sb0 hsome hne)]; exact had

end Zlib.Proof
