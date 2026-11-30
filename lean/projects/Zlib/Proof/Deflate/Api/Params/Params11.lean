import Zlib.Proof.Deflate.Api.Params.Params10

/-!
# `deflateParams` segment 4, invariant facts at the level change (`Zlib.Proof.DeflateApiParams11`)

* `dap_cfg_func_family`: rows with the same `func` agree on `level = 0` and on `level ≥ 4` (P2, P4).
* `DapSymClause` (the proposed invariant clause of P2) and `dap_symZero`: with it, `sym_next = 0` at S7b on every
  path that changes the level to 0, i.e. `DeflateRestSlack` I3 is re-established.  Without it no clause of
  `DeflateStateInv`, `DeflateRestSlack` or the `deflate` post relates `sym_next` to `strstart - block_start`.
* `dap_matchAvail`: P4, `match_available = 1 →` new level ≥ 4 ∧ strategy ∉ {2, 3}.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_cfg_func_family : ∀ k : Nat, k < 10 → ∀ j : Nat, j < 10 →
    (configurationTableVals[k]!).2.2.2.2 = (configurationTableVals[j]!).2.2.2.2 →
    (k = 0 ↔ j = 0) ∧ (4 ≤ k ↔ 4 ≤ j) := by decide

/-- P2: proposed at-rest clause (each tallied symbol covers at least one byte of `[block_start, strstart)`). -/
def DapSymClause (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ sn ss bs,
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
    sn ≠ 0 → bs < (ss : Int)

/-- P2 with the proposed clause: `sym_next = 0` whenever `strstart = block_start`. -/
theorem dap_symZero_of_eq {tags : TypeEnv} {mm : Mem} {dw : DeflateWitness} (hc : DapSymClause tags mm dw)
    {ss : Nat} {bs : Int}
    (rss : readNatField? tags mm (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (rbs : readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "block_start" = some bs) (he : (ss : Int) = bs) :
    ∀ sn, readNatField? tags mm (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn = 0 := by
  intro sn hsn
  by_cases h0 : sn = 0
  · exact h0
  · have := hc sn ss bs hsn rss rbs h0; omega

/-- P2, the `last_flush = -2` path: `DeflateIdleLookExtra` gives `block_start = strstart`. -/
theorem dap_idle_eq {tags : TypeEnv} {gEnv : Env} {mm : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv mm strm dw)
    (hlf : readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "last_flush" = some (-2)) :
    ∃ ss bs, readNatField? tags mm (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧
      readIntField? tags mm (.ptr dw.stBid 0) "internal_state" "block_start" = some bs ∧
      (ss : Int) = bs ∧
      readNatField? tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bs, _, _, _, ss, _, look, _, _, _, _, _,
    _, _, _, _, rbs, _, _, _, rss, _, rlook, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, lf, lvl, _, _, _, _, rlf, rlvl, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hlf] at rlf; injection rlf with e; subst e
  obtain ⟨_, hidle⟩ := hinv.2.2.2 look lvl (-2) bs ss rlook rlvl hlf rbs rss
  obtain ⟨hl0, hbs⟩ := hidle rfl
  subst hl0
  exact ⟨ss, bs, rss, rbs, hbs.symm, rlook⟩

/-- P2 assembled: at S7b with new level 0 and old level `k ≠ 0`, on the memory `m1` after S6 (`DapMid`),
`sym_next = 0`, given the proposed clause at the S6 entry memory `m` (no flush) resp. at `m1` (flush). -/
theorem dap_symZero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m1 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {st lv' : BitVec IntKind.i32.bits} {dw : DeflateWitness} {k : Nat}
    (hk : 0 < k) (hk9 : k ≤ 9) (hlv0 : lv'.toInt = 0)
    (hmu : MemBlocksUnchanged m mc)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hc1 : DapSymClause prog.tags m1 dw)
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw) :
    ∀ sn, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn → sn = 0 := by
  rcases hmid with ⟨rfl, hnf⟩ | hA
  · rcases hnf with hlf | ⟨_, hfn⟩
    · have hinvc : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw :=
        DeflateApi.DeflateStateInv.congr_all hmu.2 hinv
      obtain ⟨ss, bs, rss, rbs, he, _⟩ :=
        dap_idle_eq hinvc ((readIntField?_congr_block _ (hmu.2 _)).trans hlf)
      exact dap_symZero_of_eq hc1 rss rbs he
    · have h0 : lv'.toInt.toNat = 0 := by omega
      rw [h0] at hfn
      have := (dap_cfg_func_family k (by omega) 0 (by omega) hfn).1
      omega
  · obtain ⟨ss, bs, _, rss, rbs, _, _, he, _⟩ := dap_after_flush_facts (DeflateApi.DeflateStateInv.congr_all hmu.2 hinv) hinv1 hA
    exact dap_symZero_of_eq hc1 rss rbs he

/-- P4: after S6, `match_available = 1` only for an unchanged strategy outside `{Z_HUFFMAN_ONLY, Z_RLE}` and a
new level `≥ 4` (the `DeflateBaseRestExtra` clause for the new `level` / `strategy`). -/
theorem dap_matchAvail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m mc m1 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {st lv' : BitVec IntKind.i32.bits} {dw : DeflateWitness} {k : Nat}
    (hk9 : k ≤ 9) (a1 : 0 ≤ lv'.toInt) (a2 : lv'.toInt ≤ 9)
    (hmu : MemBlocksUnchanged m mc)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw)
    (hlv : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some (k : Int))
    (hmid : (m1 = mc ∧ DapNoFlush prog m dw st k lv') ∨ DapAfterFlush prog gEnv m0 os0 mc m1 os sb soff dw) :
    ∀ ma, readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma → ma = 1 →
      4 ≤ lv'.toInt ∧ st.toInt ≠ 2 ∧ st.toInt ≠ 3 := by
  intro ma hma h1
  rcases hmid with ⟨rfl, hnf⟩ | hA
  · have hmam : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma :=
      (readIntField?_congr_block _ (hmu.2 _)).symm.trans hma
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bs, ml, _, ma', ss, _, look, _, _, _, _, _,
      ins, _, _, _, rbs, rml, _, rma, rss, _, rlook, _, _, _, _, _, rins, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, lf, lvl, sg, _, _, _, rlf, rlvl, _, _, rsg, _, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hmam] at rma; injection rma with e; subst e
    rw [hlv] at rlvl; injection rlvl with e; subst e
    obtain ⟨_, _, hmatch⟩ := hinv.2.1
    obtain ⟨_, hm1, _⟩ := hmatch ml ma (look) k sg lf bs ss ins rml hmam rlook hlv rsg rlf rbs rss rins
    obtain ⟨h4, hs2, hs3, hlf2, _⟩ := hm1 h1
    rcases hnf with hlf | ⟨hsg, hfn⟩
    · rw [hlf] at rlf; injection rlf with e; exact absurd e.symm hlf2
    · rw [hsg] at rsg; injection rsg with e
      have hfam := (dap_cfg_func_family k (by omega) lv'.toInt.toNat (by omega) hfn).2
      refine ⟨?_, by omega, by omega⟩
      have : 4 ≤ lv'.toInt.toNat := hfam.1 (by omega)
      omega
  · obtain ⟨_, _, ma0, _, _, _, rma0, _, hz⟩ := dap_after_flush_facts (DeflateApi.DeflateStateInv.congr_all hmu.2 hinv) hinv1 hA
    rw [hma] at rma0; injection rma0 with e; subst e; omega

end Zlib.Proof.DeflateApiParams
