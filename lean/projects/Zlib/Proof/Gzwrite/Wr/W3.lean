import Zlib.Proof.Gzwrite.Wr.Base

/-! # The two invariant gaps as named hypotheses, and the `checkWriteIn` toggles (`Zlib.Proof.GzwriteWrW3`)

## `hW3 : GzwwW3 prog gEnv` (finding W3), the exact corrected clause

For a `GZ_WRITE` handle with buffers (`mode = 31153`, `0 < size`, `in? = some inBid`), the write-mode input clause
of `GzStateInvBase` (`Invariant.lean:3161-3167`) with the bound `size` instead of `2 * size`:
```
(availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ size, nextIn = .ptr inBid (Int64.ofNat o))) ∨
(∃ o : Nat, nextIn = .ptr inBid (Int64.ofNat o) ∧ o + availIn ≤ size ∧
   ∀ j < availIn, ∃ u : UInt8, inBlk.bytes (o + j) = .byte u)
```
i.e. `next_in − in + avail_in ≤ size` at every boundary where `GzStateInv` holds.  Checked: `gz_write` (small path
keeps `have ≤ size`: `copy ≤ size − have`; large path resets `next_in = in` with `avail_in = 0`), `gzputc` (writes only
for `have < size`, then `have + 1 ≤ size`), `gzvprintf` (`len < size` is appended after a `gz_vacate` that leaves
`o + avail ≤ size`, i.e. up to `2 * size − 1` *between* the two `gz_vacate` calls only; on exit either the second
`gz_vacate` returned 0 (`≤ size`) or 1 and `avail_in −= len` restores `≤ size` at offset 0), `gz_zero` / `gz_comp`
(drain or advance `next_in` by the consumed amount: `o + avail` unchanged or `avail = 0`).  `GzwwW3` states that the
current invariant implies this clause; it becomes a projection once the clause is part of `GzStateInvBase`
(until then it is not provable, and the frozen `GzVacatePre` must be relaxed for the second `gz_vacate`, lower audit 3).

## W11: reply to the proposed conditional clause
`err = Z_OK → (availIn = 0 ∨ (next_in = in ∧ availIn ≤ size))` is NOT invariant.  Scenario: a non-blocking direct
write handle; `gzwrite` fills `in`, `gz_comp` writes part of it (`write` returns `0 < k < put`), the next `write`
fails with `EAGAIN`: `gz_comp` returns -1 with `next_in = in + k`, `avail_in > 0`, `err = Z_ERRNO`, `again = 1`.  The
next `gzwrite` passes `state->err != Z_OK && !state->again`, runs `gz_error(state, Z_OK, NULL)` (now `err = Z_OK`) and
enters `gz_write` with `next_in ≠ in`, `avail_in ≠ 0`: the clause fails; `gz_write` is nevertheless safe there because
`o + avail_in = (old avail_in) ≤ size`.  The bound that is preserved by every step (partial consumption keeps
`o + avail_in`, `gz_error` does not touch it, `gz_vacate` memmoves to offset 0) is the unconditional
`o + avail_in ≤ size` above (`GzwwW3`); the only state exceeding it is `gz_vacate`'s `r = 1` exit (`avail_in > size`
at offset 0), which only `gzvprintf` consumes and which it repairs (`avail_in -= len` gives `≤ size`) before
returning.  Hence the fix: the tight clause in `GzStateInvBase`'s write branch, and the relaxed core for
`GzVacatePost` `r = 1` and for the pre of the second `gz_vacate` in `gzvprintf` (lower audit items 3-4).  Checked:
every caller of `gz_write` (`gzwrite`, `gzfwrite`, `gzputs`, `gzputc`) runs `gz_error(state, Z_OK, NULL)` first and
returns before `gz_write` on its own errors, so `err = Z_OK` at `gz_write` entry; `gz_write` does not need it.
NB: against the CURRENT invariant `GzwwW3` is not satisfiable (it is the statement of the fix); every result using
`hW3` (`gzwaWriteSpecC`, `gzwa_gzwrite_closed`, the `GzWritePreT` path) becomes unconditional once the clause lands.

## `hW10` (finding W10): `∀ v owned m os, ZlibInv … v owned m os → GzwaStrerrorApart v os` (in `GzwriteApiInv2`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- The write-mode input clause with bound `k * size` (`k = 2`: frozen; `k = 1`: W3). -/
def GzwwInClause (k : Nat) (tags : TypeEnv) (m : Mem) (gz inBid : BlockId) (inBlk : Block) (sz : Nat) : Prop :=
  ∃ nextIn availIn,
    readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nextIn ∧
    readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some availIn ∧
    ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ k * sz, nextIn = .ptr inBid (Int64.ofNat o))) ∨
     (∃ o : Nat, nextIn = .ptr inBid (Int64.ofNat o) ∧ o + availIn ≤ k * sz ∧
       ∀ j < availIn, ∃ u : UInt8, inBlk.bytes (o + j) = .byte u))

/-- **W3** as one named hypothesis. -/
def GzwwW3 (prog : Prog) (gEnv : Env) : Prop :=
  ∀ (m : Mem) (gw : GzWitness), GzStateInvBase true true true prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
    ∀ inBid inBlk, gw.in? = some inBid → m.blocks inBid = some inBlk →
      GzwwInClause 1 prog.tags m gw.gzBid inBid inBlk sz

/-- Set the `checkWriteIn` flag from the (frozen-bound) clause. -/
theorem gzww_setCI {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX false tags gEnv m gw)
    (hC : ∀ sz, readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
      ∀ inBid inBlk, gw.in? = some inBid → m.blocks inBid = some inBlk →
        GzwwInClause 2 tags m gw.gzBid inBid inBlk sz) :
    GzStateInvBase tP cX true tags gEnv m gw := by
  rcases h with ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  refine ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, fun hw => ?_⟩
  rcases hwrite hw with ⟨hd1, hxh, inBid, inBlk, hinw, hb1, hb2, hb3, hb4, hb5, hb6, _, hd_1, hd_0⟩
  exact ⟨hd1, hxh, inBid, inBlk, hinw, hb1, hb2, hb3, hb4, hb5, hb6,
    fun _ => hC size f3 hw.1 inBid inBlk hinw hb1, hd_1, hd_0⟩

/-- The write-mode clause of an invariant with `checkWriteIn`. -/
theorem gzww_inClause_of_inv {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    {sz : Nat} (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ inBid inBlk, gw.in? = some inBid ∧ m.blocks inBid = some inBlk ∧ 2 * sz ≤ inBlk.size ∧
      GzwwInClause 2 tags m gw.gzBid inBid inBlk sz := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
  rw [hsz] at f3; cases f3
  rw [hmode] at f1; cases f1
  obtain ⟨_, _, inBid, inBlk, hinw, hb1, _, _, hb4, _, _, hwi, _, _⟩ := hwrite ⟨hpos, rfl⟩
  exact ⟨inBid, inBlk, hinw, hb1, hb4, hwi rfl⟩

/-- Replace the invariant component of a write step. -/
theorem gzww_step_setInv {c c' : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness}
    (F : FrozenGzWriteStepPostCore c prog gEnv m0 os0 m os gw m' os' gw')
    (hinv : GzStateInvBase true true c' prog.tags gEnv m' gw') :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gw m' os' gw' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, rest⟩ := F
  exact ⟨⟨a1, a2, a3, a4, a5, hinv, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, rest⟩

/-- A rest point from the four field values. -/
theorem gzww_rest_of_vals {tags : TypeEnv} {m : Mem} {gz : BlockId} {sz : Nat} {ib : BlockId} {nI : Val} {aI : Nat}
    (hsz : readNatField? tags m (.ptr gz 0) "gz_state" "size" = some sz)
    (hin : readField? tags m (.ptr gz 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some nI)
    (hav : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some aI)
    (hc : (aI = 0 ∧ (nI = .null ∨ ∃ o ≤ sz, nI = .ptr ib (Int64.ofNat o))) ∨
      (∃ o : Nat, nI = .ptr ib (Int64.ofNat o) ∧ o + aI ≤ sz)) :
    GzWriteRest tags m gz := by
  intro size hs _ _ inBid hin' nI' aI' hni' hav'
  rw [hsz] at hs; cases hs
  rw [hin] at hin'; cases hin'
  rw [hni] at hni'; cases hni'
  rw [hav] at hav'; cases hav'
  exact hc

/-- The tight clause holds when `avail_in = 0`. -/
theorem gzww_tight_of_avail0 {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hav : readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) :
    GzwwTight tags m gw.gzBid := by
  intro sz hsz hpos
  obtain ⟨_, _, _, _, _, nI, aI, hni, hav', _⟩ := gzww_inClause_of_inv hinv hmode hsz hpos
  rw [hav] at hav'; cases hav'
  exact ⟨nI, 0, hni, hav, Or.inl rfl⟩

/-- Under `hW3`, the frozen `gz_write` pre gives the corrected one. -/
theorem gzww_preT_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (hW3 : GzwwW3 prog gEnv)
    {m : Mem} {os : OSState} {args : List Val} (hp : GzWritePre prog gEnv m0 os0 m os args) :
    GzWritePreT prog gEnv m0 os0 m os args := by
  refine ⟨hp, fun gz hhd sz hsz hpos => ?_⟩
  obtain ⟨gw, bufPtr, len, rfl, hstep, _, _⟩ := hp
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
  subst hhd
  obtain ⟨inBid, inBlk, hinw, hb, _, _⟩ := gzww_inClause_of_inv hstep.2.1 hstep.2.2.1 hsz hpos
  obtain ⟨nextIn, availIn, hni, hav, hc⟩ := hW3 m gw hstep.2.1 hstep.2.2.1 sz hsz hpos inBid inBlk hinw hb
  refine ⟨nextIn, availIn, hni, hav, ?_⟩
  rcases hc with ⟨h0, _⟩ | ⟨o, rfl, ho, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨inBid, o, rfl, by omega⟩

end Zlib.Proof.GzwriteWr
