import Zlib.Proof.DeflateBlocksFastM11

/-!
# M11 preservation, memory level (`Zlib.Proof.DeflateBlocksE2M11`)

The memory-level facts that thread M11 (`FastM11At`) through one `deflate_fast` iteration:
`dbE2_m11_step` — if every `head` entry either keeps its value or becomes a position `p` with
`p + MIN_MATCH ≤ T`, where `T = strstart + lookahead` before, and afterwards `T ≤ strstart' + lookahead'`
(emission moves bytes from `lookahead` to `strstart`; `fill_window` only adds), then M11 is preserved.
This covers every arm: no insert (all entries kept), `INSERT_STRING` at the old `strstart` under
`lookahead ≥ 3` (`ss + 3 ≤ ss + look`), the `max_insert_length` loop (positions `≤ ss + ml − 1` with
`look − ml ≥ 3`), and `FLUSH_BLOCK` (head, `strstart`, `lookahead` unchanged). `dbE2_m11_trans` chains steps.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 C99.Sem C99.Proof Zlib.Spec
open Zlib.Proof

/-- One memory step that preserves M11 relative to the horizon `T`. -/
structure dbE2_M11Step (tags : TypeEnv) (m m' : Mem) (stBid hb : BlockId) (T : Nat) : Prop where
  hd : readField? tags m' (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0)
  blocks : ∃ sblk hblk, m'.blocks stBid = some sblk ∧ sblk.kind = .heap ∧
    m'.blocks hb = some hblk ∧ hblk.kind = .heap
  horizon : ∀ ss look, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → ss + look = T
  horizon' : ∀ ss' look', readNatField? tags m' (.ptr stBid 0) "internal_state" "strstart" = some ss' →
    readNatField? tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' → T ≤ ss' + look'
  reads : ∃ ss look, readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look
  hsize : ∀ hs, readNatField? tags m' (.ptr stBid 0) "internal_state" "hash_size" = some hs →
    readNatField? tags m (.ptr stBid 0) "internal_state" "hash_size" = some hs
  entries : ∀ i, Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) ∨
    ∃ p, p + 3 ≤ T ∧ p < 65536 ∧
      Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 p))

theorem dbE2_m11_step {tags : TypeEnv} {m m' : Mem} {stBid hb : BlockId} {T : Nat}
    (h : FastM11At tags m stBid)
    (hhd : readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hs : dbE2_M11Step tags m m' stBid hb T) : FastM11At tags m' stBid := by
  obtain ⟨hb0, _, _, hhd0, _, _, _, _, hm⟩ := h
  have e : hb0 = hb := by
    have := Option.some.inj (hhd0.symm.trans hhd); injection this
  subst e
  obtain ⟨sblk', hblk', hsb', hk', hhb', hk2'⟩ := hs.blocks
  refine ⟨hb0, sblk', hblk', hs.hd, hsb', hk', hhb', hk2', ?_⟩
  intro ss' look' hsz' r1 r2 r3 i hi
  obtain ⟨ss, look, q1, q2⟩ := hs.reads
  have hT := hs.horizon ss look q1 q2
  have hT' := hs.horizon' ss' look' r1 r2
  rcases hs.entries i with he | ⟨p, hp, hp16, he⟩
  · obtain ⟨hv, hrd, hc⟩ := hm ss look hsz' q1 q2 (hs.hsize _ r3) i hi
    refine ⟨hv, he.trans hrd, ?_⟩
    rcases hc with h0 | h3
    · exact Or.inl h0
    · right; omega
  · refine ⟨BitVec.ofNat 16 p, he, Or.inr ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp16]; omega

/-- Steps that keep the head entries and the horizon compose. -/
theorem dbE2_m11_of_frame {tags : TypeEnv} {m m' : Mem} {stBid hb : BlockId}
    (h : FastM11At tags m stBid)
    (hhd : readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hhd' : readField? tags m' (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hblk : ∃ sblk hblk, m'.blocks stBid = some sblk ∧ sblk.kind = .heap ∧
      m'.blocks hb = some hblk ∧ hblk.kind = .heap)
    {ss look : Nat}
    (q1 : readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (q2 : readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hT' : ∀ ss' look', readNatField? tags m' (.ptr stBid 0) "internal_state" "strstart" = some ss' →
      readNatField? tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' → ss + look ≤ ss' + look')
    (hhs : ∀ hs, readNatField? tags m' (.ptr stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m (.ptr stBid 0) "internal_state" "hash_size" = some hs)
    (hent : ∀ i, Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) ∨
      ∃ p, p + 3 ≤ ss + look ∧ p < 65536 ∧
        Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 p))) :
    FastM11At tags m' stBid :=
  dbE2_m11_step h hhd
    { hd := hhd', blocks := hblk,
      horizon := fun a b r1 r2 => by
        have e1 := Option.some.inj (r1.symm.trans q1); have e2 := Option.some.inj (r2.symm.trans q2)
        subst e1 e2; rfl,
      horizon' := hT', reads := ⟨ss, look, q1, q2⟩, hsize := hhs, entries := hent }

/-- `INSERT_STRING` at the old `strstart = ss` (head entry `W` set to `ss`, every other entry kept)
under `lookahead ≥ MIN_MATCH`, followed by any advance that keeps `strstart + lookahead`. -/
theorem dbE2_m11_insert {tags : TypeEnv} {m m' : Mem} {stBid hb : BlockId} {ss look W : Nat}
    (h : FastM11At tags m stBid)
    (hhd : readField? tags m (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hhd' : readField? tags m' (.ptr stBid 0) "internal_state" "head" = some (.ptr hb 0))
    (hblk : ∃ sblk hblk, m'.blocks stBid = some sblk ∧ sblk.kind = .heap ∧
      m'.blocks hb = some hblk ∧ hblk.kind = .heap)
    (q1 : readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (q2 : readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (h3 : 3 ≤ look) (hss16 : ss < 65536)
    (hT' : ∀ ss' look', readNatField? tags m' (.ptr stBid 0) "internal_state" "strstart" = some ss' →
      readNatField? tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' → ss + look ≤ ss' + look')
    (hhs : ∀ hs, readNatField? tags m' (.ptr stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m (.ptr stBid 0) "internal_state" "hash_size" = some hs)
    (hnew : Sem.readVal tags m' hb (Int64.ofNat (2 * W)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 ss)))
    (hoth : ∀ i, i ≠ W → Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16)) :
    FastM11At tags m' stBid := by
  refine dbE2_m11_of_frame h hhd hhd' hblk q1 q2 hT' hhs (fun i => ?_)
  by_cases hi : i = W
  · subst hi; exact Or.inr ⟨ss, by omega, hss16, hnew⟩
  · exact Or.inl (hoth i hi)

end Zlib.Proof.DeflateBlocks
