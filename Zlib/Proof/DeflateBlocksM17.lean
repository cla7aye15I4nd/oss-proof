import Zlib.Proof.FrozenSpecs

/-!
# M17: the `prev_length` rest-point clause (`Zlib.Proof.DeflateBlocksM17`)

`LongestMatchPre` requires only `prev_length ≤ 258`; `LongestMatchPost` gives the distance bound
`1 ≤ strstart − match_start ≤ w_size − 262` only when `prev_length < r` (C `best_len = prev_length;
… return best_len` may return `prev_length` with a stale `match_start`). `deflate_fast` is entered with
`match_available = 0`, so (C1) gives `prev_length ≤ 2`, hence `prev_length < r` whenever the match arm
(`r ≥ 3`) runs. Exit analysis (lm_init / deflateResetKeep / deflateSetDictionary tail: ma = 0, pl = 2;
fast / rle / huff / stored never write pl, ma; slow prev-match arm: ma = 0, pl = 0; slow ma-arm
need_more: ma = 1 with `pl ≥ 3 → ml > pl`; slow else arm: ma = 1, pl = old ml ≤ 2; slow break + tail:
ma = 0, pl ≤ 2 since `ma = 1 ∧ pl ≥ 3` forces `ml ≥ 4`, `lookahead ≥ 3`, so no break; `deflateParams`
switches slow→fast only when `strstart − block_start + lookahead = 0`, impossible with ma = 1 because
the invariant has `ma = 1 → block_start < strstart`): the pair (C1, C2) holds at every rest point and is
inductive together with the frozen `3 ≤ ml → ma = 1 ∧ ml ≤ lookahead + 1`. No C issue.
-/

namespace Zlib.Proof.DeflateBlocks

open C99 C99.Sem C99.Proof Zlib.Spec

/-- M17 rest-point clause: (C1) `match_available = 0 → prev_length < MIN_MATCH`,
(C2) `match_available = 1 ∧ prev_length ≥ MIN_MATCH → match_length > prev_length`. -/
def dbM17_PrevLenClause (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ ma pl ml,
    readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "match_length" = some ml →
    (ma = 0 → pl < 3) ∧ (ma = 1 → 3 ≤ pl → pl < ml)

end Zlib.Proof.DeflateBlocks
