import Zlib.Proof.Deflate.Api.Set.Dict18

/-!
# `deflateSetDictionary`: `sym_next = 0` at entry (`Zlib.Proof.DeflateApiSetDict19`)

`sd_symNext_zero_entry`: for the guard-admitted `wrap ∈ {0, 1}`, `sym_next = 0` at entry: `wrap == 1` forces
`status == INIT_STATE` (42 < 113, rest clause I7), `wrap == 0` forces `strstart == block_start` (rest clause I5).
`sym_next` is not written by `deflateSetDictionary` (nor in `fill_window`'s changed fields), so the exit value is
the same; at the exit `block_start = strstart`, so I5 and I7 hold there with `sym_next = 0`.
The guard does not exclude `wrap < 0` (zlib negates `wrap` after writing the trailer): for `wrap ∈ {-1, -2}`
neither I7 (status `FINISH_STATE` = 666) nor the `strstart == block_start` test applies.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem sd_symNext_zero_entry {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness} {w : Int}
    (hcore : DeflateStateInvCore tags gEnv m strmPtr dw) (hslk : DeflateRestSlack tags m dw)
    (hg : SDGuardOK tags m dw.stBid w) (hw : w = 0 ∨ w = 1) :
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
  obtain ⟨sn, se, ss, bs, lv, bv, ma, pl, ml, st, lf, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
    dapiW_core_reads hcore
  obtain ⟨_, _, _, _, hI5, _, hI7, _⟩ := hslk sn se ss bs lv bv ma pl ml st lf r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
  rcases hw with rfl | rfl
  · obtain ⟨ss', e1, e2⟩ := hg.2.2.2 rfl
    have a : ss = ss' := Option.some.inj (r3.symm.trans e1)
    have b : bs = ss' := Option.some.inj (r4.symm.trans e2)
    subst a b
    rcases Nat.eq_zero_or_pos sn with h0 | hpos
    · rw [h0] at r1; exact r1
    · exact absurd (hI5 (by omega)) (by omega)
  · have e : st = 42 := Option.some.inj (r10.symm.trans (hg.2.1 rfl))
    subst e
    rw [hI7 (by decide)] at r1; exact r1

end Zlib.Proof.DeflateApi
