import Zlib.Proof.Inflate.Main.Dx.Distext
import Zlib.Proof.Inflate.Main.Dx.DistLink
import Zlib.Proof.Inflate.Main.Dx.MatchWin
import Zlib.Proof.Inflate.Main.Dx.MatchLoop

/-!
# `Zlib.Proof.InflateMainDxAll` — the arms `LENEXT`, `DIST`, `DISTEXT`, `MATCH`

All four arms and `dx_lenext_chain'` (the `LEN` arm's continuation, `DxLenextStep`) hold under
gap G50 alone (`DxG50`): `dx_open_of_g50` builds `DxOpen` (kept with its two fields for the
callers) from `DxG50`, and the `*_g50` forms take `DxG50` only.
* LENEXT (`dx_lenext_body`), DISTEXT (`dx_distext_body`): proved modulo G50.
* DIST (`dx_dist_body` + `dx_distSub_of_link` + `dx_link_holds`): root loop, the second-level
  `if` (`last = here;` the sub-table loop via the third agent's generic `tl_vc_sub_loop` on
  `distcode`, `DROPBITS(last.bits)`, `back += last.bits`), `DROPBITS(here.bits)`, `back +=
  here.bits`, the "invalid distance code" arm, the final stores and the DISTEXT clause: proved.
* MATCH (`dx_match_body`, `dx_mid_of_split`, `dx_src_of_win`): `left == 0` exit, `copy = out - left`,
  the source guard and output branch (`from = put - offset`, readable prefix of this call),
  `if (copy > left) copy = left`, `if (length == 0) mode = LEN; break` with the outer measure and
  the window branch of item 162 (`dx_win_holds`: "too far back" arm with `sane = 1`, `from`
  inside `window[0, whave)`, the `length` clamp) and items 164..166 (`dx_loop_holds`:
  `left -= copy; state->length -= copy; do { *put++ = *from++; } while (--copy);`, invariant
  `DxByteInv` with a virtual `IfCore` whose `left` follows `put`, measure `copy`; overlapping
  source `d` bytes behind `put`) are proved.

## G50 (closed by the merge e894fa7)
The `16199 ≤ mode ∧ mode ≤ 16205` clause of `InflateStateInv` now carries
`∀ doff : Nat, doff ≤ 1732 → dcode = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + dcount ≤ 1732`;
`dx_tabs` / `dx_tabsT` / `dxInvStep` take and re-establish it.  `DxG50` is now `True` (`dx_g50`),
kept only for callers that still pass it; the hypothesis-free names are `dxa_lenext`, `dxa_dist`,
`dxa_distext`, `dxa_match`, `dx_lenext_chain`, `dx_open`.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

variable {ctx : IfCtx} {strict : Bool}

/-- The inputs of the four arms: gap G50 and `DxMatchLoopVC` (now proved, `dx_loop_holds`). -/
structure DxOpen (ctx : IfCtx) (strict : Bool) : Prop where
  g50 : DxG50 ctx
  loop : DxMatchLoopVC ctx strict

theorem dx_bodyD (h : DxOpen ctx strict) : DxBody ctx strict 16202 16203 dxDistItems :=
  dx_dist_body h.g50 (dx_distSub_of_link dx_link_holds)
theorem dx_bodyM (h : DxOpen ctx strict) : DxMatchBody ctx strict dxMatchItems :=
  dx_match_body h.g50 (dx_mid_of_split (dx_src_of_win (dx_win_holds h.g50)) h.loop)

theorem dxa_lenext' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 144) 16201 :=
  dxa_lenext_of (dx_lenext_body h.g50) (dx_bodyD h) (dx_distext_body h.g50) (dx_bodyM h)

theorem dxa_dist' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 148) 16202 :=
  dxa_dist_of (dx_bodyD h) (dx_distext_body h.g50) (dx_bodyM h)

theorem dxa_distext' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 157) 16203 :=
  dxa_distext_of (dx_distext_body h.g50) (dx_bodyM h)

theorem dxa_match' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 160) 16204 :=
  dxa_match_of (dx_bodyM h)

/-- The `LEN` arm's fall-through target (from `case LENEXT:` on). -/
theorem dx_lenext_chain' (h : DxOpen ctx strict) :
    ∃ restLenext : List AnnStmt,
      AnnStmt.eraseList restLenext = ifSwitchList.drop 143 ∧
      (∀ lbl, AnnStmt.annHasLabelList lbl restLenext = false) ∧
      ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
        DxLenextStep ctx strict (ctx.contracts strict) n kp restLenext :=
  dx_lenext_chain_of (dx_lenext_body h.g50) (dx_bodyD h) (dx_distext_body h.g50) (dx_bodyM h)

theorem dx_open_of_g50 (hg50 : DxG50 ctx) : DxOpen ctx strict := ⟨hg50, dx_loop_holds⟩

theorem dx_open : DxOpen ctx strict := dx_open_of_g50 (dx_g50 ctx)

theorem dxa_lenext : IfArmOK ctx strict (ifSwitchList.drop 144) 16201 := dxa_lenext' dx_open
theorem dxa_dist : IfArmOK ctx strict (ifSwitchList.drop 148) 16202 := dxa_dist' dx_open
theorem dxa_distext : IfArmOK ctx strict (ifSwitchList.drop 157) 16203 := dxa_distext' dx_open
theorem dxa_match : IfArmOK ctx strict (ifSwitchList.drop 160) 16204 := dxa_match' dx_open

theorem dx_lenext_chain :
    ∃ restLenext : List AnnStmt,
      AnnStmt.eraseList restLenext = ifSwitchList.drop 143 ∧
      (∀ lbl, AnnStmt.annHasLabelList lbl restLenext = false) ∧
      ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
        DxLenextStep ctx strict (ctx.contracts strict) n kp restLenext :=
  dx_lenext_chain' dx_open

theorem dxa_lenext_g50 (hg50 : DxG50 ctx) : IfArmOK ctx strict (ifSwitchList.drop 144) 16201 :=
  dxa_lenext' (dx_open_of_g50 hg50)
theorem dxa_dist_g50 (hg50 : DxG50 ctx) : IfArmOK ctx strict (ifSwitchList.drop 148) 16202 :=
  dxa_dist' (dx_open_of_g50 hg50)
theorem dxa_distext_g50 (hg50 : DxG50 ctx) : IfArmOK ctx strict (ifSwitchList.drop 157) 16203 :=
  dxa_distext' (dx_open_of_g50 hg50)
theorem dxa_match_g50 (hg50 : DxG50 ctx) : IfArmOK ctx strict (ifSwitchList.drop 160) 16204 :=
  dxa_match' (dx_open_of_g50 hg50)

theorem dx_lenext_chain_g50 (hg50 : DxG50 ctx) :
    ∃ restLenext : List AnnStmt,
      AnnStmt.eraseList restLenext = ifSwitchList.drop 143 ∧
      (∀ lbl, AnnStmt.annHasLabelList lbl restLenext = false) ∧
      ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
        DxLenextStep ctx strict (ctx.contracts strict) n kp restLenext :=
  dx_lenext_chain' (dx_open_of_g50 hg50)

end Zlib.Proof.InflateMain.Dx
