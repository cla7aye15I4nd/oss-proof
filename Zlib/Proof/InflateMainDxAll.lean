import Zlib.Proof.InflateMainDxDistext
import Zlib.Proof.InflateMainDxDistLink
import Zlib.Proof.InflateMainDxMatchWin

/-!
# `Zlib.Proof.InflateMainDxAll` — the arms `LENEXT`, `DIST`, `DISTEXT`, `MATCH`

All four arms and `dx_lenext_chain'` (the `LEN` arm's continuation, `DxLenextStep`) hold under
`DxOpen`: gap G50 and one narrowed statement obligation.
* LENEXT (`dx_lenext_body`), DISTEXT (`dx_distext_body`): proved modulo G50.
* DIST (`dx_dist_body` + `dx_distSub_of_link` + `dx_link_holds`): root loop, the second-level
  `if` (`last = here;` the sub-table loop via the third agent's generic `tl_vc_sub_loop` on
  `distcode`, `DROPBITS(last.bits)`, `back += last.bits`), `DROPBITS(here.bits)`, `back +=
  here.bits`, the "invalid distance code" arm, the final stores and the DISTEXT clause: proved.
* MATCH (`dx_match_body`, `dx_mid_of_split`, `dx_src_of_win`): `left == 0` exit, `copy = out - left`,
  the source guard and output branch (`from = put - offset`, readable prefix of this call),
  `if (copy > left) copy = left`, `if (length == 0) mode = LEN; break` with the outer measure and
  the window branch of item 162 (`dx_win_holds`: "too far back" arm with `sane = 1`, `from`
  inside `window[0, whave)`, the `length` clamp) are proved; open: `DxMatchLoopVC` (items
  164..166: `left -= copy; state->length -= copy;` and the byte loop; `IfCore`'s output-buffer
  clause only holds again after the loop, so these three are one obligation).

## G50 = the third agent's G42 (`InflateMainLenInvLow`, `doff + count ≤ 1732`)
The clause wanted in `InflateStateInv` (mode-indexed part, `16199 ≤ mode ∧ mode ≤ 16205`), replacing
`(∃ dcount, CodeTableValid tags m dcode distbits dcount true)` by
```
(∃ dcount, CodeTableValid tags m dcode distbits dcount true ∧
  ∀ doff : Nat, dcode = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + dcount ≤ 1732)
```
`DxG50` (InflateMainDxFr) is the consequence used here.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain

variable {ctx : IfCtx} {strict : Bool}

/-- The open inputs of the four arms (gap G50 and one narrowed statement obligation). -/
structure DxOpen (ctx : IfCtx) (strict : Bool) : Prop where
  g50 : DxG50 ctx
  loop : DxMatchLoopVC ctx strict

theorem dx_bodyD (h : DxOpen ctx strict) : DxBody ctx strict 16202 16203 dxDistItems :=
  dx_dist_body h.g50 (dx_distSub_of_link dx_link_holds)
theorem dx_bodyM (h : DxOpen ctx strict) : DxMatchBody ctx strict dxMatchItems :=
  dx_match_body h.g50 (dx_mid_of_split (dx_src_of_win (dx_win_holds h.g50)) h.loop)

theorem dxa_lenext' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 144) 16201 :=
  dxa_lenext (dx_lenext_body h.g50) (dx_bodyD h) (dx_distext_body h.g50) (dx_bodyM h)

theorem dxa_dist' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 148) 16202 :=
  dxa_dist (dx_bodyD h) (dx_distext_body h.g50) (dx_bodyM h)

theorem dxa_distext' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 157) 16203 :=
  dxa_distext (dx_distext_body h.g50) (dx_bodyM h)

theorem dxa_match' (h : DxOpen ctx strict) : IfArmOK ctx strict (ifSwitchList.drop 160) 16204 :=
  dxa_match (dx_bodyM h)

/-- The `LEN` arm's fall-through target (from `case LENEXT:` on). -/
theorem dx_lenext_chain' (h : DxOpen ctx strict) :
    ∃ restLenext : List AnnStmt,
      AnnStmt.eraseList restLenext = ifSwitchList.drop 143 ∧
      (∀ lbl, AnnStmt.annHasLabelList lbl restLenext = false) ∧
      ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
        DxLenextStep ctx strict (ctx.contracts strict) n kp restLenext :=
  dx_lenext_chain (dx_lenext_body h.g50) (dx_bodyD h) (dx_distext_body h.g50) (dx_bodyM h)

end Zlib.Proof.InflateMain.Dx
