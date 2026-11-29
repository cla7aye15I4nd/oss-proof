import Zlib.Proof.InflateMainHeadEval
import Zlib.Proof.InflateMainHeadInv
import Zlib.Proof.InflateMainHeadCrc

/-!
# `Zlib.Proof.InflateMainHeadCase` — `case HEAD:` of `inflate()` (current top of the header work)

## Hand-off (round 2)
Files (each compiles, 0 sorry / 0 warnings):
* `InflateMainHeadBase`: annotated HEAD body + `rfl` bridge `ifSwitchList_head`; `IfLoopInvL` =
  shared `IfLoopInv` body (`IfLoopBody`) + extra-clause record `IfHdrX` (one field per gap:
  `ret0` G9, `headEq` G12a, `headOk` G12b (`IfHeadOk`, required only in non-terminal modes),
  `extraB` G12c (`IfExtraBound`), `headIn` G13); `IfLoopInvL.mk'`, `.toLoopInv`, `HeadEntry`.
* `InflateMainHead` (wrap==0, `NEEDBITS(16)`), `InflateMainHeadRest` (BAD exit `hdr_bad_brk`),
  `InflateMainHeadZlib` (`vc_if_bad`, zlib checks, final break), `InflateMainHeadEval` (pure
  condition evaluations), `InflateMainHeadInv` (`ifInvStep_holds`, G11).
* `InflateMainHeadDone`: header-block writes (`IfCore.step_head_mut`, `IfHeadOk.step_cell`,
  `InflateStateInv.step_head`, `IfMsgOk.step_head`), `headDoneVC_holds` (both arms of
  `if (state->head != Z_NULL) state->head->done = -1;`).
* `InflateMainHeadSet`: `IfHdrContracts` (contract-env entries for `adler32` / `crc32`), `SetFr`
  frame, `vc_adler_init` (`strm->adler = state->check = adler32(0, NULL, 0)`), `vc_st_set_e`
  (state store of a pure expression), `headSetVC_holds` (items 10..14).
* `InflateMainHeadCrc`: `hbuf` stores (`vc_hbuf_store`, `vc_hbuf_stores`, `HbufInit`),
  `vc_crc_hbuf` (`state->check = crc32(state->check, hbuf, n)`), `vc_crc_list` (CRC2 / CRC4 body
  for any `n ≤ 4`), `vc_crc2` (the annotated `CRC2` do-while).
* `InflateMainHeadGzip`: `vc_crc_init` (`state->check = crc32(0L, Z_NULL, 0)`).

Main theorem: `vc_head_case_gz` below. Remaining hypothesis for HEAD: `HeadGzipVC` (the gzip
arm). All its statements are proved as lemmas (`wbits` fix-up: copy item 10 of
`headSetVC_holds` with literal 15; `vc_crc_init`; `vc_crc2`; `vc_initbits`; `vc_set_mode` FLAGS);
still to write: the `(wrap & 2) && hold == 0x8b1f` condition walk (use the `simp only
[vcExprR_*_mk …]` + `repeat' (first | exact hblock | exact hnorm | …)` recipe of
`InflateMainHeadEval`, with the block lemma tried before `apply And.intro`) and the break
(`head_final_brk` with `HeadSetPost` mode `16181`, `L = 15`, `rv3 = rv2`).
Not started: FLAGS … LENGTH.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof

/-- `case HEAD:` with every proved piece plugged in; open: `hgz`, `hset`. -/
theorem vc_head_case_full {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hgz : HeadGzipVC ctx strict contracts) (hdone : HeadDoneVC ctx strict contracts)
    (hset : HeadSetVC ctx strict contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) :=
  vc_head_case_main (ifInvStep_holds ctx) hgz hdone hset hrest he hn hK

/-- `case HEAD:` with the `head != NULL` arm, items 10..14 and the `adler32` call proved; the
only remaining input is the gzip-magic arm `hgz`. -/
theorem vc_head_case_gz {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hctr : IfHdrContracts ctx contracts) (hgz : HeadGzipVC ctx strict contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) :=
  vc_head_case_full hgz (headDoneVC_holds ctx strict contracts) (headSetVC_holds hctr) hrest he hn hK

end Zlib.Proof.InflateMain
