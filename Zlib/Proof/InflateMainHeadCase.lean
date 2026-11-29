import Zlib.Proof.InflateMainHeadEval
import Zlib.Proof.InflateMainHeadInv
import Zlib.Proof.InflateMainHeadCrc

/-!
# `Zlib.Proof.InflateMainHeadCase` — `case HEAD:` of `inflate()` (current top of the header work)

## Hand-off (round 5)
Switch arms: `InflateMainHeadAll` gives one `IfArmOK ctx strict (ifSwitchList.drop (i+1)) v` per
header/trailer mode (`hda_head`, `hda_flags`, `hda_time`, `hda_os`, `hda_exlen`, `hda_extra`,
`hda_name`, `hda_comment`, `hda_hcrc`, `hda_dictid`, `hda_dict`, `hda_check`, `hda_length`), with the
contract environment `ctx.contracts strict` and the uniform hypotheses
`hTI : HdTotalsInv ctx` (G28), `hbud`, `hcrc : HdCrcC ctx strict` (G29: the shared `crc32` entry
uses the definition's parameter types, the call site the prototype's). Fall-through arms carry
the whole chain to the next `break` (FLAGS … HCRC; DICTID → DICT → TYPE via `if_step_type_ctx`;
CHECK → LENGTH → DONE via `ifa_case_doneG`); NAME / COMMENT carry `hdStrInv` / `hdStrMeas` in
their own `ann`. `IfCaseK` (Base) now owes `IfLeavePostG` at `inf_leave` and carries `tot`.
Remaining hypotheses: `hda_dict` / `hda_dictid`: `HdDictPost ctx` (G30, `IfCallPostG ctx 2` at the
`Z_NEED_DICT` return) and `HdPtrs0 ctx` (G31); `hda_check`: `HdChkMidVC` (G17: the statements
`out -= left … BAD-check` between `NEEDBITS(32)` and `INITBITS()`).
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof

/-- `case HEAD:` with every proved piece plugged in; open: `hgz`, `hset`. -/
theorem vc_head_case_full {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hTI : HdTotalsInv ctx) (hgz : HeadGzipVC ctx strict contracts) (hdone : HeadDoneVC ctx strict contracts)
    (hset : HeadSetVC ctx strict contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) :=
  vc_head_case_main hTI (ifInvStep_holds ctx) hgz hdone hset hrest he hn hK

/-- `case HEAD:` with the `head != NULL` arm, items 10..14 and the `adler32` call proved; the
only remaining input is the gzip-magic arm `hgz`. -/
theorem vc_head_case_gz {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hTI : HdTotalsInv ctx) (hctr : IfHdrContracts ctx contracts) (hgz : HeadGzipVC ctx strict contracts)
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (he : HeadEntry ctx rv sf sv s) (hn : n = ifMeas ctx s) (hK : IfCaseK ctx n k) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (ifHeadTail ctx strict ++ rest) :=
  vc_head_case_full hTI hgz (headDoneVC_holds ctx strict contracts) (headSetVC_holds hctr) hrest he hn hK

end Zlib.Proof.InflateMain
