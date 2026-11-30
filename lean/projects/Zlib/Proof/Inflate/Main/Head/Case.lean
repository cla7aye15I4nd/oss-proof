import Zlib.Proof.Inflate.Main.Head.Eval
import Zlib.Proof.Inflate.Main.Head.Inv
import Zlib.Proof.Inflate.Main.Head.Crc

/-!
# `Zlib.Proof.InflateMainHeadCase` — `case HEAD:` of `inflate()` (current top of the header work)

## Hand-off (round 6)
Switch arms: `InflateMainHeadAll` gives one `IfArmOK ctx strict (ifSwitchList.drop (i+1)) v` per
header/trailer mode (`hda_head`, `hda_flags`, `hda_time`, `hda_os`, `hda_exlen`, `hda_extra`,
`hda_name`, `hda_comment`, `hda_hcrc`, `hda_dictid`, `hda_dict`, `hda_check`, `hda_length`), with the
contract environment `ctx.contracts strict` (`crc32` via `IfCtx.specs_crc32`) and the uniform
hypothesis `hbud` (G28's totals are carried in `IfHeadOk`, from `IfHead.lf` at entry). CHECK is fully proved (`HdChkMidVC` via
`hd_chkMid_holds` + `hd_chkUpd_holds`, CheckUpd); G31 comes from `IfCtx.hnin_shape` / `hnout_shape`.
Remaining: `hda_dict` / `hda_dictid` take `HdDictGap ctx` (DictPost: the `IfMsgStr`, accumulator
and unchanged-output-block inputs of `ifp_post_of` at the `Z_NEED_DICT` return, which the loop
invariant does not carry; every other input of the post is derived in `hd_dict_post`).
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
