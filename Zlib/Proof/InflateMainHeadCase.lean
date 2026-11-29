import Zlib.Proof.InflateMainHeadEval
import Zlib.Proof.InflateMainHeadInv
import Zlib.Proof.InflateMainHeadCrc

/-!
# `Zlib.Proof.InflateMainHeadCase` — `case HEAD:` of `inflate()` (current top of the header work)

## Hand-off (round 4)
Loop invariant: `IfLoopInvL` is `abbrev` for the shared `IfLoopInvS` (`InflateMainTerm`);
`IfHeadOk` (Base) = `InflateHeaderReady` at the current memory + the relaxed `IfHead.headFix`
(`HdrFix`); `IfLoopInvL.mk'` builds `IfHead` (incl. `entry` by auto-param, `lf` explicit).
`HdrState` / `HeadEntry` carry `ws : sf.wsize.toNat = ctx.wsize0` (from `IfHead.lf`).

Case theorems (all compile, 0 sorry / 0 axiom / 0 warnings; inputs: `IfHdrContracts` and, for
every case that breaks to the loop head, `hTI : HdTotalsInv ctx` (G28)):
* fully proved: HEAD `vc_head_case_all` (GzipArm), FLAGS `vc_flags_case`, TIME, OS, EXLEN
  `vc_exlen_case_full` (ExlenNull), HCRC `vc_hcrc_case`, DICTID `vc_dictid_case`, LENGTH
  `vc_length_case`, NAME `vc_name_case_full` / COMMENT `vc_comment_case_full` (NameStore; the
  byte loop is annotated `hdStrInv` / `hdStrMeas`, which the switch annotation must use).
* EXTRA `vc_extra_case_full` (ExtraMem): needs `IfMemcpyContract`, `hbud`, and the entry fact
  `hlen` (`length ≤ extra_len`).
* DICT `vc_dict_case_ret` (DictRet): `RESTORE()`, `total_in +=`, `return 2` proved against
  `IfRetK`; open: `htot` (total_in readable after RESTORE) and `hpost` (`IfCallPost ctx 2` from
  `HdDictRetPre`, i.e. `FrozenInflatePostL` for `Z_NEED_DICT`).
* CHECK: not started (G17: `IfCore.left_le` is broken by `out -= left` until `out = left`).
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
