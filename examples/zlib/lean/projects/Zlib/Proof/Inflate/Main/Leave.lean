import Zlib.Proof.Inflate.Main.Macros

/-!
# `Zlib.Proof.InflateMainLeave` — AST Bridges and the `inf_leave:` Obligation for `inflate()`

This slice provides
* the raw-AST views of `inflate()` (`inflateFnStmts`, `ifForStmt`, `ifSwitchList`, the
  `inf_leave:` tail) with `rfl` bridges, and the `LOAD()` / `RESTORE()` statements as the
  annotated forms consumed by `vc_load` / `vc_restore`;
* the annotated epilogue `ifLeaveAnn` (erases to the raw tail after the label);
* `IfLeaveObligation`: the epilogue statement "from `IfLeavePost` the function returns with
  `FrozenInflatePostL`", left as an explicit named proposition for the next slice.

Hand-off (epilogue proof plan, statements `[24..34]`):
1. `RESTORE()` — `vc_restore` (needs `put`/`next` pointer-shaped: from `IfOutBuf`/`IfInBuf` and
   `InflatePre`'s `next_out ≠ NULL` check at `[15]`).
2. `[25]` `if (state->wsize || (out != strm->avail_out && mode < BAD && (mode < CHECK || flush != 4)))`
   `if (updatewindow(strm, strm->next_out, out - strm->avail_out)) { mode = MEM; return -4; }`
   — `UpdatewindowPre` from `InflateStateInv` (loop-carried), `wbits ≥ 8` (`InflateStateInv`
   clause for modes 16181..16208 / existing window), `end - copy = next_out₀ + (out₀ - out)`
   readable (`IfOutBuf` prefix), `eb ∉ owned`, `eb ≠ sb` (`IfCtx.out_foreign`).  The MEM return
   must still satisfy `FrozenInflatePostL` (window may now be allocated: `iw'` from
   `FrozenUpdatewindowPost`).
3. `[26..30]` `in -= avail_in; out -= avail_out; total_in += in; total_out += out;
   state->total += out;` — `vc_strm_set` for `uLong` fields (`total_in` 16, `total_out` 40 are in
   `[0,56)`), `vc_st_set` for `total` (48).
4. `[31]` `UPDATE_CHECK` — `crc32` / `adler32` Wave-1 specs on `next_out - out` (readable prefix);
   writes `strm->adler` (offset 96, in `[88,112)`: `vc_strm_set` second range).
5. `[32]` `data_type` (offset 88, `[88,112)`), `[33]` `Z_BUF_ERROR` adjustment (uses `IfRetOk`),
   `[34]` `return ret;`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (annotateInfbackListAux erase_annotateInfbackList)

set_option maxRecDepth 200000

def inflateFnStmts : List CStmt :=
  match inflateTU_fn_inflate.body with
  | .block ss => ss
  | _ => []

theorem inflateBody_eq : inflateTU_fn_inflate.body = .block inflateFnStmts := rfl

def ifForStmt : CStmt := inflateFnStmts[22]!

def ifSwitchList : List CStmt :=
  match ifForStmt with
  | .forStmt _ _ _ (.switchStmt _ (.block ss)) => ss
  | _ => []

theorem ifForStmt_eq :
    ifForStmt = .forStmt none none none
      (.switchStmt (.arrow (.var "state") "mode") (.block ifSwitchList)) := rfl

theorem ifSwitchList_length : ifSwitchList.length = 192 := rfl

/-- Raw statements from the `inf_leave:` label on. -/
def ifLeaveRaw : List CStmt := inflateFnStmts.drop 23

/-- Raw statements after the label (`RESTORE()` … `return ret;`). -/
def ifLeaveNoLblRaw : List CStmt := inflateFnStmts.drop 24

theorem ifLeaveRaw_eq : ifLeaveRaw = .labelStmt "inf_leave" .nop :: ifLeaveNoLblRaw := rfl

theorem ifLeaveNoLblRaw_length : ifLeaveNoLblRaw.length = 11 := rfl

/-- `LOAD()` at `[18]` is the statement `vc_load` handles. -/
theorem ifLoad_eq : ∃ sfx lb raw, inflateFnStmts[18]! =
    (AnnStmt.doWhileLoop
        (.block [
          .expr (.assign .eq (.var "put") (.arrow (.var "strm") "next_out")),
          .expr (.assign .eq (.var "left") (.arrow (.var "strm") "avail_out")),
          .expr (.assign .eq (.var "next") (.arrow (.var "strm") "next_in")),
          .expr (.assign .eq (.var "have") (.arrow (.var "strm") "avail_in")),
          .expr (.assign .eq (.var "hold") (.arrow (.var "state") "hold")),
          .expr (.assign .eq (.var "bits") (.arrow (.var "state") "bits")) ])
        (.lit 0 .i32 sfx lb raw)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)).erase :=
  ⟨_, _, _, rfl⟩

/-- `RESTORE()` at `[24]` is the statement `vc_restore` handles. -/
theorem ifRestore_eq : ∃ sfx lb raw, inflateFnStmts[24]! =
    (AnnStmt.doWhileLoop
        (.block [
          .expr (.assign .eq (.arrow (.var "strm") "next_out") (.var "put")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.var "left")),
          .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
          .expr (.assign .eq (.arrow (.var "state") "hold") (.var "hold")),
          .expr (.assign .eq (.arrow (.var "state") "bits") (.var "bits")) ])
        (.lit 0 .i32 sfx lb raw)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)).erase :=
  ⟨_, _, _, rfl⟩

/-- Annotation config: stack cells `hbuf`, `last`, `here`; no loop/join annotations needed in
the epilogue. -/
def ifAnnCfg0 : AnnConfig :=
  { stkVars := ["hbuf", "last", "here"], loops := fun _ => none, joins := fun _ => none }

def ifLeaveAnn : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 ifLeaveNoLblRaw).1

theorem erase_ifLeaveAnn : AnnStmt.eraseList ifLeaveAnn = ifLeaveNoLblRaw :=
  erase_annotateInfbackList ifAnnCfg0 0 0 ifLeaveNoLblRaw

/-- Post of the call that the epilogue must establish (args fixed by the context). -/
def IfCallPost (ctx : IfCtx) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflatePostL ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mIn ctx.osIn
    [ctx.strm, .int .i32 ctx.flush] rv m' os'

/-- **Open obligation (next slice).**  From `IfLeavePost` the epilogue returns with
`FrozenInflatePostL` (modulo dropping the three stack cells, which the `vcFn` frame does:
`onReturn` is taken *before* `dropBlks`, so the caller of this obligation must instantiate
`R` with the post composed with `dropBlks [hbuf, last, here]`, cf. `hpost_drop`). -/
def IfLeaveObligation (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv)
    (R : Val → Mem → OSState → Prop) : Prop :=
  ∀ s, IfLeavePost ctx s →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { normal := fun _ => False, onBreak := fun _ => False, onContinue := fun _ => False,
        onReturn := R, onGoto := fun _ _ => False } s ifLeaveAnn

end Zlib.Proof.InflateMain
