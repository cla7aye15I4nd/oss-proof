import Logic.Auto
import Curl.Code.All.Src__tool_stderr

/-!
# `curl/src/tool_stderr.c` on the Iris-based logic (`Curl.IrisProof.ToolStderr`)

Verifies `void tool_init_stderr(void)` from `Curl.Code.All.Src__tool_stderr.tu` on `Logic.Auto`.
-/

namespace Curl.IrisProof.ToolStderr

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Curl.Code.All.Src__tool_stderr

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- `FILE *` type (`struct _IO_FILE *`) as used in `src/tool_stderr.c`. -/
abbrev filePtrTy : CTy := .ptr (.structTy "_IO_FILE")

/-- Owned, initialized `stderr` and `tool_stderr` globals established by `tool_init_stderr`. -/
def stdErrReady (tags : TypeEnv) : IProp GF :=
  iprop(∃ fp : AbsVal, ⌜Interface.PureEval.evalCast filePtrTy fp = some fp⌝ ∗
    lift (c99GlobalPointsTo tags ⟨none, "stderr"⟩ filePtrTy (some fp)) ∗
    lift (c99GlobalPointsTo tags ⟨none, "tool_stderr"⟩ filePtrTy (some fp)))

/-- Specification of `void tool_init_stderr(void)`. -/
def toolInitStderrSpec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(⌜args = []⌝ ∗
    ∃ fp : AbsVal, ⌜Interface.PureEval.evalCast filePtrTy fp = some fp⌝ ∗
      lift (c99GlobalPointsTo tags ⟨none, "stderr"⟩ filePtrTy (some fp)) ∗
      lift (c99GlobalPointsTo tags ⟨none, "tool_stderr"⟩ filePtrTy none))
  post _ rv := iprop(⌜rv = .void⌝ ∗ stdErrReady tags)

/-- `src/tool_stderr.c:tool_init_stderr(void)`. -/
theorem tool_init_stderr_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (toolInitStderrSpec prog.tags) := by
  wp_start
  iintro ⟨%hargs, %fp, %hfp, Hstd, Htool⟩
  subst hargs
  wp_run
  isplitr; · ipureintro; rfl
  unfold stdErrReady; iexists fp; wp_post

end

end Curl.IrisProof.ToolStderr
