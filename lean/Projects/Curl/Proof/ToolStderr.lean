import Logic.Interface
import Curl.Code.ToolStderr

/-!
# Opaque-Barrier Proof of `curl/src/tool_stderr.c:tool_init_stderr` (`Curl.Proof.ToolStderr`)

Verifies the real upstream `curl` CLI stderr initializer `void tool_init_stderr(void)`
(`Curl.Code.ToolStderr.tu`, mechanically translated by `c2lean --core`) strictly across
the opaque program-logic barrier:
- NEVER imports `Semantics` or `Logic.Soundness`.
- Uses `L.fnValid_of_wp_void` (implicit C99 §6.9.1p12 fall-off-the-end `void` return),
  `L.wp_load_global`, `L.wp_setLocal`, and `L.wp_store_global`.
- Directly discharged inside `Curl.Proof.ToolMain` from entry `L.InitialGlobals` via
  `L.initialGlobals_split` and `L.globalPointsTo_ptr_cast`.
-/

namespace Curl.Proof.ToolStderr

open Core Logic.Interface Curl.Code.ToolStderr

/-- `FILE *` type (`struct _IO_FILE *`) as used in `src/tool_stderr.c`. -/
def filePtrTy : CTy := .ptr (.structTy "_IO_FILE")

/-- Internal (0 TCB) summary for `void tool_init_stderr(void)` over global `stderr` and `tool_stderr`. -/
def toolInitStderrGlobalSummary (L : CProgramLogic) (tags : TypeEnv) : FnSummary L.Heap where
  paramTys := []
  retTy := .void
  variadic := false
  pre args h :=
    letI : SepAlg L.Heap := L.sepAlg
    args = [] ∧
    ∃ fp : AbsVal, PureEval.evalCast filePtrTy fp = some fp ∧
      (L.GlobalPointsTo tags ⟨none, "stderr"⟩ filePtrTy (some fp) ∗
       L.GlobalPointsTo tags ⟨none, "tool_stderr"⟩ filePtrTy none) h
  post _args rv h :=
    letI : SepAlg L.Heap := L.sepAlg
    rv = .void ∧
    ∃ fp : AbsVal, PureEval.evalCast filePtrTy fp = some fp ∧
      (L.GlobalPointsTo tags ⟨none, "stderr"⟩ filePtrTy (some fp) ∗
       L.GlobalPointsTo tags ⟨none, "tool_stderr"⟩ filePtrTy (some fp)) h

/-- Full opaque-barrier verification of real upstream `src/tool_stderr.c:tool_init_stderr(void)`. -/
theorem tool_init_stderr_valid (L : CProgramLogic) (prog : Program)
    (hFind : prog.findFn? (Curl.Code.ToolStderr.tu.fns[0]!).sym = some (Curl.Code.ToolStderr.tu.fns[0]!)) :
    L.FnValid prog (Curl.Code.ToolStderr.tu.fns[0]!).sym (toolInitStderrGlobalSummary L prog.tags) := by
  letI : SepAlg L.Heap := L.sepAlg
  let fn := Curl.Code.ToolStderr.tu.fns[0]!
  apply L.fnValid_of_wp_void prog fn (toolInitStderrGlobalSummary L prog.tags) hFind rfl rfl rfl rfl rfl
  intro args _ _
  dsimp only
  intro h hpre
  rcases hpre with ⟨rfl, fp, hfpCast, hGlobs⟩
  let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip ([] : List AbsVal)).lookup name)
  let R : AbsVal → IProp L.Heap := (toolInitStderrGlobalSummary L prog.tags).post []
  have hfpNotF32 : ∀ bits, fp ≠ .flt .f32 bits := by
    intro bits heq; subst heq; cases hfpCast
  -- 1. `__t0 = *(FILE **)&stderr;`
  apply L.wp_seq prog fn
  apply L.wp_load_global prog fn "__t0" ⟨none, "stderr"⟩ filePtrTy filePtrTy fp fp _ R initEnv
    hfpCast
  refine ⟨IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) h hGlobs, ?_⟩
  let env1 := initEnv.update "__t0" fp
  -- 2. `__t1 = __t0;`
  apply L.wp_seq prog fn
  apply L.wp_setLocal prog fn "__t1" (.var "__t0" filePtrTy) fp fp _ R env1
    (by simp [PureEval.evalExpr, env1, AbsEnv.update])
    hfpCast
  let env2 := env1.update "__t1" fp
  -- 3. `*(FILE **)&tool_stderr = __t1;`
  have hSwap := IProp.sep_comm
    (L.GlobalPointsTo prog.tags ⟨none, "stderr"⟩ filePtrTy (some fp))
    (L.GlobalPointsTo prog.tags ⟨none, "tool_stderr"⟩ filePtrTy none) h hGlobs
  apply L.wp_store_global prog fn ⟨none, "tool_stderr"⟩ filePtrTy filePtrTy
    (.var "__t1" filePtrTy) none fp fp (fun _ => R .void) R env2
    (by simp [PureEval.evalExpr, env2, AbsEnv.update])
    hfpCast hfpNotF32 rfl
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hSwap
  intro hk hkH hp hc hNewTool
  refine ⟨rfl, fp, hfpCast, ?_⟩
  exact ⟨hk, hp, hc, rfl, hkH, hNewTool⟩

end Curl.Proof.ToolStderr
