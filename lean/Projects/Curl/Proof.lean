import Logic.Interface
import Curl.Code
import Curl.Math
import Curl.Proof.ToolMain
import Curl.Proof.CurlxTimediff
import Curl.Proof.ToolStderr

/-!
# Opaque-Barrier Proofs for `Curl` (`Curl.Proof`)

Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
Verifies real upstream `curl` + `libcurl` Profile 0 units linked in `Curl.Code.tus`:
- `src/tool_main.c`: `main_checkfds` + `main(int argc, char **argv)` DSL contract
- `lib/curlx/timediff.c`: `curlx_mstotv` + `curlx_tvtoms` (with pure-math model `Curl.Math.Timediff`)
- `src/tool_stderr.c`: `tool_init_stderr` (discharged directly into `main` from `L.InitialGlobals`)

To keep modular verification genuinely non-vacuous before all 132 `curl` units are linked,
`curl_all_contracts_abstract` quantifies over any open-world continuation `extraTUs`
supplying the remaining 4 internal callees (`errorf`, `globalconf_init`, `operate`,
`globalconf_free`), and `curl_stub_deps_valid` witnesses that `ToolMainInternalDeps` is
inhabited for a concrete linked continuation `[stubExtraTU]`.
-/

namespace Curl.Proof

open Core Logic.Interface Logic.Interface.VCGen Logic.Interface.Libc Curl.Code
open Curl.Proof.ToolMain Curl.Proof.CurlxTimediff Curl.Proof.ToolStderr

/-- Linked `lib/curlx/timediff.c:curlx_mstotv` summary theorem in `Curl.Code.tus`. -/
theorem curl_mstotv_valid (L : CProgramLogic) :
    let prog := (linkTUs tus).1
    L.FnValid prog (Curl.Code.CurlxTimediff.tu.fns[0]!).sym (mstotvSummary L prog.tags) :=
  curlx_mstotv_valid L (linkTUs tus).1 rfl rfl rfl

/-- Linked `lib/curlx/timediff.c:curlx_tvtoms` summary theorem in `Curl.Code.tus`. -/
theorem curl_tvtoms_valid (L : CProgramLogic) :
    let prog := (linkTUs tus).1
    L.FnValid prog (Curl.Code.CurlxTimediff.tu.fns[1]!).sym (tvtomsSummary L prog.tags) :=
  curlx_tvtoms_valid L (linkTUs tus).1 rfl rfl rfl

/-- Linked `src/tool_stderr.c:tool_init_stderr` summary theorem in `Curl.Code.tus`. -/
theorem curl_tool_init_stderr_valid (L : CProgramLogic) :
    let prog := (linkTUs tus).1
    L.FnValid prog (Curl.Code.ToolStderr.tu.fns[0]!).sym (toolInitStderrGlobalSummary L prog.tags) :=
  tool_init_stderr_valid L (linkTUs tus).1 rfl

private theorem findFn?_append_left (base extra : List TranslationUnit) (sym : SymRef) (fn : FnDef)
    (h : (linkTUs base).1.findFn? sym = some fn) :
    (linkTUs (base ++ extra)).1.findFn? sym = some fn := by
  simp only [linkTUs, Program.findFn?, List.flatMap_append] at h ⊢
  rw [List.find?_append, h]
  rfl

private theorem findFn?_append_none (base extra : List TranslationUnit) (sym : SymRef)
    (h1 : (linkTUs base).1.findFn? sym = none)
    (h2 : (linkTUs extra).1.findFn? sym = none) :
    (linkTUs (base ++ extra)).1.findFn? sym = none := by
  simp only [linkTUs, Program.findFn?, List.flatMap_append] at h1 h2 ⊢
  rw [List.find?_append, h1, h2]
  rfl

private theorem collectProgStrs_append_left (base extra : List TranslationUnit) (bs : List UInt8)
    (h : bs ∈ Core.collectProgStrs (linkTUs base).1) :
    bs ∈ Core.collectProgStrs (linkTUs (base ++ extra)).1 := by
  simp only [linkTUs, Core.collectProgStrs, List.flatMap_append] at h ⊢
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_append_left _ (List.mem_append_left _ h1)
  · exact List.mem_append_right _ (List.mem_append_left _ h2)

private theorem flatMap_contracts_empty (extra : List TranslationUnit)
    (h : extra.all (fun t => t.contracts.isEmpty) = true) :
    extra.flatMap (·.contracts) = [] := by
  induction extra with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [h.1, ih h.2]

private theorem any_sym_false_of_all_ne {gs : List GlobalDef} {sym : SymRef}
    (h : gs.all (fun g => g.sym != sym) = true) :
    gs.any (fun g => g.sym == sym) = false := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hneq : (g.sym == sym) = false := by
      have h1 := h.1
      cases hb : (g.sym == sym)
      · rfl
      · simp [bne, hb] at h1
    simp [hneq, ih h.2]

private theorem any_flatMap_globals_false (extra : List TranslationUnit) (sym : SymRef)
    (h : extra.all (fun t => t.globals.all (fun g => g.sym != sym)) = true) :
    (extra.flatMap (·.globals)).any (fun g => g.sym == sym) = false := by
  induction extra with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.flatMap_cons, List.any_append, Bool.or_eq_false_iff]
    exact ⟨any_sym_false_of_all_ne h.1, ih h.2⟩

/-- Modular open-world verification of `Curl.Code.tus ++ extraTUs`:
discharges `main_checkfds` and `tool_init_stderr` unconditionally and parameterizes
only over `extraTUs` supplying the remaining 4 internal callees (`errorf`, `globalconf_init`,
`operate`, `globalconf_free`). -/
theorem curl_all_contracts_abstract (L : CProgramLogic) (extraTUs : List TranslationUnit)
    (hNoContracts : extraTUs.all (fun t => t.contracts.isEmpty) = true)
    (hExtFcntl : (linkTUs extraTUs).1.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : (linkTUs extraTUs).1.findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : (linkTUs extraTUs).1.findFn? ⟨none, "signal"⟩ = none)
    (hNoStderr : extraTUs.all (fun t => t.globals.all (fun g => g.sym != ⟨none, "stderr"⟩)) = true)
    (hFcntl : L.ExtValid "fcntl" (fcntlGetfdSummary L))
    (hOpen : L.ExtValid "open" (openRoCStrSummary L))
    (hSignal : L.ExtValid "signal" (signalIgnSummary L))
    (deps : ToolMainInternalDeps L (linkTUs (tus ++ extraTUs)).1) :
    AllContractsHold L (tus ++ extraTUs) := by
  intro c hc
  simp only [List.flatMap_append, flatMap_contracts_empty extraTUs hNoContracts,
    List.append_nil, tus, Curl.Code.ToolMain.tu, Curl.Code.CurlxTimediff.tu,
    Curl.Code.ToolStderr.tu, List.flatMap_cons, List.flatMap_nil, List.mem_singleton] at hc
  subst hc
  have hStderrGlob :
      ∃ g ∈ Core.allInitGlobals (linkTUs (tus ++ extraTUs)).1,
        g.sym = ⟨none, "stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false ∧ g.initBytes? = none ∧ g.init? = none := by
    refine ⟨{ sym := ⟨none, "stderr"⟩, ty := ToolStderr.filePtrTy, isConst := false }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨by decide, ?_⟩
    simp only [linkTUs, List.flatMap_append, List.any_append,
      any_flatMap_globals_false extraTUs ⟨none, "stderr"⟩ hNoStderr, Bool.or_false]
    decide
  have hToolStderrGlob :
      ∃ g ∈ Core.allInitGlobals (linkTUs (tus ++ extraTUs)).1,
        g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false := by
    refine ⟨{ sym := ⟨none, "tool_stderr"⟩, ty := ToolStderr.filePtrTy, isConst := false }, ?_, rfl, rfl, rfl⟩
    apply List.mem_append_left
    simp only [linkTUs, List.flatMap_append]
    apply List.mem_append_left
    decide
  exact tool_main_contract_valid L (linkTUs (tus ++ extraTUs)).1
    (findFn?_append_left tus extraTUs _ _ rfl)
    (findFn?_append_left tus extraTUs _ _ rfl)
    (findFn?_append_left tus extraTUs _ _ rfl)
    hStderrGlob hToolStderrGlob
    (collectProgStrs_append_left tus extraTUs _ (by decide))
    (collectProgStrs_append_left tus extraTUs _ (by decide))
    (findFn?_append_none tus extraTUs _ rfl hExtFcntl)
    (findFn?_append_none tus extraTUs _ rfl hExtOpen)
    (findFn?_append_none tus extraTUs _ rfl hExtSignal)
    hFcntl hOpen hSignal deps

/-- Minimal concrete stub translation unit supplying the 4 not-yet-linked `curl` internal
callees (`errorf`, `globalconf_init`, `operate`, `globalconf_free`) solely to witness
non-vacuity of `ToolMainInternalDeps` and `Curl.Final.safety`. -/
def stubExtraTU : TranslationUnit where
  tuId := "curl_stub_deps.c"
  cFile := "curl_stub_deps.c"
  fns :=
    [ { sym := ⟨none, "errorf"⟩
        retTy := .void
        params := [("fmt", .ptr (.const_ (.int .i8)))]
        variadic := true
        locals := []
        body := .skip }
    , { sym := ⟨none, "globalconf_init"⟩
        retTy := .int .i32
        params := []
        variadic := false
        locals := []
        body := .returnStmt (some (.intLit .i32 0)) }
    , { sym := ⟨none, "operate"⟩
        retTy := .int .i32
        params := [("argc", .int .i32), ("argv", .ptr (.ptr (.int .i8)))]
        variadic := false
        locals := []
        body := .returnStmt (some (.intLit .i32 0)) }
    , { sym := ⟨none, "globalconf_free"⟩
        retTy := .void
        params := []
        variadic := false
        locals := []
        body := .skip } ]

/-- Non-vacuity witness for `ToolMainInternalDeps`: under ANY `L : CProgramLogic`,
the linked program `tus ++ [stubExtraTU]` inhabits `ToolMainInternalDeps`. -/
def curl_stub_deps_valid (L : CProgramLogic) :
    ToolMainInternalDeps L (linkTUs (tus ++ [stubExtraTU])).1 :=
  letI : SepAlg L.Heap := L.sepAlg
  let prog := (linkTUs (tus ++ [stubExtraTU])).1
  { GlobalReady := fun _ => True
    hErrorf := by
      apply L.fnValid_of_wp_void prog (stubExtraTU.fns[0]!) (errorfSummary L prog.tags)
        rfl rfl rfl rfl rfl rfl
      intro args _ _
      dsimp only
      intro h _
      exact L.wp_skip prog _ _ _ _ h rfl
    hGlobalInit := by
      apply L.fnValid_of_wp prog (stubExtraTU.fns[1]!) (globalconfInitSummary L prog.tags (fun _ => True))
        rfl rfl rfl rfl rfl
      intro args _ _
      dsimp only
      intro h ⟨_, h62s⟩
      apply L.wp_return_expr prog _ (.intLit .i32 0) (.int .i32 0) (.int .i32 0)
      · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega)]
      · exact evalCast_i32_of_bounds (by omega) (by omega)
      · refine ⟨0, rfl, by decide, by decide, ?_⟩
        exact IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) h h62s
    hOperate := by
      apply L.fnValid_of_wp prog (stubExtraTU.fns[2]!) (operateSummary L (fun _ => True))
        rfl rfl rfl rfl rfl
      intro args _ _
      dsimp only
      intro h h62g
      apply L.wp_return_expr prog _ (.intLit .i32 0) (.int .i32 0) (.int .i32 0)
      · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega)]
      · exact evalCast_i32_of_bounds (by omega) (by omega)
      · refine ⟨0, rfl, by decide, by decide, ?_⟩
        exact IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) h h62g
    hGlobalFree := by
      apply L.fnValid_of_wp_void prog (stubExtraTU.fns[3]!) (globalconfFreeSummary L (fun _ => True))
        rfl rfl rfl rfl rfl rfl
      intro args _ _
      dsimp only
      intro h _
      exact L.wp_skip prog _ _ _ _ h rfl }

end Curl.Proof
