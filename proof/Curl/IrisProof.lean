import Logic.Contract
import Logic.Libc
import Curl.IrisProof.Dynbuf
import Curl.IrisProof.Strcopy
import Curl.IrisProof.Timediff
import Curl.IrisProof.ToolStderr
import Curl.IrisProof.ToolMain
import Curl.IrisProof.Warnless
import Curl.IrisProof.Strdup
import Curl.IrisProof.Bufref
import Curl.IrisProof.Strcase
import Curl.IrisProof.Llist
import Curl.IrisProof.Nonblock
import Curl.IrisProof.Wait
import Curl.IrisProof.Strequal
import Curl.IrisProof.Slist
import Curl.IrisProof.Strparse
import Curl.IrisProof.MuslTime
import Curl.IrisProof.Timeval
import Curl.IrisProof.Splay
import Curl.IrisProof.Hash

/-!
# Whole-program Iris proofs for `Curl` (`Curl.IrisProof`)

Exports all 146 verified functions (142 `curl` / `libcurl` functions across 18 `curl-core` TUs +
4 musl functions across 4 musl TUs: `explicit_bzero`, `gettimeofday`, `__secs_to_tm`, `gmtime_r`)
on the Iris-based logic (`Logic.Auto`) and assembles
`Curl.IrisProof.safety : Spec.ContractSafety` directly through `Logic.contractSafety_of_proved`
(with `Curl.IrisProof.safety_nonvacuous` witnessing that all hypotheses are inhabited on
`Curl.Code.tus ++ [stubExtraTU]`).
-/

namespace Curl.IrisProof

open Iris Iris.ProgramLogic Iris.BI Core Semantics Spec Logic Logic.Soundness
open Curl.Code Curl.IrisProof.ToolMain Curl.IrisProof.ToolStderr

local stepindex Nat

private theorem findFn?_of_find? (ts : List TranslationUnit) (sym : SymRef) (res : Option FnDef)
    (h : (ts.flatMap (·.fns)).find? (fun f => f.sym == sym) = res) :
    (linkTUs ts).findFn? sym = res := by
  simp only [linkTUs, Program.findFn?, buildFnIndex_getElem?]; exact h

private theorem find?_flatMap_cons_some {t : TranslationUnit} {ts : List TranslationUnit}
    {sym : SymRef} {fn : FnDef}
    (ht : t.fns.find? (fun f => f.sym == sym) = some fn) :
    ((t :: ts).flatMap (·.fns)).find? (fun f => f.sym == sym) = some fn := by
  simp [List.flatMap_cons, List.find?_append, ht]

private theorem find?_flatMap_cons_skip {t : TranslationUnit} {ts : List TranslationUnit}
    {sym : SymRef} {res : Option FnDef}
    (ht : t.fns.find? (fun f => f.sym == sym) = none)
    (hts : (ts.flatMap (·.fns)).find? (fun f => f.sym == sym) = res) :
    ((t :: ts).flatMap (·.fns)).find? (fun f => f.sym == sym) = res := by
  simp [List.flatMap_cons, List.find?_append, ht, hts]

private theorem findFn?_append_left (base extra : List TranslationUnit) (sym : SymRef) (fn : FnDef)
    (h : (linkTUs base).findFn? sym = some fn) :
    (linkTUs (base ++ extra)).findFn? sym = some fn := by
  simp only [linkTUs, Program.findFn?, buildFnIndex_getElem?, List.flatMap_append] at h ⊢
  rw [List.find?_append, h]; rfl

private theorem findFn?_append_right (base extra : List TranslationUnit) (sym : SymRef) (fn : FnDef)
    (h1 : (linkTUs base).findFn? sym = none) (h2 : (linkTUs extra).findFn? sym = some fn) :
    (linkTUs (base ++ extra)).findFn? sym = some fn := by
  simp only [linkTUs, Program.findFn?, buildFnIndex_getElem?, List.flatMap_append] at h1 h2 ⊢
  rw [List.find?_append, h1, h2]; rfl

private theorem findFn?_append_none (base extra : List TranslationUnit) (sym : SymRef)
    (h1 : (linkTUs base).findFn? sym = none) (h2 : (linkTUs extra).findFn? sym = none) :
    (linkTUs (base ++ extra)).findFn? sym = none := by
  simp only [linkTUs, Program.findFn?, buildFnIndex_getElem?, List.flatMap_append] at h1 h2 ⊢
  rw [List.find?_append, h1, h2]; rfl

local macro "prove_tus_findFn" : tactic => `(tactic| (
  apply findFn?_of_find?
  dsimp only [tus]
  repeat (first
    | exact rfl
    | exact find?_flatMap_cons_some rfl
    | (apply find?_flatMap_cons_skip rfl))))

private theorem collectProgStrs_append_left (base extra : List TranslationUnit) (bs : List UInt8)
    (h : bs ∈ Core.collectProgStrs (linkTUs base)) :
    bs ∈ Core.collectProgStrs (linkTUs (base ++ extra)) := by
  simp only [linkTUs, Core.collectProgStrs, List.flatMap_append] at h ⊢
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_append_left _ (List.mem_append_left _ h1)
  · exact List.mem_append_right _ (List.mem_append_left _ h2)

private theorem any_sym_false_of_all_ne {gs : List GlobalDef} {sym : SymRef}
    (h : gs.all (fun g => g.sym != sym) = true) :
    gs.any (fun g => g.sym == sym) = false := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hneq : (g.sym == sym) = false := by
      have h1 := h.1; cases hb : (g.sym == sym)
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

/-- Modular whole-program safety theorem for `Curl.Code.tus ++ extraTUs` assembled directly on
the Iris logic: discharges `main`, `main_checkfds`, `tool_init_stderr`, `fcntl`, `open`, and
`signal` unconditionally, parameterized only over the 4 remaining unlinked callees
(`errorf`, `globalconf_init`, `operate`, `globalconf_free`). -/
theorem safety (extraTUs : List TranslationUnit)
    (hExtFcntl : (linkTUs extraTUs).findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : (linkTUs extraTUs).findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : (linkTUs extraTUs).findFn? ⟨none, "signal"⟩ = none)
    (hNoStderr : extraTUs.all (fun t => t.globals.all (fun g => g.sym != ⟨none, "stderr"⟩)) = true)
    (deps : ∀ [CGS HasLC.hasLC cFunctors],
      ToolMainInternalDeps (GF := cFunctors) (linkTUs (tus ++ extraTUs)) Libc.call) :
    ContractSafety (tus ++ extraTUs) contracts Libc.call 64 := by
  apply contractSafety_of_proved (tus ++ extraTUs) contracts Libc.call (fuel := 63)
  intro c hc
  simp only [contracts, List.mem_singleton] at hc
  subst hc
  have hStderrGlob :
      ∃ g ∈ Core.allInitGlobals (linkTUs (tus ++ extraTUs)),
        g.sym = ⟨none, "stderr"⟩ ∧ g.ty = filePtrTy ∧ g.isConst = false ∧
        g.initBytes? = none ∧ g.init? = none := by
    refine ⟨{ sym := ⟨none, "stderr"⟩, ty := filePtrTy, isConst := false }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    apply List.mem_append_right; rw [List.mem_filter]
    refine ⟨by decide, ?_⟩
    simp only [linkTUs, List.flatMap_append, List.any_append,
      any_flatMap_globals_false extraTUs ⟨none, "stderr"⟩ hNoStderr, Bool.or_false]
    decide
  have hToolStderrGlob :
      ∃ g ∈ Core.allInitGlobals (linkTUs (tus ++ extraTUs)),
        g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = filePtrTy ∧ g.isConst = false := by
    refine ⟨{ sym := ⟨none, "tool_stderr"⟩, ty := filePtrTy, isConst := false }, ?_, rfl, rfl, rfl⟩
    apply List.mem_append_left; simp only [linkTUs, List.flatMap_append]
    apply List.mem_append_left; decide
  refine ⟨⟨Curl.Code.All.Src__tool_main.tu.fns[1]!, fun _ _ _ => True,
    findFn?_append_left tus extraTUs _ _ (by prove_tus_findFn), rfl, rfl, rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, ?_⟩⟩
  intro inst
  exact main_holds (linkTUs (tus ++ extraTUs)) Libc.call
    (findFn?_append_left tus extraTUs _ _ (by prove_tus_findFn))
    (findFn?_append_left tus extraTUs _ _ (by prove_tus_findFn))
    hStderrGlob hToolStderrGlob
    (collectProgStrs_append_left tus extraTUs _ (by decide))
    (collectProgStrs_append_left tus extraTUs _ (by decide))
    (findFn?_append_none tus extraTUs _ (by prove_tus_findFn) hExtFcntl)
    (findFn?_append_none tus extraTUs _ (by prove_tus_findFn) hExtOpen)
    (findFn?_append_none tus extraTUs _ (by prove_tus_findFn) hExtSignal)
    ext_fcntl_getfd ext_open_cstr ext_signal_ign deps

/-- Minimal concrete stub translation unit supplying the 4 not-yet-linked `curl` internal
callees (`errorf`, `globalconf_init`, `operate`, `globalconf_free`) solely to witness
non-vacuity of `ToolMainInternalDeps` and `Curl.IrisProof.safety`. -/
def stubExtraTU : TranslationUnit where
  tuId := "curl_stub_deps.c"
  cFile := "curl_stub_deps.c"
  fns :=
    [ { sym := ⟨none, "errorf"⟩, retTy := .void,
        params := [("fmt", .ptr (.const_ (.int .i8)))], variadic := true,
        locals := [], body := .skip }
    , { sym := ⟨none, "globalconf_init"⟩, retTy := .int .u32,
        params := [], variadic := false, locals := [],
        body := .returnStmt (some (.intLit .u32 0)) }
    , { sym := ⟨none, "operate"⟩, retTy := .int .u32,
        params := [("argc", .int .i32), ("argv", .ptr (.ptr (.int .i8)))],
        variadic := false, locals := [],
        body := .returnStmt (some (.intLit .u32 0)) }
    , { sym := ⟨none, "globalconf_free"⟩, retTy := .void,
        params := [], variadic := false, locals := [], body := .skip } ]

/-- Non-vacuity witness for `ToolMainInternalDeps` on `tus ++ [stubExtraTU]`. -/
noncomputable def stubDeps {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF] :
    ToolMainInternalDeps (GF := GF) (linkTUs (tus ++ [stubExtraTU])) Libc.call where
  GlobalReady := iprop(True)
  dErrorf :=
    { fn := stubExtraTU.fns[0]!
      hfind := findFn?_append_right tus [stubExtraTU] _ _ (by prove_tus_findFn) rfl
      hna := rfl, hret := rfl, hptys := rfl, hva := rfl
      holds := by
        wp_start; iintro ⟨%_, %_, %_, Hf, _, _⟩; wp_run; wp_post }
  dGlobalInit :=
    { fn := stubExtraTU.fns[1]!
      hfind := findFn?_append_right tus [stubExtraTU] _ _ (by prove_tus_findFn) rfl
      hna := rfl, hret := rfl, hptys := rfl, hva := rfl
      holds := by
        wp_start; iintro ⟨%_, Hf, _⟩; wp_run; iexists 0
        isplitr; · ipureintro; exact ⟨rfl, by omega, by decide⟩
        isplitl [Hf]; · iexact Hf
        simp only [↓reduceIte]; ipureintro; trivial }
  dOperate :=
    { fn := stubExtraTU.fns[2]!
      hfind := findFn?_append_right tus [stubExtraTU] _ _ (by prove_tus_findFn) rfl
      hna := rfl, hret := rfl, hptys := rfl, hva := rfl
      holds := by
        wp_start; iintro ⟨Hf, Hg, _⟩; wp_run; iexists 0
        isplitr; · ipureintro; exact ⟨rfl, by omega, by decide⟩
        wp_post }
  dGlobalFree :=
    { fn := stubExtraTU.fns[3]!
      hfind := findFn?_append_right tus [stubExtraTU] _ _ (by prove_tus_findFn) rfl
      hna := rfl, hret := rfl, hptys := rfl, hva := rfl
      holds := by
        wp_start; iintro ⟨%_, Hf, _⟩; wp_run; wp_post }

/-- Unconditional non-vacuity witness for `Curl.IrisProof.safety`: zero unproven assumptions. -/
theorem safety_nonvacuous :
    ContractSafety (tus ++ [stubExtraTU]) contracts Libc.call 64 :=
  safety [stubExtraTU] rfl rfl rfl rfl stubDeps

end Curl.IrisProof
