import Logic.Interface
import Curl.Code
import Curl.Math
import Curl.Proof.ToolMain
import Curl.Proof.CurlxTimediff
import Curl.Proof.ToolStderr
import Curl.Proof.CurlxStrcopy
import Curl.Proof.DynbufAuto

/-!
# Opaque-Barrier Proofs for `Curl` (`Curl.Proof`)

Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
Verifies real upstream `curl` + `libcurl` Profile 0 units linked in `Curl.Code.tus`:
- `src/tool_main.c`: `main_checkfds` + `main(int argc, char **argv)` public contract
- `lib/curlx/timediff.c`: `curlx_mstotv` + `curlx_tvtoms` (with pure-math model `Curl.Math.Timediff`)
- `lib/curlx/strcopy.c`: `curlx_strcopy` (verified across all 3 truncation/copy paths)
- `lib/curlx/dynbuf.c`: all 12 core API & internal functions (`curlx_dyn_init`, `curlx_dyn_free`,
  `curlx_dyn_reset`, `curlx_dyn_ptr`, `curlx_dyn_uptr`, `curlx_dyn_len`, `curlx_dyn_take`,
  `curlx_dyn_setlen`, `curlx_dyn_tail`, `dyn_nappend`, `curlx_dyn_addn`, `curlx_dyn_add`)
  verified via `Logic.Interface.Auto` against `Curl.Math.Dynbuf.DynbufModel`
- `src/tool_stderr.c`: `tool_init_stderr` (discharged directly into `main` from `L.InitialGlobals`)

To keep modular verification genuinely non-vacuous before all Profile 0 units are linked,
`curl_all_contracts_abstract` quantifies over any open-world continuation `extraTUs`
supplying the remaining 4 internal callees (`errorf`, `globalconf_init`, `operate`,
`globalconf_free`), and `curl_stub_deps_valid` witnesses that `ToolMainInternalDeps` is
inhabited for a concrete linked continuation `[stubExtraTU]`.
-/

namespace Curl.Proof

open Core Logic.Interface Logic.Interface.VCGen Logic.Interface.Libc Curl.Code
open Curl.Proof.ToolMain Curl.Proof.CurlxTimediff Curl.Proof.ToolStderr Curl.Proof.CurlxStrcopy
open Curl.Proof.DynbufAuto Curl.Math.Dynbuf

/-- Linked `lib/curlx/timediff.c:curlx_mstotv` summary theorem in `Curl.Code.tus`. -/
theorem curl_mstotv_valid (L : CProgramLogic) :
    let prog := linkTUs tus
    L.FnValid prog (Curl.Code.CurlxTimediff.tu.fns[0]!).sym (mstotvSummary L prog.tags) :=
  curlx_mstotv_valid L (linkTUs tus) rfl rfl rfl

/-- Linked `lib/curlx/timediff.c:curlx_tvtoms` summary theorem in `Curl.Code.tus`. -/
theorem curl_tvtoms_valid (L : CProgramLogic) :
    let prog := linkTUs tus
    L.FnValid prog (Curl.Code.CurlxTimediff.tu.fns[1]!).sym (tvtomsSummary L prog.tags) :=
  curlx_tvtoms_valid L (linkTUs tus) rfl rfl rfl

/-- Linked `src/tool_stderr.c:tool_init_stderr` summary theorem in `Curl.Code.tus`. -/
theorem curl_tool_init_stderr_valid (L : CProgramLogic) :
    let prog := linkTUs tus
    L.FnValid prog (Curl.Code.ToolStderr.tu.fns[0]!).sym (toolInitStderrGlobalSummary L prog.tags) :=
  tool_init_stderr_valid L (linkTUs tus) rfl

/-- Linked `lib/curlx/strcopy.c:curlx_strcopy` summary theorem in `Curl.Code.tus`. -/
theorem curl_strcopy_valid (L : CProgramLogic)
    (bd bs dsz ssz : Nat) (doff soff : Int)
    (dstOld srcBs : List (Option UInt8)) (M : IProp L.Heap)
    (hMem : MemStrAxioms L)
    (hM : ∀ h, M h → L.WritableBlock bd dsz h ∧ L.ReadableBlock bs ssz h) :
    let prog := linkTUs tus
    L.FnValid prog (Curl.Code.CurlxStrcopy.tu.fns[0]!).sym
      (strcopySummary L bd bs dsz ssz doff soff dstOld srcBs M) :=
  curlx_strcopy_valid L (linkTUs tus) bd bs dsz ssz doff soff dstOld srcBs M rfl rfl hMem hM

/-- `struct dynbuf` layout witness on the linked `Curl.Code.tus` program. -/
theorem curl_dynbuf_tagOk : DynbufTagOk (linkTUs tus).tags :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_init` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_init_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_init"⟩ (dynInitSummary L prog.tags b off lo hi) :=
  curlx_dyn_init_valid L (linkTUs tus) b off lo hi rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_free` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_free_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (hAlloc : AllocAxioms L) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_free"⟩ (dynFreeSummary L prog.tags b off lo hi m) :=
  curlx_dyn_free_valid L (linkTUs tus) b off lo hi m rfl rfl curl_dynbuf_tagOk hAlloc

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_reset` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_reset_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_reset"⟩ (dynResetSummary L prog.tags b off lo hi m) :=
  curlx_dyn_reset_valid L (linkTUs tus) b off lo hi m rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_ptr` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_ptr_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_ptr"⟩ (dynPtrSummary L prog.tags b off lo hi m) :=
  curlx_dyn_ptr_valid L (linkTUs tus) b off lo hi m rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_uptr` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_uptr_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_uptr"⟩ (dynUptrSummary L prog.tags b off lo hi m) :=
  curlx_dyn_uptr_valid L (linkTUs tus) b off lo hi m rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_len` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_len_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_len"⟩ (dynLenSummary L prog.tags b off lo hi m) :=
  curlx_dyn_len_valid L (linkTUs tus) b off lo hi m rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_take` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_take_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (bp : Nat) (offp : Int) (lop hip : Nat) (oldPlen : Option AbsVal) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_take"⟩
      (dynTakeSummary L prog.tags b off lo hi m bp offp lop hip oldPlen) :=
  curlx_dyn_take_valid L (linkTUs tus) b off lo hi m bp offp lop hip oldPlen rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_setlen` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_setlen_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_setlen"⟩ (dynSetlenSummary L prog.tags b off lo hi m) :=
  curlx_dyn_setlen_valid L (linkTUs tus) b off lo hi m rfl curl_dynbuf_tagOk

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_tail` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_tail_valid (L : CProgramLogic) (b : Nat) (off : Int) (lo hi : Nat)
    (m : DynbufModel) (hMem : MemStrAxioms L) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_tail"⟩ (dynTailSummary L prog.tags b off lo hi m) :=
  curlx_dyn_tail_valid L (linkTUs tus) b off lo hi m rfl
    (curl_dyn_reset_valid L b off lo hi m) rfl curl_dynbuf_tagOk hMem

/-- Linked `lib/curlx/dynbuf.c:dyn_nappend` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_nappend_valid (L : CProgramLogic)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat) (add : List UInt8)
    (hAlloc : AllocAxioms L) (hMem : MemStrAxioms L) :
    let prog := linkTUs tus
    L.FnValid prog ⟨some "curlx/dynbuf.c", "dyn_nappend"⟩
      (dynNappendSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) :=
  dyn_nappend_valid L (linkTUs tus) b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add
    rfl (curl_dyn_free_valid L b off lo hi m hAlloc) rfl rfl curl_dynbuf_tagOk hAlloc hMem

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_addn` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_addn_valid (L : CProgramLogic)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat) (add : List UInt8)
    (hAlloc : AllocAxioms L) (hMem : MemStrAxioms L) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_addn"⟩
      (dynAddnSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add) :=
  curlx_dyn_addn_valid L (linkTUs tus) b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add rfl
    (curl_dyn_nappend_valid L b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc add hAlloc hMem)

/-- Linked `lib/curlx/dynbuf.c:curlx_dyn_add` summary theorem in `Curl.Code.tus`. -/
theorem curl_dyn_add_valid (L : CProgramLogic)
    (b : Nat) (off : Int) (lo hi : Nat) (m : DynbufModel)
    (bSrc szSrc : Nat) (wSrc : Bool) (offSrc : Int) (loSrc hiSrc : Nat) (str : List UInt8)
    (hAlloc : AllocAxioms L) (hMem : MemStrAxioms L) :
    let prog := linkTUs tus
    L.FnValid prog ⟨none, "curlx_dyn_add"⟩
      (dynAddSummary L prog.tags b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str) :=
  curlx_dyn_add_valid L (linkTUs tus) b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str rfl rfl
    (curl_dyn_nappend_valid L b off lo hi m bSrc szSrc wSrc offSrc loSrc hiSrc str hAlloc hMem) hMem

private theorem findFn?_append_left (base extra : List TranslationUnit) (sym : SymRef) (fn : FnDef)
    (h : (linkTUs base).findFn? sym = some fn) :
    (linkTUs (base ++ extra)).findFn? sym = some fn := by
  simp only [linkTUs, Program.findFn?, buildFnIndex_getElem?, List.flatMap_append] at h ⊢
  rw [List.find?_append, h]
  rfl

private theorem findFn?_append_none (base extra : List TranslationUnit) (sym : SymRef)
    (h1 : (linkTUs base).findFn? sym = none)
    (h2 : (linkTUs extra).findFn? sym = none) :
    (linkTUs (base ++ extra)).findFn? sym = none := by
  simp only [linkTUs, Program.findFn?, buildFnIndex_getElem?, List.flatMap_append] at h1 h2 ⊢
  rw [List.find?_append, h1, h2]
  rfl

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

/-- Modular open-world verification of `Curl.Code.tus ++ extraTUs` against `Curl.Code.contracts`:
discharges `main_checkfds` and `tool_init_stderr` unconditionally and parameterizes
only over `extraTUs` supplying the remaining 4 internal callees (`errorf`, `globalconf_init`,
`operate`, `globalconf_free`). -/
theorem curl_all_contracts_abstract (L : CProgramLogic) (extraTUs : List TranslationUnit)
    (hExtFcntl : (linkTUs extraTUs).findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : (linkTUs extraTUs).findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : (linkTUs extraTUs).findFn? ⟨none, "signal"⟩ = none)
    (hNoStderr : extraTUs.all (fun t => t.globals.all (fun g => g.sym != ⟨none, "stderr"⟩)) = true)
    (hFcntl : L.ExtValid "fcntl" (fcntlGetfdSummary L))
    (hOpen : L.ExtValid "open" (openRoCStrSummary L))
    (hSignal : L.ExtValid "signal" (signalIgnSummary L))
    (deps : ToolMainInternalDeps L (linkTUs (tus ++ extraTUs))) :
    AllContractsHold L (tus ++ extraTUs) contracts := by
  intro c hc
  simp only [contracts, List.mem_singleton] at hc
  subst hc
  have hStderrGlob :
      ∃ g ∈ Core.allInitGlobals (linkTUs (tus ++ extraTUs)),
        g.sym = ⟨none, "stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false ∧ g.initBytes? = none ∧ g.init? = none := by
    refine ⟨{ sym := ⟨none, "stderr"⟩, ty := ToolStderr.filePtrTy, isConst := false }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨by decide, ?_⟩
    simp only [linkTUs, List.flatMap_append, List.any_append,
      any_flatMap_globals_false extraTUs ⟨none, "stderr"⟩ hNoStderr, Bool.or_false]
    decide
  have hToolStderrGlob :
      ∃ g ∈ Core.allInitGlobals (linkTUs (tus ++ extraTUs)),
        g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false := by
    refine ⟨{ sym := ⟨none, "tool_stderr"⟩, ty := ToolStderr.filePtrTy, isConst := false }, ?_, rfl, rfl, rfl⟩
    apply List.mem_append_left
    simp only [linkTUs, List.flatMap_append]
    apply List.mem_append_left
    decide
  exact tool_main_contract_valid L (linkTUs (tus ++ extraTUs))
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
        retTy := .int .u32
        params := []
        variadic := false
        locals := []
        body := .returnStmt (some (.intLit .u32 0)) }
    , { sym := ⟨none, "operate"⟩
        retTy := .int .u32
        params := [("argc", .int .i32), ("argv", .ptr (.ptr (.int .i8)))]
        variadic := false
        locals := []
        body := .returnStmt (some (.intLit .u32 0)) }
    , { sym := ⟨none, "globalconf_free"⟩
        retTy := .void
        params := []
        variadic := false
        locals := []
        body := .skip } ]

/-- Non-vacuity witness for `ToolMainInternalDeps`: under ANY `L : CProgramLogic`,
the linked program `tus ++ [stubExtraTU]` inhabits `ToolMainInternalDeps`. -/
noncomputable def curl_stub_deps_valid (L : CProgramLogic) :
    ToolMainInternalDeps L (linkTUs (tus ++ [stubExtraTU])) :=
  letI : SepAlg L.Heap := L.sepAlg
  let prog := linkTUs (tus ++ [stubExtraTU])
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
      apply L.wp_return_expr prog _ (.intLit .u32 0) (.int .u32 0) (.int .u32 0)
      · rfl
      · rfl
      · refine ⟨0, rfl, by omega, by decide, ?_⟩
        exact IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) h h62s
    hOperate := by
      apply L.fnValid_of_wp prog (stubExtraTU.fns[2]!) (operateSummary L (fun _ => True))
        rfl rfl rfl rfl rfl
      intro args _ _
      dsimp only
      intro h h62g
      apply L.wp_return_expr prog _ (.intLit .u32 0) (.int .u32 0) (.int .u32 0)
      · rfl
      · rfl
      · refine ⟨0, rfl, by omega, by decide, ?_⟩
        exact IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) h h62g
    hGlobalFree := by
      apply L.fnValid_of_wp_void prog (stubExtraTU.fns[3]!) (globalconfFreeSummary L (fun _ => True))
        rfl rfl rfl rfl rfl rfl
      intro args _ _
      dsimp only
      intro h _
      exact L.wp_skip prog _ _ _ _ h rfl }

end Curl.Proof
