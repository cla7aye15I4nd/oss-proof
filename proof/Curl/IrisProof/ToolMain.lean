import Logic.Auto
import Logic.Contract
import Curl.Code
import Curl.IrisProof.ToolStderr

/-!
# `curl/src/tool_main.c` on the Iris-based logic (`Curl.IrisProof.ToolMain`)

Verifies both functions of `Curl.Code.All.Src__tool_main.tu` on `Logic.Auto`:
* `main_checkfds` — verifies all three `while (1)` `fcntl`/`open("/dev/null", ...)` loops;
* `main(int argc, char **argv)` — verifies `Curl.Code.mainContract`, discharging
  `tool_init_stderr` and `main_checkfds` unconditionally and parameterizing only over the
  4 remaining unlinked callees (`errorf`, `globalconf_init`, `operate`, `globalconf_free`).
-/

namespace Curl.IrisProof.ToolMain

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal AbsEnv)
open Logic.Interface.Libc (fcntlGetfdSummary openRoCStrSummary signalIgnSummary)
open Curl.Code.All.Src__tool_main Curl.IrisProof.ToolStderr

local stepindex Nat

/-- UTF-8 bytes of `"/dev/null"`. -/
abbrev devnullBytes : List UInt8 := [47, 100, 101, 118, 47, 110, 117, 108, 108]

/-- UTF-8 bytes of `"out of file descriptors"`. -/
abbrev outOfFdsBytes : List UInt8 :=
  [111, 117, 116, 32, 111, 102, 32, 102, 105, 108, 101, 32, 100, 101, 115, 99, 114, 105, 112, 116,
   111, 114, 115]

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- Specification of `static int main_checkfds(void)`. -/
def mainCheckfdsSpec : FnSpec GF where
  pre args := iprop(⌜args = []⌝)
  post _ rv := iprop(⌜rv = .int .i32 0 ∨ rv = .int .i32 1⌝)

/-- Specification of variadic `void errorf(const char *fmt, ...)` on a plain `.rodata` format
string with 0 varargs. -/
def errorfSpec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(∃ (fmt : AbsVal) (bs : List UInt8),
    ⌜args = [fmt] ∧ ∀ b ∈ bs, b ≠ 37⌝ ∗
    stackFuel 62 ∗ stdErrReady tags ∗ lift (c99IsRoCStr fmt bs))
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel 62)

/-- Specification of `CURLcode globalconf_init(void)` (`CURLcode` = `u32`). -/
def globalconfInitSpec (tags : TypeEnv) (GlobalReady : IProp GF) : FnSpec GF where
  pre args := iprop(⌜args = []⌝ ∗ stackFuel 62 ∗ stdErrReady tags)
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .u32 r ∧ 0 ≤ r ∧ r ≤ IntKind.u32.maxVal⌝ ∗
    stackFuel 62 ∗ (if r = 0 then GlobalReady else iprop(True)))

/-- Specification of `CURLcode operate(int argc, char **argv)` (`CURLcode` = `u32`). -/
def operateSpec (GlobalReady : IProp GF) : FnSpec GF where
  pre args := iprop(stackFuel 62 ∗ GlobalReady ∗
    lift (c99SpecPred args none Curl.Code.mainContract.pre))
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .u32 r ∧ 0 ≤ r ∧ r ≤ IntKind.u32.maxVal⌝ ∗
    stackFuel 62 ∗ GlobalReady)

/-- Specification of `void globalconf_free(void)`. -/
def globalconfFreeSpec (GlobalReady : IProp GF) : FnSpec GF where
  pre args := iprop(⌜args = []⌝ ∗ stackFuel 62 ∗ GlobalReady)
  post _ rv := iprop(⌜rv = .void⌝ ∗ stackFuel 62)

/-- A verified internal callee of `prog` with its C signature and `fnHolds` proof. -/
structure FnDep (prog : Program) (ext : ExtFn) (sym : SymRef) (rty : CTy)
    (ptys : List CTy) (va : Bool) (S : FnSpec GF) where
  fn : FnDef
  hfind : prog.findFn? sym = some fn
  hna : fn.locals.all (fun d => !d.isAddressTaken) = true
  hret : fn.retTy = rty
  hptys : fn.params.map (·.2) = ptys
  hva : fn.variadic = va
  holds : ⊢ fnHolds (GF := GF) prog ext fn S

theorem FnDep.paramsLen {prog : Program} {ext : ExtFn} {sym : SymRef} {rty : CTy}
    {ptys : List CTy} {va : Bool} {S : FnSpec GF}
    (d : FnDep (GF := GF) prog ext sym rty ptys va S) :
    d.fn.params.length = ptys.length := by
  simpa using congrArg List.length d.hptys

/-- Call a verified internal dependency `d : FnDep …`, bringing its signature facts into scope. -/
local macro "wp_dep " d:term : tactic =>
  `(tactic| (
    have _hfi := ($d).hfind; have _hna := ($d).hna; have _hrt := ($d).hret
    have _hpt := ($d).hptys; have _hva := ($d).hva; have _hlen := ($d).paramsLen
    wp_call ($d).fn ($d).holds
    clear _hfi _hna _hrt _hpt _hva _hlen))

/-- The 4 remaining unlinked internal callees of `src/tool_main.c:main`.
`tool_init_stderr` and `main_checkfds` are already discharged unconditionally. -/
structure ToolMainInternalDeps (prog : Program) (ext : ExtFn) where
  GlobalReady : IProp GF
  dErrorf : FnDep (GF := GF) prog ext ⟨none, "errorf"⟩ .void [.ptr (.const_ (.int .i8))] true (errorfSpec (GF := GF) prog.tags)
  dGlobalInit : FnDep (GF := GF) prog ext ⟨none, "globalconf_init"⟩ (.int .u32) [] false (globalconfInitSpec (GF := GF) prog.tags GlobalReady)
  dOperate : FnDep (GF := GF) prog ext ⟨none, "operate"⟩ (.int .u32) [.int .i32, .ptr (.ptr (.int .i8))] false (operateSpec (GF := GF) GlobalReady)
  dGlobalFree : FnDep (GF := GF) prog ext ⟨none, "globalconf_free"⟩ .void [] false (globalconfFreeSpec (GF := GF) GlobalReady)

/-! ## Initial globals extraction -/

/-- Split `stderr` (initialized pointer) and `tool_stderr` (writable slot) out of
`lift (c99InitialGlobals prog)`. -/
private theorem split_stderr_globals {prog : Program}
    (hStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "stderr"⟩ ∧ g.ty = filePtrTy ∧ g.isConst = false ∧
      g.initBytes? = none ∧ g.init? = none)
    (hToolStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = filePtrTy ∧ g.isConst = false) :
    lift (GF := GF) (c99InitialGlobals prog) ⊢
      iprop((∃ fp : AbsVal, ⌜Interface.PureEval.evalCast filePtrTy fp = some fp⌝ ∗
        lift (c99GlobalPointsTo prog.tags ⟨none, "stderr"⟩ filePtrTy (some fp)) ∗
        lift (c99GlobalPointsTo prog.tags ⟨none, "tool_stderr"⟩ filePtrTy none)) ∗
      lift (fun _ => True)) := by
  have hsp := lift_initialGlobals_split (GF := GF) (prog := prog)
    [(⟨none, "stderr"⟩, filePtrTy, true), (⟨none, "tool_stderr"⟩, filePtrTy, false)]
    (by decide)
    (by
      intro sym ty needVal hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by simp [filePtrTy, CTy.unqual, sizeofTy], ?_⟩
        rcases hStderrGlob with ⟨g, h1, h2, h3, h4, h5, h6⟩
        exact ⟨g, h1, h2, h3, fun _ => h4, fun _ => ⟨h5, h6, .structTy "_IO_FILE", rfl⟩⟩
      · refine ⟨by simp [filePtrTy, CTy.unqual, sizeofTy], ?_⟩
        rcases hToolStderrGlob with ⟨g, h1, h2, h3, h4⟩
        exact ⟨g, h1, h2, h3, fun _ => h4, fun h => by cases h⟩)
  simp only [List.foldr, Bool.false_eq_true, ↓reduceIte] at hsp
  iintro Hg
  icases hsp $$ Hg with ⟨Hpair, Htr⟩
  icases (lift_sep _ _).mp $$ Hpair with ⟨HstdE, Hrest⟩
  icases (lift_sep _ _).mp $$ Hrest with ⟨Htool, -⟩
  icases (lift_exists _).mp $$ HstdE with ⟨%fp, Hstd⟩
  icases lift_globalPointsTo_ptr_cast $$ Hstd with ⟨%hfp, Hstd⟩
  isplitr [Htr]
  · iexists fp; wp_post
  · iexact Htr

/-! ## `static int main_checkfds(void)` -/

/-- One `while (1) { if (fcntl(fd, F_GETFD) != -1) break; fd = open(devnull, flags); if (fd < 0) return 1; }` loop. -/
local macro "wp_checkfd_loop " bStr:ident Hro:ident hFcntl:ident hOpen:ident : tactic =>
  `(tactic| (
    wp_while
      (fun _ => iprop(∃ bs, lift (c99IsRoCStr (.ptr $bStr 0 0 (devnullBytes.length + 1)) bs)))
      (fun _ => iprop(∃ bs, lift (c99IsRoCStr (.ptr $bStr 0 0 (devnullBytes.length + 1)) bs)))
    · iexists _; iexact $Hro:ident
    · iintro ⟨%bs, $Hro:ident⟩ IH
      wp_step; wp_straight
      wp_fcntl $hFcntl; iintro %rF %hrF
      rcases hrF with rfl | ⟨hge0, hleMax⟩
      · wp_straight
        wp_open $hOpen; iintro %fd %bs' %hfd $Hro:ident
        simp only [Core.IntKind.minVal, Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits, ↓reduceIte] at hfd
        have hfdLo := hfd.1; have hfdHi := hfd.2
        wp_straight
        by_cases hneg : fd < 0 <;> wp_run
        · wp_post
        · wp_next IH; iexists bs'; iexact $Hro:ident
      · simp only [Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits, ↓reduceIte] at hleMax
        have : rF ≠ -1 := by omega
        wp_run; iexists bs; iexact $Hro:ident
    iintro ⟨%bs, $Hro:ident⟩))

/-- `src/tool_main.c:main_checkfds(void)`. -/
theorem main_checkfds_holds (prog : Program) (ext : ExtFn)
    (hDevnull : devnullBytes ∈ Core.collectProgStrs prog)
    (hExtFcntl : prog.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : prog.findFn? ⟨none, "open"⟩ = none)
    (hFcntl : c99ExtValid (extRel ext) "fcntl" (fcntlGetfdSummary (c99Logic (extRel ext))))
    (hOpen : c99ExtValid (extRel ext) "open" (openRoCStrSummary (c99Logic (extRel ext)))) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! mainCheckfdsSpec := by
  wp_start
  iintro %hargs; subst hargs
  wp_step
  iapply Logic.wpA_setLocal_strLit devnullBytes hDevnull
    (by intro _; simp [Logic.Interface.castLocal, c_vc])
  iintro %bStr Hro !>
  wp_straight
  wp_checkfd_loop bStr Hro hFcntl hOpen
  wp_straight
  wp_checkfd_loop bStr Hro hFcntl hOpen
  wp_straight
  wp_checkfd_loop bStr Hro hFcntl hOpen
  wp_run; wp_post

/-! ## `int main(int argc, char **argv)` -/

/-- `src/tool_main.c:main(int argc, char **argv)` against `Curl.Code.mainContract`. -/
theorem main_holds (prog : Program) (ext : ExtFn)
    (hFindCheck : prog.findFn? tu.fns[0]!.sym = some tu.fns[0]!)
    (hFindInitStderr : prog.findFn? Curl.Code.All.Src__tool_stderr.tu.fns[0]!.sym =
      some Curl.Code.All.Src__tool_stderr.tu.fns[0]!)
    (hStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "stderr"⟩ ∧ g.ty = filePtrTy ∧ g.isConst = false ∧
      g.initBytes? = none ∧ g.init? = none)
    (hToolStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = filePtrTy ∧ g.isConst = false)
    (hDevnull : devnullBytes ∈ Core.collectProgStrs prog)
    (hOutOfFds : outOfFdsBytes ∈ Core.collectProgStrs prog)
    (hExtFcntl : prog.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : prog.findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : prog.findFn? ⟨none, "signal"⟩ = none)
    (hFcntl : c99ExtValid (extRel ext) "fcntl" (fcntlGetfdSummary (c99Logic (extRel ext))))
    (hOpen : c99ExtValid (extRel ext) "open" (openRoCStrSummary (c99Logic (extRel ext))))
    (hSignal : c99ExtValid (extRel ext) "signal" (signalIgnSummary (c99Logic (extRel ext))))
    (deps : ToolMainInternalDeps (GF := GF) prog ext) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]!
        (entrySpec prog Curl.Code.mainContract 63 (fun _ _ _ => True)) := by
  wp_start
  obtain ⟨a0, a1, rfl, ha0, ha1⟩ := argsOk_two hargs rfl rfl
  iintro ⟨Hf, Hg, _Herrno, Hpre⟩
  icases split_stderr_globals hStderrGlob hToolStderrGlob $$ Hg with ⟨⟨%fp, %hfp, Hstd, Htool⟩, -⟩
  wp_straight
  -- 1. `tool_init_stderr();`
  wp_call Curl.Code.All.Src__tool_stderr.tu.fns[0]! (tool_init_stderr_holds prog ext)
  isplitl [Hstd Htool]
  · isplitr; · ipureintro; rfl
    iexists fp; wp_post
  iintro %rv0 ⟨%_, HstdReady⟩
  wp_bind; iintro Hf1
  icases (stackFuel_split 1 62).mpr $$ [$Hf1 $Hf] with Hf
  wp_straight
  -- 2. `if (main_checkfds()) { errorf("out of file descriptors"); return 2; }`
  wp_call tu.fns[0]! (main_checkfds_holds prog ext hDevnull hExtFcntl hExtOpen hFcntl hOpen)
  isplitl []
  · ipureintro; rfl
  iintro %rChk %hChk
  rcases hChk with rfl | rfl
  · -- `main_checkfds() == 0`: proceed to `signal`, `globalconf_init`, `operate`, `globalconf_free`
    wp_bind; iintro Hf1
    icases (stackFuel_split 1 62).mpr $$ [$Hf1 $Hf] with Hf
    wp_straight
    wp_signal hSignal
    wp_straight
    wp_dep deps.dGlobalInit
    iintro %rvInit ⟨%resInit, %hInit, Hf62, Hglob⟩
    obtain ⟨rfl, hRLo, hRHi⟩ := hInit
    have hRHi' : resInit ≤ 4294967295 := hRHi
    wp_bind; iintro Hf1
    icases (stackFuel_split 1 62).mpr $$ [$Hf1 $Hf62] with Hf
    wp_straight
    by_cases hZero : resInit = 0
    · subst hZero
      wp_straight
      wp_dep deps.dOperate
      · iapply (show (if (0 : Int) = 0 then deps.GlobalReady else iprop(True)) ⊢
          deps.GlobalReady from by simp) $$ Hglob
      iintro %rvOp ⟨%resOp, %hOp, Hf62, Hglob⟩
      obtain ⟨rfl, hOLo, hOHi⟩ := hOp
      have hOHi' : resOp ≤ 4294967295 := hOHi
      wp_bind; iintro Hf1
      icases (stackFuel_split 1 62).mpr $$ [$Hf1 $Hf62] with Hf
      wp_straight
      wp_dep deps.dGlobalFree
      iintro %rvFr ⟨%_, Hf62⟩
      wp_bind; iintro Hf1
      wp_run
      iapply stackFuel_entails_lift_true $$ Hf62
    · wp_run
      iapply stackFuel_entails_lift_true $$ Hf
  · -- `main_checkfds() == 1`: `errorf("out of file descriptors"); return 2;`
    wp_bind; iintro Hf1
    icases (stackFuel_split 1 62).mpr $$ [$Hf1 $Hf] with Hf
    wp_straight
    iapply wpA_intro_strLit outOfFdsBytes hOutOfFds; iintro %bMsg Hro
    wp_dep deps.dErrorf
    isplitl [Hf HstdReady Hro]
    · iexists _, outOfFdsBytes
      isplitr; · ipureintro; exact ⟨rfl, by decide⟩
      iframe
    iintro %rvErr ⟨%_, Hf62⟩
    wp_bind; iintro Hf1
    wp_run
    iapply stackFuel_entails_lift_true $$ Hf62

end

end Curl.IrisProof.ToolMain
