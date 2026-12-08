import Logic.Interface
import Curl.Code
import Curl.Proof.ToolStderr

/-!
# Opaque-Barrier Proof of `curl/src/tool_main.c` (`Curl.Proof.ToolMain`)

Verifies the real upstream `curl` CLI entry translation unit (`Curl.Code.ToolMain.tu`,
mechanically translated from unmodified `src/tool_main.c` via `oss-proof c2lean --core`)
strictly across the opaque program-logic barrier:
- NEVER imports `Semantics` or `Logic.Soundness`.
- Proves `main_checkfds_valid`: full compositional verification of `static int main_checkfds(void)`
  (3 `while (1)` loops calling POSIX `fcntl` and `open("/dev/null", ...)`) using `L.wp_setLocal_strLit`,
  `L.wp_while_break`, `L.wp_call_ext`, and the abstract libc summaries in `Logic.Interface.LibcAxioms`.
- Discharges `src/tool_stderr.c:tool_init_stderr` directly from entry `L.InitialGlobals` via
  `L.contract_of_wp_globals`, `L.initialGlobals_split`, `L.globalPointsTo_ptr_cast`, and
  `Curl.Proof.ToolStderr.tool_init_stderr_valid`.
- Proves `tool_main_contract_valid`: full compositional verification of `main(int argc, char **argv)`
  against external `Curl.Code.mainContract` (`requires argc >= 0 && posix_argv(argc, argv); ensures true;`),
  parameterized ONLY over the 4 remaining unlinked callees (`errorf`, `globalconf_init`, `operate`,
  `globalconf_free`), matching real upstream `CURLcode` (`u32`) return types.
-/

namespace Curl.Proof.ToolMain

open Core Logic.Interface Logic.Interface.VCGen Logic.Interface.Libc Curl.Code.ToolMain

/-- UTF-8 bytes of `"/dev/null"`. -/
def devnullBytes : List UInt8 := "/dev/null".toUTF8.data.toList

/-- UTF-8 bytes of `"out of file descriptors"`. -/
def outOfFdsBytes : List UInt8 := "out of file descriptors".toUTF8.data.toList

/-- Concrete separation-logic ownership of initialized `stderr` and `tool_stderr` globals
established by the verified `src/tool_stderr.c:tool_init_stderr`. -/
def stdErrReady (L : CProgramLogic) (tags : TypeEnv) : IProp L.Heap :=
  letI : SepAlg L.Heap := L.sepAlg
  fun h =>
    ∃ fp : AbsVal, PureEval.evalCast ToolStderr.filePtrTy fp = some fp ∧
      (L.GlobalPointsTo tags ⟨none, "stderr"⟩ ToolStderr.filePtrTy (some fp) ∗
       L.GlobalPointsTo tags ⟨none, "tool_stderr"⟩ ToolStderr.filePtrTy (some fp)) h

/-- Internal (0 TCB) function summary for `static int main_checkfds(void)`. -/
def mainCheckfdsSummary (L : CProgramLogic) : FnSummary L.Heap where
  paramTys := []
  retTy := .int .i32
  variadic := false
  pre args := @IProp.pure L.Heap L.sepAlg (args = [])
  post _args rv _ := rv = .int .i32 0 ∨ rv = .int .i32 1

/-- Internal (0 TCB) summary for variadic `void errorf(const char *fmt, ...)` when called
with a plain (no `%` conversion specifier) `.rodata` format string and 0 varargs. -/
def errorfSummary (L : CProgramLogic) (tags : TypeEnv) : FnSummary L.Heap where
  paramTys := [.ptr (.const_ (.int .i8))]
  retTy := .void
  variadic := true
  pre args h :=
    ∃ fmt bs, args = [fmt] ∧
      (∀ b ∈ bs, b ≠ 37) ∧
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62)
        (@IProp.sep L.Heap L.sepAlg (stdErrReady L tags) (L.IsRoCStr fmt bs))) h
  post _args rv _ := rv = .void

/-- Internal (0 TCB) summary for `CURLcode globalconf_init(void)` (`CURLcode` = `u32`). -/
def globalconfInitSummary (L : CProgramLogic) (tags : TypeEnv) (GlobalReady : IProp L.Heap) :
    FnSummary L.Heap where
  paramTys := []
  retTy := .int .u32
  variadic := false
  pre args h :=
    args = [] ∧ (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62) (stdErrReady L tags)) h
  post _args rv h :=
    ∃ r, rv = .int .u32 r ∧ 0 ≤ r ∧ r ≤ IntKind.u32.maxVal ∧
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62)
        (if r = 0 then GlobalReady else fun _ => True)) h

/-- Internal (0 TCB) summary for `CURLcode operate(int argc, char **argv)` (`CURLcode` = `u32`). -/
def operateSummary (L : CProgramLogic) (GlobalReady : IProp L.Heap) : FnSummary L.Heap where
  paramTys := [.int .i32, .ptr (.ptr (.int .i8))]
  retTy := .int .u32
  variadic := false
  pre args :=
    @IProp.sep L.Heap L.sepAlg (L.StackFuel 62)
      (@IProp.sep L.Heap L.sepAlg GlobalReady
        (L.SpecPred args none Curl.Code.mainContract.pre))
  post _args rv h :=
    ∃ r, rv = .int .u32 r ∧ 0 ≤ r ∧ r ≤ IntKind.u32.maxVal ∧
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62) GlobalReady) h

/-- Internal (0 TCB) summary for `void globalconf_free(void)`. -/
def globalconfFreeSummary (L : CProgramLogic) (GlobalReady : IProp L.Heap) : FnSummary L.Heap where
  paramTys := []
  retTy := .void
  variadic := false
  pre args h :=
    args = [] ∧ (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62) GlobalReady) h
  post _args rv _ := rv = .void

/-- Remaining 4 unlinked internal callee dependencies of `src/tool_main.c:main`.
`tool_init_stderr` and `main_checkfds` are already discharged unconditionally.
Each remaining field is discharged bottom-up as its translation unit is verified. -/
structure ToolMainInternalDeps (L : CProgramLogic) (prog : Program) where
  GlobalReady : IProp L.Heap
  hErrorf : L.FnValid prog ⟨none, "errorf"⟩ (errorfSummary L prog.tags)
  hGlobalInit : L.FnValid prog ⟨none, "globalconf_init"⟩ (globalconfInitSummary L prog.tags GlobalReady)
  hOperate : L.FnValid prog ⟨none, "operate"⟩ (operateSummary L GlobalReady)
  hGlobalFree : L.FnValid prog ⟨none, "globalconf_free"⟩ (globalconfFreeSummary L GlobalReady)

/-! ## Pure Arithmetic & Separation-Algebra Helpers -/

private theorem evalIntBin_i32_eq {a b : Int}
    (haLo : -2147483648 ≤ a) (haHi : a ≤ 2147483647)
    (hbLo : -2147483648 ≤ b) (hbHi : b ≤ 2147483647) :
    PureEval.evalIntBin .eq (.int .i32 a) (.int .i32 b) =
      some (.int .i32 (if a == b then 1 else 0)) := by
  have hu : IntKind.usualArith .i32 .i32 = .i32 := rfl
  simp [PureEval.evalIntBin, PureEval.asInt?, hu,
    normInt_i32_of_bounds haLo haHi, normInt_i32_of_bounds hbLo hbHi]

private theorem i32_bounds_of_minMax {r : Int}
    (hlo : IntKind.i32.minVal ≤ r) (hhi : r ≤ IntKind.i32.maxVal) :
    -2147483648 ≤ r ∧ r ≤ 2147483647 := by
  simp only [IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte] at hlo hhi
  omega

private theorem u32_bounds_of_max {r : Int}
    (hlo : 0 ≤ r) (hhi : r ≤ IntKind.u32.maxVal) :
    0 ≤ r ∧ r ≤ 4294967295 := by
  simp only [IntKind.maxVal, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte] at hhi
  omega

private theorem normInt_u32_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 4294967295) :
    PureEval.normInt .u32 v = v := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  have hNat : (BitVec.ofInt 32 v).toNat = v.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : v % ((2 ^ 32 : Nat) : Int) = v := Int.emod_eq_of_lt hlo (by omega)
    rw [hmod]
  rw [hNat]; omega

private theorem evalCast_u32_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 4294967295) :
    PureEval.evalCast (.int .u32) (.int .u32 v) = some (.int .u32 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u32_of_bounds hlo hhi]

private theorem evalCast_i32_normInt (v : Int) :
    PureEval.evalCast (.int .i32) (.int .i32 (PureEval.normInt .i32 v)) =
      some (.int .i32 (PureEval.normInt .i32 v)) := by
  have h1 : -(2 ^ (32 - 1) : Int) ≤ (BitVec.ofInt 32 v).toInt := BitVec.le_toInt (BitVec.ofInt 32 v)
  have h2 : (BitVec.ofInt 32 v).toInt < (2 ^ (32 - 1) : Int) := @BitVec.toInt_lt 32 (BitVec.ofInt 32 v)
  have hlo : -2147483648 ≤ (BitVec.ofInt 32 v).toInt := by omega
  have hhi : (BitVec.ofInt 32 v).toInt ≤ 2147483647 := by omega
  exact evalCast_i32_of_bounds hlo hhi

private theorem noop_do_while_zero_wp (L : CProgramLogic) (prog : Program) (fn : FnDef)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) :
    IProp.entails (Q env)
      (L.wp prog fn
        (.whileLoop (.intLit .i32 1)
          (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip))
        Q R env) := by
  apply L.wp_while_if_break prog fn _ _ Q Q R env
  intro env' h hQ
  refine ⟨.int .i32 1, true, ?_, rfl, hQ⟩
  simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega), PureEval.isTruthy]

private theorem sep_split_fuel63 (L : CProgramLogic) (P : IProp L.Heap) {h : L.Heap} :
    letI : SepAlg L.Heap := L.sepAlg
    (L.StackFuel 63 ∗ P) h → (L.StackFuel 1 ∗ (L.StackFuel 62 ∗ P)) h := by
  letI : SepAlg L.Heap := L.sepAlg
  intro hH
  exact IProp.sep_assoc_l (L.StackFuel 1) (L.StackFuel 62) P h
    (IProp.sep_mono (L.stackFuel_split 1 62) (IProp.entails_refl P) h hH)

private theorem sep_merge_fuel63 (L : CProgramLogic) (P Q : IProp L.Heap)
    {hf hr : L.Heap} (hc : L.sepAlg.compat hf hr)
    (hFrame : Q hf)
    (hRet : (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1)
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62) P)) hr) :
    (@IProp.sep L.Heap L.sepAlg (L.StackFuel 63) (@IProp.sep L.Heap L.sepAlg P Q))
      (L.sepAlg.op hf hr) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hComb : (Q ∗ (L.StackFuel 1 ∗ (L.StackFuel 62 ∗ P))) (L.sepAlg.op hf hr) :=
    ⟨hf, hr, hc, rfl, hFrame, hRet⟩
  have h1 := IProp.sep_comm Q _ _ hComb
  have h2 := IProp.sep_mono (IProp.sep_assoc_r (L.StackFuel 1) (L.StackFuel 62) P)
    (IProp.entails_refl Q) _ h1
  have h3 := IProp.sep_mono
    (IProp.sep_mono (L.stackFuel_merge 1 62) (IProp.entails_refl P))
    (IProp.entails_refl Q) _ h2
  exact IProp.sep_assoc_l (L.StackFuel 63) P Q _ h3

private theorem sep_merge_fuel63_frame (L : CProgramLogic) (F P : IProp L.Heap)
    {hf hr : L.Heap} (hc : L.sepAlg.compat hf hr)
    (hFrame : (@IProp.sep L.Heap L.sepAlg (L.StackFuel 62) F) hf)
    (hRet : (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1) P) hr) :
    (@IProp.sep L.Heap L.sepAlg (L.StackFuel 63) (@IProp.sep L.Heap L.sepAlg P F))
      (L.sepAlg.op hf hr) := by
  letI : SepAlg L.Heap := L.sepAlg
  have h0 : ((L.StackFuel 62 ∗ F) ∗ (L.StackFuel 1 ∗ P)) (L.sepAlg.op hf hr) :=
    ⟨hf, hr, hc, rfl, hFrame, hRet⟩
  have h1 := IProp.sep_comm (L.StackFuel 62 ∗ F) (L.StackFuel 1 ∗ P) _ h0
  have h2 := IProp.sep_assoc_l (L.StackFuel 1) P (L.StackFuel 62 ∗ F) _ h1
  have h3 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
    (IProp.sep_assoc_r P (L.StackFuel 62) F) _ h2
  have h4 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
    (IProp.sep_mono (IProp.sep_comm P (L.StackFuel 62)) (IProp.entails_refl F)) _ h3
  have h5 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
    (IProp.sep_assoc_l (L.StackFuel 62) P F) _ h4
  have h6 := IProp.sep_assoc_r (L.StackFuel 1) (L.StackFuel 62) (P ∗ F) _ h5
  exact IProp.sep_mono (L.stackFuel_merge 1 62) (IProp.entails_refl (P ∗ F)) _ h6

/-- Split `stderr` (initialized pointer) and `tool_stderr` (writable slot) out of `L.InitialGlobals prog`. -/
private theorem split_stderr_globals (L : CProgramLogic) (prog : Program)
    (hStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false ∧ g.initBytes? = none ∧ g.init? = none)
    (hToolStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false) :
    letI : SepAlg L.Heap := L.sepAlg
    IProp.entails (L.InitialGlobals prog)
      ((fun h =>
          ∃ fp : AbsVal, PureEval.evalCast ToolStderr.filePtrTy fp = some fp ∧
            (L.GlobalPointsTo prog.tags ⟨none, "stderr"⟩ ToolStderr.filePtrTy (some fp) ∗
             L.GlobalPointsTo prog.tags ⟨none, "tool_stderr"⟩ ToolStderr.filePtrTy none) h) ∗
        fun _ => True) := by
  letI : SepAlg L.Heap := L.sepAlg
  intro h hInitG
  have hsplit := L.initialGlobals_split prog
    [(⟨none, "stderr"⟩, ToolStderr.filePtrTy, true),
     (⟨none, "tool_stderr"⟩, ToolStderr.filePtrTy, false)]
    (by decide)
    (by
      intro sym ty needVal hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by simp [ToolStderr.filePtrTy, CTy.unqual, sizeofTy], ?_⟩
        rcases hStderrGlob with ⟨g, hgMem, hgSym, hgTy, hgNc, hgInit, hgInitE⟩
        exact ⟨g, hgMem, hgSym, hgTy, fun _ => hgNc, fun _ => ⟨hgInit, hgInitE, .structTy "_IO_FILE", rfl⟩⟩
      · refine ⟨by simp [ToolStderr.filePtrTy, CTy.unqual, sizeofTy], ?_⟩
        rcases hToolStderrGlob with ⟨g, hgMem, hgSym, hgTy, hgNc⟩
        exact ⟨g, hgMem, hgSym, hgTy, fun _ => hgNc, fun h => by cases h⟩)
    h hInitG
  dsimp only [List.foldr] at hsplit
  rcases hsplit with ⟨hPair, hTr, hcPT, rfl, hPairP, _⟩
  rcases hPairP with ⟨hStd, hRest, hcSR, rfl, ⟨fp, hStdP⟩, ⟨hTool, hEmp, hcTE, rfl, hToolP, hEmpP⟩⟩
  change hEmp = L.sepAlg.emp at hEmpP
  subst hEmpP
  rw [L.sepAlg.op_emp_right] at hcSR hcPT ⊢
  have hfpCast : PureEval.evalCast ToolStderr.filePtrTy fp = some fp :=
    L.globalPointsTo_ptr_cast prog.tags ⟨none, "stderr"⟩ (.structTy "_IO_FILE") fp hStd hStdP
  exact ⟨L.sepAlg.op hStd hTool, hTr, hcPT, rfl, ⟨fp, hfpCast, hStd, hTool, hcSR, rfl, hStdP, hToolP⟩, trivial⟩

/-! ## Part 1: Verification of `static int main_checkfds(void)` -/

private theorem checkfd_loop_wp (L : CProgramLogic) (prog : Program)
    (hExtFcntl : prog.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : prog.findFn? ⟨none, "open"⟩ = none)
    (hFcntl : L.ExtValid "fcntl" (fcntlGetfdSummary L))
    (hOpen : L.ExtValid "open" (openRoCStrSummary L))
    (fdNum openFlags : Int)
    (hfdLo : -2147483648 ≤ fdNum) (hfdHi : fdNum ≤ 2147483647)
    (hflLo : -2147483648 ≤ openFlags) (hflHi : openFlags ≤ 2147483647)
    (hNoCreat : ((BitVec.ofInt 32 openFlags).toNat &&& 0x40) = 0)
    (hNoTmp : ((BitVec.ofInt 32 openFlags).toNat &&& 0x410000) ≠ 0x410000)
    (tFcntl tOpen tAssign : String)
    (htFNe : tFcntl ≠ "devnull") (htONe : tOpen ≠ "devnull") (htANe : tAssign ≠ "devnull")
    (htFLoc : ∀ rv : Int, -2147483648 ≤ rv → rv ≤ 2147483647 →
      castLocal (fnLocalTys (Curl.Code.ToolMain.tu.fns[0]!)) tFcntl (.int .i32 rv) = some (.int .i32 rv))
    (htOLoc : ∀ rv : Int, -2147483648 ≤ rv → rv ≤ 2147483647 →
      castLocal (fnLocalTys (Curl.Code.ToolMain.tu.fns[0]!)) tOpen (.int .i32 rv) = some (.int .i32 rv))
    (htALoc : ∀ rv : Int, -2147483648 ≤ rv → rv ≤ 2147483647 →
      castLocal (fnLocalTys (Curl.Code.ToolMain.tu.fns[0]!)) tAssign (.int .i32 rv) = some (.int .i32 rv))
    (htAFdNe : tAssign ≠ "fd")
    (p : AbsVal)
    (R : AbsVal → IProp L.Heap)
    (hR1 : ∀ h, R (.int .i32 1) h)
    (env : AbsEnv) :
    let checkFn := Curl.Code.ToolMain.tu.fns[0]!
    let pre : Stmt := .call (some tFcntl)
      (.addrOfFn ⟨none, "fcntl"⟩ (.int .i32) [.int .i32, .int .i32] true)
      [.intLit .i32 fdNum, .intLit .i32 1]
    let exitCond : Expr := .unary .logNot
      (.binary .eq (.var tFcntl (.int .i32)) (.unary .neg (.intLit .i32 1) (.int .i32)) (.int .i32)) (.int .i32)
    let body : Stmt := .seq
      (.seq
        (.call (some tOpen)
          (.addrOfFn ⟨none, "open"⟩ (.int .i32) [.ptr (.const_ (.int .i8)), .int .i32] true)
          [.var "devnull" (.ptr (.const_ (.int .i8))), .intLit .i32 openFlags])
        (.seq
          (.setLocal "fd" (.var tOpen (.int .i32)))
          (.setLocal tAssign (.var "fd" (.int .i32)))))
      (.ifElse (.binary .lt (.var "fd" (.int .i32)) (.intLit .i32 0) (.int .i32))
        (.returnStmt (some (.intLit .i32 1))) .skip)
    let Inv : Assert L.Heap := fun e h => e "devnull" = some p ∧ ∃ bs, L.IsRoCStr p bs h
    IProp.entails (Inv env)
      (L.wp prog checkFn
        (.whileLoop (.intLit .i32 1) (.seq pre (.seq (.ifElse exitCond .breakStmt .skip) body)))
        Inv R env) := by
  dsimp only
  let checkFn := Curl.Code.ToolMain.tu.fns[0]!
  let Inv : Assert L.Heap := fun e h => e "devnull" = some p ∧ ∃ bs, L.IsRoCStr p bs h
  apply L.wp_while_break prog checkFn _ _ _ Inv Inv R env
  intro env' h' ⟨hdev', bsCur, hro'⟩
  -- 1. `tFcntl = fcntl(fdNum, 1);`
  apply L.wp_call_ext prog checkFn (some tFcntl) ⟨none, "fcntl"⟩ (.int .i32) [.int .i32, .int .i32] true
    [.intLit .i32 fdNum, .intLit .i32 1] [.int .i32 fdNum, .int .i32 1]
    (fcntlGetfdSummary L) _ R env'
    hExtFcntl hFcntl rfl rfl rfl
    (by simp [PureEval.evalExprList, PureEval.evalExpr,
      ofIntExact_i32_of_bounds hfdLo hfdHi,
      ofIntExact_i32_of_bounds (v := 1) (by omega) (by omega)])
    (by simp)
    (fun t v hm => by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_succ_cons, List.take_zero,
        List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact evalCast_i32_of_bounds hfdLo hfdHi
      · exact evalCast_i32_of_bounds (by omega) (by omega))
    (fun d hd rv _ hpost => by
      cases hd
      rcases hpost with ⟨⟨r, rfl, hr⟩, _⟩
      rcases hr with rfl | ⟨hge0, hleMax⟩
      · exact htFLoc (-1) (by omega) (by omega)
      · have hb := i32_bounds_of_minMax (by simp [IntKind.minVal, IntKind.signed, IntKind.bits]; omega) hleMax
        exact htFLoc r hb.1 hb.2)
  refine ⟨L.sepAlg.emp, h', L.sepAlg.compat_emp_left h', (L.sepAlg.op_emp_left h').symm,
    ⟨⟨fdNum, rfl⟩, rfl⟩, ?_⟩
  intro rv hpost _ hsp
  rcases hsp with ⟨⟨r, rfl, hr⟩, rfl⟩
  rw [L.sepAlg.op_emp_right]
  let env1 := env'.update tFcntl (.int .i32 r)
  have hdev1 : env1 "devnull" = some p := by
    simp only [env1, AbsEnv.update]
    have hbeq : ("devnull" == tFcntl) = false := beq_false_of_ne htFNe.symm
    simp [hbeq, hdev']
  -- 2. Evaluate exit condition `!(tFcntl == -1)`
  rcases hr with rfl | ⟨hge0, hleMax⟩
  · -- Case `r = -1`: `!(-1 == -1)` is `0` (falsy) -> execute loop body
    refine ⟨.int .i32 0, false, ?_, rfl, ?_⟩
    · simp [PureEval.evalExpr, AbsEnv.update, PureEval.asInt?, IntKind.promote,
        ofIntExact_i32_of_bounds (v := 1) (by omega) (by omega),
        ofIntExact_i32_of_bounds (v := -1) (by omega) (by omega),
        evalIntBin_i32_eq (a := -1) (b := -1) (by omega) (by omega) (by omega) (by omega),
        PureEval.isTruthy]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      -- 3. `(tOpen = open(devnull, openFlags); fd = tOpen; tAssign = fd); if (fd < 0) return 1;`
      apply L.wp_seq prog checkFn
      apply L.wp_seq prog checkFn
      apply L.wp_call_ext prog checkFn (some tOpen) ⟨none, "open"⟩ (.int .i32)
        [.ptr (.const_ (.int .i8)), .int .i32] true
        [.var "devnull" (.ptr (.const_ (.int .i8))), .intLit .i32 openFlags]
        [p, .int .i32 openFlags]
        (openRoCStrSummary L) _ R env1
        hExtOpen hOpen rfl rfl rfl
        (by simp [PureEval.evalExprList, PureEval.evalExpr, hdev1,
          ofIntExact_i32_of_bounds hflLo hflHi])
        (by simp)
        (fun t v hm => by
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_succ_cons, List.take_zero,
            List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨htEq, hvEq⟩ | ⟨htEq, hvEq⟩
          · rw [htEq, hvEq]; exact L.isRoCStr_cast_ptr p bsCur h' (.const_ (.int .i8)) hro'
          · rw [htEq, hvEq]; exact evalCast_i32_of_bounds hflLo hflHi)
        (fun d hd rv _ hpost => by
          cases hd
          rcases hpost with ⟨⟨fdVal, rfl, hlo, hhi⟩, _⟩
          have hb := i32_bounds_of_minMax hlo hhi
          exact htOLoc fdVal hb.1 hb.2)
      refine ⟨h', L.sepAlg.emp, L.sepAlg.compat_emp_right h', (L.sepAlg.op_emp_right h').symm,
        ⟨p, openFlags, bsCur, rfl, hNoCreat, hNoTmp, hro'⟩, ?_⟩
      intro rv hpost2 _ hsp
      rcases hsp with ⟨⟨fdVal, rfl, hfdValLo, hfdValHi⟩, ⟨p', _, bs', hargEq, hro2⟩⟩
      rw [L.sepAlg.op_emp_left]
      simp only [List.cons.injEq, and_true] at hargEq
      rcases hargEq with ⟨rfl, _⟩
      have hfdB := i32_bounds_of_minMax hfdValLo hfdValHi
      let env2 := env1.update tOpen (.int .i32 fdVal)
      -- `fd = tOpen; tAssign = fd;`
      apply L.wp_seq prog checkFn
      apply L.wp_setLocal prog checkFn "fd" (.var tOpen (.int .i32)) (.int .i32 fdVal) (.int .i32 fdVal)
      · simp [PureEval.evalExpr, AbsEnv.update]
      · change PureEval.evalCast (.int .i32) (.int .i32 fdVal) = some (.int .i32 fdVal)
        exact evalCast_i32_of_bounds hfdB.1 hfdB.2
      let env3 := env2.update "fd" (.int .i32 fdVal)
      apply L.wp_setLocal prog checkFn tAssign (.var "fd" (.int .i32)) (.int .i32 fdVal) (.int .i32 fdVal)
      · simp [PureEval.evalExpr, AbsEnv.update]
      · exact htALoc fdVal hfdB.1 hfdB.2
      let env4 := env3.update tAssign (.int .i32 fdVal)
      have hdev4 : env4 "devnull" = some p := by
        have hbA : ("devnull" == tAssign) = false := beq_false_of_ne htANe.symm
        have hbO : ("devnull" == tOpen) = false := beq_false_of_ne htONe.symm
        simp [env4, env3, env2, AbsEnv.update, hbA, hbO, hdev1]
      have hfd4 : env4 "fd" = some (.int .i32 fdVal) := by
        have hbA : ("fd" == tAssign) = false := beq_false_of_ne htAFdNe.symm
        simp [env4, env3, AbsEnv.update, hbA]
      -- 4. `if (fd < 0) return 1; else skip;`
      apply L.wp_if prog checkFn _ _ _ (.int .i32 (if fdVal < 0 then 1 else 0)) (decide (fdVal < 0)) Inv R env4
      · simp [PureEval.evalExpr, hfd4,
          ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
          evalIntBin_i32_lt (b := 0) hfdB.1 hfdB.2 (by omega) (by omega)]
      · by_cases hlt : fdVal < 0 <;> simp [hlt, PureEval.isTruthy]
      · by_cases hlt : fdVal < 0
        · simp only [hlt, decide_true, ↓reduceIte]
          apply L.wp_return_expr prog checkFn (.intLit .i32 1) (.int .i32 1) (.int .i32 1)
          · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 1) (by omega) (by omega)]
          · exact evalCast_i32_of_bounds (by omega) (by omega)
          · exact hR1 hpost2
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact L.wp_skip prog checkFn Inv R env4 hpost2 ⟨hdev4, bs', hro2⟩
  · -- Case `0 ≤ r ≤ INT_MAX`: `!(r == -1)` is `1` (truthy) -> break out with `Inv`
    have hb := i32_bounds_of_minMax (by simp [IntKind.minVal, IntKind.signed, IntKind.bits]; omega) hleMax
    have hne : (r == -1) = false := beq_false_of_ne (by omega)
    refine ⟨.int .i32 1, true, ?_, rfl, hdev1, bsCur, hro'⟩
    simp [PureEval.evalExpr, AbsEnv.update, PureEval.asInt?, IntKind.promote,
      ofIntExact_i32_of_bounds (v := 1) (by omega) (by omega),
      ofIntExact_i32_of_bounds (v := -1) (by omega) (by omega),
      evalIntBin_i32_eq (a := r) (b := -1) hb.1 hb.2 (by omega) (by omega),
      hne, PureEval.isTruthy]

/-- Full opaque-barrier verification of `static int main_checkfds(void)` for ANY linked `Program`
containing `ToolMain.tu.fns[0]!` and keeping POSIX `fcntl`/`open` external. -/
theorem main_checkfds_valid (L : CProgramLogic) (prog : Program)
    (hFind : prog.findFn? (Curl.Code.ToolMain.tu.fns[0]!).sym = some (Curl.Code.ToolMain.tu.fns[0]!))
    (hDevnull : devnullBytes ∈ Core.collectProgStrs prog)
    (hExtFcntl : prog.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : prog.findFn? ⟨none, "open"⟩ = none)
    (hFcntl : L.ExtValid "fcntl" (fcntlGetfdSummary L))
    (hOpen : L.ExtValid "open" (openRoCStrSummary L)) :
    L.FnValid prog (Curl.Code.ToolMain.tu.fns[0]!).sym (mainCheckfdsSummary L) := by
  let checkFn := Curl.Code.ToolMain.tu.fns[0]!
  apply L.fnValid_of_wp prog checkFn (mainCheckfdsSummary L) hFind rfl rfl rfl rfl
  intro args _ _
  dsimp only
  intro h hpre
  rcases hpre with ⟨rfl, rfl⟩
  let initEnv : AbsEnv := fun name => ((checkFn.params.map (·.1)).zip ([] : List AbsVal)).lookup name
  let R : AbsVal → IProp L.Heap := (mainCheckfdsSummary L).post []
  have hR1 : ∀ h', R (.int .i32 1) h' := fun _ => Or.inr rfl
  -- `const char * const devnull = "/dev/null";`
  apply L.wp_seq prog checkFn
  apply L.wp_setLocal_strLit prog checkFn "devnull" devnullBytes _ R initEnv hDevnull (fun _ => rfl)
  intro p hro _ hIsRo
  rw [L.sepAlg.op_emp_left]
  let env0 := initEnv.update "devnull" p
  have hdev0 : env0 "devnull" = some p := rfl
  -- Loop 1: STDIN (fd 0, __t0/__t1/__t2, O_RDONLY=0)
  apply L.wp_seq prog checkFn
  have hLoop0 := checkfd_loop_wp L prog hExtFcntl hExtOpen hFcntl hOpen
    0 0 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    "__t0" "__t1" "__t2" (by decide) (by decide) (by decide)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (by decide) p R hR1 env0 hro ⟨hdev0, devnullBytes, hIsRo⟩
  refine L.wp_conseq prog checkFn _ _ _ _ _ env0 ?_ (fun _ => IProp.entails_refl _) hro hLoop0
  intro env1 h1 hInv1
  -- Loop 2: STDOUT (fd 1, __t3/__t4/__t5, O_WRONLY=1)
  apply L.wp_seq prog checkFn
  have hLoop1 := checkfd_loop_wp L prog hExtFcntl hExtOpen hFcntl hOpen
    1 1 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    "__t3" "__t4" "__t5" (by decide) (by decide) (by decide)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (by decide) p R hR1 env1 h1 hInv1
  refine L.wp_conseq prog checkFn _ _ _ _ _ env1 ?_ (fun _ => IProp.entails_refl _) h1 hLoop1
  intro env2 h2 hInv2
  -- Loop 3: STDERR (fd 2, __t6/__t7/__t8, O_WRONLY=1)
  apply L.wp_seq prog checkFn
  have hLoop2 := checkfd_loop_wp L prog hExtFcntl hExtOpen hFcntl hOpen
    2 1 (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
    "__t6" "__t7" "__t8" (by decide) (by decide) (by decide)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (fun rv hlo hhi => evalCast_i32_of_bounds hlo hhi)
    (by decide) p R hR1 env2 h2 hInv2
  refine L.wp_conseq prog checkFn _ _ _ _ _ env2 ?_ (fun _ => IProp.entails_refl _) h2 hLoop2
  intro env3 h3 _
  -- `return 0;`
  apply L.wp_return_expr prog checkFn (.intLit .i32 0) (.int .i32 0) (.int .i32 0)
  · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega)]
  · exact evalCast_i32_of_bounds (by omega) (by omega)
  · exact Or.inl rfl

/-! ## Part 2: Verification of `int main(int argc, char **argv)` Contract -/

/-- Full opaque-barrier verification of real `curl/src/tool_main.c:main(int argc, char **argv)`
against external `Curl.Code.mainContract` (`requires argc >= 0 && posix_argv(argc, argv); ensures true;`).
Directly discharges both `main_checkfds` and `src/tool_stderr.c:tool_init_stderr`. -/
theorem tool_main_contract_valid (L : CProgramLogic) (prog : Program)
    (hFindCheck : prog.findFn? (Curl.Code.ToolMain.tu.fns[0]!).sym = some (Curl.Code.ToolMain.tu.fns[0]!))
    (hFindMain : prog.findFn? (Curl.Code.ToolMain.tu.fns[1]!).sym = some (Curl.Code.ToolMain.tu.fns[1]!))
    (hFindInitStderr : prog.findFn? (Curl.Code.ToolStderr.tu.fns[0]!).sym = some (Curl.Code.ToolStderr.tu.fns[0]!))
    (hStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false ∧ g.initBytes? = none ∧ g.init? = none)
    (hToolStderrGlob : ∃ g ∈ Core.allInitGlobals prog,
      g.sym = ⟨none, "tool_stderr"⟩ ∧ g.ty = ToolStderr.filePtrTy ∧ g.isConst = false)
    (hDevnull : devnullBytes ∈ Core.collectProgStrs prog)
    (hOutOfFds : outOfFdsBytes ∈ Core.collectProgStrs prog)
    (hExtFcntl : prog.findFn? ⟨none, "fcntl"⟩ = none)
    (hExtOpen : prog.findFn? ⟨none, "open"⟩ = none)
    (hExtSignal : prog.findFn? ⟨none, "signal"⟩ = none)
    (hFcntl : L.ExtValid "fcntl" (fcntlGetfdSummary L))
    (hOpen : L.ExtValid "open" (openRoCStrSummary L))
    (hSignal : L.ExtValid "signal" (signalIgnSummary L))
    (deps : ToolMainInternalDeps L prog) :
    L.ContractHolds prog Curl.Code.mainContract := by
  letI : SepAlg L.Heap := L.sepAlg
  let mainFn := Curl.Code.ToolMain.tu.fns[1]!
  let checkFn := Curl.Code.ToolMain.tu.fns[0]!
  let mainContract := Curl.Code.mainContract
  have hCheckValid : L.FnValid prog checkFn.sym (mainCheckfdsSummary L) :=
    main_checkfds_valid L prog hFindCheck hDevnull hExtFcntl hExtOpen hFcntl hOpen
  have hInitStderrValid :
      L.FnValid prog ⟨none, "tool_init_stderr"⟩ (ToolStderr.toolInitStderrGlobalSummary L prog.tags) :=
    ToolStderr.tool_init_stderr_valid L prog hFindInitStderr
  apply L.contract_of_wp_globals prog mainFn mainContract hFindMain rfl rfl rfl
  intro args hlen hcast
  dsimp only
  match args with
  | [a0, a1] =>
    let SPre : IProp L.Heap := L.SpecPred [a0, a1] none mainContract.pre
    let StdReady : IProp L.Heap := stdErrReady L prog.tags
    let StdErrPre : IProp L.Heap := fun h =>
      ∃ fp : AbsVal, PureEval.evalCast ToolStderr.filePtrTy fp = some fp ∧
        (L.GlobalPointsTo prog.tags ⟨none, "stderr"⟩ ToolStderr.filePtrTy (some fp) ∗
         L.GlobalPointsTo prog.tags ⟨none, "tool_stderr"⟩ ToolStderr.filePtrTy none) h
    let Rpost : AbsVal → IProp L.Heap := fun rv =>
      (fun _ => True) ∗ L.SpecPred [a0, a1] (some rv) mainContract.post
    have hRpost : ∀ rv h', Rpost rv h' := by
      intro rv h'
      refine ⟨h', L.sepAlg.emp, L.sepAlg.compat_emp_right h', (L.sepAlg.op_emp_right h').symm, trivial, ?_⟩
      exact L.specPred_pure_intro [a0, a1] (some rv) .tt (Or.inl rfl) trivial L.sepAlg.emp trivial
    let initEnv : AbsEnv := fun name => ((mainFn.params.map (·.1)).zip [a0, a1]).lookup name
    intro h hInit
    -- 1. `CURLcode result = CURLE_OK;` (`result = (u32)0`)
    apply L.wp_seq prog mainFn
    apply L.wp_setLocal prog mainFn "result" (.cast (.int .u32) (.intLit .i32 0)) (.int .u32 0) (.int .u32 0)
    · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
        PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast, PureEval.normInt]
    · exact evalCast_u32_of_bounds (by omega) (by omega)
    let env1 := initEnv.update "result" (.int .u32 0)
    -- 2. `do {} while (0);` (platform init macro no-op on Linux)
    apply L.wp_seq prog mainFn
    apply noop_do_while_zero_wp L prog mainFn _ Rpost env1
    -- 3. `tool_init_stderr();` — discharged directly using verified `ToolStderr.tool_init_stderr_valid`!
    apply L.wp_seq prog mainFn
    have hSplit1 : (L.StackFuel 1 ∗ (StdErrPre ∗ (L.StackFuel 62 ∗ (SPre ∗ fun _ => True)))) h := by
      have hG := IProp.sep_mono (IProp.entails_refl (L.StackFuel 63))
        (IProp.sep_mono (split_stderr_globals L prog hStderrGlob hToolStderrGlob) (IProp.entails_refl SPre))
        h hInit
      have hF := sep_split_fuel63 L ((StdErrPre ∗ fun _ => True) ∗ SPre) hG
      refine IProp.sep_mono (IProp.entails_refl (L.StackFuel 1)) ?_ h hF
      intro hx hxH
      have hA := IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
        (IProp.sep_assoc_l StdErrPre (fun _ => True) SPre) hx hxH
      have hB := IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
        (IProp.sep_mono (IProp.entails_refl StdErrPre) (IProp.sep_comm (fun _ => True) SPre)) hx hA
      have hC := IProp.sep_assoc_r (L.StackFuel 62) StdErrPre (SPre ∗ fun _ => True) hx hB
      have hD := IProp.sep_mono (IProp.sep_comm (L.StackFuel 62) StdErrPre)
        (IProp.entails_refl (SPre ∗ fun _ => True)) hx hC
      exact IProp.sep_assoc_l StdErrPre (L.StackFuel 62) (SPre ∗ fun _ => True) hx hD
    apply L.wp_call_internal prog mainFn none ⟨none, "tool_init_stderr"⟩ .void [] [] []
      (ToolStderr.toolInitStderrGlobalSummary L prog.tags) _ Rpost env1
      hInitStderrValid rfl rfl rfl rfl (fun _ => rfl) (by simp) (fun _ hd => by cases hd)
    refine IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
      (IProp.sep_mono (fun _ hs => ⟨rfl, hs⟩) ?_) h hSplit1
    intro hRem1 hRem1H rv1 hRet1 hc1 ⟨hf1', hPost1, hc1', heq1', hF1', ⟨_, hStdReady⟩⟩
    have hState1 : (L.StackFuel 63 ∗ (StdReady ∗ (SPre ∗ fun _ => True))) (L.sepAlg.op hRem1 hRet1) :=
      sep_merge_fuel63_frame L (SPre ∗ fun _ => True) StdReady hc1 hRem1H
        ⟨hf1', hPost1, hc1', heq1', hF1', hStdReady⟩
    -- 4. `if (main_checkfds()) { errorf("out of file descriptors"); return CURLE_FAILED_INIT; }`
    apply L.wp_seq prog mainFn
    apply L.wp_seq prog mainFn
    have hSplit2 := sep_split_fuel63 L (StdReady ∗ (SPre ∗ fun _ => True)) hState1
    apply L.wp_call_internal prog mainFn (some "__t0") checkFn.sym (.int .i32) [] [] []
      (mainCheckfdsSummary L) _ Rpost env1
      hCheckValid rfl rfl rfl rfl (fun h => by cases h) (by simp)
      (fun d hd rv _ hpost => by
        cases hd
        rcases hpost with rfl | rfl
        · exact evalCast_i32_of_bounds (by omega) (by omega)
        · exact evalCast_i32_of_bounds (by omega) (by omega))
    refine IProp.sep_mono (IProp.entails_refl _) ?_ _ hSplit2
    intro hRem2 hRem2H
    refine ⟨L.sepAlg.emp, hRem2, L.sepAlg.compat_emp_left hRem2, (L.sepAlg.op_emp_left hRem2).symm,
      ⟨rfl, rfl⟩, ?_⟩
    intro rv2 hRet2 hc2 ⟨hf1_2, hPost2, hc2', heq2', hF1_2, hCheckRes⟩
    have hState2 : (L.StackFuel 63 ∗ ((StdReady ∗ SPre) ∗ fun _ => True))
        (L.sepAlg.op hRem2 hRet2) := by
      have hM := sep_merge_fuel63_frame L (StdReady ∗ (SPre ∗ fun _ => True)) (fun _ => True) hc2 hRem2H
        ⟨hf1_2, hPost2, hc2', heq2', hF1_2, trivial⟩
      refine IProp.sep_mono (IProp.entails_refl (L.StackFuel 63)) ?_ _ hM
      intro hx hxH
      have h1 := IProp.sep_comm (fun _ => True) (StdReady ∗ (SPre ∗ fun _ => True)) hx hxH
      have h2 := IProp.sep_mono (IProp.sep_assoc_r StdReady SPre (fun _ => True))
        (IProp.entails_refl (fun _ => True)) hx h1
      have h3 := IProp.sep_assoc_l (StdReady ∗ SPre) (fun _ => True) (fun _ => True) hx h2
      exact IProp.sep_mono (IProp.entails_refl (StdReady ∗ SPre)) (fun _ _ => trivial) hx h3
    let env2 := env1.update "__t0" rv2
    rcases hCheckRes with rfl | rfl
    · -- Case `__t0 = 0`: branch not taken (`skip`), continue to `signal`
      apply L.wp_if prog mainFn (.var "__t0" (.int .i32)) _ .skip (.int .i32 0) false _ Rpost env2
      · simp [PureEval.evalExpr, env2, AbsEnv.update]
      · rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply L.wp_skip prog mainFn
      -- 5. `__t1 = signal(SIGPIPE, SIG_IGN);`
      apply L.wp_seq prog mainFn
      let sigFnTy : CTy := .fnPtr .void [.int .i32] false
      let sigIgnVal : AbsVal := .fnPtr ⟨some "__posix__", "SIG_IGN"⟩ sigFnTy
      apply L.wp_call_ext prog mainFn (some "__t1") ⟨none, "signal"⟩ sigFnTy [.int .i32, sigFnTy] false
        [.intLit .i32 13, .cast sigFnTy (.intLit .i32 1)]
        [.int .i32 13, sigIgnVal]
        (signalIgnSummary L) _ Rpost env2
        hExtSignal hSignal rfl rfl rfl rfl rfl
        (fun t v hm => by
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.take_succ_cons, List.take_zero,
            List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact evalCast_i32_of_bounds (by omega) (by omega)
          · rfl)
        (fun d hd rv _ hpost => by
          cases hd
          rcases hpost with ⟨rfl | ⟨s, sig, rfl, hsig⟩, _⟩
          · rfl
          · change PureEval.evalCast (.fnPtr .void [.int .i32] false) (.fnPtr s sig) = some (.fnPtr s sig)
            simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, hsig])
      refine ⟨L.sepAlg.emp, L.sepAlg.op hRem2 hRet2, L.sepAlg.compat_emp_left _,
        (L.sepAlg.op_emp_left _).symm, ⟨⟨13, sigFnTy, rfl, rfl⟩, rfl⟩, ?_⟩
      intro rvSig _ _ hsp
      rcases hsp with ⟨_, rfl⟩
      rw [L.sepAlg.op_emp_right]
      let env2s := env2.update "__t1" rvSig
      -- 6. `do {} while (0);` (second platform macro no-op)
      apply L.wp_seq prog mainFn
      apply noop_do_while_zero_wp L prog mainFn _ Rpost env2s
      -- 7. `__t2 = globalconf_init(); result = __t2; __t3 = result;`
      apply L.wp_seq prog mainFn
      apply L.wp_seq prog mainFn
      have hSplit3 : (L.StackFuel 1 ∗ ((L.StackFuel 62 ∗ StdReady) ∗ (SPre ∗ fun _ => True)))
          (L.sepAlg.op hRem2 hRet2) := by
        have h1 := sep_split_fuel63 L ((StdReady ∗ SPre) ∗ fun _ => True) hState2
        have h2 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
          (IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
            (IProp.sep_assoc_l StdReady SPre (fun _ => True))) _ h1
        exact IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
          (IProp.sep_assoc_r (L.StackFuel 62) StdReady (SPre ∗ fun _ => True)) _ h2
      apply L.wp_call_internal prog mainFn (some "__t2") ⟨none, "globalconf_init"⟩ (.int .u32) [] [] []
        (globalconfInitSummary L prog.tags deps.GlobalReady) _ Rpost env2s
        deps.hGlobalInit rfl rfl rfl rfl (fun h => by cases h) (by simp)
        (fun d hd rv _ hpost => by
          cases hd
          rcases hpost with ⟨r, rfl, hlo, hhi, _⟩
          have hb := u32_bounds_of_max hlo hhi
          exact evalCast_u32_of_bounds hb.1 hb.2)
      refine IProp.sep_mono (IProp.entails_refl _) (IProp.sep_mono (fun _ h62s => ⟨rfl, h62s⟩) ?_) _ hSplit3
      intro hFrame3 hFrame3H rv3 hRet3 hc3 hsp3
      rcases hsp3 with ⟨hf1_3, hPost3, hc3', heq3', hF1_3, ⟨resInit, rfl, hResLo, hResHi, h62Glb⟩⟩
      have hResB := u32_bounds_of_max hResLo hResHi
      have hState3 : (L.StackFuel 63 ∗
          ((if resInit = 0 then deps.GlobalReady else fun _ => True) ∗ (SPre ∗ fun _ => True)))
          (L.sepAlg.op hFrame3 hRet3) :=
        sep_merge_fuel63 L (if resInit = 0 then deps.GlobalReady else fun _ => True) (SPre ∗ fun _ => True)
          hc3 hFrame3H ⟨hf1_3, hPost3, hc3', heq3', hF1_3, h62Glb⟩
      let env3a := env2s.update "__t2" (.int .u32 resInit)
      apply L.wp_seq prog mainFn
      apply L.wp_setLocal prog mainFn "result" (.var "__t2" (.int .u32)) (.int .u32 resInit) (.int .u32 resInit)
      · simp [PureEval.evalExpr, AbsEnv.update]
      · exact evalCast_u32_of_bounds hResB.1 hResB.2
      let env3b := env3a.update "result" (.int .u32 resInit)
      apply L.wp_setLocal prog mainFn "__t3" (.var "result" (.int .u32)) (.int .u32 resInit) (.int .u32 resInit)
      · simp [PureEval.evalExpr, AbsEnv.update]
      · exact evalCast_u32_of_bounds hResB.1 hResB.2
      let env3 := env3b.update "__t3" (.int .u32 resInit)
      have hRes3 : env3 "result" = some (.int .u32 resInit) := rfl
      have hArgc3 : env3 "argc" = some a0 := rfl
      have hArgv3 : env3 "argv" = some a1 := rfl
      -- 8. `if (!result) { result = operate(argc, argv); globalconf_free(); }`
      apply L.wp_seq prog mainFn
      by_cases hZero : resInit = 0
      · subst hZero
        simp only [↓reduceIte] at hState3
        apply L.wp_if prog mainFn (.unary .logNot (.var "result" (.int .u32)) (.int .i32)) _ .skip
          (.int .i32 1) true _ Rpost env3
        · simp [PureEval.evalExpr, hRes3, PureEval.isTruthy]
        · rfl
        simp only [↓reduceIte]
        -- 8a. `__t4 = operate(argc, argv); result = __t4; __t5 = result;`
        apply L.wp_seq prog mainFn
        apply L.wp_seq prog mainFn
        have hSplit4 : (L.StackFuel 1 ∗ ((L.StackFuel 62 ∗ (deps.GlobalReady ∗ SPre)) ∗ fun _ => True))
            (L.sepAlg.op hFrame3 hRet3) := by
          have h1 := sep_split_fuel63 L (deps.GlobalReady ∗ (SPre ∗ fun _ => True)) hState3
          have h2 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
            (IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
              (IProp.sep_assoc_r deps.GlobalReady SPre (fun _ => True))) _ h1
          exact IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
            (IProp.sep_assoc_r (L.StackFuel 62) (deps.GlobalReady ∗ SPre) (fun _ => True)) _ h2
        apply L.wp_call_internal prog mainFn (some "__t4") ⟨none, "operate"⟩ (.int .u32)
          [.int .i32, .ptr (.ptr (.int .i8))]
          [.var "argc" (.int .i32), .var "argv" (.ptr (.ptr (.int .i8)))]
          [a0, a1]
          (operateSummary L deps.GlobalReady) _ Rpost env3
          deps.hOperate rfl rfl
          (by simp [PureEval.evalExprList, PureEval.evalExpr, hArgc3, hArgv3])
          rfl (fun h => by cases h) hcast
          (fun d hd rv _ hpost => by
            cases hd
            rcases hpost with ⟨r, rfl, hlo, hhi, _⟩
            have hb := u32_bounds_of_max hlo hhi
            exact evalCast_u32_of_bounds hb.1 hb.2)
        refine IProp.sep_mono (IProp.entails_refl _) (IProp.sep_mono (IProp.entails_refl _) ?_) _ hSplit4
        intro hFrame4 hFrame4H rv4 hRet4 hc4 hsp4
        rcases hsp4 with ⟨hf1_4, hPost4, hc4', heq4', hF1_4, ⟨resOp, rfl, hOpLo, hOpHi, h62Glb2⟩⟩
        have hOpB := u32_bounds_of_max hOpLo hOpHi
        have hState4 : (L.StackFuel 63 ∗ (deps.GlobalReady ∗ fun _ => True)) (L.sepAlg.op hFrame4 hRet4) :=
          sep_merge_fuel63 L deps.GlobalReady (fun _ => True) hc4 hFrame4H
            ⟨hf1_4, hPost4, hc4', heq4', hF1_4, h62Glb2⟩
        let env4a := env3.update "__t4" (.int .u32 resOp)
        apply L.wp_seq prog mainFn
        apply L.wp_setLocal prog mainFn "result" (.var "__t4" (.int .u32)) (.int .u32 resOp) (.int .u32 resOp)
        · simp [PureEval.evalExpr, AbsEnv.update]
        · exact evalCast_u32_of_bounds hOpB.1 hOpB.2
        let env4b := env4a.update "result" (.int .u32 resOp)
        apply L.wp_setLocal prog mainFn "__t5" (.var "result" (.int .u32)) (.int .u32 resOp) (.int .u32 resOp)
        · simp [PureEval.evalExpr, AbsEnv.update]
        · exact evalCast_u32_of_bounds hOpB.1 hOpB.2
        let env4 := env4b.update "__t5" (.int .u32 resOp)
        -- 8b. `globalconf_free();`
        have hSplit5 : (L.StackFuel 1 ∗ ((L.StackFuel 62 ∗ deps.GlobalReady) ∗ fun _ => True))
            (L.sepAlg.op hFrame4 hRet4) := by
          have h1 := sep_split_fuel63 L (deps.GlobalReady ∗ fun _ => True) hState4
          exact IProp.sep_mono (IProp.entails_refl (L.StackFuel 1))
            (IProp.sep_assoc_r (L.StackFuel 62) deps.GlobalReady (fun _ => True)) _ h1
        apply L.wp_call_internal prog mainFn none ⟨none, "globalconf_free"⟩ .void [] [] []
          (globalconfFreeSummary L deps.GlobalReady) _ Rpost env4
          deps.hGlobalFree rfl rfl rfl rfl (fun _ => rfl) (by simp) (fun _ hd => by cases hd)
        refine IProp.sep_mono (IProp.entails_refl _) (IProp.sep_mono (fun _ h62g => ⟨rfl, h62g⟩) ?_) _ hSplit5
        intro hFrame5 _ _ hRet5 _ _
        -- 9a. `return (int)result;`
        apply L.wp_return_expr prog mainFn
          (.cast (.int .i32) (.var "result" (.int .u32)))
          (.int .i32 (PureEval.normInt .i32 resOp))
          (.int .i32 (PureEval.normInt .i32 resOp))
        · simp [PureEval.evalExpr, env4, env4b, AbsEnv.update,
            PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast]
        · exact evalCast_i32_normInt resOp
        · exact hRpost _ _
      · -- Case `resInit ≠ 0`: `!result` is `0` (falsy) -> skip `operate`/`globalconf_free`
        apply L.wp_if prog mainFn (.unary .logNot (.var "result" (.int .u32)) (.int .i32)) _ .skip
          (.int .i32 0) false _ Rpost env3
        · have hne : (resInit != 0) = true := bne_iff_ne.mpr hZero
          simp [PureEval.evalExpr, hRes3, PureEval.isTruthy, hne]
        · rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply L.wp_skip prog mainFn
        -- 9b. `return (int)result;`
        apply L.wp_return_expr prog mainFn
          (.cast (.int .i32) (.var "result" (.int .u32)))
          (.int .i32 (PureEval.normInt .i32 resInit))
          (.int .i32 (PureEval.normInt .i32 resInit))
        · simp [PureEval.evalExpr, hRes3,
            PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast]
        · exact evalCast_i32_normInt resInit
        · exact hRpost _ _
    · -- Case `__t0 = 1`: branch taken -> `errorf("out of file descriptors"); return 2;`
      apply L.wp_if prog mainFn (.var "__t0" (.int .i32)) _ .skip (.int .i32 1) true _ Rpost env2
      · simp [PureEval.evalExpr, env2, AbsEnv.update]
      · rfl
      simp only [↓reduceIte]
      apply L.wp_seq prog mainFn
      have hSplitErr := sep_split_fuel63 L ((StdReady ∗ SPre) ∗ fun _ => True) hState2
      apply L.wp_call_internal_str1 prog mainFn ⟨none, "errorf"⟩ .void (.ptr (.const_ (.int .i8)))
        outOfFdsBytes (errorfSummary L prog.tags) _ Rpost env2
        deps.hErrorf rfl rfl rfl hOutOfFds (fun _ => rfl)
      refine IProp.sep_mono (IProp.entails_refl (L.StackFuel 1)) ?_ _ hSplitErr
      intro hErr hErrH vMsg hMsg hcMsg hIsMsg
      have hComb : ((L.StackFuel 62 ∗ (StdReady ∗ L.IsRoCStr vMsg outOfFdsBytes)) ∗
          (SPre ∗ fun _ => True)) (L.sepAlg.op hErr hMsg) := by
        have h0 : ((L.StackFuel 62 ∗ ((StdReady ∗ SPre) ∗ fun _ => True)) ∗
            L.IsRoCStr vMsg outOfFdsBytes) (L.sepAlg.op hErr hMsg) :=
          ⟨hErr, hMsg, hcMsg, rfl, hErrH, hIsMsg⟩
        have h1 := IProp.sep_mono
          (IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
            (IProp.sep_assoc_l StdReady SPre (fun _ => True)))
          (IProp.entails_refl _) _ h0
        have h2 := IProp.sep_assoc_l (L.StackFuel 62) (StdReady ∗ (SPre ∗ fun _ => True))
          (L.IsRoCStr vMsg outOfFdsBytes) _ h1
        have h3 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
          (IProp.sep_assoc_l StdReady (SPre ∗ fun _ => True) (L.IsRoCStr vMsg outOfFdsBytes)) _ h2
        have h4 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
          (IProp.sep_mono (IProp.entails_refl StdReady)
            (IProp.sep_comm (SPre ∗ fun _ => True) (L.IsRoCStr vMsg outOfFdsBytes))) _ h3
        have h5 := IProp.sep_mono (IProp.entails_refl (L.StackFuel 62))
          (IProp.sep_assoc_r StdReady (L.IsRoCStr vMsg outOfFdsBytes) (SPre ∗ fun _ => True)) _ h4
        exact IProp.sep_assoc_r (L.StackFuel 62) (StdReady ∗ L.IsRoCStr vMsg outOfFdsBytes)
          (SPre ∗ fun _ => True) _ h5
      refine IProp.sep_mono (fun _ hpre => ⟨vMsg, outOfFdsBytes, rfl, by decide, hpre⟩) ?_ _ hComb
      intro hk _ _ hRetErr _ _
      -- `return 2;`
      apply L.wp_return_expr prog mainFn (.intLit .i32 2) (.int .i32 2) (.int .i32 2)
      · simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 2) (by omega) (by omega)]
      · exact evalCast_i32_of_bounds (by omega) (by omega)
      · exact hRpost _ _
  | [] | [_] | _ :: _ :: _ :: _ => simp [mainContract, Curl.Code.mainContract] at hlen

end Curl.Proof.ToolMain
