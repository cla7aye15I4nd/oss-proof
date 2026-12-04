import SepLogic.PCM.AutoPCM
import C99.DSL

/-!
# End-to-End Automated Verification Suite for `SepLogic.PCM.AutoPCM`

Project-agnostic verification tests exercising all `SepLogic.PCM` automated proving engines:
1. `pcm_auto_leaf` — scalar leaf functions, `switch` tables, `modEq` (`%=`), and **`const char *`
   string-literal APIs with M8 `CStrVal` postconditions**!
2. `pcm_auto_accessor` — arbitrary-offset struct/union getters, setters, initializers,
   null-guarded getters (`OptStruct`), global getters & **global setters** (`PointsToRW`),
   and **partial-struct access on structs containing untouched nested arrays/bitfields**!
3. `pcm_auto_wrapper` — multi-arg call forwarding (`WP.call_args_pcm`).
4. `pcm_auto_loop` — arbitrary-offset byte-fill loop (`OptUninitSlice → OptBytesSliceRW`)
   allowing **`n = 0 → NULL`** (directly fixing **M3 + M4**!), plus `WP.entry_adequacy`
   deriving `C99.Sem.Safe`.
-/

namespace SepLogic.PCM.AutoPCMTests

open Machine C99 C99.Sem C99.Spec C99.DSL SepLogic.PCM

/-- A realistic struct containing untouched nested arrays and bitfields alongside scalar/pointer
fields — demonstrating that `SepLogic.PCM` field-level `PointsTo` completely bypasses whole-struct
rejection on untouched aggregates/bitfields! -/
def sComplex : TagDef :=
  .structDef
    [ ("head", .ptr .void)
    , ("flags", .bitField (.int .u32) 3 0)
    , ("pad", .array (.int .u8) (some 16))
    , ("count", .int .u64)
    ]

def sRange : TagDef :=
  .structDef
    [ ("begin", .int .u64)
    , ("end", .int .u64)
    ]

private def fnLeafMod : FnDef :=
  { name := "leaf_mod"
    retTy := .int .u32
    params := [{ name := "a", ty := .int .u32 }, { name := "b", ty := .int .u32 }]
    body := .block
      [ .expr (.assign .modEq (.var "a") (.lit 65521 .u32))
      , .returnStmt (some (.binary .add (.var "a") (.var "b")))
      ] }

private def fnSwitchStr : FnDef :=
  { name := "err_str"
    retTy := .ptr (.const_ (.int .i8))
    params := [{ name := "code", ty := .int .i32 }]
    body := .block
      [ .switchStmt (.var "code") (.block
          [ .caseStmt 0 (.returnStmt (some (.strLit "OK")))
          , .caseStmt (-1) (.returnStmt (some (.strLit "ERR")))
          , .defaultStmt (.returnStmt (some (.strLit "UNKNOWN")))
          ])
      ] }

private def fnGetCount : FnDef :=
  { name := "get_count"
    retTy := .int .u64
    params := [{ name := "p", ty := .ptr (.const_ (.structTy "complex_s")) }]
    body := .block
      [ .returnStmt (some (.arrow (.var "p") "count"))
      ] }

private def fnGetHeadOpt : FnDef :=
  { name := "get_head_opt"
    retTy := .ptr .void
    params := [{ name := "p", ty := .ptr (.const_ (.structTy "complex_s")) }]
    body := .block
      [ .ifStmt (.unary .logNot (.var "p")) (.returnStmt (some (.cast (.ptr .void) (.lit 0 .i32)))) none
      , .returnStmt (some (.arrow (.var "p") "head"))
      ] }

private def fnInitRange : FnDef :=
  { name := "init_range"
    retTy := .void
    params :=
      [ { name := "r", ty := .ptr (.structTy "range_s") }
      , { name := "b", ty := .int .u64 }
      , { name := "e", ty := .int .u64 }
      ]
    body := .block
      [ .expr (.assign .eq (.arrow (.var "r") "begin") (.var "b"))
      , .expr (.assign .eq (.arrow (.var "r") "end") (.var "e"))
      ] }

private def fnRangeEq : FnDef :=
  { name := "range_eq"
    retTy := .int .i32
    params :=
      [ { name := "a", ty := .ptr (.const_ (.structTy "range_s")) }
      , { name := "b", ty := .ptr (.const_ (.structTy "range_s")) }
      ]
    body := .block
      [ .returnStmt (some (.logAnd
          (.binary .eq (.arrow (.var "a") "begin") (.arrow (.var "b") "begin"))
          (.binary .eq (.arrow (.var "a") "end") (.arrow (.var "b") "end"))))
      ] }

private def fnSetGlobal : FnDef :=
  { name := "set_level"
    retTy := .void
    params := [{ name := "lvl", ty := .int .i32 }]
    body := .block
      [ .expr (.assign .eq (.var "g_level") (.var "lvl"))
      ] }

private def fnForward : FnDef :=
  { name := "fwd_mod"
    retTy := .int .u32
    params := [{ name := "x", ty := .int .u32 }]
    body := .block
      [ .returnStmt (some (.call (.var "leaf_mod") [.var "x", .lit 7 .u32]))
      ] }

private def fnFillBytes : FnDef :=
  { name := "fill_bytes"
    retTy := .void
    params :=
      [ { name := "dst", ty := .ptr (.int .u8) }
      , { name := "v", ty := .int .u8 }
      , { name := "n", ty := .int .u64 }
      ]
    body := .block
      [ .decl { name := "i", ty := .int .u64, init? := some (.expr (.lit 0 .u64)) }
      , .whileStmt (.binary .lt (.var "i") (.var "n")) (.block
          [ .expr (.assign .eq (.index (.var "dst") (.var "i")) (.var "v"))
          , .expr (.incDec .preInc (.var "i"))
          ])
      ] }

def testTags : TypeEnv :=
  [("complex_s", sComplex), ("range_s", sRange)]

def testProg : Prog :=
  { tags := testTags
    globals := []
    globalEnv := [("g_level", 10, .int .i32)]
    fnProtos := fun s =>
      match s with
      | "leaf_mod" => some (.int .u32, [.int .u32, .int .u32], false)
      | "err_str" => some (.ptr (.const_ (.int .i8)), [.int .i32], false)
      | "get_count" => some (.int .u64, [.ptr (.const_ (.structTy "complex_s"))], false)
      | "get_head_opt" => some (.ptr .void, [.ptr (.const_ (.structTy "complex_s"))], false)
      | "init_range" => some (.void, [.ptr (.structTy "range_s"), .int .u64, .int .u64], false)
      | "range_eq" => some (.int .i32, [.ptr (.const_ (.structTy "range_s")), .ptr (.const_ (.structTy "range_s"))], false)
      | "set_level" => some (.void, [.int .i32], false)
      | "fwd_mod" => some (.int .u32, [.int .u32], false)
      | "fill_bytes" => some (.void, [.ptr (.int .u8), .int .u8, .int .u64], false)
      | _ => none
    fns := fun s =>
      match s with
      | "leaf_mod" => some fnLeafMod
      | "err_str" => some fnSwitchStr
      | "get_count" => some fnGetCount
      | "get_head_opt" => some fnGetHeadOpt
      | "init_range" => some fnInitRange
      | "range_eq" => some fnRangeEq
      | "set_level" => some fnSetGlobal
      | "fwd_mod" => some fnForward
      | "fill_bytes" => some fnFillBytes
      | _ => none
    fnStatics := fun _ => [] }

/-! ### Test 1: Leaf scalar with `%=` (`modEq`) via `pcm_auto_leaf` -/

private def specLeafMod : PCMFnSpec where
  paramTys := [.int .u32, .int .u32]
  retTy := .int .u32
  ghost := Unit
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u32) rv⌝

private theorem valid_leafMod (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "leaf_mod" specLeafMod := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_auto_leaf

/-! ### Test 2: Switch returning `const char *` with **M8** `CStrVal` postcondition! -/

private def specSwitchStr : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .ptr (.const_ (.int .i8))
  ghost := Unit
  pre := fun _ _ => pemp
  post := fun _ _ rv => pexists fun bs => CStrVal rv Frac.full bs

private theorem valid_switchStr (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "err_str" specSwitchStr := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_auto_leaf

/-! ### Test 3: Partial-struct getter on a struct with untouched bitfield & nested array at arbitrary offset `o`! -/

derive_c_layout layoutComplex in testProg.tags type (.structTy "complex_s")
derive_c_layout layoutRange in testProg.tags type (.structTy "range_s")

private abbrev field_complex_count := @layoutComplex_field_count
private abbrev field_complex_head := @layoutComplex_field_head
private abbrev field_range_begin := @layoutRange_field_begin
private abbrev field_range_end := @layoutRange_field_end

private def specGetCount : PCMFnSpec where
  paramTys := [.ptr (.const_ (.structTy "complex_s"))]
  retTy := .int .u64
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo testProg.tags g.1 (g.2.1 + 32) g.2.2.1 (.int .u64) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon (.int .u64) rv ∧ rv = g.2.2.2⌝ ∗
    PointsTo testProg.tags g.1 (g.2.1 + 32) g.2.2.1 (.int .u64) g.2.2.2

private theorem valid_getCount (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "get_count" specGetCount := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl := field_complex_count
  pcm_enter
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with harg; subst harg
  pcm_steps

/-! ### Test 4: Null-guarded pointer-field getter via `OptStruct` at arbitrary offset `o`! -/

private def specGetHeadOpt : PCMFnSpec where
  paramTys := [.ptr (.const_ (.structTy "complex_s"))]
  retTy := .ptr .void
  ghost := Val × Frac × Val
  pre := fun g args =>
    ⌜args = [g.1]⌝ ∗
    OptStruct g.1 (fun b o => PointsTo testProg.tags b (o + 0) g.2.1 (.ptr .void) g.2.2)
      (sizeofTy testProg.tags (.structTy "complex_s"))
  post := fun g _ rv =>
    ⌜PCMRetCanon (.ptr .void) rv⌝ ∗
    OptStruct g.1 (fun b o => PointsTo testProg.tags b (o + 0) g.2.1 (.ptr .void) g.2.2)
      (sizeofTy testProg.tags (.structTy "complex_s"))

private theorem complex_head_covered {origin start}
    (hc : PtrOrigin.covers origin start (sizeofTy testProg.tags (.structTy "complex_s")) = true) :
    PtrOrigin.covers origin start (sizeofTy testProg.tags (.ptr .void)) = true := by
  cases origin <;> simp [PtrOrigin.covers, layoutComplex_sizeof] at hc ⊢
  omega

private theorem complex_const_covered {origin start}
    (hc : PtrOrigin.covers origin start (sizeofTy testProg.tags (.structTy "complex_s")) = true) :
    PtrOrigin.covers origin start (sizeofTy testProg.tags (.const_ (.structTy "complex_s"))) = true := by
  rw [← C99.Proof.sizeofTy_unqual]
  exact hc

private theorem valid_getHeadOpt (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "get_head_opt" specGetHeadOpt := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl := field_complex_head
  pcm_enter
  rcases _g with ⟨pV, q, hv⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq.symm with harg; subst harg
  pcm_steps
  -- non-null branch: unpack `OptStruct` at arbitrary offset `o`
  obtain ⟨o, rfl, ho, hcover, _hSt⟩ := PCMSt.elim_optStruct_ptr_origin (_hSt.conseq (by pcm_frame))
  have hhead := complex_head_covered hcover
  have hstruct := complex_const_covered hcover
  pcm_steps
  exact OptStruct.intro_ptr (body := fun b o => PointsTo testProg.tags b (o + 0) q (.ptr .void) hv) ho hcover

/-! ### Test 5: Multi-field struct initializer at arbitrary offset `o`! -/

private def specInitRange : PCMFnSpec where
  paramTys := [.ptr (.structTy "range_s"), .int .u64, .int .u64]
  retTy := .void
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2.1 : Int))) ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW testProg.tags g.1 (g.2.1 + 0) (.int .u64) g.2.2.1 ∗
    PointsToRW testProg.tags g.1 (g.2.1 + 8) (.int .u64) g.2.2.2
  post := fun g args rv =>
    ⌜rv = .void⌝ ∗
    PointsToRW testProg.tags g.1 (g.2.1 + 0) (.int .u64) (args[1]?.getD .undef) ∗
    PointsToRW testProg.tags g.1 (g.2.1 + 8) (.int .u64) (args[2]?.getD .undef)

private theorem valid_initRange (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "init_range" specInitRange := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl1 := field_range_begin
  have hfl2 := field_range_end
  pcm_enter
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps

/-! ### Test 6: 2-struct read-only comparator at arbitrary offsets `o1, o2`! -/

private def specRangeEq : PCMFnSpec where
  paramTys := [.ptr (.const_ (.structTy "range_s")), .ptr (.const_ (.structTy "range_s"))]
  retTy := .int .i32
  ghost := BlockId × Nat × Frac × Val × Val × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    let (b1, o1, q1, v1b, v1e, b2, o2, q2, v2b, v2e) := g
    ⌜args = [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int))] ∧
      o1 + 8 < ptrDiffLimit ∧ o2 + 8 < ptrDiffLimit⌝ ∗
    PointsTo testProg.tags b1 (o1 + 0) q1 (.int .u64) v1b ∗
    PointsTo testProg.tags b1 (o1 + 8) q1 (.int .u64) v1e ∗
    PointsTo testProg.tags b2 (o2 + 0) q2 (.int .u64) v2b ∗
    PointsTo testProg.tags b2 (o2 + 8) q2 (.int .u64) v2e
  post := fun g _ rv =>
    let (b1, o1, q1, v1b, v1e, b2, o2, q2, v2b, v2e) := g
    ⌜PCMRetCanon (.int .i32) rv⌝ ∗
    PointsTo testProg.tags b1 (o1 + 0) q1 (.int .u64) v1b ∗
    PointsTo testProg.tags b1 (o1 + 8) q1 (.int .u64) v1e ∗
    PointsTo testProg.tags b2 (o2 + 0) q2 (.int .u64) v2b ∗
    PointsTo testProg.tags b2 (o2 + 8) q2 (.int .u64) v2e

private theorem valid_rangeEq (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "range_eq" specRangeEq := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl1 := field_range_begin
  have hfl2 := field_range_end
  pcm_enter
  rcases _g with ⟨b1, o1, q1, v1b, v1e, b2, o2, q2, v2b, v2e⟩
  have ⟨⟨heq, hlim1, hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with ha1 htail
  injection htail with ha2 _
  subst ha1; subst ha2
  pcm_steps

/-! ### Test 7: Global variable setter (`PointsToRW`)! -/

private def specSetGlobal : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .void
  ghost := Val
  pre := fun g _ => PointsToRW testProg.tags 10 0 (.int .i32) g
  post := fun _ args rv =>
    ⌜rv = .void⌝ ∗ PointsToRW testProg.tags 10 0 (.int .i32) (args.head?.getD .undef)

private theorem valid_setGlobal (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "set_level" specSetGlobal := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_auto_accessor

/-! ### Test 8: Multi-arg forwarding wrapper (`WP.call_args_pcm`)! -/

private def specForward : PCMFnSpec where
  paramTys := [.int .u32]
  retTy := .int .u32
  ghost := Unit
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .u32) rv⌝

private theorem valid_forward (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "fwd_mod" specForward := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  pcm_steps
  have hc1 : castVal _m (.int .u32) (.int .u32 _bv) = some (.int .u32 _bv) := by pcm_cast
  refine WP.call_args_pcm () (valid_leafMod cfg ext i) rfl
    (args := [.int .u32 _bv, .int .u32 (BitVec.ofInt 32 7)])
    (by simp [specLeafMod, coerceCallArgs, hc1]; decide)
    (_hSt.conseq (by dsimp only [specLeafMod]; pcm_frame)) trivial ?_
  intro rv m' os' _hSt hpostOS
  dsimp only [specLeafMod] at _hSt
  have ⟨hrc, _hSt⟩ := _hSt.elim_pure_left
  pcm_steps

/-! ### Test 9: Arbitrary-offset byte-fill loop with **`n = 0 → NULL`** (M3 + M4!) -/

private def specFillBytes : PCMFnSpec where
  paramTys := [.ptr (.int .u8), .int .u8, .int .u64]
  retTy := .void
  ghost := Val × BitVec 8 × BitVec 64
  pre := fun g args =>
    ⌜args = [g.1, .int .u8 g.2.1, .int .u64 g.2.2]⌝ ∗
    OptUninitSlice g.1 g.2.2.toNat
  post := fun g _ rv =>
    ⌜rv = .void⌝ ∗
    OptBytesSliceRW g.1 (List.replicate g.2.2.toNat (UInt8.ofBitVec g.2.1))

private theorem valid_fillBytes (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid testProg cfg ext n "fill_bytes" specFillBytes := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun N => ?_) n
  pcm_enter
  rename_i bDst bV _ _ _
  rcases _g with ⟨dstV, fillV, lenBV⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq.symm with hdst htail
  injection htail with hfv htail2
  injection htail2 with hlenEq _
  subst hdst
  injection hfv with _ hfvEq; subst hfvEq
  injection hlenEq with _ hlenBvEq; subst hlenBvEq
  -- Step past `size_t i = 0;` right up to the `while (i < n)` statement
  pcm_steps
  -- Split `n = 0` (allows `dst = NULL` — M4!) vs `n > 0` (arbitrary offset `o` — M3!)
  by_cases hzero : lenBV.toNat = 0
  · -- Zero-length case: loop condition `0 < 0` is false, `dst` is untouched (even if `NULL`!)
    have hzeroSt : C99.Logic.Canon .ptr dstV ∧ PCMSt _mLocal
        (StackSlot testProg.tags _bid (.int .u64) (.int .u64 (BitVec.ofInt 64 0)) ∗
         StackSlot testProg.tags bDst (.ptr (.int .u8)) dstV ∗
         StackSlot testProg.tags bV (.int .u8) (.int .u8 fillV) ∗
         StackSlot testProg.tags _b (.int .u64) (.int .u64 lenBV)) _F :=
      PCMSt.elim_optUninitSlice_zero (p := dstV) hzero (_hSt.conseq (by dsimp only; pcm_cancel))
    obtain ⟨hcanDst, _hSt⟩ := hzeroSt
    have hbv0 : lenBV = 0 := BitVec.eq_of_toNat_eq (by simpa using hzero)
    subst hbv0
    refine WP.of_det rfl ?_
    pcm_steps
    rw [hzero, List.replicate_zero]
    exact OptBytesSliceRW.intro_nil hcanDst
  · -- Non-zero case: unpack arbitrary-offset `b, o, bm` with `o + lenBV.toNat ≤ bm.size`!
    obtain ⟨b, o, bm, rfl, hoLim, hrw, hbound, _hSt⟩ :=
      PCMSt.elim_optUninitSlice_pos hzero (_hSt.conseq (by pcm_frame))
    -- Apply `WP.while_framed` keeping arbitrary caller heap framed outside `I`!
    let I : Nat → PProp := fun k =>
      ⌜k ≤ lenBV.toNat⌝ ∗
      StackSlot testProg.tags _bid (.int .u64) (.int .u64 (BitVec.ofNat 64 k)) ∗
      StackSlot testProg.tags bDst (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot testProg.tags bV (.int .u8) (.int .u8 fillV) ∗
      StackSlot testProg.tags _b (.int .u64) (.int .u64 lenBV) ∗
      BlockInfo b bm ∗
      BytesAt b o Frac.full (List.replicate k (UInt8.ofBitVec fillV)) ∗
      Uninit b (o + k) (lenBV.toNat - k)
    let Q : Unit → PProp := fun _ =>
      StackSlot testProg.tags _bid (.int .u64) (.int .u64 lenBV) ∗
      StackSlot testProg.tags bDst (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
      StackSlot testProg.tags bV (.int .u8) (.int .u8 fillV) ∗
      StackSlot testProg.tags _b (.int .u64) (.int .u64 lenBV) ∗
      BlockInfo b bm ∗
      BytesAt b o Frac.full (List.replicate lenBV.toNat (UInt8.ofBitVec fillV))
    refine WP.while_framed I Q (a0 := 0) (R := pemp) (F := _F) ?_ ?_ ?_ ?_
    · refine _hSt.conseq ?_
      dsimp only [I, BytesAt]
      simp only [List.replicate_zero, List.map_nil, Nat.add_zero, Nat.sub_zero]
      refine (psep_emp_right _).mpr.trans (psep_mono_left ?_)
      refine psep_pure_intro_left (Nat.zero_le _) ?_
      have hemp : pemp ⊢ PointsToRaw b o Frac.full [] := (PointsToRaw_nil b o Frac.full).mpr
      calc _ ⊢ StackSlot testProg.tags _bid (.int .u64) (.int .u64 0) ∗
               StackSlot testProg.tags bDst (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
               StackSlot testProg.tags bV (.int .u8) (.int .u8 fillV) ∗
               StackSlot testProg.tags _b (.int .u64) (.int .u64 lenBV) ∗
               BlockInfo b bm ∗ pemp ∗ Uninit b o lenBV.toNat := by pcm_cancel
        _ ⊢ _ := psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left hemp)))))
    · intro F' ctx k mL osL hctx hIa
      exact ⟨_, rfl⟩
    · intro F' j hj hIH hExit ctx hctx k mL osL hIa s1 hd
      obtain ⟨hkLe, hIa⟩ := hIa.elim_pure_left
      dsimp only [stepDet, stepExprPure] at hd
      injection hd with hEq; injection hEq with hEq; subst hEq
      dsimp only
      have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe lenBV.isLt
      pcm_steps
      by_cases hkLt : k < lenBV.toNat
      · -- `k < lenBV.toNat`: execute `dst[i] = v; ++i;`
        refine WP.while_cond_branch hctx (b := true)
          (by
            simp only [isTruthy, cmpOrd, IntKind.usualArith, IntKind.signed, IntKind.bits,
              Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64,
              Option.some.injEq, bne_iff_ne, ne_eq]
            have hmod : (k : Int) % 18446744073709551616 = (k : Int) :=
              Int.emod_eq_of_lt (by omega) (by omega)
            have hltI : (k : Int) < (lenBV.toNat : Int) := by omega
            simp [hmod, hltI]; decide)
          (fun _ => ?_) (fun h => by cases h)
        pcm_steps
        have hrem : lenBV.toNat - k = (lenBV.toNat - (k + 1)) + 1 := by omega
        have hlive := PCMSt.uninit_live (b := b) (o := o + k) (bm := bm) (by omega : 0 < lenBV.toNat - k)
          (hIa.conseq ((by pcm_frame : _ ⊢ (BlockInfo b bm ∗ Uninit b (o + k) (lenBV.toNat - k)) ∗ _).trans (psep_assoc _ _ _).mp))
        refine WP.index_lval_byte rfl (by simp [sizeofTy, sizeofAux]; rfl)
          (i := k) (by change ((BitVec.ofNat 64 k).toNat : Int) = (k : Int); simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64]) (by omega) hlive ?_
        pcm_steps
        have hStU : PCMSt mL (BlockInfo b bm ∗ Uninit b (o + k) ((lenBV.toNat - (k + 1)) + 1) ∗
            (StackSlot testProg.tags _bid (.int .u64) (.int .u64 (BitVec.ofNat 64 k)) ∗
             StackSlot testProg.tags bDst (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
             StackSlot testProg.tags bV (.int .u8) (.int .u8 fillV) ∗
             StackSlot testProg.tags _b (.int .u64) (.int .u64 lenBV) ∗
             BytesAt b o Frac.full (List.replicate k (UInt8.ofBitVec fillV)))) F' := by
          rw [← hrem]; exact hIa.conseq (by pcm_cancel)
        refine WP.assign_u8_uninit_head hrw rfl (by pcm_cast) hStU ?_
        intro mW _hSt
        pcm_steps
        -- Re-establish loop invariant `I (k + 1)`
        refine hIH (k + 1) _ _ ?_
        refine _hSt.conseq ?_
        dsimp only [I]
        refine psep_pure_intro_left (by omega) ?_
        have hApp : BytesAt b o Frac.full (List.replicate k (UInt8.ofBitVec fillV)) ∗
            BytesAt b (o + k) Frac.full [UInt8.ofBitVec fillV] ⊢
            BytesAt b o Frac.full (List.replicate (k + 1) (UInt8.ofBitVec fillV)) := by
          unfold BytesAt
          rw [List.replicate_succ', List.map_append, List.map_cons, List.map_nil]
          have h1 := (PointsToRaw_append b o Frac.full
            ((List.replicate k (UInt8.ofBitVec fillV)).map MemByte.byte)
            [MemByte.byte (UInt8.ofBitVec fillV)]).mpr
          simpa [List.length_map, List.length_replicate] using h1
        have hbvNext :
            let bvK : BitVec IntKind.u64.bits := BitVec.ofNat 64 k
            Val.int (IntKind.u64.usualArith IntKind.i32)
              (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                ((if (IntKind.u64.usualArith IntKind.i32).signed = true then
                    (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                      (if IntKind.u64.signed = true then bvK.toInt else ↑bvK.toNat)).toInt
                  else
                    ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                      (if IntKind.u64.signed = true then bvK.toInt else ↑bvK.toNat)).toNat) +
                  if (IntKind.u64.usualArith IntKind.i32).signed = true then
                    (BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                      (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else ↑(BitVec.ofInt 32 1).toNat)).toInt
                  else
                    ↑(BitVec.ofInt (IntKind.u64.usualArith IntKind.i32).bits
                      (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else ↑(BitVec.ofInt 32 1).toNat)).toNat)) =
            Val.int IntKind.u64 (BitVec.ofNat 64 (k + 1)) := by
          dsimp only
          change Val.int .u64 (BitVec.ofInt 64 (↑(BitVec.ofInt 64 ↑(BitVec.ofNat 64 k).toNat).toNat + ↑(BitVec.ofInt 64 1).toNat)) = _
          congr 1; apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt hkLt64, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)]
          omega
        have hEnt : StackSlot testProg.tags _bid (.int .u64) _ ⊢
            StackSlot testProg.tags _bid (.int .u64) (.int .u64 (BitVec.ofNat 64 (k + 1))) :=
          Eq.mp (congrArg (fun v => StackSlot testProg.tags _bid (.int .u64) v ⊢
            StackSlot testProg.tags _bid (.int .u64) (.int .u64 (BitVec.ofNat 64 (k + 1)))) hbvNext.symm)
            (Entails.refl _)
        refine (psep_mono_left hEnt).trans ?_
        rw [Nat.add_assoc]
        calc _ ⊢ StackSlot testProg.tags _bid (.int .u64) (.int .u64 (BitVec.ofNat 64 (k + 1))) ∗
                 StackSlot testProg.tags bDst (.ptr (.int .u8)) (.ptr b (Int64.ofInt (o : Int))) ∗
                 StackSlot testProg.tags bV (.int .u8) (.int .u8 fillV) ∗
                 StackSlot testProg.tags _b (.int .u64) (.int .u64 lenBV) ∗
                 BlockInfo b bm ∗
                 (BytesAt b o Frac.full (List.replicate k (UInt8.ofBitVec fillV)) ∗
                  BytesAt b (o + k) Frac.full [UInt8.ofBitVec fillV]) ∗
                 Uninit b (o + (k + 1)) (lenBV.toNat - (k + 1)) := by pcm_cancel
          _ ⊢ _ := psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left hApp)))))
      · -- `k = lenBV.toNat`: exit loop with postcondition `Q ()`!
        have hkEq : k = lenBV.toNat := by omega
        subst hkEq
        refine WP.while_cond_branch hctx (b := false)
          (by simp [isTruthy, cmpOrd, IntKind.usualArith])
          (fun h => by cases h) (fun _ => ?_)
        have hbvEq : BitVec.ofNat 64 lenBV.toNat = lenBV :=
          BitVec.eq_of_toNat_eq (by simp)
        rw [hbvEq, Nat.sub_self] at hIa
        refine hExit () mL osL ?_
        have hDrop := (hIa.conseq (by dsimp only [Q]; pcm_cancel : _ ⊢ Uninit b (o + lenBV.toNat) 0 ∗ Q ())).drop_left
        exact hDrop
    · -- After loop exit: free `i`, `dst`, `v`, `n` and restore `OptBytesSliceRW`!
      intro _ mE osE _hSt
      have _hSt := _hSt.conseq (psep_emp_right _).mp
      dsimp only [Q] at _hSt
      pcm_steps
      have hneRep : (List.replicate lenBV.toNat (UInt8.ofBitVec fillV)).isEmpty = false := by
        cases h : lenBV.toNat with
        | zero => exact absurd h hzero
        | succ m => rfl
      exact OptBytesSliceRW.intro_nonempty hneRep (by simpa using hoLim) hrw (by simpa using hbound)

/-! ### Test 10: End-to-end `WP.entry_adequacy` → `C99.Sem.Safe` (Zero `withObserver`!) -/

private theorem adequacy_fillBytes (cfg : PointerConfig) (ext : ExtHandler)
    (m0 : Mem) (os0 : OSState) (dstV : Val) (fillV : BitVec 8) (lenBV : BitVec 64)
    (F : Heaplet)
    (hpre : PCMSt m0 (OptUninitSlice dstV lenBV.toNat) F) :
    Safe testProg cfg ext
      (.running
        (.expr (.ret (.rval (.int .u64 lenBV) (.int .u64))
          [.callArgF "fill_bytes" (.fnPtr .void [.ptr (.int .u8), .int .u8, .int .u64] false)
            [(dstV, .ptr (.int .u8)), (.int .u8 fillV, .int .u8)] []])
          .returnVal [])
        [] [] m0 os0 (.stop .void)) := by
  let Γ : PCMSpecTable := fun s => if s == "fill_bytes" then some specFillBytes else none
  have hΓ : ∀ n, PCMTableValid testProg cfg ext Γ n := by
    intro n f S hf
    dsimp only [Γ] at hf
    split at hf
    · next heq =>
      simp only [BEq.beq, decide_eq_true_eq] at heq; subst heq
      injection hf with hS; subst hS
      exact valid_fillBytes cfg ext n
    · cases hf
  have hcanDst : C99.Logic.Canon .ptr dstV :=
    PCMSt.optUninitSlice_canon (hpre.conseq (psep_emp_right _).mpr)
  have hcastDst : castVal m0 (.ptr (.int .u8)) dstV = some dstV :=
    C99.Logic.castVal_ptr_canon rfl hcanDst
  have hcastU8 : castVal m0 (.int .u8) (.int .u8 fillV) = some (.int .u8 fillV) := by pcm_cast
  have hcastU64 : castVal m0 (.int .u64) (.int .u64 lenBV) = some (.int .u64 lenBV) := by pcm_cast
  have hco : coerceCallArgs m0 specFillBytes.paramTys specFillBytes.variadic
      [(dstV, .ptr (.int .u8)), (.int .u8 fillV, .int .u8), (.int .u64 lenBV, .int .u64)] =
      some [dstV, .int .u8 fillV, .int .u64 lenBV] := by
    simp [specFillBytes, coerceCallArgs, hcastDst, hcastU8, hcastU64]
  have hst : PCMSt m0
      (specFillBytes.pre (dstV, fillV, lenBV) [dstV, .int .u8 fillV, .int .u64 lenBV] ∗ pemp) F :=
    hpre.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left rfl (Entails.refl _))))
  refine (WP.entry_adequacy (Γ := Γ) hΓ (f := "fill_bytes") (S := specFillBytes) rfl
    (g := (dstV, fillV, lenBV)) (R := pemp)
    (hd := rfl) (hsig := rfl) hco hst trivial ?_).1
  intro rv m' os' hpost _
  dsimp only [specFillBytes] at hpost
  have ⟨hrv, _⟩ := (hpost.conseq (psep_assoc _ _ _).mp).elim_pure_left
  exact Or.inl ⟨rfl, hrv⟩

/-! ### Wave 2 Automated Engine Tests (Tests 11–16) -/

private def sBuf : TagDef :=
  .structDef
    [ ("begin", .ptr (.int .u8))
    , ("end", .ptr (.int .u8))
    ]

private def fnBufCap : FnDef :=
  { name := "buf_cap"
    retTy := .int .u64
    params := [{ name := "buf", ty := .ptr (.const_ (.structTy "buf_s")) }]
    body := .block
      [ .returnStmt (some (.cast (.int .u64)
          (.binary .sub (.arrow (.var "buf") "end") (.arrow (.var "buf") "begin"))))
      ] }

private def fnNegIteMod : FnDef :=
  { name := "neg_ite_mod"
    retTy := .int .i32
    params := [{ name := "len", ty := .int .i64 }, { name := "d", ty := .int .i32 }]
    body := .block
      [ .ifStmt (.binary .lt (.var "len") (.lit 0 .i32))
          (.returnStmt (some (.unary .neg (.lit 120 .i32)))) none
      , .expr (.assign .modEq (.var "len") (.lit 65521 .u32))
      , .returnStmt (some (.binary .add (.cast (.int .u32) (.var "len"))
          (.binary .mul (.lit 75 .i32) (.binary .lt (.var "d") (.lit 26 .i32)))))
      ] }

private def fnSetOpaquePtr : FnDef :=
  { name := "set_opaque_ptr"
    retTy := .void
    params := [{ name := "fp", ty := .ptr (.structTy "opaque_s") }]
    body := .block
      [ .expr (.assign .eq (.var "g_fp") (.var "fp"))
      ] }

private def fnVersionAndFlags : FnDef :=
  { name := "version_and_flags"
    retTy := .ptr (.const_ (.int .i8))
    params := [{ name := "req", ty := .int .u32 }]
    body := .block
      [ .ifStmt (.binary .gt (.var "req") (.lit 1 .u32))
          (.returnStmt (some (.cast (.ptr .void) (.lit 0 .i32)))) none
      , .switchStmt (.cast (.int .i32) (.sizeOfTy (.int .u64))) (.block
          [ .caseStmt 4 (.returnStmt (some (.strLit "4")))
          , .caseStmt 8 (.returnStmt (some (.strLit "8")))
          , .defaultStmt (.returnStmt (some (.strLit "other")))
          ])
      ] }

private def fnIdxGet : FnDef :=
  { name := "idx_get"
    retTy := .int .u32
    params := [{ name := "p", ty := .ptr (.const_ (.int .u32)) }]
    body := .block
      [ .returnStmt (some (.index (.var "p") (.lit 2 .i32)))
      ] }

private def wave2Tags : TypeEnv :=
  [("buf_s", sBuf), ("range_s", sRange)]

private def wave2Prog : Prog :=
  { tags := wave2Tags
    globals := []
    globalEnv := [("g_fp", 20, .ptr (.structTy "opaque_s"))]
    fnProtos := fun s =>
      match s with
      | "buf_cap" => some (.int .u64, [.ptr (.const_ (.structTy "buf_s"))], false)
      | "neg_ite_mod" => some (.int .i32, [.int .i64, .int .i32], false)
      | "set_opaque_ptr" => some (.void, [.ptr (.structTy "opaque_s")], false)
      | "version_and_flags" => some (.ptr (.const_ (.int .i8)), [.int .u32], false)
      | "init_range" => some (.void, [.ptr (.structTy "range_s"), .int .u64, .int .u64], false)
      | "idx_get" => some (.int .u32, [.ptr (.const_ (.int .u32))], false)
      | _ => none
    fns := fun s =>
      match s with
      | "buf_cap" => some fnBufCap
      | "neg_ite_mod" => some fnNegIteMod
      | "set_opaque_ptr" => some fnSetOpaquePtr
      | "version_and_flags" => some fnVersionAndFlags
      | "init_range" => some fnInitRange
      | "idx_get" => some fnIdxGet
      | _ => none
    fnStatics := fun _ => [] }

derive_c_layout layoutBuf in wave2Prog.tags type (.structTy "buf_s")
derive_c_layout layoutRangeW2 in wave2Prog.tags type (.structTy "range_s")

/-! ### Test 11: Same-block pointer-subtraction struct getter (`LiveBlock` + `WP.ptr_sub_liveBlock`) -/

private def specBufCap : PCMFnSpec where
  paramTys := [.ptr (.const_ (.structTy "buf_s"))]
  retTy := .int .u64
  ghost := BlockId × Nat × Frac × BlockId × Nat × Nat × BlockMeta × Frac
  pre := fun g args =>
    let (b, o, q, bBuf, oBeg, oEnd, bm, qBuf) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 8 < ptrDiffLimit ∧
      oBeg ≤ bm.size ∧ oEnd ≤ bm.size⌝ ∗
    PointsTo wave2Prog.tags b (o + 0) q (.ptr (.int .u8)) (.ptr bBuf (Int64.ofInt (oBeg : Int))) ∗
    PointsTo wave2Prog.tags b (o + 8) q (.ptr (.int .u8)) (.ptr bBuf (Int64.ofInt (oEnd : Int))) ∗
    LiveBlock bBuf bm qBuf
  post := fun g _ rv =>
    let (b, o, q, bBuf, oBeg, oEnd, bm, qBuf) := g
    ⌜PCMRetCanon (.int .u64) rv⌝ ∗
    PointsTo wave2Prog.tags b (o + 0) q (.ptr (.int .u8)) (.ptr bBuf (Int64.ofInt (oBeg : Int))) ∗
    PointsTo wave2Prog.tags b (o + 8) q (.ptr (.int .u8)) (.ptr bBuf (Int64.ofInt (oEnd : Int))) ∗
    LiveBlock bBuf bm qBuf

private theorem valid_bufCap (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid wave2Prog cfg ext n "buf_cap" specBufCap := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl1 := @layoutBuf_field_begin
  have hfl2 := @layoutBuf_field_end
  pcm_enter
  rcases _g with ⟨b, o, q, bBuf, oBeg, oEnd, bm, qBuf⟩
  have ⟨⟨heq, hlim, hoBeg, hoEnd⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with ha _; subst ha
  pcm_steps

/-! ### Test 12: Constant unary `-120`, signed `%= 65521U`, and `75 * (d < 26)` ite-RHS arithmetic -/

private def specNegIteMod : PCMFnSpec where
  paramTys := [.int .i64, .int .i32]
  retTy := .int .i32
  ghost := Unit
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon (.int .i32) rv⌝

private theorem valid_negIteMod (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid wave2Prog cfg ext n "neg_ite_mod" specNegIteMod := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_auto_leaf

/-! ### Test 13: Opaque struct pointer global setter (`WP.discard_pcm`) -/

private def specSetOpaquePtr : PCMFnSpec where
  paramTys := [.ptr (.structTy "opaque_s")]
  retTy := .void
  ghost := Val
  pre := fun g _ => PointsToRW wave2Prog.tags 20 0 (.ptr (.structTy "opaque_s")) g
  post := fun _ args rv =>
    ⌜rv = .void⌝ ∗ PointsToRW wave2Prog.tags 20 0 (.ptr (.structTy "opaque_s")) (args.head?.getD .undef)

private theorem valid_setOpaquePtr (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid wave2Prog cfg ext n "set_opaque_ptr" specSetOpaquePtr := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_auto_accessor

/-! ### Test 14: Nullable string-literal return + `sizeof` constant switch (`WP.sizeOfTy_scalar` + `WP.switch_const`) -/

private def specVersionAndFlags : PCMFnSpec where
  paramTys := [.int .u32]
  retTy := .ptr (.const_ (.int .i8))
  ghost := Unit
  pre := fun _ _ => pemp
  post := fun _ _ rv => por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs)

private theorem valid_versionAndFlags (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid wave2Prog cfg ext n "version_and_flags" specVersionAndFlags := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_auto_leaf

/-! ### Test 15: Uninitialized out-struct setter (`PointsToAny` → `PointsToRW` via `WP.assign_pointsToAny`) -/

private def specInitRangeAny : PCMFnSpec where
  paramTys := [.ptr (.structTy "range_s"), .int .u64, .int .u64]
  retTy := .void
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args.head? = some (.ptr g.1 (Int64.ofInt (g.2 : Int))) ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny wave2Prog.tags g.1 (g.2 + 0) (.int .u64) ∗
    PointsToAny wave2Prog.tags g.1 (g.2 + 8) (.int .u64)
  post := fun g args rv =>
    ⌜rv = .void⌝ ∗
    PointsToRW wave2Prog.tags g.1 (g.2 + 0) (.int .u64) (args[1]?.getD .undef) ∗
    PointsToRW wave2Prog.tags g.1 (g.2 + 8) (.int .u64) (args[2]?.getD .undef)

private theorem valid_initRangeAny (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid wave2Prog cfg ext n "init_range" specInitRangeAny := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  have hfl1 := @layoutRangeW2_field_begin
  have hfl2 := @layoutRangeW2_field_end
  pcm_enter
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps

/-! ### Test 16: Constant-index scalar pointer read (`p[2]` via `WP.index_read_pointsTo`) -/

private def specIdxGet : PCMFnSpec where
  paramTys := [.ptr (.const_ (.int .u32))]
  retTy := .int .u32
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo wave2Prog.tags g.1 (g.2.1 + 2 * 4) g.2.2.1 (.int .u32) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon (.int .u32) rv ∧ rv = g.2.2.2⌝ ∗
    PointsTo wave2Prog.tags g.1 (g.2.1 + 2 * 4) g.2.2.1 (.int .u32) g.2.2.2

private theorem valid_idxGet (cfg : PointerConfig) (ext : ExtHandler) (n : Nat) :
    PCMFnValid wave2Prog cfg ext n "idx_get" specIdxGet := by
  refine PCMBodyValid.to_fnValid rfl ⟨rfl, rfl, rfl⟩ (fun i => ?_) n
  pcm_enter
  have ⟨⟨heq, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with ha _; subst ha
  pcm_steps

end SepLogic.PCM.AutoPCMTests
