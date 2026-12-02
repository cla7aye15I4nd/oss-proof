import Libunistring.Proof.PCMHelpers

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

/-!
# Batch 1 Proofs: Pure Predicates, String Literals, 2D String Tables & Struct Projection
(`Libunistring.Proof.PureAndTables`)

Proves 11 public APIs:
1. `uc_is_c_whitespace`
2. `uc_is_java_whitespace`
3. `u32_mbsnlen`
4. `libunistring_gl_locale_name_default`
5. `uc_bidi_class_name`
6. `uc_bidi_category_name`
7. `uc_bidi_class_long_name`
8. `uc_indic_conjunct_break_name`
9. `uc_joining_type_name`
10. `uc_joining_type_long_name`
11. `uninorm_decomposing_form`
-/

namespace Libunistring.Proof.PureAndTables

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Libunistring.Spec Libunistring.Proof Libunistring.Proof.PCM Libunistring.Proof.LoopFreeTerm

/-! ## 1. `uc_is_c_whitespace` -/

private def cWhitespaceSpec : PCMFnSpec where
  paramTys := Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace.params.map (·.ty)
  retTy := Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace.retTy
  ghost := BitVec IntKind.u32.bits
  pre := fun uc args => ⌜args = [.int .u32 uc]⌝
  post := fun _ _ rv => ⌜rv = .int .u8 0 ∨ rv = .int .u8 1⌝

private theorem cWhitespace_body {prog : Prog} {n : Nat} :
    PCMBodyValid prog strict memLibcExt n "uc_is_c_whitespace"
      Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace cWhitespaceSpec := by
  pcm_enter
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with harg _; cases harg
  pcm_steps
  all_goals decide

theorem uc_is_c_whitespace_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.SyCWhitespace.uc_is_c_whitespace_contract := by
  obtain ⟨_, hfns, hprotos, _, _⟩ := init_prog_eq hi
  intro m os args _ hlen hty _
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨uc, rfl⟩ := hty _ a (List.Mem.head _)
  have hf : prog.fns "uc_is_c_whitespace" =
      some Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace :=
    (congrFun hfns _).trans baseProg_fn_uc_is_c_whitespace
  have hp : prog.fnProtos "uc_is_c_whitespace" =
      some (Libunistring.LibUnictype.SyCWhitespace.sourceTU_fn_uc_is_c_whitespace.retTy,
        cWhitespaceSpec.paramTys, false) :=
    (congrFun hprotos _).trans baseProg_proto_uc_is_c_whitespace
  have hco := coerceCallArgs_of_typed (m := m) (tys := cWhitespaceSpec.paramTys)
    (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl) rfl hty
  have hV : ∀ n, PCMFnValid prog strict memLibcExt n "uc_is_c_whitespace" cWhitespaceSpec :=
    fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => cWhitespace_body (n := i)) n
  refine run_stateless_bool (fun _ => false) (allowed := fun _ => False) (R := pemp)
    (g := uc) rfl rfl rfl (fun _ h => h.elim) hf hp rfl rfl hco (by decide)
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hV (((of_frameHalf_emp m _).intro_pure_only rfl).conseq (psep_emp_right _).mpr) trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨h01, _⟩ := hsPost.elim_pure_left
  exact ⟨h01, fun _ => trivial⟩

/-! ## 2. `uc_is_java_whitespace` -/

private def javaWhitespaceSpec : PCMFnSpec where
  paramTys := Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace.params.map (·.ty)
  retTy := Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace.retTy
  ghost := BitVec IntKind.u32.bits
  pre := fun uc args => ⌜args = [.int .u32 uc]⌝
  post := fun _ _ rv => ⌜rv = .int .u8 0 ∨ rv = .int .u8 1⌝

private theorem javaWhitespace_body {prog : Prog} {n : Nat} :
    PCMBodyValid prog strict memLibcExt n "uc_is_java_whitespace"
      Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace javaWhitespaceSpec := by
  pcm_enter
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with harg _; cases harg
  pcm_steps
  all_goals decide

theorem uc_is_java_whitespace_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.SyJavaWhitespace.uc_is_java_whitespace_contract := by
  obtain ⟨_, hfns, hprotos, _, _⟩ := init_prog_eq hi
  intro m os args _ hlen hty _
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨uc, rfl⟩ := hty _ a (List.Mem.head _)
  have hf : prog.fns "uc_is_java_whitespace" =
      some Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace :=
    (congrFun hfns _).trans baseProg_fn_uc_is_java_whitespace
  have hp : prog.fnProtos "uc_is_java_whitespace" =
      some (Libunistring.LibUnictype.SyJavaWhitespace.sourceTU_fn_uc_is_java_whitespace.retTy,
        javaWhitespaceSpec.paramTys, false) :=
    (congrFun hprotos _).trans baseProg_proto_uc_is_java_whitespace
  have hco := coerceCallArgs_of_typed (m := m) (tys := javaWhitespaceSpec.paramTys)
    (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl) rfl hty
  have hV : ∀ n, PCMFnValid prog strict memLibcExt n "uc_is_java_whitespace" javaWhitespaceSpec :=
    fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => javaWhitespace_body (n := i)) n
  refine run_stateless_bool (fun _ => false) (allowed := fun _ => False) (R := pemp)
    (g := uc) rfl rfl rfl (fun _ h => h.elim) hf hp rfl rfl hco (by decide)
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hV (((of_frameHalf_emp m _).intro_pure_only rfl).conseq (psep_emp_right _).mpr) trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨h01, _⟩ := hsPost.elim_pure_left
  exact ⟨h01, fun _ => trivial⟩

/-! ## 3. `u32_mbsnlen` -/

private def u32MbsnlenSpec : PCMFnSpec where
  paramTys := Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen.params.map (·.ty)
  retTy := Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen.retTy
  ghost := Val × BitVec IntKind.u64.bits
  pre := fun g args => ⌜args = [g.1, .int .u64 g.2]⌝
  post := fun g _ rv => ⌜rv = .int .u64 g.2⌝

private theorem u32Mbsnlen_body {prog : Prog} {n : Nat} :
    PCMBodyValid prog strict memLibcExt n "u32_mbsnlen"
      Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen u32MbsnlenSpec := by
  pcm_enter
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with h1 heq2; injection heq2 with h2 _; cases h1; cases h2
  pcm_steps

theorem u32_mbsnlen_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnistr.U32Mbsnlen.u32_mbsnlen_contract := by
  obtain ⟨_, hfns, hprotos, _, _⟩ := init_prog_eq hi
  intro m os args _ hlen hty _
  obtain ⟨s, a2, rfl⟩ := (show ∃ a b, args = [a, b] from ⟨_, _, List.eq_getElem_of_length_eq_two args hlen⟩)
  obtain ⟨nVal, rfl⟩ := hty _ a2 (List.Mem.tail _ (List.Mem.head _))
  have hf : prog.fns "u32_mbsnlen" = some Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen :=
    (congrFun hfns _).trans baseProg_fn_u32_mbsnlen
  have hp : prog.fnProtos "u32_mbsnlen" =
      some (Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen.retTy, u32MbsnlenSpec.paramTys, false) :=
    (congrFun hprotos _).trans baseProg_proto_u32_mbsnlen
  have hco := coerceCallArgs_of_typed (m := m) (tys := u32MbsnlenSpec.paramTys)
    (fun t ht => by
      simp only [u32MbsnlenSpec, Libunistring.LibUnistr.U32Mbsnlen.sourceTU_fn_u32_mbsnlen,
        List.map, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) rfl hty
  have hV : ∀ n, PCMFnValid prog strict memLibcExt n "u32_mbsnlen" u32MbsnlenSpec :=
    fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => u32Mbsnlen_body (n := i)) n
  refine run_stateless_nonvoid (fun _ => false) (allowed := fun _ => False) (R := pemp)
    (g := (s, nVal)) rfl rfl rfl (Or.inl rfl) (fun _ h => h.elim) hf hp rfl rfl hco (by decide)
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hV (((of_frameHalf_emp m _).intro_pure_only rfl).conseq (psep_emp_right _).mpr) trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨rfl, _⟩ := hsPost.elim_pure_left
  refine ⟨rfl, fun _ => rfl⟩

/-! ## 4. `libunistring_gl_locale_name_default` -/

private def localeDefaultSpec : PCMFnSpec where
  paramTys := Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default.params.map (·.ty)
  retTy := Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default.retTy
  ghost := Unit
  pre := fun _ args => ⌜args = []⌝
  post := fun _ _ rv => CStrVal rv Frac.full "C".toUTF8.data.toList

private theorem localeDefault_body {prog : Prog} {n : Nat} :
    PCMBodyValid prog strict memLibcExt n "libunistring_gl_locale_name_default"
      Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default localeDefaultSpec := by
  pcm_enter
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  cases heq
  pcm_steps

theorem libunistring_gl_locale_name_default_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.Lib.LocalenameUnsafe.libunistring_gl_locale_name_default_contract := by
  obtain ⟨_, hfns, hprotos, _, _⟩ := init_prog_eq hi
  intro m os args _ hlen _ _
  have hnil : args = [] := List.eq_nil_of_length_eq_zero hlen
  subst hnil
  have hf : prog.fns "libunistring_gl_locale_name_default" =
      some Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default :=
    (congrFun hfns _).trans baseProg_fn_libunistring_gl_locale_name_default
  have hp : prog.fnProtos "libunistring_gl_locale_name_default" =
      some (Libunistring.Lib.LocalenameUnsafe.sourceTU_fn_libunistring_gl_locale_name_default.retTy,
        localeDefaultSpec.paramTys, false) :=
    (congrFun hprotos _).trans baseProg_proto_libunistring_gl_locale_name_default
  have hV : ∀ n, PCMFnValid prog strict memLibcExt n "libunistring_gl_locale_name_default" localeDefaultSpec :=
    fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => localeDefault_body (n := i)) n
  refine run_stateless_nonvoid (fun _ => false) (allowed := fun _ => False) (R := pemp)
    (g := ()) rfl rfl rfl (Or.inr (Or.inl rfl)) (fun _ h => h.elim) hf hp rfl rfl rfl (by decide)
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hV (((of_frameHalf_emp m _).intro_pure_only rfl).conseq (psep_emp_right _).mpr) trivial ?_
  intro rv m' os' hsPost _
  have hcs := cstrVal_to_CString hsPost
  obtain ⟨b, off, len, hrv, hstr⟩ := hcs
  exact ⟨by rw [hrv]; trivial, fun _ => ⟨b, off, len, hrv, hstr⟩⟩

/-! ## 5–10. Generic 2D `static const char[N][M]` String Table Lookup -/

private def str2dFn (fnName paramName tblName : String) : FnDef where
  name := fnName
  params := [{ name := paramName, ty := .int .i32 }]
  retTy := .ptr (.const_ (.int .i8))
  body := .block [
    .ifStmt
      (.logAnd (.binary .ge (.var paramName) (.lit 0))
        (.binary .lt (.var paramName)
          (.binary .div (.paren (.sizeOfExpr (.paren (.paren (.var tblName)))))
            (.paren (.sizeOfExpr (.paren (.paren (.index (.var tblName) (.lit 0)))))))))
      (.returnStmt (some (.index (.var tblName) (.var paramName))))
      none,
    .returnStmt (some (.paren (.cast (.ptr .void) (.lit 0))))]

private theorem WP.sizeOfExpr_2d_array_pp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n N M : Nat} {tbl : String} {bid : BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlookup : env.lookup tbl = some (bid, .array (.array (.const_ (.int .i8)) (some M)) (some N)))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 (N * M))) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfExpr (.paren (.paren (.var tbl)))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  simp [stepExprPure, exprType?, hlookup, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]

private theorem WP.sizeOfExpr_2d_row_pp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n N M : Nat} {tbl : String} {bid : BlockId} {idxE : CExpr}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlookup : env.lookup tbl = some (bid, .array (.array (.const_ (.int .i8)) (some M)) (some N)))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .u64 (BitVec.ofNat 64 M)) (.int .u64)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.sizeOfExpr (.paren (.paren (.index (.var tbl) idxE)))) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  simp [stepExprPure, exprType?, hlookup, CTy.decay, CTy.unqual, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]

private def str2dSpec (tbid : BlockId) (N M : Nat) : PCMFnSpec where
  paramTys := [.int .i32]
  retTy := .ptr (.const_ (.int .i8))
  ghost := BitVec IntKind.i32.bits × BlockMeta × UInt8
  pre := fun g args =>
    ⌜args = [.int .i32 g.1] ∧ g.2.1.size = N * M⌝ ∗ (BlockInfo tbid g.2.1 ∗ BytesAt tbid 0 q4 [g.2.2])
  post := fun g _ rv =>
    ⌜rv = .null ∨ ∃ k < N, rv = .ptr tbid (Int64.ofInt ((k * M : Nat) : Int))⌝ ∗
      (BlockInfo tbid g.2.1 ∗ BytesAt tbid 0 q4 [g.2.2])

private theorem str2d_table_body {prog : Prog} {n : Nat}
    {fnName paramName tblName : String} {tbid : BlockId} {N M : Nat}
    (hN : 0 < N) (hM : 0 < M) (hNlt : N < 2 ^ 31) (hNM : N * M < ptrDiffLimit)
    (hne : (tblName == paramName) = false)
    (hlook : (prog.fnStatics fnName ++ prog.globalEnv).lookup tblName =
      some (tbid, .array (.array (.const_ (.int .i8)) (some M)) (some N))) :
    PCMBodyValid prog strict memLibcExt n fnName (str2dFn fnName paramName tblName)
      (str2dSpec tbid N M) := by
  pcm_enter
  rcases _g with ⟨xv, bm, u0⟩
  have _hSt1 : PCMSt _m
      (⌜[Val.int IntKind.i32 _bv] = [Val.int IntKind.i32 xv] ∧ bm.size = N * M⌝ ∗
        (StackSlot prog.tags _b (CTy.int IntKind.i32) (Val.int IntKind.i32 _bv) ∗
         BlockInfo tbid bm ∗ BytesAt tbid 0 q4 [u0])) _F :=
    _hSt.conseq (by pcm_cancel)
  clear _hSt
  obtain ⟨⟨heq, hsz⟩, _hSt⟩ := _hSt1.elim_pure_left
  clear _hSt1
  injection heq with harg _; cases harg.symm
  have hlookup_env : ((paramName, _b, CTy.int .i32) :: (prog.fnStatics fnName ++ prog.globalEnv)).lookup tblName =
      some (tbid, .array (.array (.const_ (.int .i8)) (some M)) (some N)) := by
    simp only [List.lookup, hne, hlook]
  have hbmod : _bv.toInt.bmod (2 ^ 32) = _bv.toInt := by
    have h1 := _bv.le_toInt; have h2 := _bv.toInt_lt
    exact Int.bmod_eq_of_le (by simpa [IntKind.bits] using h1) (by simpa [IntKind.bits] using h2)
  pcm_steps
  -- Only Branch 2 (`x >= 0`) remains; Branch 1 (`x < 0`) was already closed by `pcm_steps`!
  have hx0 : 0 ≤ _bv.toInt := by
    simp only [IntKind.usualArith, IntKind.signed, IntKind.bits, ↓reduceIte,
      BitVec.toInt_ofInt, cmpOrd, show (0 : Int).bmod (2 ^ 32) = 0 from rfl] at _hand
    erw [hbmod] at _hand
    by_cases hc : 0 ≤ _bv.toInt
    · exact hc
    · simp [hc] at _hand; exact absurd rfl _hand
  -- Evaluate `sizeof((tbl))`
  refine WP.sizeOfExpr_2d_array_pp hlookup_env ?_
  pcm_steps
  -- Evaluate `sizeof((tbl[0]))`
  refine WP.sizeOfExpr_2d_row_pp hlookup_env ?_
  have hlim : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
  have hNMlt : N * M < 2 ^ 64 := by omega
  have hMlt : M < 2 ^ 64 := by have : M ≤ N * M := Nat.le_mul_of_pos_left M hN; omega
  have hdivStep : applyBinary strict prog.tags _m .div
      (.int .u64 (BitVec.ofNat 64 (N * M))) (.int .u64)
      (.int .u64 (BitVec.ofNat 64 M)) (.int .u64) =
      some (.int .u64 (BitVec.ofNat 64 N), .int .u64) := by
    unfold applyBinary evalIntBinary
    have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
    have hMmod : ((M : Int) % ((2 ^ 64 : Nat) : Int)).toNat = M := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]; exact Int.toNat_natCast M
    have hNMmod : (((N * M : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat = N * M := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]; exact Int.toNat_natCast _
    have htdiv : ((N * M : Nat) : Int).tdiv (M : Int) = (N : Int) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv, Nat.mul_div_cancel _ hM]
    have hNlt64 : N < 2 ^ 64 := by omega
    have hofExact : ofIntExact IntKind.u64 (N : Int) = some (.int .u64 (BitVec.ofNat 64 N)) := by
      unfold ofIntExact
      simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      congr 1
    have hMne0 : ((M : Int) == 0) = false := by simp; omega
    simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      valAsInt?, hua, IntKind.signed, IntKind.bits, bind, Option.bind,
      pure, Pure.pure, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      Nat.mod_eq_of_lt hNMlt, Nat.mod_eq_of_lt hMlt, hMmod, hNMmod,
      hMne0, htdiv, hofExact]
  refine WP.of_exprPure
    (es' := .ret (.rval (.int .u64 (BitVec.ofNat 64 N)) (.int .u64))
      [.binRhsF .lt (.int .i32 _bv) (CTy.int .i32).decay, .logAndEndF])
    (m' := _m) (mods' := []) (by simp [stepExprPure, hdivStep]) ?_
  pcm_steps
  -- Only Branch 2a (`x < N`) remains; Branch 2b (`x >= N`) was already closed by `pcm_steps`!
  have hxN : _bv.toInt.toNat < N := by
    have hNlt64 : N < 2 ^ 64 := by omega
    have hua32 : IntKind.i32.usualArith IntKind.u64 = .u64 := rfl
    simp only [hua32, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat, cmpOrd, Nat.mod_eq_of_lt hNlt64] at _hande
    have hbvLt : _bv.toInt < 2 ^ 31 := _bv.toInt_lt
    have htoNat : ((_bv.toInt % ((2 ^ 64 : Nat) : Int)).toNat : Int) = _bv.toInt := by
      rw [Int.emod_eq_of_lt hx0 (by omega)]; omega
    have hN_bv : ((N : Int) % ((2 ^ 64 : Nat) : Int)).toNat = N := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      exact Int.toNat_natCast N
    erw [htoNat, hN_bv] at _hande
    by_cases hc : _bv.toInt < (N : Int)
    · omega
    · simp [hc] at _hande; exact absurd rfl _hande
  have hLiveSt : PCMSt _ (BlockInfo tbid bm ∗ BytesAt tbid 0 q4 [u0] ∗
      StackSlot prog.tags _b (CTy.int IntKind.i32) (Val.int IntKind.i32 _bv)) _F :=
    _hSt.conseq (by pcm_cancel)
  obtain ⟨blk, hmb, hbm⟩ := PCMSt.bytesAt_live (by simp : 0 < [u0].length) hLiveSt
  have hblkSz : blk.size = N * M := by
    have : blk.size = bm.size := congrArg BlockMeta.size hbm
    omega
  refine WP.index_2d_str_array (N := N) (M := M) (idx := _bv.toInt.toNat)
    hmb hblkSz (by simp [IntKind.signed]; omega) hxN hM ?_
  refine WP.return_val_pcm rfl rfl rfl rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ ?_ trivial
  have hpure : Val.ptr tbid (Int64.ofInt ((_bv.toInt.toNat * M : Nat) : Int)) = Val.null ∨
      ∃ k < N, Val.ptr tbid (Int64.ofInt ((_bv.toInt.toNat * M : Nat) : Int)) =
        Val.ptr tbid (Int64.ofInt ((k * M : Nat) : Int)) :=
    Or.inr ⟨_bv.toInt.toNat, hxN, rfl⟩
  exact (_hPost.intro_pure_left hpure).conseq (by pcm_cancel)

private theorem str2d_table_pcmSt {m : Mem} {tbid : BlockId} {tblk : Block} {N M : Nat}
    (hN : 0 < N) (hM : 0 < M) (hmb : m.blocks tbid = some tblk) (h2d : Str2DBlock N M tblk) :
    ∃ u0 : UInt8, PCMSt m (BlockInfo tbid (BlockMeta.ofBlock tblk) ∗ BytesAt tbid 0 q4 [u0])
      (frameHalfPCM m (fun _ => False)) := by
  have hpos : 0 < N * M := Nat.mul_pos hN hM
  obtain ⟨u0, hu0⟩ := h2d.2.2.2.2.1 0 hpos
  have hc : Heaplet.Compat (Heaplet.metaOnly tbid (BlockMeta.ofBlock tblk))
      (Heaplet.bytesSlice tbid 0 q4 [.byte u0]) :=
    ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
  have hP : (BlockInfo tbid (BlockMeta.ofBlock tblk) ∗ BytesAt tbid 0 q4 [u0])
      (Heaplet.op (Heaplet.metaOnly tbid (BlockMeta.ofBlock tblk)) (Heaplet.bytesSlice tbid 0 q4 [.byte u0])) :=
    ⟨_, _, hc, rfl, rfl, rfl⟩
  have hlb := bytesSlice_liveBounded (o := 0) (q := q4) (bs := [.byte u0]) (num := 1) (den := 4)
    hmb (by simp [h2d.2.2.1]; omega) (fun i hi => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this; simpa using hu0) (by decide)
  exact ⟨u0, liveBounded_to_PCMSt (by decide) (by decide) hP hlb⟩

private theorem str2d_table_stateless {prog : Prog} {env : Env} {m0 : Mem}
    {c : FnContract Unit} {fnName paramName tblName : String} {N M : Nat}
    (hN : 0 < N) (hM : 0 < M) (hNlt : N < 2 ^ 31) (hNM : N * M < ptrDiffLimit)
    (hne : (tblName == paramName) = false)
    (hstat : prog.fnStatics fnName = []) (hgenv : prog.globalEnv = env)
    (htbl : Str2DTableFact env m0 tblName N M)
    (hcName : c.fnName = fnName) (hcRet : c.retTy = .ptr (.const_ (.int .i8)))
    (hcParams : c.paramTys = [.int .i32])
    (hcPost : ∀ m xv rv m', C99.Spec.OptCString m' rv →
      c.post prog.tags (fun _ => False) () m [.int .i32 xv] rv m' ())
    (hf : prog.fns fnName = some (str2dFn fnName paramName tblName))
    (hp : prog.fnProtos fnName = some (.ptr (.const_ (.int .i8)), [.int .i32], false)) :
    StatelessCall strict Libc.ExtStep false prog env m0 c := by
  obtain ⟨tbid, tblk, hlookEnv, hmb0, h2d⟩ := htbl
  have hlook : (prog.fnStatics fnName ++ prog.globalEnv).lookup tblName =
      some (tbid, .array (.array (.const_ (.int .i8)) (some M)) (some N)) := by
    rw [hstat, List.nil_append, hgenv]; exact hlookEnv
  intro m os args hro hlen hty _
  rw [hcParams] at hlen hty
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨xv, rfl⟩ := hty _ a (List.Mem.head _)
  have hmb : m.blocks tbid = some tblk := hro tbid tblk hmb0 h2d.1 h2d.2.1
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.int .i32])
    (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl) rfl hty
  have hV : ∀ n, PCMFnValid prog strict memLibcExt n fnName (str2dSpec tbid N M) :=
    fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩
      (fun i => str2d_table_body (n := i) hN hM hNlt hNM hne hlook) n
  obtain ⟨u0, hsBI⟩ := str2d_table_pcmSt hN hM hmb h2d
  have hsInit : PCMSt m ((str2dSpec tbid N M).pre (xv, BlockMeta.ofBlock tblk, u0) [.int .i32 xv] ∗ pemp)
      (frameHalfPCM m (fun _ => False)) :=
    (hsBI.intro_pure_left ⟨rfl, h2d.2.2.1⟩).conseq (psep_emp_right _).mpr
  refine run_stateless_nonvoid (fun _ => false) (allowed := fun _ => False) (R := pemp)
    (fn := str2dFn fnName paramName tblName)
    (S := str2dSpec tbid N M) (g := (xv, BlockMeta.ofBlock tblk, u0))
    hcName hcRet rfl (Or.inr (Or.inl rfl))
    (fun _ h => h.elim) hf hp rfl rfl hco
    rfl
    (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    hV hsInit trivial ?_
  intro rv m' os' hsPost _
  dsimp only [str2dSpec] at hsPost
  have hsPost1 : PCMSt m'
      (⌜rv = .null ∨ ∃ k < N, rv = .ptr tbid (Int64.ofInt ((k * M : Nat) : Int))⌝ ∗
        (BlockInfo tbid (BlockMeta.ofBlock tblk) ∗ BytesAt tbid 0 q4 [u0])) _ :=
    hsPost.conseq (by pcm_cancel)
  obtain ⟨hrv, _⟩ := hsPost1.elim_pure_left
  refine ⟨?_, fun hfr => hcPost m xv rv m' ?_⟩
  · rcases hrv with rfl | ⟨k, _, rfl⟩ <;> trivial
  · rcases hrv with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · right
      have hmb' : m'.blocks tbid = some tblk := (hfr.1 tbid (by simp [hmb]) (fun h => h)).trans hmb
      obtain ⟨len, _, hstr⟩ := str2DBlock_strlenAt hmb' h2d hk
      exact ⟨tbid, _, len, rfl, hstr⟩

theorem uc_bidi_class_name_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.BidiName.uc_bidi_class_name_contract := by
  obtain ⟨_, hfns, hprotos, hgenv, hstat⟩ := init_prog_eq hi
  have htab := init_tables hi
  exact str2d_table_stateless (fnName := "uc_bidi_class_name") (paramName := "bidi_class")
    (tblName := "u_bidi_class_name") (N := 19) (M := 4)
    (by decide) (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide)
    (hstat _) hgenv htab.bidiName rfl rfl rfl (fun _ _ _ _ h => h)
    ((congrFun hfns _).trans baseProg_fn_uc_bidi_class_name)
    ((congrFun hprotos _).trans baseProg_proto_uc_bidi_class_name)

theorem uc_bidi_class_long_name_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.BidiLongname.uc_bidi_class_long_name_contract := by
  obtain ⟨_, hfns, hprotos, hgenv, hstat⟩ := init_prog_eq hi
  have htab := init_tables hi
  exact str2d_table_stateless (fnName := "uc_bidi_class_long_name") (paramName := "bidi_class")
    (tblName := "u_bidi_class_long_name") (N := 19) (M := 24)
    (by decide) (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide)
    (hstat _) hgenv htab.bidiLong rfl rfl rfl (fun _ _ _ _ h => h)
    ((congrFun hfns _).trans baseProg_fn_uc_bidi_class_long_name)
    ((congrFun hprotos _).trans baseProg_proto_uc_bidi_class_long_name)

theorem uc_indic_conjunct_break_name_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.IncbName.uc_indic_conjunct_break_name_contract := by
  obtain ⟨_, hfns, hprotos, hgenv, hstat⟩ := init_prog_eq hi
  have htab := init_tables hi
  exact str2d_table_stateless (fnName := "uc_indic_conjunct_break_name")
    (paramName := "indic_conjunct_break") (tblName := "u_indic_conjunct_break_name") (N := 4) (M := 10)
    (by decide) (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide)
    (hstat _) hgenv htab.incbName rfl rfl rfl (fun _ _ _ _ h => h)
    ((congrFun hfns _).trans baseProg_fn_uc_indic_conjunct_break_name)
    ((congrFun hprotos _).trans baseProg_proto_uc_indic_conjunct_break_name)

theorem uc_joining_type_name_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.JoiningtypeName.uc_joining_type_name_contract := by
  obtain ⟨_, hfns, hprotos, hgenv, hstat⟩ := init_prog_eq hi
  have htab := init_tables hi
  exact str2d_table_stateless (fnName := "uc_joining_type_name") (paramName := "joining_type")
    (tblName := "u_joining_type_name") (N := 6) (M := 2)
    (by decide) (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide)
    (hstat _) hgenv htab.joinName rfl rfl rfl (fun _ _ _ _ h => h)
    ((congrFun hfns _).trans baseProg_fn_uc_joining_type_name)
    ((congrFun hprotos _).trans baseProg_proto_uc_joining_type_name)

theorem uc_joining_type_long_name_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.JoiningtypeLongname.uc_joining_type_long_name_contract := by
  obtain ⟨_, hfns, hprotos, hgenv, hstat⟩ := init_prog_eq hi
  have htab := init_tables hi
  exact str2d_table_stateless (fnName := "uc_joining_type_long_name") (paramName := "joining_type")
    (tblName := "u_joining_type_long_name") (N := 6) (M := 14)
    (by decide) (by decide) (by decide) (by unfold ptrDiffLimit; decide) (by decide)
    (hstat _) hgenv htab.joinLong rfl rfl rfl (fun _ _ _ _ h => h)
    ((congrFun hfns _).trans baseProg_fn_uc_joining_type_long_name)
    ((congrFun hprotos _).trans baseProg_proto_uc_joining_type_long_name)

/-! ## 10. `uc_bidi_category_name` (delegates to `uc_bidi_class_name`) -/

private theorem bidiCategoryName_body {prog : Prog} {n : Nat} {tbid : BlockId}
    (hvalidClass : ∀ i, PCMFnValid prog strict memLibcExt i "uc_bidi_class_name" (str2dSpec tbid 19 4))
    (hpClass : prog.fnProtos "uc_bidi_class_name" = some (.ptr (.const_ (.int .i8)), [.int .i32], false))
    (hnotEnv : (prog.fnStatics "uc_bidi_category_name" ++ prog.globalEnv).lookup "uc_bidi_class_name" = none)
    (hnotEnum : enumConst? prog.tags "uc_bidi_class_name" = none) :
    PCMBodyValid prog strict memLibcExt n "uc_bidi_category_name"
      Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name (str2dSpec tbid 19 4) := by
  let N19 : Nat := 19
  let M4 : Nat := 4
  change PCMBodyValid prog strict memLibcExt n "uc_bidi_category_name"
    Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name (str2dSpec tbid N19 M4)
  pcm_enter
  rcases _g with ⟨xv, bm, u0⟩
  have _hSt1 : PCMSt _m
      (⌜[Val.int IntKind.i32 _bv] = [Val.int IntKind.i32 xv] ∧ bm.size = N19 * M4⌝ ∗
        (StackSlot prog.tags _b (CTy.int IntKind.i32) (Val.int IntKind.i32 _bv) ∗
         BlockInfo tbid bm ∗ BytesAt tbid 0 q4 [u0])) _F :=
    _hSt.conseq (by pcm_cancel)
  clear _hSt
  obtain ⟨⟨heq, hsz⟩, _hSt⟩ := _hSt1.elim_pure_left
  clear _hSt1
  injection heq with harg _; cases harg.symm
  pcm_steps
  have hco : coerceCallArgs _m [.int .i32] false [(.int .i32 _bv, (CTy.int .i32).decay)] = some [.int .i32 _bv] := by
    unfold coerceCallArgs; simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, ofIntCast, IntKind.signed]
  have hsCall : PCMSt _m ((str2dSpec tbid 19 4).pre (_bv, bm, u0) [.int .i32 _bv] ∗
      StackSlot prog.tags _b (CTy.int IntKind.i32) (Val.int IntKind.i32 _bv)) _F := by
    dsimp only [str2dSpec]
    exact (_hSt.intro_pure_left (⟨rfl, hsz⟩ : [Val.int .i32 _bv] = [Val.int .i32 _bv] ∧ bm.size = 19 * 4)).conseq (by pcm_cancel)
  refine WP.call (_bv, bm, u0) rfl (hvalidClass n) rfl hco hsCall trivial ?_
  intro rv m' os' _hSt _
  dsimp only [str2dSpec] at _hSt
  have _hSt2 : PCMSt m'
      (⌜rv = .null ∨ ∃ k < N19, rv = .ptr tbid (Int64.ofInt ((k * M4 : Nat) : Int))⌝ ∗
        (StackSlot prog.tags _b (CTy.int IntKind.i32) (Val.int IntKind.i32 _bv) ∗
         BlockInfo tbid bm ∗ BytesAt tbid 0 q4 [u0])) _F :=
    _hSt.conseq (by pcm_cancel)
  clear _hSt
  obtain ⟨hrv, _hSt⟩ := _hSt2.elim_pure_left
  clear _hSt2
  have hcast : castVal m' (.ptr (.const_ (.int .i8))) rv = some rv := by
    unfold castVal; rcases hrv with rfl | ⟨_, _, rfl⟩ <;> rfl
  refine WP.return_val_pcm rfl rfl hcast rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ ?_ trivial
  exact (_hPost.intro_pure_left hrv).conseq (by pcm_cancel)

theorem uc_bidi_category_name_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUnictype.BidiName.uc_bidi_category_name_contract := by
  obtain ⟨htags, hfns, hprotos, hgenv, hstat⟩ := init_prog_eq hi
  have htab := init_tables hi
  obtain ⟨tbid, tblk, hlookEnv, hmb0, h2d⟩ := htab.bidiName
  have hfClass : prog.fns "uc_bidi_class_name" =
      some (str2dFn "uc_bidi_class_name" "bidi_class" "u_bidi_class_name") :=
    (congrFun hfns _).trans baseProg_fn_uc_bidi_class_name
  have hpClass : prog.fnProtos "uc_bidi_class_name" = some (.ptr (.const_ (.int .i8)), [.int .i32], false) :=
    (congrFun hprotos _).trans baseProg_proto_uc_bidi_class_name
  have hfCat : prog.fns "uc_bidi_category_name" =
      some Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name :=
    (congrFun hfns _).trans baseProg_fn_uc_bidi_category_name
  have hpCat : prog.fnProtos "uc_bidi_category_name" =
      some (Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name.retTy,
        (str2dSpec tbid 19 4).paramTys, false) :=
    (congrFun hprotos _).trans baseProg_proto_uc_bidi_category_name
  have hlookClass : (prog.fnStatics "uc_bidi_class_name" ++ prog.globalEnv).lookup "u_bidi_class_name" =
      some (tbid, .array (.array (.const_ (.int .i8)) (some 4)) (some 19)) := by
    rw [hstat, List.nil_append, hgenv]; exact hlookEnv
  have hVClass : ∀ n, PCMFnValid prog strict memLibcExt n "uc_bidi_class_name" (str2dSpec tbid 19 4) :=
    fun n => PCMBodyValid.to_fnValid hfClass ⟨rfl, rfl, rfl⟩
      (fun i => str2d_table_body (n := i) (by decide) (by decide) (by decide)
        (by unfold ptrDiffLimit; decide) (by decide) hlookClass) n
  let ok : String → Bool := fun s => s == "uc_bidi_class_name"
  have hgenvOk : envOk ok (prog.fnStatics "uc_bidi_category_name" ++ prog.globalEnv) :=
    envOk_init (hstat _) hgenv htab (by decide)
  have hnotEnv : (prog.fnStatics "uc_bidi_category_name" ++ prog.globalEnv).lookup "uc_bidi_class_name" = none :=
    hgenvOk "uc_bidi_class_name" (by decide)
  have hnotEnum : enumConst? prog.tags "uc_bidi_class_name" = none :=
    htags ▸ baseProg_enumConst?_none (by decide)
  have hVCat : ∀ n, PCMFnValid prog strict memLibcExt n "uc_bidi_category_name" (str2dSpec tbid 19 4) :=
    fun n => PCMBodyValid.to_fnValid hfCat ⟨rfl, rfl, rfl⟩
      (fun i => bidiCategoryName_body (n := i) hVClass hpClass hnotEnv hnotEnum) n
  have htermClass : CalleeTerminates prog strict Libc.ExtStep "uc_bidi_class_name" :=
    calleeTerminates_internal (fun _ => false) hfClass
      rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  intro m os args hro hlen hty _
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨xv, rfl⟩ := hty _ a (List.Mem.head _)
  have hmb : m.blocks tbid = some tblk := hro tbid tblk hmb0 h2d.1 h2d.2.1
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.int .i32])
    (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl) rfl hty
  obtain ⟨u0, hsBI⟩ := str2d_table_pcmSt (by decide) (by decide) hmb h2d
  have hsInit : PCMSt m ((str2dSpec tbid 19 4).pre (xv, BlockMeta.ofBlock tblk, u0) [.int .i32 xv] ∗ pemp)
      (frameHalfPCM m (fun _ => False)) :=
    (hsBI.intro_pure_left ⟨rfl, h2d.2.2.1⟩).conseq (psep_emp_right _).mpr
  refine run_stateless_nonvoid ok (allowed := fun _ => False) (R := pemp)
    (g := (xv, BlockMeta.ofBlock tblk, u0)) rfl rfl rfl (Or.inr (Or.inl rfl))
    (fun _ h => h.elim) hfCat hpCat rfl rfl hco (by decide)
    (fun p hp => by
      simp only [Libunistring.LibUnictype.BidiName.sourceTU_fn_uc_bidi_category_name,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; decide)
    hgenvOk
    (fun sym hok => by
      have : sym = "uc_bidi_class_name" := beq_iff_eq.mp hok
      subst this; exact hnotEnum)
    (fun sym hok => by
      have : sym = "uc_bidi_class_name" := beq_iff_eq.mp hok
      subst this; exact @htermClass)
    hVCat hsInit trivial ?_
  intro rv m' os' hsPost _
  dsimp only [str2dSpec] at hsPost
  have hsPost1 : PCMSt m'
      (⌜rv = .null ∨ ∃ k < 19, rv = .ptr tbid (Int64.ofInt ((k * 4 : Nat) : Int))⌝ ∗
        (BlockInfo tbid (BlockMeta.ofBlock tblk) ∗ BytesAt tbid 0 q4 [u0])) _ :=
    hsPost.conseq (by pcm_cancel)
  obtain ⟨hrv, _⟩ := hsPost1.elim_pure_left
  refine ⟨?_, fun hfr => ?_⟩
  · rcases hrv with rfl | ⟨k, _, rfl⟩ <;> trivial
  · rcases hrv with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · right
      have hmb' : m'.blocks tbid = some tblk := (hfr.1 tbid (by simp [hmb]) (fun h => h)).trans hmb
      obtain ⟨len, _, hstr⟩ := str2DBlock_strlenAt hmb' h2d hk
      exact ⟨tbid, _, len, rfl, hstr⟩

/-! ## 11. `uninorm_decomposing_form` -/

private abbrev uninormPtrTy : CTy :=
  .typedef "uninorm_t" (.ptr (.const_ (.structTy "unicode_normalization_form")))

private theorem collectTagEnv_skip {tu : TU} {rest : List TU}
    (h : collectTagEnv tu.items = []) :
    collectTagEnv ((tu :: rest).flatMap (·.items)) = collectTagEnv (rest.flatMap (·.items)) := by
  rw [collectTagEnv_flatMap, List.flatMap_cons, h, List.nil_append, ← collectTagEnv_flatMap]

private def uninormTagDef : TagDef :=
  .structDef [
    ("description", .int .u32),
    ("decomposer", .fnPtr (.int .i32)
      [.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))),
       .ptr (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false),
    ("composer", .fnPtr
      (.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))
      [.typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))),
       .typedef "ucs4_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false),
    ("decomposing_variant", .ptr (.const_ (.structTy "unicode_normalization_form")))] 1

private theorem baseProg_tags_head :
    ∃ rest, baseProg.tags = ("unicode_normalization_form", uninormTagDef) :: rest := by
  change ∃ rest, collectTagEnv (Libunistring.Contracted.files.flatMap (·.items)) = _ :: rest
  unfold Libunistring.Contracted.files
  rw [collectTagEnv_skip rfl, collectTagEnv_skip rfl, collectTagEnv_skip rfl, collectTagEnv_skip rfl,
      collectTagEnv_skip rfl, collectTagEnv_skip rfl, collectTagEnv_skip rfl, collectTagEnv_skip rfl]
  rw [collectTagEnv_flatMap, List.flatMap_cons]
  have h18 : collectTagEnv Libunistring.LibUninorm.DecomposingForm.sourceTU.items =
      [("unicode_normalization_form", uninormTagDef)] := rfl
  rw [h18]
  exact ⟨_, rfl⟩

private theorem fieldLayout_uninorm_decomposing :
    fieldLayout? baseProg.tags (.structTy "unicode_normalization_form") "decomposing_variant" =
      some (24, .ptr (.const_ (.structTy "unicode_normalization_form"))) := by
  obtain ⟨rest, htags⟩ := baseProg_tags_head
  rw [htags]
  unfold fieldLayout?
  simp only [CTy.unqual, List.lookup, beq_self_eq_true, uninormTagDef]
  simp [findStructField, sizeofTy, sizeofAux, alignofTy, alignofAux, memberBit, CTy.bitWidth?,
    IntKind.bytes, IntKind.bits, IntKind.align]
  decide

private theorem readVal_ptr_extract {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {inner : CTy} {rv : Val} (hr : Sem.readVal tags m b off (.ptr inner) = some rv) :
    ∃ blk bs dp, m.blocks b = some blk ∧
      Mem.isAligned blk off 8 = true ∧
      m.readBytes b off 8 = some bs ∧
      bs.length = 8 ∧
      Mem.decodePtr bs = some dp ∧
      ((dp = .null ∧ rv = .null) ∨ ∃ b' o', dp = .ptr b' o' ∧ rv = .ptr b' o') := by
  unfold Sem.readVal at hr
  simp only [CTy.unqual, bind, Option.bind] at hr
  cases hmb : m.blocks b with
  | none => simp [hmb] at hr
  | some blk =>
    simp only [hmb] at hr
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      cases hrb : m.readBytes b off 8 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        have hlen : bs.length = 8 := by
          have hrb' := hrb
          unfold Mem.readBytes at hrb'
          simp only [hmb, bind, Option.bind, pure, Pure.pure] at hrb'
          cases hin : Mem.inBounds blk off 8 <;> simp [hin, guard] at hrb'
          subst hrb'; simp
        cases hdec : Mem.decodePtr bs with
        | none => simp [hdec] at hr
        | some dp =>
          simp only [hdec] at hr
          cases dp with
          | null =>
            simp only [pure, Pure.pure, Option.some.injEq] at hr; subst hr
            exact ⟨blk, bs, .null, rfl, hal, rfl, hlen, hdec, Or.inl ⟨rfl, rfl⟩⟩
          | ptr pb po =>
            simp only [pure, Pure.pure, Option.some.injEq] at hr; subst hr
            exact ⟨blk, bs, .ptr pb po, rfl, hal, rfl, hlen, hdec, Or.inr ⟨pb, po, rfl, rfl⟩⟩
          | fnPtr _ => cases hr

private def uninormDecomposingSpec : PCMFnSpec where
  paramTys := Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form.params.map (·.ty)
  retTy := Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form.retTy
  ghost := BlockId × Int64 × Nat × BlockMeta × List MemByte × Mem.DecodedPtr × Val
  pre := fun g args =>
    let (b, off, o24, bm, bs, dp, rv) := g
    ⌜args = [.ptr b off] ∧ (Int64.ofInt (off.toInt + 24)).toInt = (o24 : Int) ∧
      (bm.baseAddr.toNat + o24) % 8 = 0 ∧ bs.length = 8 ∧
      Mem.decodePtr bs = some dp ∧
      ((dp = .null ∧ rv = .null) ∨ ∃ b' o', dp = .ptr b' o' ∧ rv = .ptr b' o')⌝ ∗
      (BlockInfo b bm ∗ PointsToRaw b o24 q4 bs)
  post := fun g _ rv =>
    let (b, _, o24, bm, bs, _, rv0) := g
    ⌜rv = rv0⌝ ∗ (BlockInfo b bm ∗ PointsToRaw b o24 q4 bs)

private theorem int64_ofInt_toInt_eq (x : Int64) : Int64.ofInt x.toInt = x := by
  cases x with | ofUInt64 u => cases u with | ofBitVec bv =>
    change Int64.ofUInt64 (UInt64.ofBitVec (BitVec.ofInt 64 bv.toInt)) = _
    rw [BitVec.ofInt_toInt]

private theorem uninormDecomposing_body {prog : Prog} {n : Nat}
    (htags : prog.tags = baseProg.tags) :
    PCMBodyValid prog strict memLibcExt n "uninorm_decomposing_form"
      Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form
      uninormDecomposingSpec := by
  pcm_enter
  rcases _g with ⟨b, off, o24, bm, bs, dp, rv0⟩
  dsimp only at _hSt hk
  have _hSt1 : PCMSt _m
      (⌜[_a] = [Val.ptr b off] ∧ (Int64.ofInt (off.toInt + 24)).toInt = (o24 : Int) ∧
        (bm.baseAddr.toNat + o24) % 8 = 0 ∧ bs.length = 8 ∧
        Mem.decodePtr bs = some dp ∧
        ((dp = .null ∧ rv0 = .null) ∨ ∃ b' o', dp = .ptr b' o' ∧ rv0 = .ptr b' o')⌝ ∗
        (StackSlot prog.tags _b uninormPtrTy _a ∗ BlockInfo b bm ∗ PointsToRaw b o24 q4 bs)) _F :=
    _hSt.conseq (by pcm_cancel)
  clear _hSt
  obtain ⟨⟨heq, ho24, hal8, hlen8, hdec, hrvPtr⟩, _hSt⟩ := _hSt1.elim_pure_left
  clear _hSt1
  injection heq with harg _; cases harg
  pcm_steps
  -- Now at `.arrowF .rval "decomposing_variant"`
  have hRawSt : PCMSt _m (PointsToRaw b o24 q4 bs ∗ (StackSlot prog.tags _b uninormPtrTy (.ptr b off) ∗ BlockInfo b bm)) _F :=
    _hSt.conseq (by pcm_cancel)
  have hrb := PCMSt.readBytes hRawSt (by omega : 0 < bs.length)
  have hBI : ∃ blk, _m.blocks b = some blk ∧ BlockMeta.ofBlock blk = bm := by
    obtain ⟨h, ⟨h1, h2, hc12, rfl, hP1, hP2⟩, hH⟩ := _hSt
    obtain ⟨h2a, h2b, hc2, rfl, hBI2, hRaw2⟩ := hP2
    subst hBI2; subst hRaw2
    have hH1 := (hH.drop_left hc12).drop_right hc2
    have hH2 := (hH.drop_left hc12).drop_left hc2
    have hv := ((Heaplet.ValidIn.op_iff hH1.1).mp hH1.2).1
    have hvRaw := ((Heaplet.ValidIn.op_iff hH2.1).mp hH2.2).1
    have hbyte0 : (Heaplet.bytesSlice b o24 q4 bs).bytes (b, o24) = some (q4, bs[0]'(by omega)) := by
      unfold Heaplet.bytesSlice; dsimp only
      have hc0 : b = b ∧ o24 ≤ o24 ∧ o24 < o24 + bs.length := ⟨rfl, Nat.le_refl _, by omega⟩
      simp only [hc0, and_self, ↓reduceDIte, Nat.sub_self]
    obtain ⟨blk, hmb, _, _⟩ := hvRaw.1 b o24 q4 _ hbyte0
    have hmeta : (Heaplet.metaOnly b bm).blockMeta b = some bm := by simp [Heaplet.metaOnly]
    exact ⟨blk, hmb, (hv.2.1 b bm hmeta).2 blk hmb⟩
  obtain ⟨blk, hmb, hbm⟩ := hBI
  have hoff24 : Int64.ofInt (off.toInt + 24) = Int64.ofInt (o24 : Int) := by
    rw [← ho24, int64_ofInt_toInt_eq]
  have halBlk : Mem.isAligned blk (Int64.ofInt (off.toInt + 24)) 8 = true := by
    unfold Mem.isAligned
    rw [ho24, Int.toNat_natCast]
    have hbase : blk.baseAddr = bm.baseAddr := congrArg BlockMeta.baseAddr hbm
    rw [hbase]; simp [hal8]
  have hread : Sem.readVal baseProg.tags _m b (Int64.ofInt (off.toInt + 24))
      (.ptr (.const_ (.structTy "unicode_normalization_form"))) = some rv0 := by
    unfold Sem.readVal
    simp only [CTy.unqual, bind, Option.bind, hmb, halBlk, guard_true]
    rw [hoff24, ← hlen8, hrb]
    simp only [hdec]
    rcases hrvPtr with ⟨rfl, rfl⟩ | ⟨b', o', rfl, rfl⟩ <;> rfl
  have hfl : fieldLayout? baseProg.tags (.const_ (.structTy "unicode_normalization_form")) "decomposing_variant" =
      some (24, .ptr (.const_ (.structTy "unicode_normalization_form"))) := fieldLayout_uninorm_decomposing
  refine WP.of_exprPure
    (es' := .ret (.rval rv0 (CTy.ptr (.const_ (.structTy "unicode_normalization_form"))).decay) [])
    (m' := _m) (mods' := []) ?_ ?_
  · unfold stepExprPure
    have hread' : Sem.readVal baseProg.tags _m b (Int64.ofInt (off.toInt + (24 : Nat)))
        (.ptr (.const_ (.structTy "unicode_normalization_form"))) = some rv0 := hread
    simp only [CTy.decay, CTy.unqual, htags, hfl, bind, Option.bind, readPlace, ModSet.conflicts,
      List.any_nil, Bool.not_false, guard_true, hread', Option.map_some, pure, Pure.pure]
  have hcast : castVal _m uninormPtrTy rv0 = some rv0 := by
    unfold castVal; rcases hrvPtr with ⟨_, rfl⟩ | ⟨b', o', _, rfl⟩ <;> rfl
  refine WP.return_val_pcm rfl rfl hcast rfl (by pcm_free_stack) (fun _hPost => ?_)
  refine hk _ _ _ ?_ trivial
  exact (_hPost.intro_pure_left (rfl : rv0 = rv0)).conseq (by pcm_cancel)

theorem uninorm_decomposing_form_call {gb sb str eb prog env m0 os0}
    (hi : initProg Libunistring.Contracted.files gb sb str eb = some (prog, env, m0, os0)) :
    StatelessCall strict Libc.ExtStep false prog env m0
      Libunistring.LibUninorm.DecomposingForm.uninorm_decomposing_form_contract := by
  obtain ⟨htags, hfns, hprotos, _, _⟩ := init_prog_eq hi
  intro m os args _ hlen hty hpre
  obtain ⟨nf, rfl⟩ := List.length_eq_one_iff.mp hlen
  change UninormOk prog.tags m nf at hpre
  obtain ⟨rv0, hrf⟩ := Option.isSome_iff_exists.mp hpre
  have hrf' := hrf
  unfold readField? at hrf'
  cases nf with
  | ptr b off =>
    simp only [htags, fieldLayout_uninorm_decomposing, bind, Option.bind] at hrf'
    let off24 : Int64 := Int64.ofInt (off.toInt + (24 : Nat))
    have hrf'' : Sem.readVal baseProg.tags m b off24
        (.ptr (.const_ (.structTy "unicode_normalization_form"))) = some rv0 := hrf'
    obtain ⟨blk, bs, dp, hmb, hal, hrb, hlen8, hdec, hrvPtr⟩ := readVal_ptr_extract hrf''
    have hin : Mem.inBounds blk off24 8 = true := by
      have hrb' := hrb
      unfold Mem.readBytes at hrb'
      rw [hmb] at hrb'
      simp only [bind, Option.bind, pure, Pure.pure] at hrb'
      cases h : Mem.inBounds blk off24 8
      · rw [h] at hrb'; simp [guard] at hrb'
      · rfl
    have hin' := inBounds_iff.mp hin
    have hszLt := blk.sizeLt
    let o24 : Nat := off24.toInt.toNat
    have ho24 : (Int64.ofInt (off.toInt + 24)).toInt = (o24 : Int) := by
      change off24.toInt = (o24 : Int); omega
    have hal8 : ((BlockMeta.ofBlock blk).baseAddr.toNat + o24) % 8 = 0 := by
      unfold Mem.isAligned at hal
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal
      exact hal.2
    have hbytesEq : ∀ i (hi : i < bs.length), blk.bytes (o24 + i) = bs[i]'hi := by
      have hrb' := hrb
      unfold Mem.readBytes at hrb'
      rw [hmb] at hrb'
      simp only [bind, Option.bind, pure, Pure.pure, hin, guard_true, Option.some.injEq] at hrb'
      intro i hi
      have hget := congrArg (fun l => l[i]?) hrb'
      have hi8 : i < 8 := by omega
      simp only [List.getElem?_map, List.getElem?_range, hi8,
        List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hget
      exact hget
    have hc : Heaplet.Compat (Heaplet.metaOnly b (BlockMeta.ofBlock blk))
        (Heaplet.bytesSlice b o24 q4 bs) :=
      ⟨(fun _ _ _ _ _ e _ => by cases e), (fun _ _ _ _ e => by cases e), fun _ => Or.inl rfl⟩
    have hP : (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o24 q4 bs)
        (Heaplet.op (Heaplet.metaOnly b (BlockMeta.ofBlock blk)) (Heaplet.bytesSlice b o24 q4 bs)) :=
      ⟨_, _, hc, rfl, rfl, rfl⟩
    have hlb := bytesSlice_liveBounded (o := o24) (q := q4) (num := 1) (den := 4)
      hmb (by omega) hbytesEq (by decide)
    have hsBI : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o24 q4 bs)
        (frameHalfPCM m (fun _ => False)) :=
      liveBounded_to_PCMSt (by decide) (by decide) hP hlb
    have hsInit : PCMSt m (uninormDecomposingSpec.pre (b, off, o24, BlockMeta.ofBlock blk, bs, dp, rv0)
        [.ptr b off] ∗ pemp) (frameHalfPCM m (fun _ => False)) :=
      (hsBI.intro_pure_left ⟨rfl, ho24, hal8, hlen8, hdec, hrvPtr⟩).conseq (psep_emp_right _).mpr
    have hf : prog.fns "uninorm_decomposing_form" =
        some Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form :=
      (congrFun hfns _).trans baseProg_fn_uninorm_decomposing_form
    have hp : prog.fnProtos "uninorm_decomposing_form" =
        some (Libunistring.LibUninorm.DecomposingForm.sourceTU_fn_uninorm_decomposing_form.retTy,
          uninormDecomposingSpec.paramTys, false) :=
      (congrFun hprotos _).trans baseProg_proto_uninorm_decomposing_form
    have hco := coerceCallArgs_of_typed (m := m) (tys := uninormDecomposingSpec.paramTys)
      (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact Or.inr (Or.inl rfl)) rfl hty
    have hV : ∀ n, PCMFnValid prog strict memLibcExt n "uninorm_decomposing_form" uninormDecomposingSpec :=
      fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩
        (fun i => uninormDecomposing_body (n := i) htags) n
    refine run_stateless_nonvoid (fun _ => false) (allowed := fun _ => False) (R := pemp)
      (g := (b, off, o24, BlockMeta.ofBlock blk, bs, dp, rv0)) rfl rfl rfl (Or.inr (Or.inl rfl))
      (fun _ h => h.elim) hf hp rfl rfl hco (by decide)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      hV hsInit trivial ?_
    intro rv m' os' hsPost _
    dsimp only [uninormDecomposingSpec] at hsPost
    have hsPost1 : PCMSt m' (⌜rv = rv0⌝ ∗ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o24 q4 bs)) _ :=
      hsPost.conseq (by pcm_cancel)
    obtain ⟨hrvEq, _⟩ := hsPost1.elim_pure_left
    refine ⟨?_, fun hfr => ?_⟩
    · rw [hrvEq]; rcases hrvPtr with ⟨_, h⟩ | ⟨b', o', _, h⟩ <;> rw [h] <;> trivial
    · rw [hrvEq]
      change readField? prog.tags m' (.ptr b off) "unicode_normalization_form" "decomposing_variant" = some rv0
      unfold readField?
      simp only [htags, fieldLayout_uninorm_decomposing, bind, Option.bind]
      have hmb' : m'.blocks b = some blk := (hfr.1 b (by simp [hmb]) (fun h => h)).trans hmb
      change Sem.readVal baseProg.tags m' b off24
        (.ptr (.const_ (.structTy "unicode_normalization_form"))) = some rv0
      unfold Sem.readVal; simp only [CTy.unqual, bind, Option.bind, hmb', hal, guard_true]
      have hrb' : m'.readBytes b off24 8 = some bs := by
        unfold Mem.readBytes at hrb ⊢; rw [hmb] at hrb; rw [hmb']; exact hrb
      simp only [hrb', hdec]
      rcases hrvPtr with ⟨rfl, rfl⟩ | ⟨b', o', rfl, rfl⟩ <;> rfl
  | _ => cases hrf'

end Libunistring.Proof.PureAndTables
