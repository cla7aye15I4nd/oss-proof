import Ngtcp2.Proof.Leaf
import Ngtcp2.Proof.Lookup

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM Ngtcp2.Spec
open Ngtcp2 Ngtcp2.Proof.PCM Ngtcp2.Proof.Leaf Ngtcp2.Proof.LoopFreeTerm

/-! # Struct Function Proofs (18 functions across 12 TUs) -/

/-! ## Generic Struct-Getter & Struct-Writer Runners -/

/-- One-field read-only struct getter spec (`fn(p)` returning a scalar/int with `ensures true;`). -/
def struct1Spec (fn : FnDef) (tags : TypeEnv) (foff : Nat) (fty : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    let (b, o, q, v) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + foff) q fty v
  post := fun _ _ rv => ⌜PCMRetCanon fn.retTy rv⌝ ∗ (fun _ => True)

/-- Two-field read-only same-struct getter spec (`fn(p)` reading `f1` and `f2`). -/
def struct2Spec (fn : FnDef) (tags : TypeEnv) (foff1 : Nat) (fty1 : CTy)
    (foff2 : Nat) (fty2 : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Frac × Val × Frac × Val
  pre := fun g args =>
    let (b, o, q1, v1, q2, v2) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + foff1) q1 fty1 v1 ∗
    PointsTo tags b (o + foff2) q2 fty2 v2
  post := fun _ _ rv => ⌜PCMRetCanon fn.retTy rv⌝ ∗ (fun _ => True)

/-- One-field void struct setter spec (`fn(p)` writing `f` with `StructWritable`, `ensures true;`). -/
def struct1WriteSpec (fn : FnDef) (tags : TypeEnv) (foff : Nat) (fty : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o < ptrDiffLimit⌝ ∗
    PointsToAny tags b (o + foff) fty
  post := fun _ _ _ => fun _ => True

theorem nat_eq_of_int64_ofNat {a b : Nat} (ha : a < ptrDiffLimit) (hb : b < ptrDiffLimit)
    (heq : Int64.ofInt (a : Int) = Int64.ofInt (b : Int)) : a = b := by
  have h := congrArg Int64.toInt heq
  rw [int64_ofNat_toInt ha, int64_ofNat_toInt hb] at h
  omega

theorem valHasCTy_ptr_of_isPtr {t : CTy} {b : BlockId} {off : Int64}
    (h : t.isPtr = true) : ValHasCTy t (.ptr b off) := by
  unfold ValHasCTy; unfold CTy.isPtr at h
  cases hu : t.unqual <;> simp [hu] at h ⊢

theorem coerceCallArgs_ptr1 {m : Mem} {t : CTy} {v : Val}
    (hptr : t.isPtr = true) (hv : ValHasCTy t v) :
    coerceCallArgs m [t] false [(v, .void)] = some [v] :=
  coerceCallArgs_of_typed (tys := [t]) (args := [v])
    (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact Or.inr (Or.inl hptr))
    rfl
    (by intro ty a ha; simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha; exact hv)

theorem coerceCallArgs_ptr2 {m : Mem} {t1 t2 : CTy} {v1 v2 : Val}
    (h1 : t1.isPtr = true) (h2 : t2.isPtr = true)
    (hv1 : ValHasCTy t1 v1) (hv2 : ValHasCTy t2 v2) :
    coerceCallArgs m [t1, t2] false [(v1, .void), (v2, .void)] = some [v1, v2] :=
  coerceCallArgs_of_typed (tys := [t1, t2]) (args := [v1, v2])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact Or.inr (Or.inl h1); exact Or.inr (Or.inl h2))
    rfl
    (by intro ty a ha; simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hv1; exact hv2)

/-- Run a 1-field read-only struct getter `fn(p)` with `requires struct_valid(p, st); ensures true;`. -/
theorem run_struct1_nonvoid {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {p : Val} {st fld : String} {foff : Nat} {fty : CTy}
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hnv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hparamLen : fn.params.length = 1) (hparamPtr : ∀ t, fn.params.map (·.ty) = [t] → t.isPtr = true)
    (hvar : fn.variadic = false)
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hfl : fieldLayout? prog.tags (.structTy st) fld = some (foff, fty))
    (hscal : (fty.isIntLike || fty.isPtr) = true)
    (hv : StructValid prog.tags m p st)
    (hbody : ∀ n, PCMBodyValid prog strict noExt n fn.name fn (struct1Spec fn prog.tags foff fty))
    (hPost : ∀ rv m', PCMRetCanon fn.retTy rv →
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) :
    SafetyOblig prog env m0 os0 c m os [p] := by
  have hpath := structPath?_singleton (Or.inl ⟨st, rfl⟩) hfl
  obtain ⟨b, o, blk, v, h, rfl, hb, hlim, _, hPT, hLB⟩ := structValid_field_pointsTo hv hpath hscal
  have hlim0 : o < ptrDiffLimit := by omega
  have hco : coerceCallArgs m (fn.params.map (·.ty)) false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    obtain ⟨pt, hpt⟩ := List.length_eq_one_iff.mp (show (fn.params.map (·.ty)).length = 1 by simp [hparamLen])
    rw [hpt]
    exact coerceCallArgs_ptr1 (hparamPtr pt hpt) (valHasCTy_ptr_of_isPtr (hparamPtr pt hpt))
  have hsInit : PCMSt m ((struct1Spec fn prog.tags foff fty).pre (b, o, q8, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [])) := by
    have h0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT hLB
    exact h0.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim0⟩ (Entails.refl _))))
  have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (struct1Spec fn prog.tags foff fty) :=
    fun n => by
      cases n with
      | zero => exact PCMFnValid.zero _ _
      | succ k =>
        exact pcm_fnValid_succ_of_body hf ⟨rfl, hvar, rfl⟩ (fun i _ => hbody i)
  refine run_leaf_nonvoid_empty kept hname hnotVer hretEq hnv hretScal hf hp rfl rfl hco hlf
    hValid hsInit trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
  exact ⟨hrc, fun _ => hPost rv m' hrc⟩

/-- Run a 2-field read-only struct getter `fn(p)` with `requires struct_valid(p, st); ensures true;`. -/
theorem run_struct2_nonvoid {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {p : Val} {st f1 f2 : String}
    {foff1 foff2 : Nat} {fty1 fty2 : CTy}
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hnv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hparamLen : fn.params.length = 1) (hparamPtr : ∀ t, fn.params.map (·.ty) = [t] → t.isPtr = true)
    (hvar : fn.variadic = false)
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hfl1 : fieldLayout? prog.tags (.structTy st) f1 = some (foff1, fty1))
    (hfl2 : fieldLayout? prog.tags (.structTy st) f2 = some (foff2, fty2))
    (hscal1 : (fty1.isIntLike || fty1.isPtr) = true)
    (hscal2 : (fty2.isIntLike || fty2.isPtr) = true)
    (hv : StructValid prog.tags m p st)
    (hbody : ∀ n, PCMBodyValid prog strict noExt n fn.name fn (struct2Spec fn prog.tags foff1 fty1 foff2 fty2))
    (hPost : ∀ rv m', PCMRetCanon fn.retTy rv →
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) :
    SafetyOblig prog env m0 os0 c m os [p] := by
  have hp1 := structPath?_singleton (Or.inl ⟨st, rfl⟩) hfl1
  have hp2 := structPath?_singleton (Or.inl ⟨st, rfl⟩) hfl2
  obtain ⟨b, o, _, v1, h1, rfl, _, hlim1, _, hPT1, hLB1⟩ := structValid_field_pointsTo hv hp1 hscal1
  obtain ⟨b', o', _, v2, h2, heq, _, hlim2, _, hPT2, hLB2⟩ := structValid_field_pointsTo hv hp2 hscal2
  injection heq with hbEq hoEq; subst hbEq
  have hlim0 : o < ptrDiffLimit := by omega
  have hoEq' : o' = o := (nat_eq_of_int64_ofNat hlim0 (by omega) hoEq).symm
  subst o'
  obtain ⟨h12, hPT12, hLB12⟩ := liveBounded_sep (by decide) (by decide) ⟨h1, hPT1, hLB1⟩ ⟨h2, hPT2, hLB2⟩
  have hco : coerceCallArgs m (fn.params.map (·.ty)) false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    obtain ⟨pt, hpt⟩ := List.length_eq_one_iff.mp (show (fn.params.map (·.ty)).length = 1 by simp [hparamLen])
    rw [hpt]
    exact coerceCallArgs_ptr1 (hparamPtr pt hpt) (valHasCTy_ptr_of_isPtr (hparamPtr pt hpt))
  have hsInit : PCMSt m ((struct2Spec fn prog.tags foff1 fty1 foff2 fty2).pre
      (b, o, q8, v1, q8, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [])) := by
    have h0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT12 hLB12
    exact h0.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim0⟩ (Entails.refl _))))
  have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (struct2Spec fn prog.tags foff1 fty1 foff2 fty2) :=
    fun n => by
      cases n with
      | zero => exact PCMFnValid.zero _ _
      | succ k =>
        exact pcm_fnValid_succ_of_body hf ⟨rfl, hvar, rfl⟩ (fun i _ => hbody i)
  refine run_leaf_nonvoid_empty kept hname hnotVer hretEq hnv hretScal hf hp rfl rfl hco hlf
    hValid hsInit trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
  exact ⟨hrc, fun _ => hPost rv m' hrc⟩

/-- Run a 1-field void struct setter `fn(p)` with `requires struct_writable(p, st); modifies p; ensures true;`. -/
theorem run_struct1_void_write {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {p : Val} {st fld : String} {foff : Nat} {fty : CTy}
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hv : fn.retTy.isVoid = true)
    (hmod : c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [p] = writes [p])
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hparamLen : fn.params.length = 1) (hparamPtr : ∀ t, fn.params.map (·.ty) = [t] → t.isPtr = true)
    (hvar : fn.variadic = false)
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hfl : fieldLayout? prog.tags (.structTy st) fld = some (foff, fty))
    (hw : StructWritable prog.tags (LibGlobals os0.errnoBlk m0) m p st)
    (hbody : ∀ n, PCMBodyValid prog strict noExt n fn.name fn (struct1WriteSpec fn prog.tags foff fty))
    (hPost : ∀ m', c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] .void m' ()) :
    SafetyOblig prog env m0 os0 c m os [p] := by
  have hdisj := hw.2.2
  have hpath := structPath?_singleton (Or.inl ⟨st, rfl⟩) hfl
  obtain ⟨b, o, blk, rfl, hb, hlim, hsField⟩ := of_frameHalf_pointsToAny_structWritable hw hpath
  have hlim0 : o < ptrDiffLimit := by omega
  have hco : coerceCallArgs m (fn.params.map (·.ty)) false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    obtain ⟨pt, hpt⟩ := List.length_eq_one_iff.mp (show (fn.params.map (·.ty)).length = 1 by simp [hparamLen])
    rw [hpt]
    exact coerceCallArgs_ptr1 (hparamPtr pt hpt) (valHasCTy_ptr_of_isPtr (hparamPtr pt hpt))
  have hsInit : PCMSt m ((struct1WriteSpec fn prog.tags foff fty).pre (b, o) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
    hsField.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim0⟩ (Entails.refl _))))
  have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (struct1WriteSpec fn prog.tags foff fty) :=
    fun n => by
      cases n with
      | zero => exact PCMFnValid.zero _ _
      | succ k =>
        exact pcm_fnValid_succ_of_body hf ⟨rfl, hvar, rfl⟩ (fun i _ => hbody i)
  refine run_leaf_void_writes1 kept hdisj hname hnotVer hretEq hv hmod hf hp rfl rfl hco hlf
    hValid hsInit trivial ?_
  intro _ m' _ _ _ _; exact hPost m'

/-! ## Field Type Abbreviations -/

private abbrev u64Ty := CTy.typedef "uint64_t" (CTy.typedef "__uint64_t" (.int .u64))
private abbrev u8PtrTy := CTy.ptr (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8)))
private abbrev socklenTy := CTy.typedef "ngtcp2_socklen" (CTy.typedef "socklen_t" (CTy.typedef "__socklen_t" (.int .u32)))
private abbrev tstampTy := CTy.typedef "ngtcp2_tstamp" (CTy.typedef "uint64_t" (CTy.typedef "__uint64_t" (.int .u64)))
private abbrev oplEntryPtrTy := CTy.ptr (CTy.typedef "ngtcp2_opl_entry" (.structTy "ngtcp2_opl_entry"))

/-! ## 1. `Range` (`ngtcp2_range_len`, `ngtcp2_range_eq`, `ngtcp2_range_not_after`) -/

private theorem range_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo1 fo2 : Nat}
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_range") "end" = some (fo1, u64Ty))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_range") "begin" = some (fo2, u64Ty)) :
    PCMBodyValid prog cfg ext n "ngtcp2_range_len" Range.sourceTU_fn_ngtcp2_range_len
      (struct2Spec Range.sourceTU_fn_ngtcp2_range_len prog.tags fo1 u64Ty fo2 u64Ty) := by
  pcm_enter
  rcases _g with ⟨b, o, q1, v1, q2, v2⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with hp _; subst hp
  pcm_steps
  exact fun _ _ => trivial

private def rangeEqSpec (tags : TypeEnv) (foB foE : Nat) : PCMFnSpec where
  paramTys := Range.sourceTU_fn_ngtcp2_range_eq.params.map (·.ty)
  retTy := Range.sourceTU_fn_ngtcp2_range_eq.retTy
  ghost := (BlockId × Nat × Val × Val) × (BlockId × Nat × Val × Val)
  pre := fun g args =>
    let ((ba, oa, vaB, vaE), (bb, ob, vbB, vbE)) := g
    ⌜args = [.ptr ba (Int64.ofInt (oa : Int)), .ptr bb (Int64.ofInt (ob : Int))] ∧
      oa < ptrDiffLimit ∧ ob < ptrDiffLimit⌝ ∗
    PointsTo tags ba (oa + foB) q8 u64Ty vaB ∗
    PointsTo tags ba (oa + foE) q8 u64Ty vaE ∗
    PointsTo tags bb (ob + foB) q8 u64Ty vbB ∗
    PointsTo tags bb (ob + foE) q8 u64Ty vbE
  post := fun _ _ rv => ⌜PCMRetCanon Range.sourceTU_fn_ngtcp2_range_eq.retTy rv⌝ ∗ (fun _ => True)

private theorem range_eq_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foB foE : Nat}
    (hflB : fieldLayout? prog.tags (.structTy "ngtcp2_range") "begin" = some (foB, u64Ty))
    (hflE : fieldLayout? prog.tags (.structTy "ngtcp2_range") "end" = some (foE, u64Ty)) :
    PCMBodyValid prog cfg ext n "ngtcp2_range_eq" Range.sourceTU_fn_ngtcp2_range_eq
      (rangeEqSpec prog.tags foB foE) := by
  pcm_enter
  rcases _g with ⟨⟨ba, oa, vaB, vaE⟩, ⟨bb, ob, vbB, vbE⟩⟩
  have ⟨⟨heq, _hlima, _hlimb⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1 htl; injection htl with h2 _; subst h1; subst h2
  pcm_steps
  all_goals exact fun _ _ => trivial

private def rangeNotAfterSpec (tags : TypeEnv) (foE : Nat) : PCMFnSpec where
  paramTys := Range.sourceTU_fn_ngtcp2_range_not_after.params.map (·.ty)
  retTy := Range.sourceTU_fn_ngtcp2_range_not_after.retTy
  ghost := (BlockId × Nat × Val) × (BlockId × Nat × Val)
  pre := fun g args =>
    let ((ba, oa, vaE), (bb, ob, vbE)) := g
    ⌜args = [.ptr ba (Int64.ofInt (oa : Int)), .ptr bb (Int64.ofInt (ob : Int))] ∧
      oa < ptrDiffLimit ∧ ob < ptrDiffLimit⌝ ∗
    PointsTo tags ba (oa + foE) q8 u64Ty vaE ∗
    PointsTo tags bb (ob + foE) q8 u64Ty vbE
  post := fun _ _ rv => ⌜PCMRetCanon Range.sourceTU_fn_ngtcp2_range_not_after.retTy rv⌝ ∗ (fun _ => True)

private theorem range_not_after_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foE : Nat}
    (hflE : fieldLayout? prog.tags (.structTy "ngtcp2_range") "end" = some (foE, u64Ty)) :
    PCMBodyValid prog cfg ext n "ngtcp2_range_not_after" Range.sourceTU_fn_ngtcp2_range_not_after
      (rangeNotAfterSpec prog.tags foE) := by
  pcm_enter
  rcases _g with ⟨⟨ba, oa, vaE⟩, ⟨bb, ob, vbE⟩⟩
  have ⟨⟨heq, _hlima, _hlimb⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1 htl; injection htl with h2 _; subst h1; subst h2
  pcm_steps
  exact fun _ _ => trivial

theorem range_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Range.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (_hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨htags, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  have ⟨foB, hflB⟩ := fieldLayout?_of_tu_keys (xs := pre6) (x := Range.sourceTU)
    (st := "ngtcp2_range") (fld := "begin") (fty := u64Ty) rfl preTgKeys6_eq (by decide) rfl rfl
  have ⟨foE, hflE⟩ := fieldLayout?_of_tu_keys (xs := pre6) (x := Range.sourceTU)
    (st := "ngtcp2_range") (fld := "end") (fty := u64Ty) rfl preTgKeys6_eq (by decide) rfl rfl
  rw [← htags] at hflB hflE
  change c ∈ [Range.ngtcp2_range_len_contract, Range.ngtcp2_range_eq_contract,
    Range.ngtcp2_range_not_after_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have hf : prog.fns "ngtcp2_range_len" = some Range.sourceTU_fn_ngtcp2_range_len := by
      rw [hfns]; exact lookup_fns_by_keys (xs := pre6) (x := Range.sourceTU) rfl preFnKeys6_eq (by decide) rfl
    have hp : prog.fnProtos "ngtcp2_range_len" =
        some (Range.sourceTU_fn_ngtcp2_range_len.retTy, Range.sourceTU_fn_ngtcp2_range_len.params.map (·.ty), false) := by
      rw [hprotos]; exact lookup_protos_by_keys (xs := pre6) (x := Range.sourceTU) rfl prePrKeys6_eq (by decide) rfl
    refine run_struct2_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl
      (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hflE hflB rfl rfl hpre
      (fun _ => range_len_body hflE hflB) ?_
    intro rv _ hrc
    obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial
  · have ⟨a, b, hargs⟩ : ∃ a b, args = [a, b] := by
      have hlen2 : args.length = 2 := hlen
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases hlen2
      · cases hlen2
      · exact ⟨a, b, rfl⟩
      · cases hlen2
    subst hargs
    obtain ⟨hva, hvb⟩ := hpre
    have hpB := structPath?_singleton (Or.inl ⟨"ngtcp2_range", rfl⟩) hflB
    have hpE := structPath?_singleton (Or.inl ⟨"ngtcp2_range", rfl⟩) hflE
    obtain ⟨ba, oa, _, vaB, haB, rfl, _, hlimaB, _, hPTaB, hLBaB⟩ := structValid_field_pointsTo hva hpB rfl
    obtain ⟨ba', oa', _, vaE, haE, heqa, _, hlimaE, _, hPTaE, hLBaE⟩ := structValid_field_pointsTo hva hpE rfl
    obtain ⟨bb, ob, _, vbB, hbB, rfl, _, hlimbB, _, hPTbB, hLBbB⟩ := structValid_field_pointsTo hvb hpB rfl
    obtain ⟨bb', ob', _, vbE, hbE, heqb, _, hlimbE, _, hPTbE, hLBbE⟩ := structValid_field_pointsTo hvb hpE rfl
    injection heqa with hbaEq hoaEq; subst hbaEq
    injection heqb with hbbEq hobEq; subst hbbEq
    have hlima : oa < ptrDiffLimit := by omega
    have hlimb : ob < ptrDiffLimit := by omega
    have hoaEq' : oa' = oa := (nat_eq_of_int64_ofNat hlima (by omega) hoaEq).symm
    have hobEq' : ob' = ob := (nat_eq_of_int64_ofNat hlimb (by omega) hobEq).symm
    subst oa'; subst ob'
    obtain ⟨hA, hPTA, hLBA⟩ := liveBounded_sep (by decide) (by decide) ⟨haB, hPTaB, hLBaB⟩ ⟨haE, hPTaE, hLBaE⟩
    obtain ⟨hB, hPTB, hLBB⟩ := liveBounded_sep (by decide) (by decide) ⟨hbB, hPTbB, hLBbB⟩ ⟨hbE, hPTbE, hLBbE⟩
    obtain ⟨hAB, hPTAB, hLBAB⟩ := liveBounded_sep (by decide) (by decide) ⟨hA, hPTA, hLBA⟩ ⟨hB, hPTB, hLBB⟩
    have hf : prog.fns "ngtcp2_range_eq" = some Range.sourceTU_fn_ngtcp2_range_eq := by
      rw [hfns]; exact lookup_fns_by_keys (xs := pre6) (x := Range.sourceTU) rfl preFnKeys6_eq (by decide) rfl
    have hp : prog.fnProtos "ngtcp2_range_eq" =
        some (Range.sourceTU_fn_ngtcp2_range_eq.retTy, Range.sourceTU_fn_ngtcp2_range_eq.params.map (·.ty), false) := by
      rw [hprotos]; exact lookup_protos_by_keys (xs := pre6) (x := Range.sourceTU) rfl prePrKeys6_eq (by decide) rfl
    have hco : coerceCallArgs m (rangeEqSpec prog.tags foB foE).paramTys false
        [(.ptr ba (Int64.ofInt (oa : Int)), .void), (.ptr bb (Int64.ofInt (ob : Int)), .void)] =
        some [.ptr ba (Int64.ofInt (oa : Int)), .ptr bb (Int64.ofInt (ob : Int))] :=
      coerceCallArgs_ptr2 rfl rfl (by simp [ValHasCTy, CTy.unqual]) (by simp [ValHasCTy, CTy.unqual])
    have hsInit : PCMSt m ((rangeEqSpec prog.tags foB foE).pre
        ((ba, oa, vaB, vaE), (bb, ob, vbB, vbE))
        [.ptr ba (Int64.ofInt (oa : Int)), .ptr bb (Int64.ofInt (ob : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) := by
      have h0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPTAB hLBAB
      exact h0.conseq ((psep_emp_right _).mpr.trans
        (psep_mono_left ((psep_assoc _ _ _).mp.trans (psep_pure_intro_left ⟨rfl, hlima, hlimb⟩ (Entails.refl _)))))
    have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_range_eq" (rangeEqSpec prog.tags foB foE) :=
      fun n => by
        cases n with
        | zero => exact PCMFnValid.zero _ _
        | succ k =>
          exact pcm_fnValid_succ_of_body hf ⟨rfl, rfl, rfl⟩ (fun _ _ => range_eq_body hflB hflE)
    refine run_leaf_nonvoid_empty (S := rangeEqSpec prog.tags foB foE) kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      hValid hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · have ⟨a, b, hargs⟩ : ∃ a b, args = [a, b] := by
      have hlen2 : args.length = 2 := hlen
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases hlen2
      · cases hlen2
      · exact ⟨a, b, rfl⟩
      · cases hlen2
    subst hargs
    obtain ⟨hva, hvb⟩ := hpre
    have hpE := structPath?_singleton (Or.inl ⟨"ngtcp2_range", rfl⟩) hflE
    obtain ⟨ba, oa, _, vaE, haE, rfl, _, hlimaE, _, hPTaE, hLBaE⟩ := structValid_field_pointsTo hva hpE rfl
    obtain ⟨bb, ob, _, vbE, hbE, rfl, _, hlimbE, _, hPTbE, hLBbE⟩ := structValid_field_pointsTo hvb hpE rfl
    have hlima : oa < ptrDiffLimit := by omega
    have hlimb : ob < ptrDiffLimit := by omega
    obtain ⟨hAB, hPTAB, hLBAB⟩ := liveBounded_sep (by decide) (by decide) ⟨haE, hPTaE, hLBaE⟩ ⟨hbE, hPTbE, hLBbE⟩
    have hf : prog.fns "ngtcp2_range_not_after" = some Range.sourceTU_fn_ngtcp2_range_not_after := by
      rw [hfns]; exact lookup_fns_by_keys (xs := pre6) (x := Range.sourceTU) rfl preFnKeys6_eq (by decide) rfl
    have hp : prog.fnProtos "ngtcp2_range_not_after" =
        some (Range.sourceTU_fn_ngtcp2_range_not_after.retTy, Range.sourceTU_fn_ngtcp2_range_not_after.params.map (·.ty), false) := by
      rw [hprotos]; exact lookup_protos_by_keys (xs := pre6) (x := Range.sourceTU) rfl prePrKeys6_eq (by decide) rfl
    have hco : coerceCallArgs m (rangeNotAfterSpec prog.tags foE).paramTys false
        [(.ptr ba (Int64.ofInt (oa : Int)), .void), (.ptr bb (Int64.ofInt (ob : Int)), .void)] =
        some [.ptr ba (Int64.ofInt (oa : Int)), .ptr bb (Int64.ofInt (ob : Int))] :=
      coerceCallArgs_ptr2 rfl rfl (by simp [ValHasCTy, CTy.unqual]) (by simp [ValHasCTy, CTy.unqual])
    have hsInit : PCMSt m ((rangeNotAfterSpec prog.tags foE).pre
        ((ba, oa, vaE), (bb, ob, vbE))
        [.ptr ba (Int64.ofInt (oa : Int)), .ptr bb (Int64.ofInt (ob : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) := by
      have h0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPTAB hLBAB
      exact h0.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlima, hlimb⟩ (Entails.refl _))))
    have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_range_not_after" (rangeNotAfterSpec prog.tags foE) :=
      fun n => by
        cases n with
        | zero => exact PCMFnValid.zero _ _
        | succ k =>
          exact pcm_fnValid_succ_of_body hf ⟨rfl, rfl, rfl⟩ (fun _ _ => range_not_after_body hflE)
    refine run_leaf_nonvoid_empty (S := rangeNotAfterSpec prog.tags foE) kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      hValid hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩

/-! ## 2. `Buf` (`ngtcp2_buf_reset`, `ngtcp2_buf_cap`) -/

private theorem ngtcp2_buf_fieldLayouts :
    fieldLayout? baseProg.tags (.structTy "ngtcp2_buf") "begin" = some (0, u8PtrTy) ∧
    fieldLayout? baseProg.tags (.structTy "ngtcp2_buf") "end" = some (8, u8PtrTy) ∧
    fieldLayout? baseProg.tags (.structTy "ngtcp2_buf") "pos" = some (16, u8PtrTy) ∧
    fieldLayout? baseProg.tags (.structTy "ngtcp2_buf") "last" = some (24, u8PtrTy) := by
  have htag : baseProg.tags.lookup "ngtcp2_buf" = some (.structDef
      [("begin", u8PtrTy), ("end", u8PtrTy), ("pos", u8PtrTy), ("last", u8PtrTy)] 1) :=
    lookup_tags_by_keys (xs := pre5) (x := Pkt.sourceTU) rfl preTgKeys5_eq (by decide) rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [fieldLayout?, CTy.unqual, htag, findStructField, sizeofTy, sizeofAux, alignofTy, alignofAux, memberBit, CTy.bitWidth?]; rfl)

private def bufResetSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Buf.sourceTU_fn_ngtcp2_buf_reset.params.map (·.ty)
  retTy := Buf.sourceTU_fn_ngtcp2_buf_reset.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    let (b, o, vBegin) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + 0) Frac.full u8PtrTy vBegin ∗
    PointsToAny tags b (o + 16) u8PtrTy ∗
    PointsToAny tags b (o + 24) u8PtrTy
  post := fun _ _ _ => fun _ => True

private theorem buf_reset_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflB : fieldLayout? prog.tags (.structTy "ngtcp2_buf") "begin" = some (0, u8PtrTy))
    (hflP : fieldLayout? prog.tags (.structTy "ngtcp2_buf") "pos" = some (16, u8PtrTy))
    (hflL : fieldLayout? prog.tags (.structTy "ngtcp2_buf") "last" = some (24, u8PtrTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_buf_reset" Buf.sourceTU_fn_ngtcp2_buf_reset
      (bufResetSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, vBegin⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with hp _; subst hp
  have _hlim0 : o < ptrDiffLimit := by omega
  iterate 16 pcm_step
  have hsz8 : sizeofTy prog.tags u8PtrTy = 8 := by simp [u8PtrTy, sizeofTy, sizeofAux]
  have hnomod : C99.ModSet.conflicts
      [⟨b, Int64.ofInt ((o + 24 : Nat) : Int), sizeofTy prog.tags u8PtrTy⟩]
      b (Int64.ofInt ((o + 16 : Nat) : Int)) (sizeofTy prog.tags u8PtrTy) = false := by
    rw [hsz8]
    simp only [C99.ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true,
      Bool.true_and, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq]
    rw [int64_ofNat_toInt (by omega : o + 24 < ptrDiffLimit),
        int64_ofNat_toInt (by omega : o + 16 < ptrDiffLimit)]
    right; omega
  have hcast : castVal _mW u8PtrTy vBegin = some vBegin := by
    unfold Logic.Canon at _hcan
    cases vBegin <;> simp at _hcan <;> rfl
  refine WP.assign_pointsToAny rfl rfl rfl hnomod hcast
    (_hSt.conseq (by pcm_cancel : _ ⊢ PointsToAny prog.tags b (o + 16) u8PtrTy ∗
      (PointsToRW prog.tags b (o + 24) u8PtrTy vBegin ∗
       StackSlot prog.tags _b (CTy.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf")).ptr (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsTo prog.tags b (o + 0) Frac.full u8PtrTy vBegin)))
    (fun _mW2 _hSt => ?_)
  pcm_steps
  exact fun _ _ => trivial

private theorem allocStack_preserves_block {m m' : Mem} {sz al : Nat} {base : UInt64}
    {init : Nat → MemByte} {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0}
    {bid : BlockId} {bTgt : BlockId} {blkTgt : Block}
    (hblk : m.blocks bTgt = some blkTgt)
    (halloc : m.alloc sz al .rw .stack base init hsz hal hba = (bid, m')) :
    m'.blocks bTgt = some blkTgt := by
  have hlt : bTgt < m.nextBlock := lt_nextBlock_of_some hblk
  unfold Mem.alloc at halloc
  injection halloc with hbid hm'; subst hm'
  simp [Nat.ne_of_lt hlt, hblk]

private theorem writeBytes_preserves_other_block {m m' : Mem} {bid b' : BlockId} {off : Int64}
    {bs : List MemByte} (hne : b' ≠ bid) (h : m.writeBytes bid off bs = some m') :
    m'.blocks b' = m.blocks b' := by
  unfold Mem.writeBytes at h
  split at h
  · cases h
  · split at h
    · injection h with hm'; subst hm'; simp [beq_eq_false_iff_ne.mpr hne]
    · cases h

theorem buf_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Buf.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (_hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨htags, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  obtain ⟨hflB, hflE, hflP, hflL⟩ := ngtcp2_buf_fieldLayouts
  rw [← htags] at hflB hflE hflP hflL
  change c ∈ [Buf.ngtcp2_buf_reset_contract, Buf.ngtcp2_buf_cap_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- ngtcp2_buf_reset
    obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨hv, htc, hdisj⟩ := hpre
    have hpB := structPath?_singleton (Or.inl ⟨"ngtcp2_buf", rfl⟩) hflB
    have hpP := structPath?_singleton (Or.inl ⟨"ngtcp2_buf", rfl⟩) hflP
    have hpL := structPath?_singleton (Or.inl ⟨"ngtcp2_buf", rfl⟩) hflL
    obtain ⟨b, o, blk, vBegin, _, rfl, hb, hlimB, hrdB, _, _⟩ := structValid_field_pointsTo hv hpB rfl
    obtain ⟨b', off', blk', heqTc, hb', hrw, _, _⟩ := htc
    injection heqTc with hbEq hoffEq; subst hbEq
    rw [hb, Option.some.injEq] at hb'; subst hb'
    have ⟨b0, off0, blk0, heqL, hb0, _, _, hsubL⟩ := hv.1
    injection heqL with hb0Eq hoff0Eq; subst hb0Eq
    rw [hb, Option.some.injEq] at hb0; subst hb0
    have ⟨hhiB, halB⟩ := hsubL ["begin"] 0 u8PtrTy hpB
    have ⟨hhiP, halP⟩ := hsubL ["pos"] 16 u8PtrTy hpP
    have ⟨hhiL, halL⟩ := hsubL ["last"] 24 u8PtrTy hpL
    have hsz8 : sizeofTy prog.tags u8PtrTy = 8 := by simp [u8PtrTy, sizeofTy, sizeofAux]
    have hal8 : alignofTy prog.tags u8PtrTy = 8 := by simp [u8PtrTy, alignofTy, alignofAux]
    have ho_toInt : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
    have hoff_nat : off0.toInt.toNat = o := by rw [← hoff0Eq, ho_toInt, Int.toNat_natCast]
    rw [hoff_nat, hsz8] at hhiB hhiP hhiL
    have hlim24 : o + 24 < ptrDiffLimit := by have := blk.sizeLt; omega
    have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨_, List.Mem.head _, rfl⟩
    have hFull := of_frameHalf_fullBlock hall hb
    let allBs := (List.range blk.size).map blk.bytes
    have hlenAll : allBs.length = blk.size := by simp [allBs]
    have hSplit := raw_extract_three_slices (b := b) (o1 := o + 0) (n1 := 8) (o2 := o + 16) (n2 := 8)
      (o3 := o + 24) (n3 := 8) (bs := allBs) (by omega) (by omega) (by rw [hlenAll]; omega)
    obtain ⟨blkB, bsB, hbB, hrbB, _, hencB⟩ := encodeTyped?_of_readVal (by decide) hrdB
    rw [hb, Option.some.injEq] at hbB; subst hbB
    rw [hsz8] at hrbB
    have hsliceB : (allBs.drop (o + 0)).take 8 = bsB := readBytes_slice_eq hb hlimB hrbB
    have halNat : ∀ (foff : Nat), Mem.isAligned blk (Int64.ofInt (off0.toInt + (foff : Int))) (alignofTy prog.tags u8PtrTy) = true →
        o + foff < ptrDiffLimit → (blk.baseAddr.toNat + (o + foff)) % 8 = 0 := by
      intro foff halF hlimF
      rw [hal8] at halF; unfold Mem.isAligned at halF
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at halF
      have hcastF : (Int64.ofInt (off0.toInt + (foff : Int))).toInt = ((o + foff : Nat) : Int) := by
        have hsum : off0.toInt + (foff : Int) = ((o + foff : Nat) : Int) := by rw [← hoff0Eq, ho_toInt]; omega
        rw [hsum]; exact int64_ofNat_toInt hlimF
      rw [hcastF, Int.toNat_natCast] at halF; exact halF.2
    have hhalB := halNat 0 halB (by omega)
    have hhalP := halNat 16 halP (by omega)
    have hhalL := halNat 24 halL hlim24
    have hlenB : bsB.length = 8 := by rw [← hsz8]; exact (encodeTyped?_length prog.tags hencB).1
    have hlenP : ((allBs.drop (o + 16)).take 8).length = 8 := by simp [allBs]; omega
    have hlenL : ((allBs.drop (o + 24)).take 8).length = 8 := by simp [allBs]; omega
    let bm := BlockMeta.ofBlock blk
    have hEntB : BlockInfo b bm ∗ PointsToRaw b (o + 0) Frac.full bsB ⊢ PointsTo prog.tags b (o + 0) Frac.full u8PtrTy vBegin :=
      pexists_intro bm (pexists_intro bsB (psep_pure_intro_left ⟨hencB, by rw [hal8]; exact hhalB, by dsimp [bm, BlockMeta.ofBlock]; omega⟩ (Entails.refl _)))
    have hEntP : BlockInfo b bm ∗ PointsToRaw b (o + 16) Frac.full ((allBs.drop (o + 16)).take 8) ⊢
        PointsToAny prog.tags b (o + 16) u8PtrTy := by
      unfold PointsToAny; rw [hsz8, hal8]
      exact pexists_intro bm (psep_pure_intro_left ⟨hrw, hhalP, by dsimp [bm, BlockMeta.ofBlock]; omega⟩
        (psep_mono_right (pexists_intro _ (psep_pure_intro_left hlenP (Entails.refl _)))))
    have hEntL : BlockInfo b bm ∗ PointsToRaw b (o + 24) Frac.full ((allBs.drop (o + 24)).take 8) ⊢
        PointsToAny prog.tags b (o + 24) u8PtrTy := by
      unfold PointsToAny; rw [hsz8, hal8]
      exact pexists_intro bm (psep_pure_intro_left ⟨hrw, hhalL, by dsimp [bm, BlockMeta.ofBlock]; omega⟩
        (psep_mono_right (pexists_intro _ (psep_pure_intro_left hlenL (Entails.refl _)))))
    have hDup3 : BlockInfo b bm ⊢ BlockInfo b bm ∗ BlockInfo b bm ∗ BlockInfo b bm :=
      (BlockInfo_dup_equiv b bm).mpr.trans (psep_mono_right (BlockInfo_dup_equiv b bm).mpr)
    let remRaw := PointsToRaw b 0 Frac.full (allBs.take (o + 0)) ∗
      PointsToRaw b (o + 0 + 8) Frac.full ((allBs.drop (o + 0 + 8)).take (o + 16 - (o + 0 + 8))) ∗
      PointsToRaw b (o + 16 + 8) Frac.full ((allBs.drop (o + 16 + 8)).take (o + 24 - (o + 16 + 8))) ∗
      PointsToRaw b (o + 24 + 8) Frac.full (allBs.drop (o + 24 + 8))
    have hsPre : PCMSt m (PointsTo prog.tags b (o + 0) Frac.full u8PtrTy vBegin ∗
        PointsToAny prog.tags b (o + 16) u8PtrTy ∗ PointsToAny prog.tags b (o + 24) u8PtrTy)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      have hStep : BlockInfo b bm ∗ PointsToRaw b 0 Frac.full allBs ⊢
          ((BlockInfo b bm ∗ PointsToRaw b (o + 0) Frac.full bsB) ∗
           (BlockInfo b bm ∗ PointsToRaw b (o + 16) Frac.full ((allBs.drop (o + 16)).take 8)) ∗
           (BlockInfo b bm ∗ PointsToRaw b (o + 24) Frac.full ((allBs.drop (o + 24)).take 8))) ∗ remRaw := by
        refine (psep_mono hDup3 hSplit).trans ?_
        rw [hsliceB]
        dsimp only [remRaw]
        pcm_cancel
      exact (hFull.conseq hStep).drop_right.conseq (psep_mono hEntB (psep_mono hEntP hEntL))
    have hsInit : PCMSt m ((bufResetSpec prog.tags).pre (b, o, vBegin) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      hsPre.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim24⟩ (Entails.refl _))))
    have hf : prog.fns "ngtcp2_buf_reset" = some Buf.sourceTU_fn_ngtcp2_buf_reset := by
      rw [hfns]; exact lookup_fns_by_keys (xs := pre7) (x := Buf.sourceTU) rfl preFnKeys7_eq (by decide) rfl
    have hp : prog.fnProtos "ngtcp2_buf_reset" =
        some (Buf.sourceTU_fn_ngtcp2_buf_reset.retTy, Buf.sourceTU_fn_ngtcp2_buf_reset.params.map (·.ty), false) := by
      rw [hprotos]; exact lookup_protos_by_keys (xs := pre7) (x := Buf.sourceTU) rfl prePrKeys7_eq (by decide) rfl
    have hco : coerceCallArgs m (bufResetSpec prog.tags).paramTys false
        [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))] :=
      coerceCallArgs_ptr1 rfl (by simp [ValHasCTy, CTy.unqual])
    have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_buf_reset" (bufResetSpec prog.tags) :=
      fun n => by
        cases n with
        | zero => exact PCMFnValid.zero _ _
        | succ k =>
          exact pcm_fnValid_succ_of_body hf ⟨rfl, rfl, rfl⟩ (fun _ _ => buf_reset_body hflB hflP hflL)
    refine run_leaf_void_writes1 (S := bufResetSpec prog.tags) kept hdisj rfl (by decide) rfl rfl rfl hf hp rfl rfl hco (by decide)
      hValid hsInit trivial ?_
    intro _ _ _ _ _ _; trivial
  · -- ngtcp2_buf_cap
    obtain ⟨buf, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨hv, hcap⟩ := hpre
    have hpE := structPath?_singleton (Or.inl ⟨"ngtcp2_buf", rfl⟩) hflE
    have hpB := structPath?_singleton (Or.inl ⟨"ngtcp2_buf", rfl⟩) hflB
    obtain ⟨b, o, _, vE, hE, rfl, _, hlimE, hrdE, hPTE, hLBE⟩ := structValid_field_pointsTo hv hpE rfl
    obtain ⟨b', o', _, vB, hB, heq, _, hlimB, hrdB, hPTB, hLBB⟩ := structValid_field_pointsTo hv hpB rfl
    injection heq with hbEq hoEq; subst hbEq
    have hlim0 : o < ptrDiffLimit := by omega
    have hoEq' : o' = o := (nat_eq_of_int64_ofNat hlim0 (by omega) hoEq).symm
    subst o'
    obtain ⟨bTgt, blkTgt, o1, o2, hrfE, hrfB, hblkTgt, ho1Lo, ho1Hi, ho2Lo, ho2Hi⟩ := hcap
    have hvE_eq : vE = .ptr bTgt (Int64.ofInt (o1.toInt.toNat : Int)) := by
      unfold readField? at hrfE; simp only [hflE, bind, Option.bind] at hrfE
      have hcastE : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + ((8 : Nat) : Int)) = Int64.ofInt ((o + 8 : Nat) : Int) := by
        rw [int64_ofNat_toInt hlim0]; congr 1
      rw [hcastE, hrdE, Option.some.injEq] at hrfE
      have h1 : Int64.ofInt (o1.toInt.toNat : Int) = o1 := by
        rw [Int.toNat_of_nonneg ho1Lo]
        rcases o1 with ⟨⟨bv⟩⟩
        change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
        congr 2; exact BitVec.ofInt_toInt
      rw [h1]; exact hrfE
    have hvB_eq : vB = .ptr bTgt (Int64.ofInt (o2.toInt.toNat : Int)) := by
      unfold readField? at hrfB; simp only [hflB, bind, Option.bind] at hrfB
      have hcastB : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + ((0 : Nat) : Int)) = Int64.ofInt ((o + 0 : Nat) : Int) := by
        rw [int64_ofNat_toInt hlim0]; congr 1
      rw [hcastB, hrdB, Option.some.injEq] at hrfB
      have h2 : Int64.ofInt (o2.toInt.toNat : Int) = o2 := by
        rw [Int.toNat_of_nonneg ho2Lo]
        rcases o2 with ⟨⟨bv⟩⟩
        change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
        congr 2; exact BitVec.ofInt_toInt
      rw [h2]; exact hrfB
    subst hvE_eq; subst hvB_eq
    obtain ⟨hEB, hPTEB, hLBEB⟩ := liveBounded_sep (by decide) (by decide) ⟨hE, hPTE, hLBE⟩ ⟨hB, hPTB, hLBB⟩
    have hsM : PCMSt m (PointsTo prog.tags b (o + 8) q8 u8PtrTy (.ptr bTgt (Int64.ofInt (o1.toInt.toNat : Int))) ∗
        PointsTo prog.tags b (o + 0) q8 u8PtrTy (.ptr bTgt (Int64.ofInt (o2.toInt.toNat : Int))))
        (frameHalfPCM m (writes [])) :=
      liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPTEB hLBEB
    have hf : prog.fns "ngtcp2_buf_cap" = some Buf.sourceTU_fn_ngtcp2_buf_cap := by
      rw [hfns]; exact lookup_fns_by_keys (xs := pre7) (x := Buf.sourceTU) rfl preFnKeys7_eq (by decide) rfl
    have hp : prog.fnProtos "ngtcp2_buf_cap" =
        some (Buf.sourceTU_fn_ngtcp2_buf_cap.retTy, Buf.sourceTU_fn_ngtcp2_buf_cap.params.map (·.ty), false) := by
      rw [hprotos]; exact lookup_protos_by_keys (xs := pre7) (x := Buf.sourceTU) rfl prePrKeys7_eq (by decide) rfl
    unfold SafetyOblig
    obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
      (m := m) (os := os) (args := [.ptr b (Int64.ofInt (o : Int))]) hp
    refine ⟨s, hcall, ?_⟩
    have hnub : ¬ s.isUB := by cases hs : s <;> rw [hs] at hd; exact Bool.false_ne_true; cases hd; cases hd
    have hnotret : ∀ v m' os', s ≠ .returned v m' os' := by intro v m' os' heq; rw [heq] at hd; cases hd
    have hco : coerceCallArgs m (Buf.sourceTU_fn_ngtcp2_buf_cap.params.map (·.ty)) false
        [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))] :=
      coerceCallArgs_ptr1 rfl (by simp [ValHasCTy, CTy.unqual])
    have hwp_all : ∀ n, WP prog strict noExt n s
        (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ ValHasCTy Buf.sourceTU_fn_ngtcp2_buf_cap.retTy rv) := by
      intro n
      cases n with
      | zero =>
        exact ⟨hnub, fun v m' os' heq => False.elim (hnotret v m' os' heq)⟩
      | succ i =>
        let pty := (CTy.typedef "ngtcp2_buf" (.structTy "ngtcp2_buf")).const_.ptr
        have hszBufPtr : sizeofTy prog.tags pty = 8 := by simp [pty, sizeofTy, sizeofAux]
        have halBufPtr : alignofTy prog.tags pty = 8 := by simp [pty, alignofTy, alignofAux]
        have hencArg : encodeTyped? pty.stripConst (.ptr b (Int64.ofInt (o : Int))) =
            some (Mem.encodePtr b (Int64.ofInt (o : Int))) := by
          simp [pty, encodeTyped?, CTy.stripConst, scalarKind?, CTy.unqual, encodeScalar?]
        have hszLt : max 1 (sizeofTy prog.tags pty) < ptrDiffLimit := by rw [hszBufPtr]; decide
        have halPos : 0 < max 1 (alignofTy prog.tags pty) := by rw [halBufPtr]; decide
        have hbaZ : (0 : UInt64).toNat % max 1 (alignofTy prog.tags pty) = 0 := by rw [halBufPtr]; decide
        have hwit : ∃ callEnv callBlks m1,
            pushCallParams prog.tags m (fun _ => 0) 0
              (Buf.sourceTU_fn_ngtcp2_buf_cap.params.zip [.ptr b (Int64.ofInt (o : Int))])
              (prog.fnStatics "ngtcp2_buf_cap" ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) := by
          have hsU0 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := pty) (base := 0) hsM
            (by rw [hszBufPtr]; decide) (by rw [halBufPtr]; decide)
            (by rw [halBufPtr]; decide) (by rw [halBufPtr]; decide)
          cases ha0 : m.alloc (max 1 (sizeofTy prog.tags pty)) (max 1 (alignofTy prog.tags pty))
              .rw .stack 0 (fun _ => .undef) hszLt halPos hbaZ with
          | mk bid0 mA0 =>
            simp only [ha0] at hsU0
            obtain ⟨mW0, hwr0, _⟩ := PCMSt.write_stackSlotUninit hsU0 (stripConst_unqual pty)
              (isConst_stripConst pty) hencArg
            refine ⟨("buf", bid0, pty) :: (prog.fnStatics "ngtcp2_buf_cap" ++ prog.globalEnv), [bid0], mW0, ?_⟩
            change pushCallParams prog.tags m (fun _ => 0) 0
              [(⟨"buf", pty⟩, .ptr b (Int64.ofInt (o : Int)))]
              (prog.fnStatics "ngtcp2_buf_cap" ++ prog.globalEnv) [] = _
            unfold pushCallParams
            simp only [hszLt, halPos, hbaZ, ↓reduceDIte, ha0, hwr0, Option.bind, pushCallParams]
        refine ⟨hnub, fun v m' os' heq => False.elim (hnotret v m' os' heq), ?_⟩
        intro s' hstep
        obtain ⟨base, callEnv, callBlks, m1, hpush, rfl⟩ :=
          step_call_internal_inv hd hf (by decide +kernel) hco hwit hstep
        change pushCallParams prog.tags m base 0
          [(⟨"buf", pty⟩, .ptr b (Int64.ofInt (o : Int)))]
          (prog.fnStatics "ngtcp2_buf_cap" ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) at hpush
        unfold pushCallParams at hpush
        simp only [hszLt, halPos, ↓reduceDIte] at hpush
        split at hpush
        · rename_i hba
          cases ha : m.alloc (max 1 (sizeofTy prog.tags pty)) (max 1 (alignofTy prog.tags pty))
              .rw .stack (base 0) (fun _ => .undef) hszLt halPos hba with
          | mk bid mA =>
            simp only [ha, Option.bind] at hpush
            cases hw : Sem.writeVal mA bid 0 pty.stripConst (.ptr b (Int64.ofInt (o : Int))) with
            | none => simp [hw] at hpush
            | some mW =>
              simp only [hw, pushCallParams, Option.some.injEq, Prod.mk.injEq] at hpush
              obtain ⟨rfl, rfl, rfl⟩ := hpush
              have hblkA := allocStack_preserves_block hblkTgt ha
              have hne : bid ≠ bTgt := by
                have hlt := lt_nextBlock_of_some hblkTgt
                unfold Mem.alloc at ha; injection ha with hbid _; rw [← hbid]; exact Nat.ne_of_gt hlt
              have hblkW : mW.blocks bTgt = some blkTgt := by
                unfold Sem.writeVal at hw
                simp only [pty, CTy.stripConst, CTy.unqual, CTy.isConst, Bool.not_false, guard_true, bind, Option.bind] at hw
                cases hbaM : mA.blocks bid with
                | none => simp [hbaM] at hw
                | some blkA =>
                  simp only [hbaM] at hw
                  cases his : Mem.isAligned blkA 0 8 with
                  | false => simp [his, guard, Alternative.failure] at hw
                  | true =>
                    simp only [his, guard_true] at hw
                    rw [writeBytes_preserves_other_block (Ne.symm hne) hw, hblkA]
              have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := pty) hsM
                (by rw [hszBufPtr]; decide) (by rw [halBufPtr]; decide) hba (by rw [halBufPtr]; decide)
              simp only [ha] at hsU
              obtain ⟨mW', hwr', hsW⟩ := PCMSt.write_stackSlotUninit hsU (stripConst_unqual pty)
                (isConst_stripConst pty) hencArg
              have hmEq : mW = mW' := by rw [hw] at hwr'; exact Option.some.inj hwr'
              subst hmEq
              have _hSt := hsW
              pcm_steps
              have hszU8 : sizeofTy prog.tags (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))) = 1 := by
                simp [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
              refine WP.ptr_sub_same_block (b := bTgt) (o1 := o1.toInt.toNat) (o2 := o2.toInt.toNat)
                (bm := BlockMeta.ofBlock blkTgt) rfl rfl hszU8 ⟨blkTgt, hblkW, rfl⟩
                (by dsimp [BlockMeta.ofBlock]; omega) (by dsimp [BlockMeta.ofBlock]; omega) ?_
              pcm_steps
              let bvCap := BitVec.ofInt IntKind.u64.bits
                (if IntKind.i64.signed = true then (BitVec.ofInt 64 ((o1.toInt.toNat : Int) - (o2.toInt.toNat : Int))).toInt
                 else ((BitVec.ofInt 64 ((o1.toInt.toNat : Int) - (o2.toInt.toNat : Int))).toNat : Int))
              have hcastCap : ∀ mX, castVal mX Buf.sourceTU_fn_ngtcp2_buf_cap.retTy (.int .u64 bvCap) =
                  some (.int .u64 bvCap) := fun _ =>
                castVal_self_of_retCanon (Or.inl rfl) (show PCMRetCanon Buf.sourceTU_fn_ngtcp2_buf_cap.retTy (.int .u64 bvCap) from rfl)
              refine WP.return_val_pcm (v := .int .u64 bvCap) (cv := .int .u64 bvCap)
                rfl rfl (hcastCap mW) rfl (PCMSt.free_stackSlot _hSt) (fun hsFree => ?_)
              refine WP.of_det (s' := .returned (.int .u64 bvCap) (mW.freeStack [bid]) os) ?_
                (WP.ret ⟨hsFree.pemp_of_any, ⟨bvCap, rfl⟩⟩)
              unfold stepDet
              simp [Cont.topRetTy, CTy.isVoid, hcastCap, unwindReturn, freeStack_nil]; rfl
        · cases hpush
    obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
    have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hf (by decide) (fun _ _ => rfl)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, ?_⟩
    intro rv m' os' hstar
    obtain ⟨_, htyRet, hfr⟩ := hpost rv m' os' hstar
    refine ⟨fun h => absurd h (by decide), htyRet, ?_, framePreserved_of_empty hfr, kept_of_empty kept hfr⟩
    obtain ⟨_, rfl⟩ := htyRet; trivial

/-! ## 3. `Addr`, `Cid`, `Pq`, `Pv`, `Pmtud`, `Ringbuf`, `Map`, `Ksl`, `Log`, `Opl` -/

private theorem addr_empty_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_addr") "addrlen" = some (fo, socklenTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_addr_empty" Addr.sourceTU_fn_ngtcp2_addr_empty
      (struct1Spec Addr.sourceTU_fn_ngtcp2_addr_empty prog.tags fo socklenTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem cid_empty_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_cid") "datalen" = some (fo, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_cid_empty" Cid.sourceTU_fn_ngtcp2_cid_empty
      (struct1Spec Cid.sourceTU_fn_ngtcp2_cid_empty prog.tags fo sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem pq_empty_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_pq") "length" = some (fo, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_pq_empty" Pq.sourceTU_fn_ngtcp2_pq_empty
      (struct1Spec Pq.sourceTU_fn_ngtcp2_pq_empty prog.tags fo sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem pq_size_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_pq") "length" = some (fo, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_pq_size" Pq.sourceTU_fn_ngtcp2_pq_size
      (struct1Spec Pq.sourceTU_fn_ngtcp2_pq_size prog.tags fo sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem pv_should_send_probe_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_pv") "probe_pkt_left" = some (fo, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_pv_should_send_probe" Pv.sourceTU_fn_ngtcp2_pv_should_send_probe
      (struct1Spec Pv.sourceTU_fn_ngtcp2_pv_should_send_probe prog.tags fo sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem pmtud_require_probe_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_pmtud") "expiry" = some (fo, tstampTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_pmtud_require_probe" Pmtud.sourceTU_fn_ngtcp2_pmtud_require_probe
      (struct1Spec Pmtud.sourceTU_fn_ngtcp2_pmtud_require_probe prog.tags fo tstampTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem pmtud_finished_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo1 fo2 : Nat}
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_pmtud") "mtu_idx" = some (fo1, sizeTy))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_pmtud") "probeslen" = some (fo2, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_pmtud_finished" Pmtud.sourceTU_fn_ngtcp2_pmtud_finished
      (struct2Spec Pmtud.sourceTU_fn_ngtcp2_pmtud_finished prog.tags fo1 sizeTy fo2 sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q1, v1, q2, v2⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem ringbuf_full_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo1 fo2 : Nat}
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_ringbuf") "len" = some (fo1, sizeTy))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_ringbuf") "mask" = some (fo2, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_ringbuf_full" Ringbuf.sourceTU_fn_ngtcp2_ringbuf_full
      (struct2Spec Ringbuf.sourceTU_fn_ngtcp2_ringbuf_full prog.tags fo1 sizeTy fo2 sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q1, v1, q2, v2⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem map_size_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_map") "size" = some (fo, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_map_size" Map.sourceTU_fn_ngtcp2_map_size
      (struct1Spec Map.sourceTU_fn_ngtcp2_map_size prog.tags fo sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem ksl_len_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_ksl") "n" = some (fo, sizeTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_ksl_len" Ksl.sourceTU_fn_ngtcp2_ksl_len
      (struct1Spec Ksl.sourceTU_fn_ngtcp2_ksl_len prog.tags fo sizeTy) := by
  pcm_enter; rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem log_timestamp_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo1 fo2 : Nat}
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_log") "last_ts" = some (fo1, tstampTy))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_log") "ts" = some (fo2, tstampTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_log_timestamp" Log.sourceTU_fn_ngtcp2_log_timestamp
      (struct2Spec Log.sourceTU_fn_ngtcp2_log_timestamp prog.tags fo1 tstampTy fo2 tstampTy) := by
  pcm_enter; rcases _g with ⟨b, o, q1, v1, q2, v2⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem opl_init_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_opl") "head" = some (fo, oplEntryPtrTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_opl_init" Opl.sourceTU_fn_ngtcp2_opl_init
      (struct1WriteSpec Opl.sourceTU_fn_ngtcp2_opl_init prog.tags fo oplEntryPtrTy) := by
  pcm_enter; rcases _g with ⟨b, o⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

private theorem opl_clear_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fo : Nat} (hfl : fieldLayout? prog.tags (.structTy "ngtcp2_opl") "head" = some (fo, oplEntryPtrTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_opl_clear" Opl.sourceTU_fn_ngtcp2_opl_clear
      (struct1WriteSpec Opl.sourceTU_fn_ngtcp2_opl_clear prog.tags fo oplEntryPtrTy) := by
  pcm_enter; rcases _g with ⟨b, o⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right; injection heq with hp _; subst hp
  pcm_steps; exact fun _ _ => trivial

theorem small_structs_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit)
    (hc : c ∈ Addr.sourceTUContracts ++ Cid.sourceTUContracts ++ Pq.sourceTUContracts ++
      Pv.sourceTUContracts ++ Pmtud.sourceTUContracts ++ Ringbuf.sourceTUContracts ++
      Map.sourceTUContracts ++ Ksl.sourceTUContracts ++ Log.sourceTUContracts ++
      Opl.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (_hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨htags, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  change c ∈ [Addr.ngtcp2_addr_empty_contract, Cid.ngtcp2_cid_empty_contract,
    Pq.ngtcp2_pq_empty_contract, Pq.ngtcp2_pq_size_contract,
    Pv.ngtcp2_pv_should_send_probe_contract,
    Pmtud.ngtcp2_pmtud_require_probe_contract, Pmtud.ngtcp2_pmtud_finished_contract,
    Ringbuf.ngtcp2_ringbuf_full_contract, Map.ngtcp2_map_size_contract,
    Ksl.ngtcp2_ksl_len_contract, Log.ngtcp2_log_timestamp_contract,
    Opl.ngtcp2_opl_init_contract, Opl.ngtcp2_opl_clear_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ngtcp2_addr_empty
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre5) (x := Pkt.sourceTU)
      (st := "ngtcp2_addr") (fld := "addrlen") (fty := socklenTy) rfl preTgKeys5_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre8) (x := Addr.sourceTU) rfl preFnKeys8_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre8) (x := Addr.sourceTU) rfl prePrKeys8_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => addr_empty_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_cid_empty
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre5) (x := Pkt.sourceTU)
      (st := "ngtcp2_cid") (fld := "datalen") (fty := sizeTy) rfl preTgKeys5_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre9) (x := Cid.sourceTU) rfl preFnKeys9_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre9) (x := Cid.sourceTU) rfl prePrKeys9_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => cid_empty_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_pq_empty
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre10) (x := Pq.sourceTU)
      (st := "ngtcp2_pq") (fld := "length") (fty := sizeTy) rfl preTgKeys10_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre10) (x := Pq.sourceTU) rfl preFnKeys10_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre10) (x := Pq.sourceTU) rfl prePrKeys10_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => pq_empty_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_pq_size
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre10) (x := Pq.sourceTU)
      (st := "ngtcp2_pq") (fld := "length") (fty := sizeTy) rfl preTgKeys10_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre10) (x := Pq.sourceTU) rfl preFnKeys10_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre10) (x := Pq.sourceTU) rfl prePrKeys10_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => pq_size_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_pv_should_send_probe
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre11) (x := Pv.sourceTU)
      (st := "ngtcp2_pv") (fld := "probe_pkt_left") (fty := sizeTy) rfl preTgKeys11_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre11) (x := Pv.sourceTU) rfl preFnKeys11_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre11) (x := Pv.sourceTU) rfl prePrKeys11_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => pv_should_send_probe_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_pmtud_require_probe
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre12) (x := Pmtud.sourceTU)
      (st := "ngtcp2_pmtud") (fld := "expiry") (fty := tstampTy) rfl preTgKeys12_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre12) (x := Pmtud.sourceTU) rfl preFnKeys12_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre12) (x := Pmtud.sourceTU) rfl prePrKeys12_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => pmtud_require_probe_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_pmtud_finished
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo1, hfl1⟩ := fieldLayout?_of_tu_keys (xs := pre12) (x := Pmtud.sourceTU)
      (st := "ngtcp2_pmtud") (fld := "mtu_idx") (fty := sizeTy) rfl preTgKeys12_eq (by decide) rfl rfl
    have ⟨fo2, hfl2⟩ := fieldLayout?_of_tu_keys (xs := pre12) (x := Pmtud.sourceTU)
      (st := "ngtcp2_pmtud") (fld := "probeslen") (fty := sizeTy) rfl preTgKeys12_eq (by decide) rfl rfl
    rw [← htags] at hfl1 hfl2
    refine run_struct2_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre12) (x := Pmtud.sourceTU) rfl preFnKeys12_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre12) (x := Pmtud.sourceTU) rfl prePrKeys12_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl1 hfl2 rfl rfl hpre
      (fun _ => pmtud_finished_body hfl1 hfl2)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_ringbuf_full
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo1, hfl1⟩ := fieldLayout?_of_tu_keys (xs := pre11) (x := Pv.sourceTU)
      (st := "ngtcp2_ringbuf") (fld := "len") (fty := sizeTy) rfl preTgKeys11_eq (by decide) rfl rfl
    have ⟨fo2, hfl2⟩ := fieldLayout?_of_tu_keys (xs := pre11) (x := Pv.sourceTU)
      (st := "ngtcp2_ringbuf") (fld := "mask") (fty := sizeTy) rfl preTgKeys11_eq (by decide) rfl rfl
    rw [← htags] at hfl1 hfl2
    refine run_struct2_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre13) (x := Ringbuf.sourceTU) rfl preFnKeys13_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre13) (x := Ringbuf.sourceTU) rfl prePrKeys13_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl1 hfl2 rfl rfl hpre
      (fun _ => ringbuf_full_body hfl1 hfl2)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_map_size
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre14) (x := Map.sourceTU)
      (st := "ngtcp2_map") (fld := "size") (fty := sizeTy) rfl preTgKeys14_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre14) (x := Map.sourceTU) rfl preFnKeys14_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre14) (x := Map.sourceTU) rfl prePrKeys14_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => map_size_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_ksl_len
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre15) (x := Ksl.sourceTU)
      (st := "ngtcp2_ksl") (fld := "n") (fty := sizeTy) rfl preTgKeys15_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre15) (x := Ksl.sourceTU) rfl preFnKeys15_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre15) (x := Ksl.sourceTU) rfl prePrKeys15_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl rfl hpre
      (fun _ => ksl_len_body hfl)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_log_timestamp
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo1, hfl1⟩ := fieldLayout?_of_tu_keys (xs := pre11) (x := Pv.sourceTU)
      (st := "ngtcp2_log") (fld := "last_ts") (fty := tstampTy) rfl preTgKeys11_eq (by decide) rfl rfl
    have ⟨fo2, hfl2⟩ := fieldLayout?_of_tu_keys (xs := pre11) (x := Pv.sourceTU)
      (st := "ngtcp2_log") (fld := "ts") (fty := tstampTy) rfl preTgKeys11_eq (by decide) rfl rfl
    rw [← htags] at hfl1 hfl2
    refine run_struct2_nonvoid kept rfl (by decide) rfl rfl (Or.inl rfl)
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre16) (x := Log.sourceTU) rfl preFnKeys16_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre11) (x := Pv.sourceTU) rfl prePrKeys11_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl1 hfl2 rfl rfl hpre
      (fun _ => log_timestamp_body hfl1 hfl2)
      (fun rv _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_opl_init
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre15) (x := Ksl.sourceTU)
      (st := "ngtcp2_opl") (fld := "head") (fty := oplEntryPtrTy) rfl preTgKeys15_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_void_write kept rfl (by decide) rfl rfl rfl
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre17) (x := Opl.sourceTU) rfl preFnKeys17_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre17) (x := Opl.sourceTU) rfl prePrKeys17_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl hpre
      (fun _ => opl_init_body hfl) (fun _ => trivial)
  · -- ngtcp2_opl_clear
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have ⟨fo, hfl⟩ := fieldLayout?_of_tu_keys (xs := pre15) (x := Ksl.sourceTU)
      (st := "ngtcp2_opl") (fld := "head") (fty := oplEntryPtrTy) rfl preTgKeys15_eq (by decide) rfl rfl
    rw [← htags] at hfl
    refine run_struct1_void_write kept rfl (by decide) rfl rfl rfl
      (by rw [hfns]; exact lookup_fns_by_keys (xs := pre17) (x := Opl.sourceTU) rfl preFnKeys17_eq (by decide) rfl)
      (by rw [hprotos]; exact lookup_protos_by_keys (xs := pre17) (x := Opl.sourceTU) rfl prePrKeys17_eq (by decide) rfl)
      rfl (by intro _ h; injection h with h; subst h; rfl) rfl (by decide) hfl hpre
      (fun _ => opl_clear_body hfl) (fun _ => trivial)

theorem structs_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit)
    (hc : c ∈ Range.sourceTUContracts ++ Buf.sourceTUContracts ++
      Addr.sourceTUContracts ++ Cid.sourceTUContracts ++ Pq.sourceTUContracts ++
      Pv.sourceTUContracts ++ Pmtud.sourceTUContracts ++ Ringbuf.sourceTUContracts ++
      Map.sourceTUContracts ++ Ksl.sourceTUContracts ++ Log.sourceTUContracts ++
      Opl.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  simp only [List.mem_append] at hc
  rcases hc with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact range_calls hi c h m kept os args hlen hty hpre
  · exact buf_calls hi c h m kept os args hlen hty hpre
  all_goals exact small_structs_calls hi c (by simp [h]) m kept os args hlen hty hpre

end Ngtcp2.Proof
