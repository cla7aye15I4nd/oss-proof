import Ngtcp2.Proof.Init
import Ngtcp2.Proof.PCMHelpers
import Ngtcp2.Proof.LoopFreeTerm

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Ngtcp2.Proof.Leaf

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open Ngtcp2.Spec Ngtcp2.Proof Ngtcp2.Proof.PCM Ngtcp2.Proof.LoopFreeTerm

/-! ## Shared `Goal.safety` Goal Shape & Generic Leaf Runners -/

abbrev SafetyOblig (prog : Prog) (env : Env) (m0 : Mem) (os0 : OSState)
    (c : FnContract Unit) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ s, callState prog env m os c.fnName args = some s ∧
    Safe prog strict Libc.ExtStep s ∧
    TerminatesSafely prog strict Libc.ExtStep s ∧
    ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
      (c.fnName = "ngtcp2_version" → rv = .null ∨ ∃ b ty,
        (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
      ValHasCTy c.retTy rv ∧
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
      FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
      GlobalsKept os0.errnoBlk m0 m'

theorem framePreserved_of_empty {m m' : Mem} {S : BlockSet}
    (hfr : FramePreserved m m' (writes [])) : FramePreserved m m' S :=
  ⟨fun b hb _ => hfr.1 b hb (by simp [writes]),
   fun b blk ha hp _ => hfr.2 b blk ha hp (by simp [writes])⟩

/-- Generic runner for a non-void, callee-free, loop-free PCM function with empty `modSet`. -/
theorem run_leaf_nonvoid_empty {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {args : List Val}
    {S : PCMFnSpec} {g : S.ghost} {R : PProp}
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hnv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, S.paramTys, false))
    (hSret : S.retTy = fn.retTy) (hSvar : S.variadic = false)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hValid : ∀ n, PCMFnValid prog strict noExt n fn.name S)
    (hsInit : PCMSt m (S.pre g args ∗ R) (frameHalfPCM m (writes [])))
    (hpreOS : S.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) (frameHalfPCM m (writes [])) →
      S.postOS g args os rv os' →
      RetCanon fn.retTy rv ∧
      (FramePreserved m m' (writes []) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) :
    SafetyOblig prog env m0 os0 c m os args := by
  unfold SafetyOblig
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := args) hp
  rw [hname]
  refine ⟨s, hcall, ?_⟩
  have hwp_all : ∀ n, WP prog strict noExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
        ValHasCTy fn.retTy rv ∧
        (FramePreserved m m' (writes []) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) := by
    intro n
    have hsig : (CTy.fnPtr fn.retTy S.paramTys false).unqual = .fnPtr S.retTy S.paramTys S.variadic := by
      simp [CTy.unqual, hSret, hSvar]
    refine WP.call g hd (hValid n) hsig (hSvar ▸ hco) hsInit hpreOS ?_
    intro rv m' os' hsPost hpostOS
    obtain ⟨hrc, hcp⟩ := hPost rv m' os' hsPost hpostOS
    have hcv := castVal_self_of_retCanon (m := m') hretScal hrc
    have hretOk : fn.retTy.isVoid = true ∨ (scalarKind? fn.retTy).isSome = true := by
      right; rw [← scalarKind?_unqual]
      rcases hretScal with hint | hptr | ⟨r, ps, vr, hfn⟩
      · unfold CTy.isIntLike at hint; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
        · rfl
        · rename_i isU; cases isU <;> rfl
      · unfold CTy.isPtr at hptr; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢; rfl
      · rw [hfn]; rfl
    have hfs : m'.freeStack [] = m' := freeStack_nil m'
    refine WP.of_det (s' := .returned rv m' os') ?_ (WP.ret ⟨hsPost.pemp_of_any, valHasCTy_of_retCanon hretOk hrc, hcp⟩)
    unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hf hlf (fun _ _ => rfl)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, ⟨hty, hcp⟩, hfr⟩ := hpost rv m' os' hstar
  refine ⟨fun h => (hnotVer (hname ▸ h)).elim, hretEq ▸ hty, hcp hfr,
    framePreserved_of_empty hfr, kept_of_empty kept hfr⟩

/-- Generic runner for a non-void, callee-free, loop-free PCM function with single-pointer `modSet`. -/
theorem run_leaf_nonvoid_writes1 {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {args : List Val} {p : Val}
    {S : PCMFnSpec} {g : S.ghost} {R : PProp}
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hdisj : DisjointFrom p (LibGlobals os0.errnoBlk m0))
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hnv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hmod : c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args = writes [p])
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, S.paramTys, false))
    (hSret : S.retTy = fn.retTy) (hSvar : S.variadic = false)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hValid : ∀ n, PCMFnValid prog strict noExt n fn.name S)
    (hsInit : PCMSt m (S.pre g args ∗ R) (frameHalfPCM m (writes [p])))
    (hpreOS : S.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) (frameHalfPCM m (writes [p])) →
      S.postOS g args os rv os' →
      RetCanon fn.retTy rv ∧
      (FramePreserved m m' (writes [p]) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) :
    SafetyOblig prog env m0 os0 c m os args := by
  unfold SafetyOblig
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := args) hp
  rw [hname]
  refine ⟨s, hcall, ?_⟩
  have hwp_all : ∀ n, WP prog strict noExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [p])) ∧
        ValHasCTy fn.retTy rv ∧
        (FramePreserved m m' (writes [p]) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) := by
    intro n
    have hsig : (CTy.fnPtr fn.retTy S.paramTys false).unqual = .fnPtr S.retTy S.paramTys S.variadic := by
      simp [CTy.unqual, hSret, hSvar]
    refine WP.call g hd (hValid n) hsig (hSvar ▸ hco) hsInit hpreOS ?_
    intro rv m' os' hsPost hpostOS
    obtain ⟨hrc, hcp⟩ := hPost rv m' os' hsPost hpostOS
    have hcv := castVal_self_of_retCanon (m := m') hretScal hrc
    have hretOk : fn.retTy.isVoid = true ∨ (scalarKind? fn.retTy).isSome = true := by
      right; rw [← scalarKind?_unqual]
      rcases hretScal with hint | hptr | ⟨r, ps, vr, hfn⟩
      · unfold CTy.isIntLike at hint; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
        · rfl
        · rename_i isU; cases isU <;> rfl
      · unfold CTy.isPtr at hptr; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢; rfl
      · rw [hfn]; rfl
    have hfs : m'.freeStack [] = m' := freeStack_nil m'
    refine WP.of_det (s' := .returned rv m' os') ?_ (WP.ret ⟨hsPost.pemp_of_any, valHasCTy_of_retCanon hretOk hrc, hcp⟩)
    unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hf hlf (fun _ _ => rfl)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, ⟨hty, hcp⟩, hfr⟩ := hpost rv m' os' hstar
  refine ⟨fun h => (hnotVer (hname ▸ h)).elim, hretEq ▸ hty, hcp hfr, ?_, kept_of_frame kept hdisj hfr⟩
  rw [hmod]; exact hfr

/-- Generic runner for a void, callee-free, loop-free PCM function with single-pointer `modSet`. -/
theorem run_leaf_void_writes1 {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {args : List Val} {p : Val}
    {S : PCMFnSpec} {g : S.ghost} {R : PProp}
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hdisj : DisjointFrom p (LibGlobals os0.errnoBlk m0))
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hv : fn.retTy.isVoid = true)
    (hmod : c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args = writes [p])
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, S.paramTys, false))
    (hSret : S.retTy = fn.retTy) (hSvar : S.variadic = false)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hValid : ∀ n, PCMFnValid prog strict noExt n fn.name S)
    (hsInit : PCMSt m (S.pre g args ∗ R) (frameHalfPCM m (writes [p])))
    (hpreOS : S.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) (frameHalfPCM m (writes [p])) →
      S.postOS g args os rv os' →
      FramePreserved m m' (writes [p]) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args .void m' ()) :
    SafetyOblig prog env m0 os0 c m os args := by
  unfold SafetyOblig
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := args) hp
  rw [hname]
  refine ⟨s, hcall, ?_⟩
  have hwp_all : ∀ n, WP prog strict noExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [p])) ∧
        rv = .void ∧
        (FramePreserved m m' (writes [p]) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args .void m' ())) := by
    intro n
    have hsig : (CTy.fnPtr fn.retTy S.paramTys false).unqual = .fnPtr S.retTy S.paramTys S.variadic := by
      simp [CTy.unqual, hSret, hSvar]
    refine WP.call g hd (hValid n) hsig (hSvar ▸ hco) hsInit hpreOS ?_
    intro rv m' os' hsPost hpostOS
    have hcp := hPost rv m' os' hsPost hpostOS
    have hfs : m'.freeStack [] = m' := freeStack_nil m'
    refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret ⟨hsPost.pemp_of_any, rfl, hcp⟩)
    unfold stepDet; simp [Cont.topRetTy, hv, unwindReturn, hfs]
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hf hlf (fun _ _ => rfl)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, ⟨rfl, hcp⟩, hfr⟩ := hpost rv m' os' hstar
  have hvalVoid : ValHasCTy fn.retTy .void := by
    unfold CTy.isVoid at hv; unfold ValHasCTy
    cases hu : fn.retTy.unqual <;> simp [hu] at hv ⊢
  refine ⟨fun h => (hnotVer (hname ▸ h)).elim, hretEq ▸ hvalVoid, hcp hfr, ?_, kept_of_frame kept hdisj hfr⟩
  rw [hmod]; exact hfr

/-! ## 1. `ngtcp2_version` (`Version.versionTU`) -/

private def versionSpec : PCMFnSpec where
  paramTys := Version.versionTU_fn_ngtcp2_version.params.map (·.ty)
  retTy := Version.versionTU_fn_ngtcp2_version.retTy
  ghost := BitVec IntKind.i32.bits
  pre := fun n args => ⌜args = [.int .i32 n]⌝
  post := fun n _ rv => ⌜rv = if n.toInt > 0x011a5a then .null else .ptr 1 0⌝

private theorem version_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hlook : (prog.fnStatics "ngtcp2_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_version" Version.versionTU_fn_ngtcp2_version versionSpec := by
  pcm_enter
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with harg _; cases harg
  have hbmod : _g.toInt.bmod (2 ^ 32) = _g.toInt := by
    have h1 := _g.le_toInt; have h2 := _g.toInt_lt
    exact Int.bmod_eq_of_le (by simpa [IntKind.bits] using h1) (by simpa [IntKind.bits] using h2)
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  pcm_steps
  · simp only [hua, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt, cmpOrd,
      show (72282 : Int).bmod (2 ^ 32) = 72282 from rfl] at _hbr
    erw [hbmod] at _hbr
    by_cases hc : 72282 < BitVec.toInt _g
    · exact hc
    · simp [hc] at _hbr; exact absurd rfl _hbr
  · simp only [hua, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt, cmpOrd,
      show (72282 : Int).bmod (2 ^ 32) = 72282 from rfl] at _hbr
    erw [hbmod] at _hbr
    by_cases hc : 72282 < BitVec.toInt _g
    · simp [hc] at _hbr; exact absurd _hbr (by simp [IntKind.bits])
    · omega

theorem version_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Version.versionTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a) :
    SafetyOblig prog env m0 os0 c m os args := by
  change c ∈ [Version.ngtcp2_version_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
  obtain ⟨bv, rfl⟩ := hty (.int .i32) arg (List.Mem.head _)
  obtain ⟨hf, hp, hlook, hinfo⟩ := init_version_facts hi
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := [.int .i32 bv]) hp
  refine ⟨s, hcall, ?_⟩
  have hco : coerceCallArgs m [.int .i32] false [(.int .i32 bv, .void)] = some [.int .i32 bv] :=
    coerceCallArgs_of_typed (fun t ht => by
      rcases List.mem_singleton.mp ht with rfl; exact Or.inl rfl) rfl hty
  have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_version" versionSpec :=
    fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => version_body (n := i) hlook) n
  have hwp_all : ∀ n, WP prog strict noExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
        rv = if bv.toInt > 0x011a5a then .null else .ptr 1 0) := by
    intro n
    refine wp_of_callState hd (hValid n) rfl hco
      ((of_frameHalf_emp m (writes [])).intro_pure_only rfl) trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨hrv, hs'⟩ := hsPost.elim_pure_only; subst hrv
    refine ⟨_, ?_, hs', rfl⟩
    split <;> rfl
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call (fun _ => false) hd hf (by decide) (fun _ _ => rfl)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, rfl, hfr⟩ := hpost rv m' os' hstar
  have kept' := kept_of_empty kept hfr
  refine ⟨fun _ => ?_, ?_, ?_, framePreserved_of_empty hfr, kept'⟩
  · split
    · exact Or.inl rfl
    · exact Or.inr ⟨1, versionTy, hlook, rfl⟩
  · split
    · exact Or.inl rfl
    · exact Or.inr ⟨1, 0, rfl⟩
  · change VersionResult prog.tags m' (Int32.ofBitVec bv) (if bv.toInt > 0x011a5a then .null else .ptr 1 0)
    unfold VersionResult
    change (if bv.toInt > 0x011a5a then _ else _)
    split <;> rename_i h
    · simp
    · simpa [h] using hinfo m' kept'

/-! ## 2. `ngtcp2_mem_default` (`Mem.sourceTU`) -/

private def memDefaultSpec : PCMFnSpec where
  paramTys := Mem.sourceTU_fn_ngtcp2_mem_default.params.map (·.ty)
  retTy := Mem.sourceTU_fn_ngtcp2_mem_default.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜rv = .ptr 3 0⌝

private theorem mem_default_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hlook : (prog.fnStatics "ngtcp2_mem_default" ++ prog.globalEnv).lookup "mem_default" = some (3, memTy)) :
    PCMBodyValid prog cfg ext n "ngtcp2_mem_default" Mem.sourceTU_fn_ngtcp2_mem_default memDefaultSpec := by
  pcm_enter
  pcm_steps
  all_goals first
    | (refine (psep_emp_left _).mp.trans (ppure_intro ?_); simp_all [hlook])
    | simp_all [hlook]

theorem mem_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Mem.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length) :
    SafetyOblig prog env m0 os0 c m os args := by
  change c ∈ [Mem.ngtcp2_mem_default_contract] at hc
  rw [List.mem_singleton] at hc; subst hc
  cases args with
  | cons _ _ => cases hlen
  | nil =>
    obtain ⟨hf, hp, hlook, hinfo⟩ := init_mem_default_facts hi
    have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_mem_default" memDefaultSpec :=
      fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => mem_default_body (n := i) hlook) n
    refine run_leaf_nonvoid_empty (S := memDefaultSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inr (Or.inl rfl)) hf hp rfl rfl rfl (by decide) hValid
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    refine ⟨RetCanon.of_canon rfl rfl trivial, fun hfr => hinfo m' (kept_of_empty kept hfr)⟩

/-! ## 3. `ngtcp2_err.c` (3 functions) -/

private def errIsFatalSpec : PCMFnSpec where
  paramTys := Err.sourceTU_fn_ngtcp2_err_is_fatal.params.map (·.ty)
  retTy := Err.sourceTU_fn_ngtcp2_err_is_fatal.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Err.sourceTU_fn_ngtcp2_err_is_fatal.retTy rv⌝

private theorem err_is_fatal_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_err_is_fatal" Err.sourceTU_fn_ngtcp2_err_is_fatal errIsFatalSpec := by
  pcm_auto_leaf

private def errInferQuicSpec : PCMFnSpec where
  paramTys := Err.sourceTU_fn_ngtcp2_err_infer_quic_transport_error_code.params.map (·.ty)
  retTy := Err.sourceTU_fn_ngtcp2_err_infer_quic_transport_error_code.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Err.sourceTU_fn_ngtcp2_err_infer_quic_transport_error_code.retTy rv⌝

private theorem err_infer_quic_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_err_infer_quic_transport_error_code"
      Err.sourceTU_fn_ngtcp2_err_infer_quic_transport_error_code errInferQuicSpec := by
  pcm_auto_leaf

private def strerrorSpec : PCMFnSpec where
  paramTys := Err.sourceTU_fn_ngtcp2_strerror.params.map (·.ty)
  retTy := Err.sourceTU_fn_ngtcp2_strerror.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => pexists fun bs => CStrVal rv Frac.full bs

/-- Generic verifier for a switch arm `.block (.nop :: .returnStmt (some (.strLit s)) :: rest)`
returning a string literal with no other heap resources. -/
private def isStrLitArm : CStmt → Bool
  | .block (.nop :: .returnStmt (some (.strLit s)) :: _) =>
      decide (s.utf8ByteSize + 1 < ptrDiffLimit) && s.toUTF8.data.toList.all (· != 0)
  | _ => false

private theorem wp_strLit_arm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {env : Env} {b : BlockId} {bv : BitVec 32} {m : Mem} {os : OSState}
    {envOut : Env} {blksOut : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {kOut : Cont}
    {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    {tgt : CStmt}
    (harm : isStrLitArm tgt = true)
    (hs : PCMSt m ((StackSlot prog.tags b (.int .i32) (.int .i32 bv) ∗ pemp) ∗ pemp) F)
    (hk : ∀ rv m' os', PCMSt m' (pexists fun bs => CStrVal rv Frac.full bs) F → True →
      WP prog cfg ext n (.running (.expr (.ret (.rval rv (.ptr (.const_ (.int .i8)))) fs) ctx []) envOut blksOut m' os' kOut) Φ) :
    WP prog cfg ext n
      (.running (.stmt tgt) env [] m os
        (.switchCont (.blockEnd env [b]
          (.callFrame envOut blksOut (.ptr (.const_ (.int .i8))) Err.sourceTU_fn_ngtcp2_strerror.body fs ctx kOut)))) Φ := by
  cases tgt with
  | block ss =>
    cases ss with
    | nil => cases harm
    | cons s1 rest =>
      cases s1 <;> try cases harm
      cases rest with
      | nil => cases harm
      | cons s2 tl =>
        cases s2 <;> try cases harm
        rename_i e?
        cases e? with
        | none => cases harm
        | some e =>
          cases e <;> try cases harm
          rename_i str
          simp only [isStrLitArm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at harm
          have hst : PCMSt m (StackSlot prog.tags b (.int .i32) (.int .i32 bv)) F :=
            hs.conseq ((psep_emp_right _).mp.trans (psep_emp_right _).mp)
          refine WP.of_det rfl ?_
          refine WP.of_det rfl ?_
          refine WP.of_det rfl ?_
          refine WP.strLit_cstr (str := str) harm.1 harm.2 hst (fun bStr m' hst' => ?_)
          refine WP.return_val_pcm rfl rfl rfl rfl
            (PCMSt.free_stackSlot (hst'.conseq (psep_comm _ _).mp))
            (fun hPost => hk _ _ _ (hPost.conseq (pexists_intro _ (Entails.refl _))) trivial)
  | _ => cases harm

private theorem switchCasesSafe_of_all {P : Int → CStmt → Prop} {xs : List (Int × CStmt)}
    (hall : ∀ p ∈ xs, P p.1 p.2) : SwitchCasesSafe P xs := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    exact ⟨hall hd (.head _), ih fun p hp => hall p (.tail _ hp)⟩

private abbrev strerrorSwitchBody : CStmt :=
  match Err.sourceTU_fn_ngtcp2_strerror.body with
  | .block [.switchStmt _ sb] => sb
  | _ => .nop

private theorem strerror_cases_all :
    (collectSwitchStmt strerrorSwitchBody).all (fun q => isStrLitArm q.2) = true := by
  decide

private theorem strerror_default_eq :
    findSwitchStmt 0 true strerrorSwitchBody =
      some (.block [.nop, .returnStmt (some (.strLit "(unknown)"))]) := rfl

private theorem strerror_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_strerror" Err.sourceTU_fn_ngtcp2_strerror strerrorSpec := by
  pcm_enter
  dsimp only [List.append]
  pcm_steps
  refine WP.switch_auto ?_ ?_
  · apply switchCasesSafe_of_all
    intro p hp _
    exact wp_strLit_arm (List.all_eq_true.mp strerror_cases_all p hp) _hSt hk
  · intro _
    change SwitchDefaultSafe _ _ (findSwitchStmt 0 true strerrorSwitchBody)
    rw [strerror_default_eq]
    dsimp only [SwitchDefaultSafe]
    exact wp_strLit_arm (by decide) _hSt hk

private theorem err_prefix_none {k : String}
    (h0 : (tuFnDefs Version.versionABI).lookup k = none)
    (h1 : (tuFnDefs Version.versionTU).lookup k = none) :
    ∀ t ∈ [Version.versionABI, Version.versionTU], (tuFnDefs t).lookup k = none := by
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> assumption

private theorem err_proto_prefix_none {k : String}
    (h0 : (tuProtos Version.versionABI).lookup k = none)
    (h1 : (tuProtos Version.versionTU).lookup k = none) :
    ∀ t ∈ [Version.versionABI, Version.versionTU], (tuProtos t).lookup k = none := by
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> assumption

theorem err_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Err.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨_, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  change c ∈ [Err.ngtcp2_strerror_contract, Err.ngtcp2_err_is_fatal_contract,
    Err.ngtcp2_err_infer_quic_transport_error_code_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- ngtcp2_strerror
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (.int .i32) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_strerror" = some Err.sourceTU_fn_ngtcp2_strerror := by
      rw [hfns]; exact lookup_fns_of_prefix (tus := [Version.versionABI, Version.versionTU])
        (tu := Err.sourceTU) rfl (err_prefix_none rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_strerror" = some (Err.sourceTU_fn_ngtcp2_strerror.retTy, strerrorSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix (tus := [Version.versionABI, Version.versionTU])
        (tu := Err.sourceTU) rfl (err_proto_prefix_none rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [.int .i32] at ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := strerrorSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inr (Or.inl rfl)) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => strerror_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨bs, hsCStr⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_exists
    have hcs := cStrVal_to_cString hsCStr
    have ⟨b, off, _, hrv, _⟩ := hcs
    exact ⟨hrv ▸ RetCanon.of_canon rfl rfl trivial, fun _ => hcs⟩
  · -- ngtcp2_err_is_fatal
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (.int .i32) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_err_is_fatal" = some Err.sourceTU_fn_ngtcp2_err_is_fatal := by
      rw [hfns]; exact lookup_fns_of_prefix (tus := [Version.versionABI, Version.versionTU])
        (tu := Err.sourceTU) rfl (err_prefix_none rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_err_is_fatal" = some (Err.sourceTU_fn_ngtcp2_err_is_fatal.retTy, errIsFatalSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix (tus := [Version.versionABI, Version.versionTU])
        (tu := Err.sourceTU) rfl (err_proto_prefix_none rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [.int .i32] at ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := errIsFatalSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => err_is_fatal_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩
  · -- ngtcp2_err_infer_quic_transport_error_code
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (.int .i32) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_err_infer_quic_transport_error_code" = some Err.sourceTU_fn_ngtcp2_err_infer_quic_transport_error_code := by
      rw [hfns]; exact lookup_fns_of_prefix (tus := [Version.versionABI, Version.versionTU])
        (tu := Err.sourceTU) rfl (err_prefix_none rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_err_infer_quic_transport_error_code" = some (Err.sourceTU_fn_ngtcp2_err_infer_quic_transport_error_code.retTy, errInferQuicSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix (tus := [Version.versionABI, Version.versionTU])
        (tu := Err.sourceTU) rfl (err_proto_prefix_none rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [.int .i32] at ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := errInferQuicSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => err_infer_quic_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩

/-! ## 4. `ngtcp2_conv.c` (2 functions) -/

private abbrev convCU8Ty := CTy.const_ (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8)))

private def ordStreamIdSpec : PCMFnSpec where
  paramTys := Conv.sourceTU_fn_ngtcp2_ord_stream_id.params.map (·.ty)
  retTy := Conv.sourceTU_fn_ngtcp2_ord_stream_id.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Conv.sourceTU_fn_ngtcp2_ord_stream_id.retTy rv⌝

private theorem ord_stream_id_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_ord_stream_id" Conv.sourceTU_fn_ngtcp2_ord_stream_id ordStreamIdSpec := by
  pcm_auto_leaf

private def getUvarintlenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Conv.sourceTU_fn_ngtcp2_get_uvarintlen.params.map (·.ty)
  retTy := Conv.sourceTU_fn_ngtcp2_get_uvarintlen.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    let (b, o, q, v) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o < ptrDiffLimit⌝ ∗
    PointsTo tags b o q convCU8Ty (.int .u8 v)
  post := fun g _ rv =>
    let (b, o, q, v) := g
    ⌜PCMRetCanon Conv.sourceTU_fn_ngtcp2_get_uvarintlen.retTy rv⌝ ∗
    PointsTo tags b o q convCU8Ty (.int .u8 v)

private theorem u8_shr6_lt32 (v : BitVec 8) :
    0 ≤ ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 6).toInt ∧
    ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 6).toInt < 32 := by
  have hlt : v.toNat < 256 := v.isLt
  have hcast : BitVec.ofInt 32 (v.toNat : Int) = BitVec.ofNat 32 v.toNat := BitVec.ofInt_natCast 32 v.toNat
  rw [hcast]
  have hmsb : (BitVec.ofNat 32 v.toNat).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
    have : v.toNat % 2 ^ 32 = v.toNat := Nat.mod_eq_of_lt (by omega)
    omega
  have hnat : ((BitVec.ofNat 32 v.toNat).sshiftRight 6).toNat = v.toNat / 64 := by
    rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  have : 2 * (v.toNat / 64) < 2 ^ 32 := by omega
  simp only [this, ↓reduceIte]
  omega

private theorem get_uvarintlen_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_get_uvarintlen" Conv.sourceTU_fn_ngtcp2_get_uvarintlen
      (getUvarintlenSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with hp _; subst hp
  pcm_steps
  have ⟨hlo, hhi⟩ := u8_shr6_lt32 v
  have hpU32 : IntKind.u32.promote = .u32 := rfl
  have hshl : Sem.evalIntBinary .shl (.int .u32 (BitVec.ofInt 32 1))
      (.int .i32 ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 6)) =
      some (.int .u32 ((BitVec.ofInt 32 1) <<< ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 6).toInt.toNat), .int .u32) := by
    unfold Sem.evalIntBinary
    simp only [valAsInt?, hpU32, IntKind.bits, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
      show ((32 : Nat) : Int) = 32 from rfl, hlo, hhi, decide_true, Bool.and_self, guard_true,
      bind, Option.bind, pure, Pure.pure, show (BitVec.ofInt 32 1).toNat = 1 from rfl]
    rfl
  refine WP.of_exprPure (m' := _m) (mods' := []) (es' := .ret (.rval (.int .u32 ((BitVec.ofInt 32 1) <<< ((BitVec.ofInt 32 (v.toNat : Int)).sshiftRight 6).toInt.toNat)) (.int .u32))
      [.castF (CTy.typedef "size_t" (.int .u64))]) ?_ ?_
  · unfold stepExprPure applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      IntKind.signed, IntKind.bits, show (BitVec.ofInt 32 6).toInt.toNat = 6 from rfl]
    erw [hshl]; rfl
  · pcm_steps

theorem conv_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Conv.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨_, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  change c ∈ [Conv.ngtcp2_get_uvarintlen_contract, Conv.ngtcp2_ord_stream_id_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- ngtcp2_get_uvarintlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨b, o, v, h, rfl, hlim, hPT, hLB⟩ := pointsTo_of_readable_u8 (tags := prog.tags) hpre
    have hPT' : PointsTo prog.tags b o q8 convCU8Ty (.int .u8 v) h :=
      (PointsTo_unqual_iff (tags := prog.tags) (ty1 := .int .u8) (ty2 := convCU8Ty) rfl h).mp hPT
    have hsInit : PCMSt m ((getUvarintlenSpec prog.tags).pre (b, o, q8, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      ((liveBounded_to_frameHalf (by decide) (by decide) hPT' hLB).intro_pure_left ⟨rfl, hlim⟩).conseq (psep_emp_right _).mpr
    have hf : prog.fns "ngtcp2_get_uvarintlen" = some Conv.sourceTU_fn_ngtcp2_get_uvarintlen := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU])
        (tu := Conv.sourceTU) rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> rfl) rfl
    have hp : prog.fnProtos "ngtcp2_get_uvarintlen" = some (Conv.sourceTU_fn_ngtcp2_get_uvarintlen.retTy, (getUvarintlenSpec prog.tags).paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU])
        (tu := Conv.sourceTU) rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [.ptr convCU8Ty] at ht; simp only [List.mem_singleton] at ht; subst ht; exact Or.inr (Or.inl rfl)) rfl hty
    refine run_leaf_nonvoid_empty (S := getUvarintlenSpec prog.tags) (g := (b, o, q8, v)) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => get_uvarintlen_body (n := i)) n)
      hsInit trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_left
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩
  · -- ngtcp2_ord_stream_id
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (CTy.typedef "int64_t" (CTy.typedef "__int64_t" (.int .i64))) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_ord_stream_id" = some Conv.sourceTU_fn_ngtcp2_ord_stream_id := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU])
        (tu := Conv.sourceTU) rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> rfl) rfl
    have hp : prog.fnProtos "ngtcp2_ord_stream_id" = some (Conv.sourceTU_fn_ngtcp2_ord_stream_id.retTy, ordStreamIdSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU])
        (tu := Conv.sourceTU) rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [CTy.typedef "int64_t" (CTy.typedef "__int64_t" (.int .i64))] at ht
      simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := ordStreamIdSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => ord_stream_id_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩

/-! ## 5. `ngtcp2_pkt.c` (5 functions) -/

private def isSupportedVerSpec : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_is_supported_version.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_is_supported_version.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_is_supported_version.retTy rv⌝

private theorem is_supported_ver_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_is_supported_version"
      Pkt.sourceTU_fn_ngtcp2_is_supported_version isSupportedVerSpec := by
  pcm_auto_leaf

private def isReservedVerSpec : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_is_reserved_version.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_is_reserved_version.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_is_reserved_version.retTy rv⌝

private theorem is_reserved_ver_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_is_reserved_version"
      Pkt.sourceTU_fn_ngtcp2_is_reserved_version isReservedVerSpec := by
  pcm_auto_leaf

private def verifyReservedBitsSpec : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_pkt_verify_reserved_bits.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_pkt_verify_reserved_bits.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_pkt_verify_reserved_bits.retTy rv⌝

private theorem verify_reserved_bits_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_pkt_verify_reserved_bits"
      Pkt.sourceTU_fn_ngtcp2_pkt_verify_reserved_bits verifyReservedBitsSpec := by
  pcm_auto_leaf

private def encodePingZeroSpec : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.retTy
  pre := fun _ args => ⌜∃ out fr, args = [out, .int .u64 0, fr]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.retTy rv⌝

private theorem encode_ping_zero_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_pkt_encode_ping_frame"
      Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame encodePingZeroSpec := by
  pcm_enter
  have ⟨⟨out, fr, heq⟩, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with h1 htl; injection htl with h2 htl2; injection htl2 with h3 _
  cases h1; cases h2; cases h3
  pcm_steps

private theorem incDec_ptr_stackSlot {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {op : IncDecOp} {b bp : BlockId} {oP elSz : Nat} {bmP : BlockMeta}
    {el lty : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hop : op = .preInc ∨ op = .postInc)
    (hunq : lty.unqual = .ptr el)
    (hnc : lty.isConst = false)
    (hszEl : sizeofTy prog.tags el = elSz)
    (hposEl : 0 < elSz)
    (hbound : oP + elSz ≤ bmP.size)
    (hlim : oP + elSz < ptrDiffLimit)
    (hnomod : mods.conflicts b 0 (sizeofTy prog.tags lty) = false)
    (hlive : ∃ blkP, m.blocks bp = some blkP ∧ BlockMeta.ofBlock blkP = bmP)
    (hs : PCMSt m (StackSlot prog.tags b lty (.ptr bp (Int64.ofInt (oP : Int))) ∗ R) F)
    (hk : ∀ m', PCMSt m' (StackSlot prog.tags b lty (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) ∗ R) F →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (match op with
          | .preInc | .preDec => .ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))
          | _ => .ptr bp (Int64.ofInt (oP : Int))) lty) fs)
          ctx (⟨b, 0, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b 0 lty) (.incDecF op :: fs)) ctx mods) env blks m os k) Φ := by
  have hread := PCMSt.read_stackSlot rfl hs
  obtain ⟨blkP, hbp, hbmP⟩ := hlive
  have hsz_eq : blkP.size = bmP.size := by rw [← hbmP]; rfl
  have hadd : evalPtrAdd cfg prog.tags m (.ptr bp (Int64.ofInt (oP : Int))) el 1 =
      some (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) := by
    unfold evalPtrAdd
    simp only [hbp, hszEl, show ((1 : Int) == 0) = false from rfl, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    rw [int64_ofNat_toInt (by omega)]
    have hmax : (1 : Int) * max 1 (elSz : Int) = (elSz : Int) := by omega
    have hcast : (oP : Int) + (elSz : Int) = ((oP + elSz : Nat) : Int) := by omega
    have hlo' : (0 : Int) ≤ ((oP + elSz : Nat) : Int) := by omega
    have hhi' : ((oP + elSz : Nat) : Int) ≤ (blkP.size : Int) := by omega
    simp only [hmax, hcast, hlo', hhi', decide_true, Bool.and_self, guard_true, pure, Pure.pure]
  have hbin : applyBinary cfg prog.tags m .add (.ptr bp (Int64.ofInt (oP : Int))) lty
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
      some (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int)), lty.unqual) := by
    unfold applyBinary
    have hisptr : lty.isPtr = true := by simp [CTy.isPtr, hunq]
    have hval : valAsInt? (.int .i32 (BitVec.ofInt 32 1)) = some (.i32, 1) := rfl
    simp only [hisptr, Bool.true_or, ↓reduceIte, hunq, hval, hadd, Option.map]
  have henc' : encodeTyped? lty.stripConst (.ptr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) =
      some (Mem.encodePtr bp (Int64.ofInt ((oP + elSz : Nat) : Int))) := by
    rw [← encodeTyped?_unqual, stripConst_unqual, hunq]; rfl
  obtain ⟨m', hwr, hs'⟩ := PCMSt.write_stackSlot hs rfl hnc henc'
  rcases hop with rfl | rfl
  · refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [bind, Option.bind, pure, Pure.pure, hnomod, Bool.not_false, guard_true, hread, hbin, hwr]
  · refine WP.of_exprPure ?_ (hk m' hs')
    unfold stepExprPure
    simp only [bind, Option.bind, pure, Pure.pure, hnomod, Bool.not_false, guard_true, hread, hbin, hwr]

private theorem pointsToAny_live_meta {tags : TypeEnv} {m : Mem} {b o : Nat} {ty : CTy}
    {R : PProp} {F : Heaplet}
    (hne : 0 < sizeofTy tags ty)
    (hs : PCMSt m (PointsToAny tags b o ty ∗ R) F) :
    ∃ blk, m.blocks b = some blk ∧ o + sizeofTy tags ty ≤ blk.size := by
  have hs1 := hs.drop_right
  obtain ⟨bm, hs2⟩ := hs1.elim_exists
  obtain ⟨⟨_, _, hhi⟩, hs3⟩ := hs2.elim_pure_left
  obtain ⟨blk, hb, hbm⟩ := PCMSt.uninit_live hne
    (hs3.conseq ((psep_emp_right _).mpr.trans (psep_assoc _ _ _).mp))
  exact ⟨blk, hb, by rw [← hbm] at hhi; exact hhi⟩

private theorem stackSlot_ne_pointsToAny {tags : TypeEnv} {m : Mem} {bL b o : Nat}
    {lty ty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hsz : 0 < sizeofTy tags ty)
    (hlenL : ∀ bs, encodeTyped? lty.stripConst v = some bs → bs.length = sizeofTy tags lty)
    (hs : PCMSt m (StackSlot tags bL lty v ∗ R ∗ PointsToAny tags b o ty) F) :
    bL ≠ b := by
  intro heq; subst heq
  have hs0 : PCMSt m (StackSlot tags bL lty v ∗ PointsToAny tags bL o ty) F := by
    have h1 := hs.conseq ((psep_assoc _ _ _).mpr.trans (psep_mono_left (psep_comm _ _).mp) |>.trans (psep_assoc _ _ _).mp)
    exact h1.drop_left
  obtain ⟨bmL, hs1⟩ := hs0.elim_exists_sep
  obtain ⟨⟨_, _, hszL, _⟩, hs2⟩ := (hs1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs3 : PCMSt m (PointsToAny tags bL o ty ∗ (BlockInfo bL bmL ∗ PointsTo tags bL 0 Frac.full lty.stripConst v)) F :=
    (hs2.conseq ((psep_assoc _ _ _).mp.trans (psep_comm _ _).mp)).drop_right |> fun h =>
      (hs2.conseq (by
        calc (Dealloc bL bmL.size .stack ∗ BlockInfo bL bmL ∗ PointsTo tags bL 0 Frac.full lty.stripConst v) ∗
              PointsToAny tags bL o ty
            ⊢ PointsToAny tags bL o ty ∗ (Dealloc bL bmL.size .stack ∗ (BlockInfo bL bmL ∗ PointsTo tags bL 0 Frac.full lty.stripConst v)) :=
              (psep_comm _ _).mp
          _ ⊢ Dealloc bL bmL.size .stack ∗ (PointsToAny tags bL o ty ∗ (BlockInfo bL bmL ∗ PointsTo tags bL 0 Frac.full lty.stripConst v)) :=
              (psep_assoc _ _ _).mpr.trans ((psep_mono_left (psep_comm _ _).mp).trans (psep_assoc _ _ _).mp))).drop_left
  obtain ⟨bm, hs4⟩ := hs3.elim_exists_sep
  obtain ⟨⟨_, _, hhi⟩, hs5⟩ := (hs4.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs6 : PCMSt m ((BlockInfo bL bm ∗ BlockInfo bL bmL) ∗
      (Uninit bL o (sizeofTy tags ty) ∗ PointsTo tags bL 0 Frac.full lty.stripConst v)) F :=
    hs5.conseq (by pcm_cancel)
  obtain ⟨hbmEq, hs7⟩ := (hs6.conseq ((psep_mono_left (BlockInfo_agree bL bm bmL)).trans (psep_assoc _ _ _).mp)).elim_pure_left
  subst hbmEq
  have hs8 := hs7.drop_left
  obtain ⟨bs2, hs9⟩ := hs8.elim_exists_sep
  obtain ⟨hlen2, hs10⟩ := (hs9.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hs11 : PCMSt m (PointsTo tags bL 0 Frac.full lty.stripConst v ∗ PointsToRaw bL o Frac.full bs2) F :=
    hs10.conseq (psep_comm _ _).mp
  obtain ⟨bmP, hs12⟩ := hs11.elim_exists_sep
  obtain ⟨bs1, hs13⟩ := hs12.elim_exists_sep
  obtain ⟨⟨henc1, _, _⟩, hs14⟩ := (hs13.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hlen1 := hlenL bs1 henc1
  have hs15 : PCMSt m (PointsToRaw bL 0 Frac.full bs1 ∗ PointsToRaw bL o Frac.full bs2) F :=
    (hs14.conseq (psep_assoc _ _ _).mp).drop_left
  obtain ⟨_, ⟨h1, h2, hcompat, rfl, rfl, rfl, rfl⟩, _⟩ := hs15
  have e1 : (Heaplet.bytesSlice bL 0 Frac.full bs1).bytes (bL, o) = some (Frac.full, bs1[o]'(by omega)) := by
    unfold Heaplet.bytesSlice; dsimp only; split
    · simp
    · next h => exact absurd ⟨rfl, Nat.zero_le _, by omega⟩ h
  have e2 : (Heaplet.bytesSlice bL o Frac.full bs2).bytes (bL, o) = some (Frac.full, bs2[0]'(by omega)) := by
    unfold Heaplet.bytesSlice; dsimp only; split
    · simp
    · next h => exact absurd ⟨rfl, Nat.le_refl _, by omega⟩ h
  exact absurd (hcompat.1 (bL, o) Frac.full _ Frac.full _ e1 e2).1 (by decide)

private abbrev pktU8Ty := CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))

private def encodePingPosSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜∃ len fr, args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 len, fr] ∧ 0 < len.toNat ∧ o + 1 < ptrDiffLimit⌝ ∗
    PointsToAny tags b o pktU8Ty
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.retTy rv⌝ ∗ (fun _ => True)

private theorem encode_ping_pos_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_pkt_encode_ping_frame"
      Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame (encodePingPosSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o⟩
  have ⟨⟨len, fr, heq, hpos, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1 htl; injection htl with h2 htl2; injection htl2 with h3 _
  cases h1; cases h2; cases h3
  pcm_steps
  · exact fun _ _ => trivial
  · have hsz1 : sizeofTy prog.tags pktU8Ty = 1 := by simp [pktU8Ty, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    obtain ⟨blk, hblk, hhi⟩ := pointsToAny_live_meta (by omega)
      (_hSt.drop_left.conseq (psep_emp_right _).mpr)
    rw [hsz1] at hhi
    refine incDec_ptr_stackSlot (op := .postInc) (bmP := BlockMeta.ofBlock blk) (el := pktU8Ty) (elSz := 1)
      (Or.inr rfl) rfl rfl hsz1 (by decide) hhi _hlim rfl ⟨blk, hblk, rfl⟩
      (_hSt.conseq (psep_assoc _ _ _).mp) (fun m' _hSt => ?_)
    have hne := stackSlot_ne_pointsToAny (by omega) (fun bs h => by
      simp [encodeTyped?, CTy.stripConst, scalarKind?, CTy.unqual, encodeScalar?] at h; subst h
      simp [Mem.encodePtr, sizeofTy, sizeofAux]) _hSt
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
    refine WP.assign_pointsToAny rfl rfl rfl (by simp [C99.ModSet.conflicts, hne]) rfl
      (_hSt.conseq ((psep_assoc _ _ _).mpr.trans (psep_comm _ _).mp)) (fun _mW _hSt => ?_)
    pcm_steps
    exact fun _ _ => trivial

private def encodeHandshakeDoneZeroSpec : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.retTy
  pre := fun _ args => ⌜∃ out fr, args = [out, .int .u64 0, fr]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.retTy rv⌝

private theorem encode_handshake_done_zero_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_pkt_encode_handshake_done_frame"
      Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame encodeHandshakeDoneZeroSpec := by
  pcm_enter
  have ⟨⟨out, fr, heq⟩, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection heq with h1 htl; injection htl with h2 htl2; injection htl2 with h3 _
  cases h1; cases h2; cases h3
  pcm_steps

private def encodeHandshakeDonePosSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.params.map (·.ty)
  retTy := Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜∃ len fr, args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 len, fr] ∧ 0 < len.toNat ∧ o + 1 < ptrDiffLimit⌝ ∗
    PointsToAny tags b o pktU8Ty
  post := fun _ _ rv => ⌜PCMRetCanon Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.retTy rv⌝ ∗ (fun _ => True)

private theorem encode_handshake_done_pos_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_pkt_encode_handshake_done_frame"
      Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame (encodeHandshakeDonePosSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o⟩
  have ⟨⟨len, fr, heq, hpos, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with h1 htl; injection htl with h2 htl2; injection htl2 with h3 _
  cases h1; cases h2; cases h3
  pcm_steps
  · exact fun _ _ => trivial
  · have hsz1 : sizeofTy prog.tags pktU8Ty = 1 := by simp [pktU8Ty, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
    obtain ⟨blk, hblk, hhi⟩ := pointsToAny_live_meta (by omega)
      (_hSt.drop_left.conseq (psep_emp_right _).mpr)
    rw [hsz1] at hhi
    refine incDec_ptr_stackSlot (op := .postInc) (bmP := BlockMeta.ofBlock blk) (el := pktU8Ty) (elSz := 1)
      (Or.inr rfl) rfl rfl hsz1 (by decide) hhi _hlim rfl ⟨blk, hblk, rfl⟩
      (_hSt.conseq (psep_assoc _ _ _).mp) (fun m' _hSt => ?_)
    have hne := stackSlot_ne_pointsToAny (by omega) (fun bs h => by
      simp [encodeTyped?, CTy.stripConst, scalarKind?, CTy.unqual, encodeScalar?] at h; subst h
      simp [Mem.encodePtr, sizeofTy, sizeofAux]) _hSt
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
    refine WP.assign_pointsToAny rfl rfl rfl (by simp [C99.ModSet.conflicts, hne]) rfl
      (_hSt.conseq ((psep_assoc _ _ _).mpr.trans (psep_comm _ _).mp)) (fun _mW _hSt => ?_)
    pcm_steps
    exact fun _ _ => trivial

private theorem pointsToAny_u8_to_pktU8 (tags : TypeEnv) (b o : Nat) :
    PointsToAny tags b o (.int .u8) ⊢ PointsToAny tags b o pktU8Ty := by
  have hsz : sizeofTy tags pktU8Ty = sizeofTy tags (.int .u8) := by
    rw [← sizeofTy_unqual]; rfl
  have hal : alignofTy tags pktU8Ty = alignofTy tags (.int .u8) := by
    rw [← alignofTy_unqual]; rfl
  unfold PointsToAny; rw [hsz, hal]; exact Entails.refl _

private theorem pkt_prefix_none {k : String}
    (h0 : (tuFnDefs Version.versionABI).lookup k = none)
    (h1 : (tuFnDefs Version.versionTU).lookup k = none)
    (h2 : (tuFnDefs Err.sourceTU).lookup k = none)
    (h3 : (tuFnDefs Mem.sourceTU).lookup k = none)
    (h4 : (tuFnDefs Conv.sourceTU).lookup k = none) :
    ∀ t ∈ [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU],
      (tuFnDefs t).lookup k = none := by
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem pkt_proto_prefix_none {k : String}
    (h0 : (tuProtos Version.versionABI).lookup k = none)
    (h1 : (tuProtos Version.versionTU).lookup k = none)
    (h2 : (tuProtos Err.sourceTU).lookup k = none)
    (h3 : (tuProtos Mem.sourceTU).lookup k = none)
    (h4 : (tuProtos Conv.sourceTU).lookup k = none) :
    ∀ t ∈ [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU],
      (tuProtos t).lookup k = none := by
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem pkt_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Pkt.sourceTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨_, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  change c ∈ [Pkt.ngtcp2_pkt_encode_ping_frame_contract,
    Pkt.ngtcp2_pkt_encode_handshake_done_frame_contract,
    Pkt.ngtcp2_is_supported_version_contract,
    Pkt.ngtcp2_is_reserved_version_contract,
    Pkt.ngtcp2_pkt_verify_reserved_bits_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- ngtcp2_pkt_encode_ping_frame
    rcases args with _ | ⟨out, _ | ⟨lenVal, _ | ⟨fr, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨len, rfl⟩ := hty (CTy.typedef "size_t" (.int .u64)) lenVal (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨how, hdisj⟩ := hpre
    have hf : prog.fns "ngtcp2_pkt_encode_ping_frame" = some Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_prefix_none rfl rfl rfl rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_pkt_encode_ping_frame" = some (Pkt.sourceTU_fn_ngtcp2_pkt_encode_ping_frame.retTy,
        encodePingZeroSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_proto_prefix_none rfl rfl rfl rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [.ptr (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))),
        CTy.typedef "size_t" (.int .u64),
        .ptr (.const_ (CTy.typedef "ngtcp2_ping" (.structTy "ngtcp2_ping")))] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) rfl hty
    by_cases hz : len.toNat = 0
    · have hlen0 : len = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
      subst hlen0
      have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_pkt_encode_ping_frame" encodePingZeroSpec :=
        fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => encode_ping_zero_body (n := i)) n
      have hsInit : PCMSt m (encodePingZeroSpec.pre () [out, .int .u64 0, fr] ∗ pemp)
          (frameHalfPCM m (writes [out])) :=
        ((of_frameHalf_emp m (writes [out])).intro_pure_only ⟨out, fr, rfl⟩).conseq (psep_emp_right _).mpr
      refine run_leaf_nonvoid_writes1 (S := encodePingZeroSpec)
        (g := ()) (R := pemp) kept hdisj rfl (by decide) rfl rfl (Or.inl rfl) rfl hf hp rfl rfl hco
        (by decide) hValid hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
      obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
      exact ⟨hrc, fun _ => trivial⟩
    · have hpos : 0 < len.toNat := Nat.pos_of_ne_zero hz
      obtain ⟨b, o, blk, rfl, _, _, hhi1, hsAny⟩ := of_frameHalf_pointsToAny_optWritable_u8 (tags := prog.tags) how hpos
      have hlim1 : o + 1 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi1 blk.sizeLt
      have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_pkt_encode_ping_frame" (encodePingPosSpec prog.tags) :=
        fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => encode_ping_pos_body (n := i)) n
      have hsInit : PCMSt m ((encodePingPosSpec prog.tags).pre (b, o)
          [.ptr b (Int64.ofInt (o : Int)), .int .u64 len, fr] ∗ pemp)
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
        ((hsAny.conseq (pointsToAny_u8_to_pktU8 prog.tags b o)).intro_pure_left ⟨len, fr, rfl, hpos, hlim1⟩).conseq (psep_emp_right _).mpr
      refine run_leaf_nonvoid_writes1 (S := encodePingPosSpec prog.tags)
        (g := (b, o)) (R := pemp) kept hdisj rfl (by decide) rfl rfl (Or.inl rfl) rfl hf hp rfl rfl hco
        (by decide) hValid hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_left
      obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
      exact ⟨hrc, fun _ => trivial⟩
  · -- ngtcp2_pkt_encode_handshake_done_frame
    rcases args with _ | ⟨out, _ | ⟨lenVal, _ | ⟨fr, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨len, rfl⟩ := hty (CTy.typedef "size_t" (.int .u64)) lenVal (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨how, hdisj⟩ := hpre
    have hf : prog.fns "ngtcp2_pkt_encode_handshake_done_frame" = some Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_prefix_none rfl rfl rfl rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_pkt_encode_handshake_done_frame" = some (Pkt.sourceTU_fn_ngtcp2_pkt_encode_handshake_done_frame.retTy,
        encodeHandshakeDoneZeroSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_proto_prefix_none rfl rfl rfl rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [.ptr (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))),
        CTy.typedef "size_t" (.int .u64),
        .ptr (.const_ (CTy.typedef "ngtcp2_handshake_done" (.structTy "ngtcp2_handshake_done")))] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) rfl hty
    by_cases hz : len.toNat = 0
    · have hlen0 : len = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
      subst hlen0
      have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_pkt_encode_handshake_done_frame" encodeHandshakeDoneZeroSpec :=
        fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => encode_handshake_done_zero_body (n := i)) n
      have hsInit : PCMSt m (encodeHandshakeDoneZeroSpec.pre () [out, .int .u64 0, fr] ∗ pemp)
          (frameHalfPCM m (writes [out])) :=
        ((of_frameHalf_emp m (writes [out])).intro_pure_only ⟨out, fr, rfl⟩).conseq (psep_emp_right _).mpr
      refine run_leaf_nonvoid_writes1 (S := encodeHandshakeDoneZeroSpec)
        (g := ()) (R := pemp) kept hdisj rfl (by decide) rfl rfl (Or.inl rfl) rfl hf hp rfl rfl hco
        (by decide) hValid hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
      obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
      exact ⟨hrc, fun _ => trivial⟩
    · have hpos : 0 < len.toNat := Nat.pos_of_ne_zero hz
      obtain ⟨b, o, blk, rfl, _, _, hhi1, hsAny⟩ := of_frameHalf_pointsToAny_optWritable_u8 (tags := prog.tags) how hpos
      have hlim1 : o + 1 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi1 blk.sizeLt
      have hValid : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_pkt_encode_handshake_done_frame" (encodeHandshakeDonePosSpec prog.tags) :=
        fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => encode_handshake_done_pos_body (n := i)) n
      have hsInit : PCMSt m ((encodeHandshakeDonePosSpec prog.tags).pre (b, o)
          [.ptr b (Int64.ofInt (o : Int)), .int .u64 len, fr] ∗ pemp)
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
        ((hsAny.conseq (pointsToAny_u8_to_pktU8 prog.tags b o)).intro_pure_left ⟨len, fr, rfl, hpos, hlim1⟩).conseq (psep_emp_right _).mpr
      refine run_leaf_nonvoid_writes1 (S := encodeHandshakeDonePosSpec prog.tags)
        (g := (b, o)) (R := pemp) kept hdisj rfl (by decide) rfl rfl (Or.inl rfl) rfl hf hp rfl rfl hco
        (by decide) hValid hsInit trivial ?_
      intro rv m' os' hsPost _
      obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_left
      obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
      exact ⟨hrc, fun _ => trivial⟩
  · -- ngtcp2_is_supported_version
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_is_supported_version" = some Pkt.sourceTU_fn_ngtcp2_is_supported_version := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_prefix_none rfl rfl rfl rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_is_supported_version" = some (Pkt.sourceTU_fn_ngtcp2_is_supported_version.retTy, isSupportedVerSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_proto_prefix_none rfl rfl rfl rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))] at ht
      simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := isSupportedVerSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => is_supported_ver_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩
  · -- ngtcp2_is_reserved_version
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_is_reserved_version" = some Pkt.sourceTU_fn_ngtcp2_is_reserved_version := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_prefix_none rfl rfl rfl rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_is_reserved_version" = some (Pkt.sourceTU_fn_ngtcp2_is_reserved_version.retTy, isReservedVerSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_proto_prefix_none rfl rfl rfl rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))] at ht
      simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := isReservedVerSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => is_reserved_ver_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩
  · -- ngtcp2_pkt_verify_reserved_bits
    obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨bv, rfl⟩ := hty (CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))) arg (List.Mem.head _)
    have hf : prog.fns "ngtcp2_pkt_verify_reserved_bits" = some Pkt.sourceTU_fn_ngtcp2_pkt_verify_reserved_bits := by
      rw [hfns]; exact lookup_fns_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_prefix_none rfl rfl rfl rfl rfl) rfl
    have hp : prog.fnProtos "ngtcp2_pkt_verify_reserved_bits" = some (Pkt.sourceTU_fn_ngtcp2_pkt_verify_reserved_bits.retTy, verifyReservedBitsSpec.paramTys, false) := by
      rw [hprotos]; exact lookup_protos_of_prefix
        (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU])
        (tu := Pkt.sourceTU) rfl (pkt_proto_prefix_none rfl rfl rfl rfl rfl) rfl
    have hco := coerceCallArgs_of_typed (m := m) (fun t ht => by
      change t ∈ [CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))] at ht
      simp only [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl hty
    refine run_leaf_nonvoid_empty (S := verifyReservedBitsSpec) (g := ()) (R := pemp)
      kept rfl (by decide) rfl rfl (Or.inl rfl) hf hp rfl rfl hco (by decide)
      (fun n => PCMBodyValid.to_fnValid hf ⟨rfl, rfl, rfl⟩ (fun i => verify_reserved_bits_body (n := i)) n)
      ((of_frameHalf_emp m (writes [])).conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.conseq (psep_emp_right _).mp).elim_pure_only
    obtain ⟨rbv, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc
    exact ⟨hrc, fun _ => trivial⟩

end Ngtcp2.Proof.Leaf
