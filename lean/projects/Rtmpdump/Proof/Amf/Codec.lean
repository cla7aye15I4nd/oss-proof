import Rtmpdump.Proof.Amf.Props

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-!
# Verified `WPTermSep` Proofs for `librtmp/amf.c` Core Codecs (Wave C Part 1 — 8 Public APIs)

1. `AMF_DecodeNumber`
2. `AMF_EncodeInt16`
3. `AMF_EncodeInt24`
4. `AMF_EncodeInt32`
5. `AMF_EncodeBoolean`
6. `AMF_EncodeNumber`
7. `AMF_DecodeString`
8. `AMF_DecodeLongString`
-/

namespace Rtmpdump.Proof.Amf.Codec

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM
open SepLogic.PCM.ApiTemplate SepLogic.PCM.LoopFreeTerm SepLogic.PCM.ContractBridge
open Rtmpdump.Spec Rtmpdump.Amf Rtmpdump.External.Strings Rtmpdump.Proof.Amf Rtmpdump.Proof.Amf.Props

/-! ## 1. Function / Prototype Facts & Universal `WPTermSep` Bridge -/

theorem fn_AMF_DecodeInt16 : baseProg.fns "AMF_DecodeInt16" = some amfTU_fn_AMF_DecodeInt16 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_DecodeInt16 : baseProg.fnProtos "AMF_DecodeInt16" =
    some (amfTU_fn_AMF_DecodeInt16.retTy, amfTU_fn_AMF_DecodeInt16.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_DecodeInt32 : baseProg.fns "AMF_DecodeInt32" = some amfTU_fn_AMF_DecodeInt32 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_DecodeInt32 : baseProg.fnProtos "AMF_DecodeInt32" =
    some (amfTU_fn_AMF_DecodeInt32.retTy, amfTU_fn_AMF_DecodeInt32.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_DecodeNumber : baseProg.fns "AMF_DecodeNumber" = some amfTU_fn_AMF_DecodeNumber := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_DecodeNumber : baseProg.fnProtos "AMF_DecodeNumber" =
    some (amfTU_fn_AMF_DecodeNumber.retTy, amfTU_fn_AMF_DecodeNumber.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_DecodeString : baseProg.fns "AMF_DecodeString" = some amfTU_fn_AMF_DecodeString := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_DecodeString : baseProg.fnProtos "AMF_DecodeString" =
    some (amfTU_fn_AMF_DecodeString.retTy, amfTU_fn_AMF_DecodeString.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_DecodeLongString : baseProg.fns "AMF_DecodeLongString" = some amfTU_fn_AMF_DecodeLongString := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_DecodeLongString : baseProg.fnProtos "AMF_DecodeLongString" =
    some (amfTU_fn_AMF_DecodeLongString.retTy, amfTU_fn_AMF_DecodeLongString.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeInt16 : baseProg.fns "AMF_EncodeInt16" = some amfTU_fn_AMF_EncodeInt16 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeInt16 : baseProg.fnProtos "AMF_EncodeInt16" =
    some (amfTU_fn_AMF_EncodeInt16.retTy, amfTU_fn_AMF_EncodeInt16.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeInt24 : baseProg.fns "AMF_EncodeInt24" = some amfTU_fn_AMF_EncodeInt24 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeInt24 : baseProg.fnProtos "AMF_EncodeInt24" =
    some (amfTU_fn_AMF_EncodeInt24.retTy, amfTU_fn_AMF_EncodeInt24.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeInt32 : baseProg.fns "AMF_EncodeInt32" = some amfTU_fn_AMF_EncodeInt32 := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeInt32 : baseProg.fnProtos "AMF_EncodeInt32" =
    some (amfTU_fn_AMF_EncodeInt32.retTy, amfTU_fn_AMF_EncodeInt32.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeBoolean : baseProg.fns "AMF_EncodeBoolean" = some amfTU_fn_AMF_EncodeBoolean := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeBoolean : baseProg.fnProtos "AMF_EncodeBoolean" =
    some (amfTU_fn_AMF_EncodeBoolean.retTy, amfTU_fn_AMF_EncodeBoolean.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem fn_AMF_EncodeNumber : baseProg.fns "AMF_EncodeNumber" = some amfTU_fn_AMF_EncodeNumber := by
  dsimp only [baseProg, progOfTUs]; cbv
theorem proto_AMF_EncodeNumber : baseProg.fnProtos "AMF_EncodeNumber" =
    some (amfTU_fn_AMF_EncodeNumber.retTy, amfTU_fn_AMF_EncodeNumber.params.map (·.ty), false) := by
  dsimp only [baseProg, progOfTUs]; cbv

theorem enumConst_AMF_NUMBER : enumConst? baseTags "AMF_NUMBER" = some 0 := by cbv
theorem enumConst_AMF_BOOLEAN : enumConst? baseTags "AMF_BOOLEAN" = some 1 := by cbv
theorem enumConst_AMF_LONG_STRING : enumConst? baseTags "AMF_LONG_STRING" = some 12 := by cbv

/-- Universal `WPTermSep` → `LinkedSafety` bridge over any external subset `extSyms` disjoint from
`coveredSymbols` (works for loop-free functions, internal calls, `memcpy`/`memcmp`, and loops). -/
theorem amf_term_bridge {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {extSyms : List String} {fnName : String} {fn : FnDef} {args : List Val}
    {allowed : BlockSet} {retTy : CTy} {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals os0.errnoBlk m0 b)
    (hdisjCov : ∀ s ∈ extSyms, s ∉ coveredSymbols)
    (hoob : ExtOOBPreserved (restrictExt Libc.ExtStep extSyms))
    (hnew : ExtNewBlocksOk (restrictExt Libc.ExtStep extSyms) allowed)
    (hproto : baseProg.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hwpt : ∀ s,
      callState prog env m os fnName args = some s →
      stepDet prog strict s =
        some (.callFn fnName (.fnPtr fn.retTy (fn.params.map (·.ty)) false)
          (args.map (·, .void)) [] .returnVal env [] m os (.stop fn.retTy)) →
      WPTermSep prog strict (restrictExt Libc.ExtStep extSyms) s
        (fun rv m' os' =>
          (m.nextBlock ≤ m'.nextBlock ∧
           ∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b) ∧
          ValHasCTy retTy rv ∧
          Post rv m' os'))
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy retTy rv ∧
        Post rv m' os' ∧
        LogEffect prog.tags env m m' fnName args rv ∧
        FramePreserved m m' (fun b => LogModified env fnName b ∨ allowed b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨_, _, _, hprotos, _, _, _, _, _, _⟩ := hInit
  have hproto' : prog.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false) := hprotos ▸ hproto
  obtain ⟨s, hs, hd⟩ := stepDet_callState_eq (cfg := strict) (env := env) (m := m) (os := os) (args := args) hproto'
  have hre : restrictExt parseurlExt extSyms = restrictExt Libc.ExtStep extSyms :=
    restrictExt_parseurl_eq_libc hdisjCov
  have hw := hwpt s hs hd
  have hwR : WPTermSep prog strict (restrictExt parseurlExt extSyms) s
      (fun rv m' os' => PCMSt m' pemp (frameHalfPCM m allowed) ∧ ValHasCTy retTy rv ∧ Post rv m' os') := by
    rw [hre]
    exact hw.mono fun rv m' os' ⟨⟨hnb, heq⟩, hvt, hP⟩ =>
      ⟨pcmSt_emp_frameHalf_of_eq hnb heq, hvt, hP⟩
  obtain ⟨hsafe, hres⟩ := adequacy_frameHalf_restrict_ext hd (hre.symm ▸ hoob) (hre.symm ▸ hnew) hwR.to_WP
  have hterm : TerminatesSafely prog strict parseurlExt s :=
    ContractBridge.terminatesSafely_of_restrict hwR.adequacy.1
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, ⟨hvt, hP⟩, hFr⟩ := hres rv m' os' hstar
  exact ⟨hvt, hP, logEffect_amf_trivial h1 h2 h3 h4,
    framePreserved_weaken_right hFr,
    logGlobals_preserved_of_frame hlg hFr hdisj hdbg⟩

theorem amf_empty_bridge {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {fnName : String} {fn : FnDef} {args : List Val}
    {allowed : BlockSet} {retTy : CTy} {Post : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals os0.errnoBlk m0 b)
    (hproto : baseProg.fnProtos fnName = some (fn.retTy, fn.params.map (·.ty), false))
    (hwpt : ∀ s,
      callState prog env m os fnName args = some s →
      stepDet prog strict s =
        some (.callFn fnName (.fnPtr fn.retTy (fn.params.map (·.ty)) false)
          (args.map (·, .void)) [] .returnVal env [] m os (.stop fn.retTy)) →
      WPTermSep prog strict emptyExt s
        (fun rv m' os' =>
          (m.nextBlock ≤ m'.nextBlock ∧
           ∀ b, (m.blocks b).isSome → ¬ allowed b → m'.blocks b = m.blocks b) ∧
          ValHasCTy retTy rv ∧
          Post rv m' os'))
    (h1 : fnName ≠ "RTMP_LogSetOutput") (h2 : fnName ≠ "RTMP_LogSetLevel")
    (h3 : fnName ≠ "RTMP_LogSetCallback") (h4 : fnName ≠ "RTMP_LogGetLevel") :
    ∃ s, callState prog env m os fnName args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy retTy rv ∧
        Post rv m' os' ∧
        LogEffect prog.tags env m m' fnName args rv ∧
        FramePreserved m m' (fun b => LogModified env fnName b ∨ allowed b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' :=
  amf_term_bridge (extSyms := []) hInit hdbg hlg hdisj (fun _ h => by cases h)
    emptyExt_oob (emptyExt_newBlocksOk allowed) hproto hwpt h1 h2 h3 h4

/-! ## 2. Compact `WPTermSep` Step Combinators -/

theorem wpt_call_internal {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s : RunState} {sym : String} {fnTy : CTy} {fn : FnDef} {argVals : List (Val × CTy)}
    {coerced : List Val} {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hfn : prog.fns sym = some fn)
    (hco : coerceInternalArgs m fnTy fn argVals = some coerced)
    (hex : ∃ base callEnv callBlks m',
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m'))
    (hk : ∀ base callEnv callBlks m',
      pushCallParams prog.tags m base 0
        (fn.params.zip (coerced.take fn.params.length)) ((prog.fnStatics sym) ++ prog.globalEnv) [] =
          some (callEnv, callBlks, m') →
      WPTermSep prog cfg ext
        (.running (.stmt fn.body) callEnv callBlks m' os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    WPTermSep prog cfg ext s Φ := by
  obtain ⟨base0, callEnv0, callBlks0, m0', hp0⟩ := hex
  refine WPTermSep.step ?_ ⟨_, Step.call_internal hd hfn hco hp0⟩ ?_
  · cases s with | ub => cases hd | returned _ _ _ => cases hd | running _ _ _ _ _ _ => exact Bool.false_ne_true
  · intro s' hstep
    cases hstep with
    | det h | det_ub h | readUndefInt h | strLit h | localDecl h | localDecl_ub h => rw [hd] at h; cases h
    | call_ext h hnfn | call_ext_ub h hnfn => rw [hd] at h; cases h; rw [hfn] at hnfn; cases hnfn
    | call_internal_ub h hfn' hbad =>
      rw [hd] at h; cases h; rw [hfn] at hfn'; cases hfn'
      exact False.elim (hbad coerced base0 callEnv0 callBlks0 m0' hco hp0)
    | call_internal h hfn' hco' hpush =>
      rw [hd] at h; cases h; rw [hfn] at hfn'; cases hfn'; rw [hco] at hco'; cases hco'
      exact hk _ _ _ _ hpush

theorem blk_le_add_nat (a : BlockId) (k : Nat) : a ≤ a + k := Nat.le_add_right a k
theorem blk_ne_add_pos (a : BlockId) {k : Nat} (hk : 0 < k) : a ≠ a + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right hk)
theorem blk_lt_ne_add {x a : BlockId} (h : x < a) (k : Nat) : x ≠ a + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right a k))

theorem alloc_eq_prop {m m1 : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {ba : UInt64} {init : Nat → MemByte} {bid : BlockId}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : ba.toNat % al = 0}
    (h : m.alloc sz al perm kind ba init hsz hal hba = (bid, m1)) :
    bid = m.nextBlock ∧ m1.nextBlock = m.nextBlock + 1 ∧
    m1.blocks bid = some ⟨sz, al, perm, kind, ba, init, hsz, hal, hba⟩ ∧
    (∀ x, x ≠ bid → m1.blocks x = m.blocks x) := by
  injection h with h1 h2; subst h1 h2
  refine ⟨rfl, rfl, by simp, fun x hx => by simp [hx]⟩

theorem wpt_local_uninit {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {d : VarDecl} {rest : List VarDecl} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hstat : d.isStatic = false) (hinit : d.init? = none)
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hk : ∀ (base : UInt64) (bid : BlockId) (m1 : Mem)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
        .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1) →
      WPTermSep prog cfg ext
        (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m1 os k) Φ) :
    WPTermSep prog cfg ext (.running (.stmt (.decls (d :: rest))) env blks m os k) Φ := by
  have hd : stepDet prog cfg (.running (.stmt (.decls (d :: rest))) env blks m os k) =
      some (.allocLocal d none rest env blks m os k) := by
    rcases d with ⟨nm, ty, init?, isStatic⟩
    simp only at hstat hinit; subst hstat; subst hinit; rfl
  have hba0 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags d.ty) = 0 := Nat.zero_mod _
  refine WPTermSep.step Bool.false_ne_true
    ⟨_, Step.localDecl (init? := none) hd hsz hal hba0 rfl rfl⟩ ?_
  intro s' hstep
  cases hstep with
  | localDecl hd' _ _ hba' halloc' hwr' =>
    rw [hd] at hd'; cases hd'; cases hwr'
    exact hk _ _ _ hba' halloc'
  | localDecl_ub hd' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad 0 _ _ _ hsz hal hba0 rfl rfl)
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem wpt_local_init {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {d : VarDecl} {rv : ExprRes} {rest : List VarDecl} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hsz : max 1 (sizeofTy prog.tags d.ty) < ptrDiffLimit)
    (hal : 0 < max 1 (alignofTy prog.tags d.ty))
    (hk : ∀ (base : UInt64) (bid : BlockId) (m1 : Mem)
      (hba : base.toNat % max 1 (alignofTy prog.tags d.ty) = 0),
      m.alloc (max 1 (sizeofTy prog.tags d.ty)) (max 1 (alignofTy prog.tags d.ty))
        .rw .stack base (fun _ => .undef) hsz hal hba = (bid, m1) →
      ∃ r m2, writePlace prog.tags m1 bid 0 d.ty.stripConst rv = some (r, m2) ∧
        WPTermSep prog cfg ext
          (.running (.stmt (.decls rest)) ((d.name, bid, d.ty) :: env) (bid :: blks) m2 os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.ret rv []) (.varInit d rest) []) env blks m os k) Φ := by
  have hd : stepDet prog cfg (.running (.expr (.ret rv []) (.varInit d rest) []) env blks m os k) =
      some (.allocLocal d (some rv) rest env blks m os k) := by
    cases rv with
    | lval _ _ _ | structVal _ _ => rfl
    | rval v _ => cases v <;> rfl
  have hba0 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags d.ty) = 0 := Nat.zero_mod _
  obtain ⟨r0, m20, hwr0, _⟩ := hk 0 _ _ hba0 rfl
  refine WPTermSep.step Bool.false_ne_true
    ⟨_, Step.localDecl (init? := some rv) hd hsz hal hba0 rfl ⟨r0, hwr0⟩⟩ ?_
  intro s' hstep
  cases hstep with
  | localDecl hd' _ _ hba' halloc' hwr' =>
    rw [hd] at hd'; cases hd'
    obtain ⟨r', hr'⟩ := hwr'
    obtain ⟨r, m2, hwr, hnext⟩ := hk _ _ _ hba' halloc'
    rw [hwr] at hr'; cases hr'; exact hnext
  | localDecl_ub hd' hbad =>
    rw [hd] at hd'; cases hd'
    exact False.elim (hbad 0 _ _ m20 hsz hal hba0 rfl ⟨r0, hwr0⟩)
  | det hd' | det_ub hd' | readUndefInt hd' | strLit hd'
  | call_internal hd' | call_internal_ub hd' | call_ext hd' | call_ext_ub hd' =>
    rw [hd] at hd'; cases hd'

theorem wpt_call_ext {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s : RunState} {sym : String} {fnTy retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    {argVals : List (Val × CTy)} {coerced : List Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hnfn : prog.fns sym = none)
    (hsig : fnTy.unqual = .fnPtr retTy paramTys variadic)
    (hco : coerceCallArgs m paramTys variadic argVals = some coerced)
    (hex : ∃ ret m' os', ext sym coerced m os (.ok ret m' os'))
    (hnoub : ¬ ext sym coerced m os .ub)
    (hk : ∀ ret m' os', ext sym coerced m os (.ok ret m' os') →
      WPTermSep prog cfg ext (.running (.expr (.ret (.rval ret retTy) fs) ctx []) env blks m' os' k) Φ) :
    WPTermSep prog cfg ext s Φ := by
  obtain ⟨ret0, m0', os0', hext0⟩ := hex
  refine WPTermSep.step ?_ ⟨_, Step.call_ext hd hnfn hsig hco hext0⟩ ?_
  · cases s with | ub => cases hd | returned _ _ _ => cases hd | running _ _ _ _ _ _ => exact Bool.false_ne_true
  · intro s' hstep
    cases hstep with
    | call_ext hd' hnfn' hsig' hco' hext' =>
      rw [hd] at hd'; cases hd'; rw [hsig] at hsig'; cases hsig'; rw [hco] at hco'; cases hco'
      rename_i out'
      cases out' with
      | ok ret' m' os' => exact hk ret' m' os' hext'
      | ub => exact False.elim (hnoub hext')
    | call_ext_ub hd' _ hbad =>
      rw [hd] at hd'; cases hd'
      exact False.elim (hbad ⟨retTy, paramTys, variadic, coerced, hsig, hco⟩)
    | call_internal hd' hfn' | call_internal_ub hd' hfn' =>
      rw [hd] at hd'; cases hd'; rw [hnfn] at hfn'; cases hfn'
    | det hd' | det_ub hd' | readUndefInt hd' | strLit hd' | localDecl hd' | localDecl_ub hd' =>
      rw [hd] at hd'; cases hd'

theorem wpt_var_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {x : String} {b : BlockId} {ty : CTy} {v : Val} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = some (b, ty))
    (hnonagg : match ty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hconf : mods.conflicts b 0 (sizeofTy prog.tags ty) = false)
    (hrd : Sem.readVal prog.tags m b 0 ty = some v)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval v ty.decay) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  dsimp only [stepExprPure, readPlace]
  rw [hlu]; dsimp only
  cases hu : ty.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [hconf, hrd]; rfl)

theorem wpt_var_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {x : String} {b : BlockId} {ty : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = some (b, ty))
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.lval b 0 ty) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.eval .lval (.var x) fs) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hlu]; rfl) hk

theorem wpt_var_enum {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {x : String} {ev : Int} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = none)
    (hen : enumConst? prog.tags x = some ev)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (ofIntCast .i32 ev) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hlu, hen]) hk

theorem wpt_var_fn {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {x : String} {rt : CTy} {pts : List CTy} {var : Bool} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlu : env.lookup x = none)
    (hen : enumConst? prog.tags x = none)
    (hpr : prog.fnProtos x = some (rt, pts, var))
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.fnPtr x) (.fnPtr rt pts var)) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hlu, hen, hpr]; rfl) hk

theorem wpt_arrow_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {off : Int64} {pty sty fty : CTy} {fld : String} {foff : Nat} {v : Val}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hnonagg : match fty.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hconf : mods.conflicts b (Int64.ofInt (off.toInt + foff)) (sizeofTy prog.tags fty) = false)
    (hrd : Sem.readVal prog.tags m b (Int64.ofInt (off.toInt + foff)) fty = some v)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.ptr b off) pty) (.arrowF .rval fld :: fs)) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  dsimp only [stepExprPure]
  rw [hpty]; dsimp only; rw [hfl]
  dsimp only [bind, Option.bind, readPlace]
  cases hu : fty.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [hconf, hrd]; rfl)

theorem wpt_arrow_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {off : Int64} {pty sty fty : CTy} {fld : String} {foff : Nat}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr sty)
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.lval b (Int64.ofInt (off.toInt + foff)) fty) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.ptr b off) pty) (.arrowF .lval fld :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hpty]; dsimp only; rw [hfl]; rfl) hk

theorem wpt_deref_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {off : Int64} {pty el : CTy} {fs : List ExprFrame} {ctx : ExprCtx}
    {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.lval b off el) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.ptr b off) pty) (.derefF .lval :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hpty]; rfl) hk

theorem wpt_index_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {p : Val} {pty el : CTy} {ik : IntKind} {bv : BitVec ik.bits} {ity : CTy}
    {b : BlockId} {off : Int64} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hadd : evalPtrAdd cfg prog.tags m p el (if ik.signed then bv.toInt else (bv.toNat : Int)) = some (.ptr b off))
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.lval b off el) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.int ik bv) ity) (.indexIdxF .lval p pty :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure, valAsInt?]; rw [hpty]; dsimp only [bind, Option.bind, readPlace]; simp [hadd]) hk

theorem wpt_index_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {p : Val} {pty el : CTy} {ik : IntKind} {bv : BitVec ik.bits} {ity : CTy}
    {b : BlockId} {off : Int64} {v : Val} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hpty : pty.unqual = .ptr el)
    (hadd : evalPtrAdd cfg prog.tags m p el (if ik.signed then bv.toInt else (bv.toNat : Int)) = some (.ptr b off))
    (hnonagg : match el.unqual with
      | .array _ _ | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ => False | _ => True)
    (hconf : mods.conflicts b off (sizeofTy prog.tags el) = false)
    (hrd : Sem.readVal prog.tags m b off el = some v)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval v el.decay) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.int ik bv) ity) (.indexIdxF .rval p pty :: fs)) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  dsimp only [stepExprPure, valAsInt?]; rw [hpty]
  dsimp only [bind, Option.bind]; rw [hadd]; dsimp only [readPlace]
  cases hu : el.unqual <;> simp only [hu] at hnonagg
  all_goals first
    | exact False.elim hnonagg
    | (simp only [hconf, hrd]; rfl)

theorem wpt_assign_scalar {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {b : BlockId} {off : Int64} {lty rty : CTy} {v cv : Val} {m m' : Mem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hconf : mods.conflicts b off (sizeofTy prog.tags lty) = false)
    (hcast : castVal m lty v = some cv)
    (hwr : Sem.writeVal m b off lty cv = some m')
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval cv lty) fs) ctx (⟨b, off, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ)
    (hscalar : match lty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .bool | .flt _ => True | _ => False := by trivial) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v rty) (.assignRhsF .eq b off lty :: fs)) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  dsimp only [stepExprPure, assignOpToBin?, writePlace]
  simp only [hconf, Bool.not_false, guard_true, bind, Option.bind, pure, Pure.pure]
  cases hu : lty.unqual <;> simp only [hu] at hscalar
  all_goals first
    | exact False.elim hscalar
    | simp only [hcast, hwr]

theorem wpt_incDec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {op : IncDecOp} {b : BlockId} {off : Int64} {lty : CTy} {oldV newV : Val} {rt : CTy} {m m' : Mem}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet} {env : Env} {blks : List BlockId}
    {os : OSState} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hconf : mods.conflicts b off (sizeofTy prog.tags lty) = false)
    (hrd : Sem.readVal prog.tags m b off lty = some oldV)
    (hbin : applyBinary cfg prog.tags m .add oldV lty
      (.int .i32 (BitVec.ofInt 32 (match op with | .preInc | .postInc => 1 | .preDec | .postDec => -1)))
      (.int .i32) = some (newV, rt))
    (hwr : Sem.writeVal m b off lty newV = some m')
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (match op with | .preInc | .preDec => newV | _ => oldV) lty) fs) ctx
        (⟨b, off, sizeofTy prog.tags lty⟩ :: mods)) env blks m' os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.lval b off lty) (.incDecF op :: fs)) ctx mods) env blks m os k) Φ := by
  refine WPTermSep.of_exprPure ?_ hk
  cases op <;> (
    dsimp only [stepExprPure]
    simp only [hconf, Bool.not_false, guard_true, hrd, bind, Option.bind, pure, Pure.pure]
    rw [hbin]; dsimp only; rw [hwr])

theorem wpt_unary {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {op : UnOp} {v rv : Val} {ty rt : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hu : evalUnary op v = some (rv, rt))
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval rv rt) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.unaryF op :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hu]; rfl) hk

theorem wpt_bin {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {op : BinOp} {v1 v2 rv : Val} {t1 t2 rt : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hbin : applyBinary cfg prog.tags m op v1 t1 v2 t2 = some (rv, rt))
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval rv rt) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v2 t2) (.binRhsF op v1 t1 :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hbin]; rfl) hk

theorem wpt_cast {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {ty : CTy} {v cv : Val} {vty : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcast : castVal m ty v = some cv)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval cv ty) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v vty) (.castF ty :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; rw [hcast]; rfl) hk

theorem wpt_branch {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {b : Bool} {t f : CStmt} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some b)
    (hk : WPTermSep prog cfg ext (.running (.stmt (if b then t else f)) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.ret (.rval v ty) []) (.branch t f) mods) env blks m os k) Φ := by
  refine WPTermSep.of_det ?_ hk
  rcases v with _ | _ | ⟨ik, bv⟩ | ⟨pb, po⟩ | _ | ⟨sym⟩ | _
  · cases ht
  · cases ht
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy (.int ik bv)) = _; rw [ht]; rfl
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy (.ptr pb po)) = _; rw [ht]; rfl
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy .null) = _; rw [ht]; rfl
  · change Option.map (fun b' => DetStep.next (.running (.stmt (if b' then t else f)) env blks m os k))
      (isTruthy (.fnPtr sym)) = _; rw [ht]; rfl
  · cases ht

theorem wpt_cond {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {b : Bool} {t f : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some b)
    (hk : WPTermSep prog cfg ext (.running (.expr (.eval .rval (if b then t else f) fs) ctx []) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.condF t f :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_logOr_short {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some true)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.logOrF r :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_logOr_rhs {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {r : CExpr} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some false)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.eval .rval r (.logOrEndF :: fs)) ctx []) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.logOrF r :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_logOr_end {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {ty : CTy} {b : Bool} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (ht : isTruthy v = some b)
    (hk : WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval (.int .i32 (if b then 1 else 0)) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WPTermSep prog cfg ext
      (.running (.expr (.ret (.rval v ty) (.logOrEndF :: fs)) ctx mods) env blks m os k) Φ :=
  WPTermSep.of_exprPure (by dsimp only [stepExprPure]; simp [ht]) hk

theorem wpt_discard {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {rv : ExprRes} {mods : ModSet} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState}
    {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hk : WPTermSep prog cfg ext (.running (.stmt .nop) env blks m os k) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.ret rv []) .discard mods) env blks m os k) Φ := by
  refine WPTermSep.of_det ?_ hk
  cases rv with
  | lval _ _ _ => rfl
  | structVal _ _ => rfl
  | rval v _ => cases v <;> rfl

theorem wpt_return_callFrame {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v cv : Val} {ty rt : CTy} {mods : ModSet} {env env0 : Env} {blks blks0 : List BlockId}
    {m m' : Mem} {os : OSState} {k k0 : Cont} {fs : List ExprFrame} {rctx : ExprCtx}
    {Φ : Val → Mem → OSState → Prop}
    (hnv : rt.isVoid = false)
    (htop : k.topRetTy = rt)
    (hunw : unwindReturn m blks k = some (env0, blks0, rt, m', fs, rctx, k0))
    (hcast : castVal m rt v = some cv)
    (hk : WPTermSep prog cfg ext (.running (.expr (.ret (.rval cv rt) fs) rctx []) env0 blks0 m' os k0) Φ) :
    WPTermSep prog cfg ext (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os k) Φ := by
  refine WPTermSep.of_det ?_ hk
  cases v <;> (
    change (if k.topRetTy.isVoid = true then _ else
      Option.map (fun cv' => DetStep.next (match unwindReturn m blks k with
        | some (re, rb, _, m', fs, rctx, rk) => .running (.expr (.ret (.rval cv' k.topRetTy) fs) rctx []) re rb m' os rk
        | none => .returned cv' (m.freeStack blks) os)) (castVal m k.topRetTy _)) = _
    rw [htop, hnv]; simp [hcast, hunw])

theorem wpt_return_stop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v cv : Val} {ty rt : CTy} {mods : ModSet} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {Φ : Val → Mem → OSState → Prop}
    (hnv : rt.isVoid = false)
    (hcast : castVal m rt v = some cv)
    (hΦ : Φ cv (m.freeStack blks) os) :
    WPTermSep prog cfg ext (.running (.expr (.ret (.rval v ty) []) .returnVal mods) env blks m os (.stop rt)) Φ := by
  refine WPTermSep.of_det ?_ (WPTermSep.ret hΦ)
  cases v <;> (
    change (if rt.isVoid = true then _ else
      Option.map (fun cv' => DetStep.next (.returned cv' (m.freeStack blks) os)) (castVal m rt _)) = _
    rw [hnv]; simp [hcast])

theorem wpt_return_void_stop {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {Φ : Val → Mem → OSState → Prop}
    (hΦ : Φ .void (m.freeStack blks) os) :
    WPTermSep prog cfg ext (.running (.expr (.ret (.rval .void .void) []) .returnVal []) env blks m os (.stop .void)) Φ :=
  WPTermSep.of_det rfl (WPTermSep.ret hΦ)

/-! ## 3. Stack-Slot, Byte-Memory & Big-Endian Arithmetic Helpers -/

theorem writeVal_readVal_stack_ptr_rw {tags : TypeEnv} {m : Mem} {el : CTy} {ba : UInt64} {v : Val}
    (hba : ba.toNat % 8 = 0) (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    ∃ m2,
      Sem.writeVal (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).2
        (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.ptr el) v = some m2 ∧
      Sem.readVal tags m2 (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.ptr el) = some v ∧
      (∃ blk2, m2.blocks (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = some blk2 ∧
        blk2.size = 8 ∧ blk2.perm = .rw ∧ blk2.align = 8) ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = m.nextBlock ∧
      (∀ x, x ≠ (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 → m2.blocks x = m.blocks x) := by
  let p := m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba
  change ∃ m2, Sem.writeVal p.2 p.1 0 (.ptr el) v = some m2 ∧ Sem.readVal tags m2 p.1 0 (.ptr el) = some v ∧
    (∃ blk2, m2.blocks p.1 = some blk2 ∧ blk2.size = 8 ∧ blk2.perm = .rw ∧ blk2.align = 8) ∧
    m2.nextBlock = m.nextBlock + 1 ∧ p.1 = m.nextBlock ∧ (∀ x, x ≠ p.1 → m2.blocks x = m.blocks x)
  have hbid : p.1 = m.nextBlock := rfl
  let blk1 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hb1 : p.2.blocks p.1 = some blk1 := by simp [p, Mem.alloc, blk1]
  have hal8 : Mem.isAligned blk1 0 8 = true := mem_isAligned_zero blk1
  have hne1 : ∀ x, x ≠ p.1 → p.2.blocks x = m.blocks x := fun x hx => by
    have hf : (x == m.nextBlock) = false := beq_false_of_ne (hbid ▸ hx)
    change (if (x == m.nextBlock) = true then _ else m.blocks x) = m.blocks x; simp [hf]
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · have hin : Mem.inBounds blk1 0 Mem.encodeNull.length = true := by
      rw [encodeNull_length, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 8 ≤ 8; omega⟩
    obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
    have hb2 := writeBytes_blocks_eq hb1 hw
    obtain ⟨blk2, hb2', hal8'⟩ := writeBytes_blocks_isAligned_zero hb1 hw (a := 8) rfl
    have hrd : m2.readBytes p.1 0 8 = some Mem.encodeNull := by
      have := readBytes_writeBytes_same hb1 hw; rwa [encodeNull_length] at this
    refine ⟨m2, ?_, ?_, ⟨_, hb2, rfl, rfl, rfl⟩, writeBytes_nextBlock_eq hw, hbid,
      fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual, hal8, hw]
    · unfold Sem.readVal; simp only [CTy.unqual, bind, Option.bind, hb2', hal8', guard_true, hrd, decodePtr_encodeNull, pure, Pure.pure]
  · have hin : Mem.inBounds blk1 0 (Mem.encodePtr pb po).length = true := by
      rw [encodePtr_length, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 8 ≤ 8; omega⟩
    obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
    have hb2 := writeBytes_blocks_eq hb1 hw
    obtain ⟨blk2, hb2', hal8'⟩ := writeBytes_blocks_isAligned_zero hb1 hw (a := 8) rfl
    have hrd : m2.readBytes p.1 0 8 = some (Mem.encodePtr pb po) := by
      have := readBytes_writeBytes_same hb1 hw; rwa [encodePtr_length] at this
    refine ⟨m2, ?_, ?_, ⟨_, hb2, rfl, rfl, rfl⟩, writeBytes_nextBlock_eq hw, hbid,
      fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual, hal8, hw]
    · unfold Sem.readVal; simp only [CTy.unqual, bind, Option.bind, hb2', hal8', guard_true, hrd, decodePtr_encodePtr, pure, Pure.pure]

theorem pushCallParams_ptr_step_rw {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {nm : String} {el : CTy} {v : Val} {rest : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hv : v = .null ∨ ∃ pb po, v = .ptr pb po)
    (hp : pushCallParams tags m base idx (({ name := nm, ty := .ptr el }, v) :: rest) env blks =
      some (outEnv, outBlks, outM)) :
    ∃ bid m2, bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      Sem.readVal tags m2 bid 0 (.ptr el) = some v ∧
      (∃ blk2, m2.blocks bid = some blk2 ∧ blk2.size = 8 ∧ blk2.perm = .rw ∧ blk2.align = 8) ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      pushCallParams tags m2 base (idx + 1) rest ((nm, bid, .ptr el) :: env) (bid :: blks) =
        some (outEnv, outBlks, outM) := by
  unfold pushCallParams at hp
  have hsz : max 1 (sizeofTy tags (.ptr el)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal : max 1 (alignofTy tags (.ptr el)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz, hal, CTy.stripConst] at hp
  split at hp
  · split at hp
    · split at hp
      · next _ _ hba =>
        obtain ⟨m2, hwr, hrd, hblk, hnb, hbid, hne⟩ := writeVal_readVal_stack_ptr_rw (tags := tags) (el := el) hba hv
        rw [hwr] at hp
        exact ⟨_, m2, hbid, hnb, hrd, hblk, hne, hp⟩
      · cases hp
    · cases hp
  · cases hp

theorem writeVal_readVal_stack_i16 {tags : TypeEnv} {m : Mem} {ba : UInt64} {bv : BitVec 16}
    (hba : ba.toNat % 2 = 0) :
    ∃ m2,
      Sem.writeVal (m.alloc 2 2 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).2
        (m.alloc 2 2 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.int .i16) (.int .i16 bv) = some m2 ∧
      Sem.readVal tags m2 (m.alloc 2 2 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.int .i16) = some (.int .i16 bv) ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (m.alloc 2 2 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = m.nextBlock ∧
      (∀ x, x ≠ (m.alloc 2 2 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 → m2.blocks x = m.blocks x) := by
  let p := m.alloc 2 2 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba
  change ∃ m2, Sem.writeVal p.2 p.1 0 (.int .i16) (.int .i16 bv) = some m2 ∧
    Sem.readVal tags m2 p.1 0 (.int .i16) = some (.int .i16 bv) ∧
    m2.nextBlock = m.nextBlock + 1 ∧ p.1 = m.nextBlock ∧ (∀ x, x ≠ p.1 → m2.blocks x = m.blocks x)
  have hbid : p.1 = m.nextBlock := rfl
  let blk1 : Block := ⟨2, 2, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hb1 : p.2.blocks p.1 = some blk1 := by simp [p, Mem.alloc, blk1]
  have hal2 : Mem.isAligned blk1 0 IntKind.i16.align = true := mem_isAligned_zero blk1
  have hne1 : ∀ x, x ≠ p.1 → p.2.blocks x = m.blocks x := fun x hx => by
    have hf : (x == m.nextBlock) = false := beq_false_of_ne (hbid ▸ hx)
    change (if (x == m.nextBlock) = true then _ else m.blocks x) = m.blocks x; simp [hf]
  have hlen2 : (Mem.encodeInt .i16 bv).length = 2 := encodeInt_length .i16 bv
  have hin : Mem.inBounds blk1 0 (Mem.encodeInt .i16 bv).length = true := by
    rw [hlen2, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 2 ≤ 2; omega⟩
  obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
  obtain ⟨blk2, hb2, hal2'⟩ := writeBytes_blocks_isAligned_zero hb1 hw (show blk1.align = IntKind.i16.align from rfl)
  have hrd : m2.readBytes p.1 0 IntKind.i16.bytes = some (Mem.encodeInt .i16 bv) := by
    have := readBytes_writeBytes_same hb1 hw; rwa [hlen2] at this
  have hbv : BitVec.ofInt 16 bv.toInt = bv := BitVec.ofInt_toInt
  refine ⟨m2, ?_, ?_, writeBytes_nextBlock_eq hw, hbid, fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
  · unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual,
      CTy.intKind?, hal2, valAsInt?, IntKind.signed, ↓reduceIte, IntKind.bits, hbv, hw]
  · unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb2, hal2', guard_true, hrd, pure, Pure.pure]
    rw [decodeInt_encodeInt .i16 bv]

theorem writeVal_readVal_stack_f64 {tags : TypeEnv} {m : Mem} {ba : UInt64} {bits : BitVec 64}
    (hba : ba.toNat % 8 = 0) :
    ∃ m2,
      Sem.writeVal (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).2
        (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.flt .f64) (.int .u64 bits) = some m2 ∧
      Sem.readVal tags m2 (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 (.flt .f64) = some (.int .u64 bits) ∧
      m2.readBytes (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 0 8 = some (Mem.encodeInt .u64 bits) ∧
      (∃ blk2, m2.blocks (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = some blk2 ∧
        blk2.size = 8 ∧ blk2.perm = .rw) ∧
      m2.nextBlock = m.nextBlock + 1 ∧
      (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 = m.nextBlock ∧
      (∀ x, x ≠ (m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba).1 → m2.blocks x = m.blocks x) := by
  let p := m.alloc 8 8 .rw .stack ba (fun _ => .undef) (by decide) (by decide) hba
  change ∃ m2, Sem.writeVal p.2 p.1 0 (.flt .f64) (.int .u64 bits) = some m2 ∧
    Sem.readVal tags m2 p.1 0 (.flt .f64) = some (.int .u64 bits) ∧
    m2.readBytes p.1 0 8 = some (Mem.encodeInt .u64 bits) ∧
    (∃ blk2, m2.blocks p.1 = some blk2 ∧ blk2.size = 8 ∧ blk2.perm = .rw) ∧
    m2.nextBlock = m.nextBlock + 1 ∧ p.1 = m.nextBlock ∧ (∀ x, x ≠ p.1 → m2.blocks x = m.blocks x)
  have hbid : p.1 = m.nextBlock := rfl
  let blk1 : Block := ⟨8, 8, .rw, .stack, ba, fun _ => .undef, by decide, by decide, hba⟩
  have hb1 : p.2.blocks p.1 = some blk1 := by simp [p, Mem.alloc, blk1]
  have hal8 : Mem.isAligned blk1 0 IntKind.u64.align = true := mem_isAligned_zero blk1
  have hne1 : ∀ x, x ≠ p.1 → p.2.blocks x = m.blocks x := fun x hx => by
    have hf : (x == m.nextBlock) = false := beq_false_of_ne (hbid ▸ hx)
    change (if (x == m.nextBlock) = true then _ else m.blocks x) = m.blocks x; simp [hf]
  have hlen8 : (Mem.encodeInt .u64 bits).length = 8 := encodeInt_length .u64 bits
  have hin : Mem.inBounds blk1 0 (Mem.encodeInt .u64 bits).length = true := by
    rw [hlen8, inBounds_iff]; exact ⟨by decide, by change (0 : Int).toNat + 8 ≤ 8; omega⟩
  obtain ⟨m2, hw⟩ := writeBytes_eq_some hb1 rfl hin
  have hb2 := writeBytes_blocks_eq hb1 hw
  obtain ⟨blk2, hb2', hal8'⟩ := writeBytes_blocks_isAligned_zero hb1 hw (a := IntKind.u64.align) rfl
  have hrd : m2.readBytes p.1 0 8 = some (Mem.encodeInt .u64 bits) := by
    have := readBytes_writeBytes_same hb1 hw; rwa [hlen8] at this
  have hbv : BitVec.ofInt 64 (bits.toNat : Int) = bits := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bits.isLt
  refine ⟨m2, ?_, ?_, hrd, ⟨_, hb2, rfl, rfl⟩, writeBytes_nextBlock_eq hw, hbid,
    fun x hx => (writeBytes_blocks_ne hw hx).trans (hne1 x hx)⟩
  · unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual,
      fltIntKind?, hal8, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, hbv, hw]
  · unfold Sem.readVal
    simp only [CTy.unqual, fltIntKind?, bind, Option.bind, hb2', hal8', guard_true, pure, Pure.pure]
    change (m2.readBytes p.1 0 8 >>= fun bs => Mem.decodeInt .u64 bs >>= fun x => some (Val.int .u64 x)) = some (Val.int .u64 bits)
    rw [hrd]
    change (Mem.decodeInt .u64 (Mem.encodeInt .u64 (bits : BitVec IntKind.u64.bits)) >>= fun x => some (Val.int .u64 x)) = some (Val.int .u64 bits)
    rw [decodeInt_encodeInt .u64 bits]; rfl

theorem pushCallParams_i16_step {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {nm : String} {bv : BitVec 16} {rest : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hp : pushCallParams tags m base idx (({ name := nm, ty := .int .i16 }, .int .i16 bv) :: rest) env blks =
      some (outEnv, outBlks, outM)) :
    ∃ bid m2, bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      Sem.readVal tags m2 bid 0 (.int .i16) = some (.int .i16 bv) ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      pushCallParams tags m2 base (idx + 1) rest ((nm, bid, .int .i16) :: env) (bid :: blks) =
        some (outEnv, outBlks, outM) := by
  unfold pushCallParams at hp
  have hsz : max 1 (sizeofTy tags (.int .i16)) = 2 := by unfold sizeofTy sizeofAux; rfl
  have hal : max 1 (alignofTy tags (.int .i16)) = 2 := by unfold alignofTy alignofAux; rfl
  simp only [hsz, hal, CTy.stripConst] at hp
  split at hp
  · split at hp
    · split at hp
      · next _ _ hba =>
        obtain ⟨m2, hwr, hrd, hnb, hbid, hne⟩ := writeVal_readVal_stack_i16 (tags := tags) (bv := bv) hba
        rw [hwr] at hp
        exact ⟨_, m2, hbid, hnb, hrd, hne, hp⟩
      · cases hp
    · cases hp
  · cases hp

theorem pushCallParams_f64_step {tags : TypeEnv} {m : Mem} {base : Nat → UInt64} {idx : Nat}
    {nm : String} {bits : BitVec 64} {rest : List (Param × Val)} {env : Env} {blks : List BlockId}
    {outEnv : Env} {outBlks : List BlockId} {outM : Mem}
    (hp : pushCallParams tags m base idx (({ name := nm, ty := .flt .f64 }, .int .u64 bits) :: rest) env blks =
      some (outEnv, outBlks, outM)) :
    ∃ bid m2, bid = m.nextBlock ∧ m2.nextBlock = m.nextBlock + 1 ∧
      Sem.readVal tags m2 bid 0 (.flt .f64) = some (.int .u64 bits) ∧
      m2.readBytes bid 0 8 = some (Mem.encodeInt .u64 bits) ∧
      (∃ blk2, m2.blocks bid = some blk2 ∧ blk2.size = 8 ∧ blk2.perm = .rw) ∧
      (∀ x, x ≠ bid → m2.blocks x = m.blocks x) ∧
      pushCallParams tags m2 base (idx + 1) rest ((nm, bid, .flt .f64) :: env) (bid :: blks) =
        some (outEnv, outBlks, outM) := by
  unfold pushCallParams at hp
  have hsz : max 1 (sizeofTy tags (.flt .f64)) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal : max 1 (alignofTy tags (.flt .f64)) = 8 := by unfold alignofTy alignofAux; rfl
  simp only [hsz, hal, CTy.stripConst] at hp
  split at hp
  · split at hp
    · split at hp
      · next _ _ hba =>
        obtain ⟨m2, hwr, hrd, hrb, hblk, hnb, hbid, hne⟩ := writeVal_readVal_stack_f64 (tags := tags) (bits := bits) hba
        rw [hwr] at hp
        exact ⟨_, m2, hbid, hnb, hrd, hrb, hblk, hne, hp⟩
      · cases hp
    · cases hp
  · cases hp

theorem pushCallParams_ptr2_i16_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 : String} {el1 el2 : CTy} {v1 v2 : Val} {bv3 : BitVec 16} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .int .i16 }, .int .i16 bv3)] env blks = some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  have hba2 : (0 : UInt64).toNat % 2 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]; unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.int .i16)) = 2 := by unfold sizeofTy sizeofAux; rfl
  have hal3 : max 1 (alignofTy tags (.int .i16)) = 2 := by unfold alignofTy alignofAux; rfl
  simp only [hsz3, hal3, CTy.stripConst, show (2 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 2 by decide, hba2, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _⟩ := writeVal_readVal_stack_i16 (tags := tags) (m := m2) (bv := bv3) hba2
  rw [hwr3]; exact ⟨_, _, m3, rfl⟩

theorem pushCallParams_ptr2_i32_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 : String} {el1 el2 : CTy} {v1 v2 : Val} {bv3 : BitVec 32} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .int .i32 }, .int .i32 bv3)] env blks = some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  have hba4 : (0 : UInt64).toNat % 4 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]; unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.int .i32)) = 4 := by unfold sizeofTy sizeofAux; rfl
  have hal3 : max 1 (alignofTy tags (.int .i32)) = 4 := by unfold alignofTy alignofAux; rfl
  simp only [hsz3, hal3, CTy.stripConst, show (4 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 4 by decide, hba4, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _⟩ := writeVal_readVal_stack_i32 (tags := tags) (m := m2) (bv := bv3) hba4
  rw [hwr3]; exact ⟨_, _, m3, rfl⟩

theorem pushCallParams_ptr2_f64_exists {tags : TypeEnv} {m : Mem} {idx : Nat}
    {nm1 nm2 nm3 : String} {el1 el2 : CTy} {v1 v2 : Val} {bits : BitVec 64} {env : Env} {blks : List BlockId}
    (hv1 : v1 = .null ∨ ∃ pb po, v1 = .ptr pb po)
    (hv2 : v2 = .null ∨ ∃ pb po, v2 = .ptr pb po) :
    ∃ base e' bs' m', pushCallParams tags m base idx
      [({ name := nm1, ty := .ptr el1 }, v1), ({ name := nm2, ty := .ptr el2 }, v2),
       ({ name := nm3, ty := .flt .f64 }, .int .u64 bits)] env blks = some (e', bs', m') := by
  refine ⟨fun _ => 0, ?_⟩
  have hba8 : (0 : UInt64).toNat % 8 = 0 := by decide
  unfold pushCallParams
  have hsz1 : max 1 (sizeofTy tags (.ptr el1)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal1 : max 1 (alignofTy tags (.ptr el1)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz1, hal1, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m1, hwr1, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m) (el := el1) hba8 hv1
  rw [hwr1]; simp only [Option.bind]; unfold pushCallParams
  have hsz2 : max 1 (sizeofTy tags (.ptr el2)) = 8 := by simp [sizeofTy, sizeofAux]
  have hal2 : max 1 (alignofTy tags (.ptr el2)) = 8 := by simp [alignofTy, alignofAux]
  simp only [hsz2, hal2, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m2, hwr2, _, _, _, _⟩ := writeVal_readVal_stack_ptr (tags := tags) (m := m1) (el := el2) hba8 hv2
  rw [hwr2]; simp only [Option.bind]; unfold pushCallParams
  have hsz3 : max 1 (sizeofTy tags (.flt .f64)) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal3 : max 1 (alignofTy tags (.flt .f64)) = 8 := by unfold alignofTy alignofAux; rfl
  simp only [hsz3, hal3, CTy.stripConst, show (8 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 8 by decide, hba8, ↓reduceDIte]
  obtain ⟨m3, hwr3, _, _, _, _, _, _⟩ := writeVal_readVal_stack_f64 (tags := tags) (m := m2) (bits := bits) hba8
  rw [hwr3]; exact ⟨_, _, m3, rfl⟩

/-! ### Single-Byte Read/Write & Offset Helpers -/

theorem int64_add_nat_toInt {o : Int64} {k sz : Nat} (hlo : 0 ≤ o.toInt) (hhi : o.toInt.toNat + k ≤ sz)
    (hsz : sz < ptrDiffLimit) :
    (Int64.ofInt (o.toInt + (k : Int))).toInt = o.toInt + (k : Int) := by
  have heq : o.toInt + (k : Int) = ((o.toInt.toNat + k : Nat) : Int) := by omega
  rw [heq, int64_ofNat_toInt (by omega)]

theorem evalPtrAdd_byte {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64}
    {blk : Block} {el : CTy} {k : Int}
    (hb : m.blocks b = some blk) (hsz1 : sizeofTy tags el = 1)
    (hlo : 0 ≤ o.toInt + k) (hhi : o.toInt + k ≤ (blk.size : Int)) :
    evalPtrAdd cfg tags m (.ptr b o) el k = some (.ptr b (Int64.ofInt (o.toInt + k))) := by
  unfold evalPtrAdd
  have h1 : (max 1 (sizeofTy tags el) : Int) = 1 := by rw [hsz1]; rfl
  by_cases h0 : (k == 0 && cfg.allowAddZeroAny) = true
  · simp only [h0, ↓reduceIte]
    have hk0 : k = 0 := by simp at h0; exact h0.1
    subst hk0; rw [Int.add_zero, Props.int64_ofInt_toInt]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hb, h1, Int.mul_one, bind, Option.bind, pure, Pure.pure]
    have hgd : (decide (0 ≤ o.toInt + k) && decide (o.toInt + k ≤ (blk.size : Int))) = true := by
      rw [decide_eq_true hlo, decide_eq_true hhi]; rfl
    simp [hgd]

theorem readVal_u8_at {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {blk : Block} {u : UInt8}
    (hb : m.blocks b = some blk) (hlo : 0 ≤ o.toInt) (hhi : o.toInt.toNat + 1 ≤ blk.size)
    (hby : blk.bytes o.toInt.toNat = .byte u) :
    Sem.readVal tags m b o (.int .u8) = some (.int .u8 u.toBitVec) := by
  have hal : Mem.isAligned blk o IntKind.u8.align = true := by
    unfold Mem.isAligned; simp only [IntKind.align, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hlo, by decide⟩, Nat.mod_one _⟩
  have hin : Mem.inBounds blk o 1 = true := inBounds_iff.mpr ⟨hlo, hhi⟩
  have hrb : m.readBytes b o IntKind.u8.bytes = some [.byte u] := by
    change m.readBytes b o 1 = some [.byte u]
    unfold Mem.readBytes
    simp only [hb, hin, guard_true, bind, Option.bind, pure, Pure.pure]
    change some [blk.bytes (o.toInt.toNat + 0)] = some [.byte u]
    rw [Nat.add_zero, hby]
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb, hal, guard_true, hrb, pure, Pure.pure]
  have hdec : Mem.decodeInt .u8 [.byte u] = some u.toBitVec := by
    unfold Mem.decodeInt
    simp only [List.length, IntKind.bytes, beq_self_eq_true, guard_true, bind, Option.bind, pure, Pure.pure,
      IntKind.bits, Mem.decodeInt.go, Nat.shiftLeft_zero, Nat.zero_or]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [hdec]

theorem writeVal_u8_some {m : Mem} {b : BlockId} {o : Int64} {blk : Block} (bv : BitVec 8)
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hlo : 0 ≤ o.toInt) (hhi : o.toInt.toNat + 1 ≤ blk.size) :
    ∃ m' blk',
      Sem.writeVal m b o (.int .u8) (.int .u8 bv) = some m' ∧
      m.writeBytes b o [.byte (UInt8.ofBitVec bv)] = some m' ∧
      m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.perm = .rw ∧ blk'.align = blk.align ∧
      blk'.baseAddr = blk.baseAddr ∧
      (∀ i, blk'.bytes i = if i = o.toInt.toNat then .byte (UInt8.ofBitVec bv) else blk.bytes i) ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) := by
  have hin : Mem.inBounds blk o 1 = true := inBounds_iff.mpr ⟨hlo, hhi⟩
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp (bs := [.byte (UInt8.ofBitVec bv)]) hin
  have hb' := writeBytes_blocks_eq hb hwr
  have hbytes : ∀ i, (if o.toInt.toNat ≤ i ∧ i < o.toInt.toNat + 1 then
      ([MemByte.byte (UInt8.ofBitVec bv)][i - o.toInt.toNat]?).getD .undef else blk.bytes i) =
      if i = o.toInt.toNat then .byte (UInt8.ofBitVec bv) else blk.bytes i := by
    intro i; by_cases hi : i = o.toInt.toNat
    · subst hi; simp
    · have hcond : ¬ (o.toInt.toNat ≤ i ∧ i < o.toInt.toNat + 1) := by omega
      simp only [hi, hcond, ↓reduceIte]
  have hal : Mem.isAligned blk o 1 = true := by
    unfold Mem.isAligned; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hlo, by decide⟩, Nat.mod_one _⟩
  refine ⟨m', _, ?_, hwr, hb', rfl, hp, rfl, rfl, hbytes, writeBytes_nextBlock_eq hwr,
    fun x hx => writeBytes_blocks_ne hwr hx⟩
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, CTy.intKind?,
    show IntKind.u8.align = 1 from rfl, hal, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits]
  have hbv : BitVec.ofInt 8 (bv.toNat : Int) = bv := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bv.isLt
  have henc : Mem.encodeInt .u8 bv = [.byte (UInt8.ofBitVec bv)] := by
    unfold Mem.encodeInt
    change [MemByte.byte (UInt8.ofNat ((bv.toNat >>> (8 * 0)) % 256))] = [MemByte.byte (UInt8.ofBitVec bv)]
    congr 2; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; exact bv.isLt
  rw [hbv, henc]; exact hwr

theorem writeVal_i8_some {m : Mem} {b : BlockId} {o : Int64} {blk : Block} (bv : BitVec 8)
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hlo : 0 ≤ o.toInt) (hhi : o.toInt.toNat + 1 ≤ blk.size) :
    ∃ m' blk',
      Sem.writeVal m b o (.int .i8) (.int .i8 bv) = some m' ∧
      m.writeBytes b o [.byte (UInt8.ofBitVec bv)] = some m' ∧
      m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.perm = .rw ∧ blk'.align = blk.align ∧
      blk'.baseAddr = blk.baseAddr ∧
      (∀ i, blk'.bytes i = if i = o.toInt.toNat then .byte (UInt8.ofBitVec bv) else blk.bytes i) ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) := by
  have hin : Mem.inBounds blk o 1 = true := inBounds_iff.mpr ⟨hlo, hhi⟩
  obtain ⟨m', hwr⟩ := writeBytes_eq_some hb hp (bs := [.byte (UInt8.ofBitVec bv)]) hin
  have hb' := writeBytes_blocks_eq hb hwr
  have hbytes : ∀ i, (if o.toInt.toNat ≤ i ∧ i < o.toInt.toNat + 1 then
      ([MemByte.byte (UInt8.ofBitVec bv)][i - o.toInt.toNat]?).getD .undef else blk.bytes i) =
      if i = o.toInt.toNat then .byte (UInt8.ofBitVec bv) else blk.bytes i := by
    intro i; by_cases hi : i = o.toInt.toNat
    · subst hi; simp
    · have hcond : ¬ (o.toInt.toNat ≤ i ∧ i < o.toInt.toNat + 1) := by omega
      simp only [hi, hcond, ↓reduceIte]
  have hal : Mem.isAligned blk o 1 = true := by
    unfold Mem.isAligned; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hlo, by decide⟩, Nat.mod_one _⟩
  refine ⟨m', _, ?_, hwr, hb', rfl, hp, rfl, rfl, hbytes, writeBytes_nextBlock_eq hwr,
    fun x hx => writeBytes_blocks_ne hwr hx⟩
  unfold Sem.writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, CTy.intKind?,
    show IntKind.i8.align = 1 from rfl, hal, valAsInt?, IntKind.signed, ↓reduceIte, IntKind.bits, BitVec.ofInt_toInt]
  have henc : Mem.encodeInt .i8 bv = [.byte (UInt8.ofBitVec bv)] := by
    unfold Mem.encodeInt
    change [MemByte.byte (UInt8.ofNat ((bv.toNat >>> (8 * 0)) % 256))] = [MemByte.byte (UInt8.ofBitVec bv)]
    congr 2; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; exact bv.isLt
  rw [henc]; exact hwr

theorem writeVal_stack_ptr_update {tags : TypeEnv} {m : Mem} {b : BlockId} {el : CTy} {blk : Block} {v : Val}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw) (hsz : blk.size = 8) (hal : blk.align = 8)
    (hv : v = .null ∨ ∃ pb po, v = .ptr pb po) :
    ∃ m' blk',
      Sem.writeVal m b 0 (.ptr el) v = some m' ∧
      Sem.readVal tags m' b 0 (.ptr el) = some v ∧
      m'.blocks b = some blk' ∧ blk'.size = 8 ∧ blk'.perm = .rw ∧ blk'.align = 8 ∧
      m'.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ b → m'.blocks x = m.blocks x) := by
  have hal8 : Mem.isAligned blk 0 8 = true := mem_isAligned_zero_of_eq hal
  have hin8 : Mem.inBounds blk 0 8 = true := by
    rw [inBounds_iff, hsz]; exact ⟨by decide, by change (0 : Int).toNat + 8 ≤ 8; omega⟩
  rcases hv with rfl | ⟨pb, po, rfl⟩
  · obtain ⟨m', hw⟩ := writeBytes_eq_some hb hp (bs := Mem.encodeNull) (by rwa [encodeNull_length])
    have hb' := writeBytes_blocks_eq hb hw
    obtain ⟨blk', hb'', hal8'⟩ := writeBytes_blocks_isAligned_zero hb hw hal
    have hrd : m'.readBytes b 0 8 = some Mem.encodeNull := by
      have := readBytes_writeBytes_same hb hw; rwa [encodeNull_length] at this
    refine ⟨m', _, ?_, ?_, hb', hsz, hp, hal, writeBytes_nextBlock_eq hw, fun x hx => writeBytes_blocks_ne hw hx⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, hal8, hw]
    · unfold Sem.readVal; simp only [CTy.unqual, bind, Option.bind, hb'', hal8', guard_true, hrd, decodePtr_encodeNull, pure, Pure.pure]
  · obtain ⟨m', hw⟩ := writeBytes_eq_some hb hp (bs := Mem.encodePtr pb po) (by rwa [encodePtr_length])
    have hb' := writeBytes_blocks_eq hb hw
    obtain ⟨blk', hb'', hal8'⟩ := writeBytes_blocks_isAligned_zero hb hw hal
    have hrd : m'.readBytes b 0 8 = some (Mem.encodePtr pb po) := by
      have := readBytes_writeBytes_same hb hw; rwa [encodePtr_length] at this
    refine ⟨m', _, ?_, ?_, hb', hsz, hp, hal, writeBytes_nextBlock_eq hw, fun x hx => writeBytes_blocks_ne hw hx⟩
    · unfold Sem.writeVal; simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, hal8, hw]
    · unfold Sem.readVal; simp only [CTy.unqual, bind, Option.bind, hb'', hal8', guard_true, hrd, decodePtr_encodePtr, pure, Pure.pure]

theorem castVal_ptr_self {m : Mem} {el : CTy} {v : Val}
    (hv : v = .null ∨ ∃ b o, v = .ptr b o) :
    castVal m (.ptr el) v = some v := by
  rcases hv with rfl | ⟨b, o, rfl⟩ <;> simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]

theorem castVal_ptr_null_of_zero {m : Mem} {el : CTy} :
    castVal m (.ptr el) (.int .i32 0) = some .null := by
  simp [castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]

theorem castVal_i8_of_i32 {m : Mem} (bv : BitVec 32) :
    castVal m (.int .i8) (.int .i32 bv) = some (.int .i8 (BitVec.ofInt 8 bv.toInt)) := by
  unfold castVal ofIntCast
  simp [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits]

theorem castVal_u8_self {m : Mem} (bv : BitVec 8) :
    castVal m (.int .u8) (.int .u8 bv) = some (.int .u8 bv) := by
  unfold castVal ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.ofInt_natCast]
  congr 2; apply BitVec.eq_of_toNat_eq; simp

theorem castVal_i16_self {m : Mem} (bv : BitVec 16) :
    castVal m (.int .i16) (.int .i16 bv) = some (.int .i16 bv) := by
  unfold castVal ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  exact congrArg (fun x => some (Val.int .i16 x)) (BitVec.ofInt_toInt (x := bv))

theorem castVal_u16_self {m : Mem} (bv : BitVec 16) :
    castVal m (.int .u16) (.int .u16 bv) = some (.int .u16 bv) := by
  unfold castVal ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.ofInt_natCast]
  congr 2; apply BitVec.eq_of_toNat_eq; simp

theorem decodeInt_u64_rev_eq_be (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ∃ bits : BitVec 64,
      Mem.decodeInt .u64 [.byte b7, .byte b6, .byte b5, .byte b4, .byte b3, .byte b2, .byte b1, .byte b0] = some bits ∧
      [b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun acc u => acc * 256 + u.toNat) 0 = bits.toNat := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  have hdec : Mem.decodeInt .u64 [.byte b7, .byte b6, .byte b5, .byte b4, .byte b3, .byte b2, .byte b1, .byte b0] =
      some (BitVec.ofNat 64
        ((((((((0 ||| (b7.toNat <<< 0)) ||| (b6.toNat <<< 8)) ||| (b5.toNat <<< 16)) |||
          (b4.toNat <<< 24)) ||| (b3.toNat <<< 32)) ||| (b2.toNat <<< 40)) |||
          (b1.toNat <<< 48)) ||| (b0.toNat <<< 56))) := rfl
  refine ⟨_, hdec, ?_⟩
  have hlor : ∀ a c k : Nat, a < 2 ^ k → a ||| (c <<< k) = c * 2 ^ k + a := by
    intro a c k ha
    rw [Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm c (2 ^ k), Nat.testBit_two_pow_mul_add _ ha]
    by_cases hi : k ≤ i
    · have hfa : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))
      simp [hi, hfa]
    · simp [hi]
  have h0' : 0 ||| (b7.toNat <<< 0) = b7.toNat := by simp
  rw [h0',
    hlor _ b6.toNat 8 (by omega),
    hlor _ b5.toNat 16 (by omega),
    hlor _ b4.toNat 24 (by omega),
    hlor _ b3.toNat 32 (by omega),
    hlor _ b2.toNat 40 (by omega),
    hlor _ b1.toNat 48 (by omega),
    hlor _ b0.toNat 56 (by omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [List.foldl]
  omega

theorem encodeInt_u64_rev_be (bits : BitVec 64) :
    let u (i : Nat) : UInt8 := UInt8.ofNat ((bits.toNat >>> (8 * i)) % 256)
    [u 7, u 6, u 5, u 4, u 3, u 2, u 1, u 0].foldl (fun acc x => acc * 256 + x.toNat) 0 = bits.toNat := by
  intro u
  have hlt : bits.toNat < 2 ^ 64 := bits.isLt
  have hu : ∀ i, (u i).toNat = (bits.toNat / 2 ^ (8 * i)) % 256 := fun i => by
    change (UInt8.ofNat ((bits.toNat >>> (8 * i)) % 256)).toNat = _
    rw [Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  simp only [List.foldl, hu]
  omega

theorem encodeInt_u64_get (bits : BitVec 64) (i : Nat) (hi : i < 8) :
    (Mem.encodeInt .u64 bits)[i]'(by rw [encodeInt_length (k := .u64) (v := bits)]; exact hi) =
      .byte (UInt8.ofNat ((bits.toNat >>> (8 * i)) % 256)) := by
  unfold Mem.encodeInt
  simp [List.getElem_map, List.getElem_range]; rfl

/-! ## 4. Shared Output-Buffer Guard Helper (`if (!output || !outend || output > outend || outend - output < k)`) -/

/-- Evaluates `if (!output || !outend || output > outend || outend - output < kExpr) return ((void *)0);`.
On the failure path (any pointer null, `output > outend`, or `outend - output < k`), returns `.null`
directly to the caller frame; on the success path (`output = .ptr b o1`, `outend = .ptr b o2`,
`o1 + k ≤ o2 ≤ blk.size`), continues at `restStmt`! -/
theorem wpt_outbuf_guard {prog : Prog} {ext : ExtHandler}
    {env env0 : Env} {blks blks0 : List BlockId} {m : Mem} {os : OSState}
    {bOut bEnd : BlockId} {output outend : Val} {kExpr : CExpr} {k : Nat}
    {restStmts : List CStmt} {fnBody : CStmt} {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hvOut : output = .null ∨ ∃ b o, output = .ptr b o)
    (hOutBuf : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
        0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int))
    (hluOut : env.lookup "output" = some (bOut, .ptr (.int .i8)))
    (hluEnd : env.lookup "outend" = some (bEnd, .ptr (.int .i8)))
    (hrdOut : Sem.readVal prog.tags m bOut 0 (.ptr (.int .i8)) = some output)
    (hrdEnd : Sem.readVal prog.tags m bEnd 0 (.ptr (.int .i8)) = some outend)
    (hkSmall : k < 2 ^ 31)
    (hEvalK : ∀ fs' ctx' mods',
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 k)) (.int .i32)) fs') ctx' mods') env [] m os
          (.stmts restStmts (.blockEnd env blks (.callFrame env0 blks0 (.ptr (.int .i8)) fnBody fs rctx k0)))) Φ →
      WPTermSep prog strict ext
        (.running (.expr (.eval .rval kExpr fs') ctx' mods') env [] m os
          (.stmts restStmts (.blockEnd env blks (.callFrame env0 blks0 (.ptr (.int .i8)) fnBody fs rctx k0)))) Φ)
    (hFail : (∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + k) →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval .null (.ptr (.int .i8))) fs) rctx []) env0 blks0 ((m.freeStack []).freeStack blks) os k0) Φ)
    (hOk : ∀ b o1 o2 blk, output = .ptr b o1 → outend = .ptr b o2 →
      m.blocks b = some blk → blk.perm = .rw →
      0 ≤ o1.toInt → o1.toInt + k ≤ o2.toInt → o2.toInt ≤ (blk.size : Int) →
      WPTermSep prog strict ext
        (.running (.stmt .nop) env [] m os
          (.stmts restStmts (.blockEnd env blks (.callFrame env0 blks0 (.ptr (.int .i8)) fnBody fs rctx k0)))) Φ) :
    WPTermSep prog strict ext
      (.running (.stmt (.ifStmt
        (.logOr (.logOr (.logOr (.unary .logNot (.var "output")) (.unary .logNot (.var "outend")))
          (.binary .gt (.var "output") (.var "outend")))
          (.binary .lt (.binary .sub (.var "outend") (.var "output")) kExpr))
        (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))) none))
        env [] m os
        (.stmts restStmts (.blockEnd env blks (.callFrame env0 blks0 (.ptr (.int .i8)) fnBody fs rctx k0)))) Φ := by
  have hRetNull : (∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + k) →
      WPTermSep prog strict ext
        (.running (.stmt (.returnStmt (some (.paren (.cast (.ptr .void) (.lit 0 .i32 .none .dec none))))))
          env [] m os
          (.stmts restStmts (.blockEnd env blks (.callFrame env0 blks0 (.ptr (.int .i8)) fnBody fs rctx k0)))) Φ := by
    intro hne
    refine WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_cast (cv := .null) (by simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inl rfl)) (hFail hne)
  -- Enter `if` condition: `(((!output || !outend) || output > outend) || outend - output < kExpr)`
  refine WPTermSep.of_det rfl
    (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval hluOut trivial rfl hrdOut ?_
  rcases hOutBuf with rfl | hOutBuf
  · -- output = .null
    refine wpt_unary (rv := .int .i32 1) (rt := .int .i32) (by simp [evalUnary, isTruthy]) ?_
    refine wpt_logOr_short isTruthy_i32_one ?_
    refine wpt_logOr_short isTruthy_i32_one ?_
    refine wpt_logOr_short isTruthy_i32_one ?_
    refine wpt_branch isTruthy_i32_one ?_
    exact hRetNull (fun _ _ _ h => by cases h)
  · rcases hOutBuf with rfl | ⟨b, o1, o2, blk, rfl, rfl, hb, hperm, ho1lo, ho1hi, ho2lo, ho2hi⟩
    · -- outend = .null (output may be .null or .ptr)
      rcases hvOut with rfl | ⟨b1, o1, rfl⟩
      · refine wpt_unary (rv := .int .i32 1) (rt := .int .i32) (by simp [evalUnary, isTruthy]) ?_
        refine wpt_logOr_short isTruthy_i32_one ?_
        refine wpt_logOr_short isTruthy_i32_one ?_
        refine wpt_logOr_short isTruthy_i32_one ?_
        refine wpt_branch isTruthy_i32_one ?_
        exact hRetNull (fun _ _ _ h => by cases h)
      · refine wpt_unary (rv := .int .i32 0) (rt := .int .i32) (by simp [evalUnary, isTruthy]) ?_
        refine wpt_logOr_rhs isTruthy_i32_zero ?_
        refine WPTermSep.of_exprPure rfl ?_
        refine wpt_var_rval hluEnd trivial rfl hrdEnd ?_
        refine wpt_unary (rv := .int .i32 1) (rt := .int .i32) (by simp [evalUnary, isTruthy]) ?_
        refine wpt_logOr_end isTruthy_i32_one ?_
        refine wpt_logOr_short isTruthy_i32_one ?_
        refine wpt_logOr_short isTruthy_i32_one ?_
        refine wpt_branch isTruthy_i32_one ?_
        exact hRetNull (fun _ _ _ _ h => by cases h)
    · -- Both non-null in same block `b`
      refine wpt_unary (rv := .int .i32 0) (rt := .int .i32) (by simp [evalUnary, isTruthy]) ?_
      refine wpt_logOr_rhs isTruthy_i32_zero ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval hluEnd trivial rfl hrdEnd ?_
      refine wpt_unary (rv := .int .i32 0) (rt := .int .i32) (by simp [evalUnary, isTruthy]) ?_
      refine wpt_logOr_end isTruthy_i32_zero ?_
      refine wpt_logOr_rhs isTruthy_i32_zero ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval hluOut trivial rfl hrdOut ?_
      refine WPTermSep.of_exprPure rfl ?_
      refine wpt_var_rval hluEnd trivial rfl hrdEnd ?_
      have hgt : applyBinary strict prog.tags m .gt (.ptr b o1) (.ptr (.int .i8)) (.ptr b o2) (.ptr (.int .i8)) =
          some (.int .i32 (if o1.toInt > o2.toInt then 1 else 0), .int .i32) := by
        unfold applyBinary evalPtrCmp cmpOrd
        simp only [CTy.isPtr, CTy.unqual, Bool.or_self, beq_self_eq_true, guard_true, hb,
          bind, Option.bind, pure, Pure.pure]
        have hgd : (decide (0 ≤ o1.toInt) && decide (o1.toInt ≤ (blk.size : Int)) &&
            decide (0 ≤ o2.toInt) && decide (o2.toInt ≤ (blk.size : Int))) = true := by
          rw [decide_eq_true ho1lo, decide_eq_true ho1hi, decide_eq_true ho2lo, decide_eq_true ho2hi]; rfl
        rw [hgd]; simp only [guard_true, Option.map_some]
        by_cases h : o1.toInt > o2.toInt <;> simp [h]
      refine wpt_bin hgt ?_
      by_cases hgtC : o1.toInt > o2.toInt
      · refine wpt_logOr_end (by simp [hgtC]; exact isTruthy_i32_one) ?_
        refine wpt_logOr_short isTruthy_i32_one ?_
        refine wpt_branch isTruthy_i32_one ?_
        exact hRetNull (fun b' o1' o2' h1 h2 => by cases h1; cases h2; omega)
      · refine wpt_logOr_end (by simp [hgtC]; exact isTruthy_i32_zero) ?_
        refine wpt_logOr_rhs isTruthy_i32_zero ?_
        refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
        refine wpt_var_rval hluEnd trivial rfl hrdEnd ?_
        refine WPTermSep.of_exprPure rfl ?_
        refine wpt_var_rval hluOut trivial rfl hrdOut ?_
        have hdiffVal : o2.toInt - o1.toInt < 2 ^ 63 := by have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
        have hdiff : applyBinary strict prog.tags m .sub (.ptr b o2) (.ptr (.int .i8)) (.ptr b o1) (.ptr (.int .i8)) =
            some (.int .i64 (BitVec.ofInt 64 (o2.toInt - o1.toInt)), .int .i64) := by
          unfold applyBinary evalPtrDiff
          simp only [CTy.isPtr, CTy.unqual, Bool.and_self, Bool.or_self, Bool.or_false, ↓reduceIte, beq_self_eq_true, guard_true,
            hb, bind, Option.bind]
          have hgd : (decide (0 ≤ o2.toInt) && decide (o2.toInt ≤ (blk.size : Int)) &&
              decide (0 ≤ o1.toInt) && decide (o1.toInt ≤ (blk.size : Int))) = true := by
            rw [decide_eq_true ho2lo, decide_eq_true ho2hi, decide_eq_true ho1lo, decide_eq_true ho1hi]; rfl
          have hsz1 : (max 1 (sizeofTy prog.tags (.int .i8)) : Int) = 1 := by unfold sizeofTy sizeofAux; rfl
          rw [hgd, hsz1]; simp only [guard_true, Int.emod_one, beq_self_eq_true, Int.ediv_one]
          unfold ofIntExact IntKind.inRange
          have hge : -(2 ^ 63 : Int) ≤ o2.toInt - o1.toInt := by omega
          have hle : o2.toInt - o1.toInt ≤ 2 ^ 63 - 1 := by omega
          have hrg : (decide (-(2 ^ 63 : Int) ≤ o2.toInt - o1.toInt) && decide (o2.toInt - o1.toInt ≤ 2 ^ 63 - 1)) = true := by
            rw [decide_eq_true hge, decide_eq_true hle]; rfl
          simp only [IntKind.signed, IntKind.bits, IntKind.minVal, IntKind.maxVal, ↓reduceIte]
          change Option.map (fun x => (x, CTy.int .i64))
            (if (decide (-(2 ^ 63 : Int) ≤ o2.toInt - o1.toInt) && decide (o2.toInt - o1.toInt ≤ 2 ^ 63 - 1)) = true then
              some (Val.int .i64 (BitVec.ofInt 64 (o2.toInt - o1.toInt))) else none) = _
          rw [hrg]; rfl
        refine wpt_bin hdiff ?_
        refine WPTermSep.of_exprPure rfl ?_
        refine hEvalK _ _ _ ?_
        have hlt : applyBinary strict prog.tags m .lt
            (.int .i64 (BitVec.ofInt 64 (o2.toInt - o1.toInt))) (.int .i64)
            (.int .i32 (BitVec.ofInt 32 k)) (.int .i32) =
            some (.int .i32 (if o2.toInt - o1.toInt < k then 1 else 0), .int .i32) := by
          have h1 : applyBinary strict prog.tags m .lt
              (.int .i64 (BitVec.ofInt 64 (o2.toInt - o1.toInt))) (.int .i64)
              (.int .i32 (BitVec.ofInt 32 k)) (.int .i32) =
              evalIntBinary .lt (.int .i64 (BitVec.ofInt 64 (o2.toInt - o1.toInt))) (.int .i32 (BitVec.ofInt 32 k)) := by
            simp only [applyBinary, CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [h1]
          have h2 : evalIntBinary .lt (.int .i64 (BitVec.ofInt 64 (o2.toInt - o1.toInt))) (.int .i32 (BitVec.ofInt 32 k)) =
              some (.int .i32 (if decide ((BitVec.ofInt 64 (BitVec.ofInt 64 (o2.toInt - o1.toInt)).toInt).toInt <
                (BitVec.ofInt 64 (BitVec.ofInt 32 k).toInt).toInt) = true then 1 else 0), .int .i32) := rfl
          rw [h2, BitVec.ofInt_toInt]
          have hdTo : (BitVec.ofInt 64 (o2.toInt - o1.toInt)).toInt = o2.toInt - o1.toInt :=
            BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega)
          have hk32 : (BitVec.ofInt 32 (k : Int)).toInt = (k : Int) :=
            BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
          have hk64 : (BitVec.ofInt 64 (k : Int)).toInt = (k : Int) :=
            BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega)
          rw [hdTo, hk32, hk64]
          by_cases h : o2.toInt - o1.toInt < k <;> simp [h]
        refine wpt_bin hlt ?_
        by_cases hltC : o2.toInt - o1.toInt < k
        · refine wpt_logOr_end (by simp [hltC]; exact isTruthy_i32_one) ?_
          refine wpt_branch isTruthy_i32_one ?_
          exact hRetNull (fun b' o1' o2' h1 h2 => by cases h1; cases h2; omega)
        · refine wpt_logOr_end (by simp [hltC]; exact isTruthy_i32_zero) ?_
          refine wpt_branch isTruthy_i32_zero ?_
          exact hOk b o1 o2 blk rfl rfl hb hperm ho1lo (by omega) ho2hi

/-! ## 5. `AMF_DecodeNumber` -/

theorem decodeNumber_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeNumber_contract.paramTys.length)
    (hpre : AMF_DecodeNumber_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeNumber" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeNumber_contract.retTy rv ∧
        AMF_DecodeNumber_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeNumber" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeNumber" b ∨
          AMF_DecodeNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, rfl⟩ : ∃ a, args = [a] := by
    rcases args with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases hlen
  obtain ⟨bd, od, blkd, rfl, hbd, hind, hbyd⟩ := hpre
  obtain ⟨hodLo, hodHi⟩ := inBounds_iff.mp hind
  obtain ⟨u0, hu0⟩ := hbyd 0 (by decide)
  obtain ⟨u1, hu1⟩ := hbyd 1 (by decide)
  obtain ⟨u2, hu2⟩ := hbyd 2 (by decide)
  obtain ⟨u3, hu3⟩ := hbyd 3 (by decide)
  obtain ⟨u4, hu4⟩ := hbyd 4 (by decide)
  obtain ⟨u5, hu5⟩ := hbyd 5 (by decide)
  obtain ⟨u6, hu6⟩ := hbyd 6 (by decide)
  obtain ⟨u7, hu7⟩ := hbyd 7 (by decide)
  have hco : coerceCallArgs m (amfTU_fn_AMF_DecodeNumber.params.map (·.ty)) false
      [(.ptr bd od, .void)] = some [.ptr bd od] := by
    simp [amfTU_fn_AMF_DecodeNumber, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_empty_bridge hInit hdbg hlg (fun _ h => False.elim h)
    proto_AMF_DecodeNumber ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_DecodeNumber) hd (hInit.2.2.1 ▸ fn_AMF_DecodeNumber) hco
    (pushCallParams_ptr_exists (Or.inr ⟨bd, od, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bData, m2, hbData, hnb2, hrdData, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := .const_ (.int .i8)) (Or.inr ⟨bd, od, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by
    simpa [pushCallParams] using hpush'
  have hszF64 : max 1 (sizeofTy prog.tags (.flt .f64)) = 8 := by unfold sizeofTy sizeofAux; rfl
  have halF64 : max 1 (alignofTy prog.tags (.flt .f64)) = 8 := by unfold alignofTy alignofAux; rfl
  have hszPU8 : max 1 (sizeofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold sizeofTy sizeofAux; rfl
  have halPU8 : max 1 (alignofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold alignofTy alignofAux; rfl
  -- Step into block & allocate 3 locals: `dVal`, `ci`, `co`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
  refine wpt_local_uninit rfl rfl (by rw [hszF64]; decide) (by rw [halF64]; decide) fun baseD bDVal m3 hbaD hallD => ?_
  obtain ⟨hbDVal, hnb3, hblkD3', hne3⟩ := alloc_eq_prop hallD
  have hblkD3 : ∃ blkD, m3.blocks bDVal = some blkD ∧ blkD.size = 8 ∧ blkD.perm = .rw ∧ blkD.align = 8 :=
    ⟨_, hblkD3', hszF64, rfl, halF64⟩
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine wpt_local_uninit rfl rfl (by rw [hszPU8]; decide) (by rw [halPU8]; decide) fun baseCi bCi m4 hbaCi hallCi => ?_
  obtain ⟨hbCi, hnb4, hblkCi4', hne4⟩ := alloc_eq_prop hallCi
  have hblkCi4 : ∃ blkCi, m4.blocks bCi = some blkCi ∧ blkCi.size = 8 ∧ blkCi.perm = .rw ∧ blkCi.align = 8 :=
    ⟨_, hblkCi4', hszPU8, rfl, halPU8⟩
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine wpt_local_uninit rfl rfl (by rw [hszPU8]; decide) (by rw [halPU8]; decide) fun baseCo bCo m5 hbaCo hallCo => ?_
  obtain ⟨hbCo, hnb5, hblkCo5', hne5⟩ := alloc_eq_prop hallCo
  have hblkCo5 : ∃ blkCo, m5.blocks bCo = some blkCo ∧ blkCo.size = 8 ∧ blkCo.perm = .rw ∧ blkCo.align = 8 :=
    ⟨_, hblkCo5', hszPU8, rfl, halPU8⟩
  -- Distinctness of stack & caller blocks
  have hne_Data_D : bData ≠ bDVal := by rw [hbData, hbDVal, hnb2]; exact blk_ne_add_pos _ (by decide)
  have hne_Data_Ci : bData ≠ bCi := by rw [hbData, hbCi, hnb3, hnb2, Nat.add_assoc]; exact blk_ne_add_pos _ (by decide)
  have hne_Data_Co : bData ≠ bCo := by rw [hbData, hbCo, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_ne_add_pos _ (by decide)
  have hne_D_Ci : bDVal ≠ bCi := by rw [hbDVal, hbCi, hnb3]; exact blk_ne_add_pos _ (by decide)
  have hne_D_Co : bDVal ≠ bCo := by rw [hbDVal, hbCo, hnb4, hnb3, Nat.add_assoc]; exact blk_ne_add_pos _ (by decide)
  have hne_Ci_Co : bCi ≠ bCo := by rw [hbCi, hbCo, hnb4]; exact blk_ne_add_pos _ (by decide)
  have hbd_lt : bd < m.nextBlock := C99.Proof.lt_nextBlock_of_some hbd
  have hbd_ne : bd ≠ bData ∧ bd ≠ bDVal ∧ bd ≠ bCi ∧ bd ≠ bCo :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hbd_lt,
     by rw [hbDVal, hnb2]; exact blk_lt_ne_add hbd_lt 1,
     by rw [hbCi, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hbd_lt 2,
     by rw [hbCo, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hbd_lt 3⟩
  -- Statement 4: `ci = (unsigned char *)data;`
  obtain ⟨blkCi, hblkCi, hszCi, hpCi, halCi⟩ := hblkCi4
  have hblkCi5 : m5.blocks bCi = some blkCi := (hne5 bCi hne_Ci_Co).trans hblkCi
  obtain ⟨m6, blkCi6, hwrCi, hrdCi6, _, _, _, _, hnb6, hne6⟩ :=
    writeVal_stack_ptr_update (tags := prog.tags) (el := .int .u8) hblkCi5 hpCi hszCi halCi (Or.inr ⟨bd, od, rfl⟩)
  have hrdData5 : Sem.readVal prog.tags m5 bData 0 (.ptr (.const_ (.int .i8))) = some (.ptr bd od) := by
    rw [readVal_of_block_eq' (hne5 _ hne_Data_Co), readVal_of_block_eq' (hne4 _ hne_Data_Ci),
      readVal_of_block_eq' (hne3 _ hne_Data_D)]; exact hrdData
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_lval rfl ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_var_rval rfl trivial rfl hrdData5 ?_
  refine wpt_cast (castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)) ?_
  refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)) hwrCi ?_
  refine wpt_discard ?_
  -- Statement 5: `co = (unsigned char *)&dVal;`
  obtain ⟨blkCo, hblkCo, hszCo, hpCo, halCo⟩ := hblkCo5
  have hblkCo6 : m6.blocks bCo = some blkCo := (hne6 bCo hne_Ci_Co.symm).trans hblkCo
  obtain ⟨m7, blkCo7, hwrCo, hrdCo7, _, _, _, _, hnb7, hne7⟩ :=
    writeVal_stack_ptr_update (tags := prog.tags) (el := .int .u8) hblkCo6 hpCo hszCo halCo (Or.inr ⟨bDVal, 0, rfl⟩)
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_var_lval rfl ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
  refine wpt_var_lval rfl ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine wpt_cast (castVal_ptr_self (Or.inr ⟨bDVal, 0, rfl⟩)) ?_
  refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨bDVal, 0, rfl⟩)) hwrCo ?_
  refine wpt_discard ?_
  -- Helper for one byte-copy statement `co[dst] = ci[src];`
  have hszU8 : sizeofTy prog.tags (.int .u8) = 1 := by unfold sizeofTy sizeofAux; rfl
  have hstepCopy : ∀ {Φ : Val → Mem → OSState → Prop} {mA : Mem} {blkDA : Block} (dst src : Nat) {u : UInt8} {rest : List CStmt}
      (hdst : dst < 8) (hsrc : src < 8)
      (hCiA : Sem.readVal prog.tags mA bCi 0 (.ptr (.int .u8)) = some (.ptr bd od))
      (hCoA : Sem.readVal prog.tags mA bCo 0 (.ptr (.int .u8)) = some (.ptr bDVal 0))
      (hbdA : mA.blocks bd = some blkd)
      (hDA : mA.blocks bDVal = some blkDA) (hszDA : blkDA.size = 8) (hpDA : blkDA.perm = .rw) (halDA : blkDA.align = 8)
      (huSrc : blkd.bytes (od.toInt.toNat + src) = .byte u),
      (∀ mB blkDB,
        mB.blocks bDVal = some blkDB → blkDB.size = 8 → blkDB.perm = .rw → blkDB.align = 8 →
        (∀ i, blkDB.bytes i = if i = dst then .byte u else blkDA.bytes i) →
        mB.nextBlock = mA.nextBlock → (∀ x, x ≠ bDVal → mB.blocks x = mA.blocks x) →
        WPTermSep prog strict emptyExt
          (.running (.stmt .nop) (("co", bCo, .ptr (.int .u8)) :: ("ci", bCi, .ptr (.int .u8)) ::
            ("dVal", bDVal, .flt .f64) :: ("data", bData, .ptr (.const_ (.int .i8))) ::
            (prog.fnStatics "AMF_DecodeNumber" ++ prog.globalEnv))
            [bCo, bCi, bDVal] mB os
            (.stmts rest (.blockEnd (("data", bData, .ptr (.const_ (.int .i8))) ::
              (prog.fnStatics "AMF_DecodeNumber" ++ prog.globalEnv)) [bData]
              (.callFrame env [] (.flt .f64) amfTU_fn_AMF_DecodeNumber.body [] .returnVal (.stop (.flt .f64)))))) Φ) →
      WPTermSep prog strict emptyExt
        (.running (.stmt .nop) (("co", bCo, .ptr (.int .u8)) :: ("ci", bCi, .ptr (.int .u8)) ::
          ("dVal", bDVal, .flt .f64) :: ("data", bData, .ptr (.const_ (.int .i8))) ::
          (prog.fnStatics "AMF_DecodeNumber" ++ prog.globalEnv))
          [bCo, bCi, bDVal] mA os
          (.stmts (.expr (.assign .eq (.index (.var "co") (.lit dst .i32 .none .dec none))
            (.index (.var "ci") (.lit src .i32 .none .dec none))) :: rest)
            (.blockEnd (("data", bData, .ptr (.const_ (.int .i8))) ::
              (prog.fnStatics "AMF_DecodeNumber" ++ prog.globalEnv)) [bData]
              (.callFrame env [] (.flt .f64) amfTU_fn_AMF_DecodeNumber.body [] .returnVal (.stop (.flt .f64)))))) Φ := by
    intro Φ mA blkDA dst src u rest hdst hsrc hCiA hCoA hbdA hDA hszDA hpDA halDA huSrc hk
    have hdst32 : (BitVec.ofInt 32 (dst : Int)).toInt = (dst : Int) :=
      BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
    have hsrc32 : (BitVec.ofInt 32 (src : Int)).toInt = (src : Int) :=
      BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
    have hdst64 : (Int64.ofInt ((0 : Int64).toInt + (dst : Int))).toInt = (dst : Int) := by
      rw [Int64.toInt_zero, Int.zero_add]; exact int64_ofNat_toInt (by unfold ptrDiffLimit; omega)
    have hsrc64 : (Int64.ofInt (od.toInt + (src : Int))).toInt = od.toInt + (src : Int) :=
      int64_add_nat_toInt hodLo (by omega) blkd.sizeLt
    have haddDst : evalPtrAdd strict prog.tags mA (.ptr bDVal 0) (.int .u8) (BitVec.ofInt 32 dst).toInt =
        some (.ptr bDVal (Int64.ofInt ((0 : Int64).toInt + (dst : Int)))) := by
      rw [hdst32]; exact evalPtrAdd_byte hDA hszU8 (by simp) (by simp [hszDA]; omega)
    have haddSrc : evalPtrAdd strict prog.tags mA (.ptr bd od) (.int .u8) (BitVec.ofInt 32 src).toInt =
        some (.ptr bd (Int64.ofInt (od.toInt + (src : Int)))) := by
      rw [hsrc32]; exact evalPtrAdd_byte hbdA hszU8 (by omega) (by omega)
    have hrdSrc : Sem.readVal prog.tags mA bd (Int64.ofInt (od.toInt + (src : Int))) (.int .u8) =
        some (.int .u8 u.toBitVec) := by
      refine readVal_u8_at hbdA (by rw [hsrc64]; omega) (by rw [hsrc64]; omega) ?_
      have : (Int64.ofInt (od.toInt + (src : Int))).toInt.toNat = od.toInt.toNat + src := by rw [hsrc64]; omega
      rw [this]; exact huSrc
    obtain ⟨mB, blkDB, hwrB, _, hDB, hszDB, hpDB, halDB, _, hbyB, hnbB, hneB⟩ :=
      writeVal_u8_some u.toBitVec hDA hpDA (by rw [hdst64]; omega) (by rw [hdst64, hszDA]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hCoA ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl haddDst ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hCiA ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_rval rfl haddSrc trivial rfl hrdSrc ?_
    refine wpt_assign_scalar rfl (castVal_u8_self _) hwrB ?_
    refine wpt_discard ?_
    refine hk mB blkDB hDB (hszDB.trans hszDA) hpDB (halDB.trans halDA) (fun i => ?_) hnbB hneB
    have htn : (Int64.ofInt ((0 : Int64).toInt + (dst : Int))).toInt.toNat = dst := by rw [hdst64]; omega
    rw [hbyB i, htn]
  -- Execute all 8 byte copies!
  have hCi7 : Sem.readVal prog.tags m7 bCi 0 (.ptr (.int .u8)) = some (.ptr bd od) := by
    rw [readVal_of_block_eq' (hne7 bCi hne_Ci_Co)]; exact hrdCi6
  have hbd7 : m7.blocks bd = some blkd :=
    (hne7 bd hbd_ne.2.2.2).trans ((hne6 bd hbd_ne.2.2.1).trans ((hne5 bd hbd_ne.2.2.2).trans
      ((hne4 bd hbd_ne.2.2.1).trans ((hne3 bd hbd_ne.2.1).trans ((hne2 bd hbd_ne.1).trans hbd)))))
  obtain ⟨blkD3, hD3, hszD3, hpD3, halD3⟩ := hblkD3
  have hD7 : m7.blocks bDVal = some blkD3 :=
    (hne7 bDVal hne_D_Co).trans ((hne6 bDVal hne_D_Ci).trans ((hne5 bDVal hne_D_Co).trans
      ((hne4 bDVal hne_D_Ci).trans hD3)))
  refine hstepCopy 0 7 (by decide) (by decide) hCi7 hrdCo7 hbd7 hD7 hszD3 hpD3 halD3 hu7
    fun m8 blkD8 hD8 hszD8 hpD8 halD8 hby8 hnb8 hne8 => ?_
  refine hstepCopy 1 6 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne8 _ hbd_ne.2.1).trans hbd7) hD8 hszD8 hpD8 halD8 hu6
    fun m9 blkD9 hD9 hszD9 hpD9 halD9 hby9 hnb9 hne9 => ?_
  refine hstepCopy 2 5 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne9 _ hne_D_Ci.symm), readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne9 _ hne_D_Co.symm), readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne9 _ hbd_ne.2.1).trans ((hne8 _ hbd_ne.2.1).trans hbd7)) hD9 hszD9 hpD9 halD9 hu5
    fun m10 blkD10 hD10 hszD10 hpD10 halD10 hby10 hnb10 hne10 => ?_
  refine hstepCopy 3 4 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne10 _ hne_D_Ci.symm), readVal_of_block_eq' (hne9 _ hne_D_Ci.symm), readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne10 _ hne_D_Co.symm), readVal_of_block_eq' (hne9 _ hne_D_Co.symm), readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne10 _ hbd_ne.2.1).trans ((hne9 _ hbd_ne.2.1).trans ((hne8 _ hbd_ne.2.1).trans hbd7))) hD10 hszD10 hpD10 halD10 hu4
    fun m11 blkD11 hD11 hszD11 hpD11 halD11 hby11 hnb11 hne11 => ?_
  refine hstepCopy 4 3 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne11 _ hne_D_Ci.symm), readVal_of_block_eq' (hne10 _ hne_D_Ci.symm), readVal_of_block_eq' (hne9 _ hne_D_Ci.symm), readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne11 _ hne_D_Co.symm), readVal_of_block_eq' (hne10 _ hne_D_Co.symm), readVal_of_block_eq' (hne9 _ hne_D_Co.symm), readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne11 _ hbd_ne.2.1).trans ((hne10 _ hbd_ne.2.1).trans ((hne9 _ hbd_ne.2.1).trans ((hne8 _ hbd_ne.2.1).trans hbd7)))) hD11 hszD11 hpD11 halD11 hu3
    fun m12 blkD12 hD12 hszD12 hpD12 halD12 hby12 hnb12 hne12 => ?_
  refine hstepCopy 5 2 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne12 _ hne_D_Ci.symm), readVal_of_block_eq' (hne11 _ hne_D_Ci.symm), readVal_of_block_eq' (hne10 _ hne_D_Ci.symm), readVal_of_block_eq' (hne9 _ hne_D_Ci.symm), readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne12 _ hne_D_Co.symm), readVal_of_block_eq' (hne11 _ hne_D_Co.symm), readVal_of_block_eq' (hne10 _ hne_D_Co.symm), readVal_of_block_eq' (hne9 _ hne_D_Co.symm), readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne12 _ hbd_ne.2.1).trans ((hne11 _ hbd_ne.2.1).trans ((hne10 _ hbd_ne.2.1).trans ((hne9 _ hbd_ne.2.1).trans ((hne8 _ hbd_ne.2.1).trans hbd7))))) hD12 hszD12 hpD12 halD12 hu2
    fun m13 blkD13 hD13 hszD13 hpD13 halD13 hby13 hnb13 hne13 => ?_
  refine hstepCopy 6 1 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne13 _ hne_D_Ci.symm), readVal_of_block_eq' (hne12 _ hne_D_Ci.symm), readVal_of_block_eq' (hne11 _ hne_D_Ci.symm), readVal_of_block_eq' (hne10 _ hne_D_Ci.symm), readVal_of_block_eq' (hne9 _ hne_D_Ci.symm), readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne13 _ hne_D_Co.symm), readVal_of_block_eq' (hne12 _ hne_D_Co.symm), readVal_of_block_eq' (hne11 _ hne_D_Co.symm), readVal_of_block_eq' (hne10 _ hne_D_Co.symm), readVal_of_block_eq' (hne9 _ hne_D_Co.symm), readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne13 _ hbd_ne.2.1).trans ((hne12 _ hbd_ne.2.1).trans ((hne11 _ hbd_ne.2.1).trans ((hne10 _ hbd_ne.2.1).trans ((hne9 _ hbd_ne.2.1).trans ((hne8 _ hbd_ne.2.1).trans hbd7)))))) hD13 hszD13 hpD13 halD13 hu1
    fun m14 blkD14 hD14 hszD14 hpD14 halD14 hby14 hnb14 hne14 => ?_
  refine hstepCopy 7 0 (by decide) (by decide)
    (by rw [readVal_of_block_eq' (hne14 _ hne_D_Ci.symm), readVal_of_block_eq' (hne13 _ hne_D_Ci.symm), readVal_of_block_eq' (hne12 _ hne_D_Ci.symm), readVal_of_block_eq' (hne11 _ hne_D_Ci.symm), readVal_of_block_eq' (hne10 _ hne_D_Ci.symm), readVal_of_block_eq' (hne9 _ hne_D_Ci.symm), readVal_of_block_eq' (hne8 _ hne_D_Ci.symm)]; exact hCi7)
    (by rw [readVal_of_block_eq' (hne14 _ hne_D_Co.symm), readVal_of_block_eq' (hne13 _ hne_D_Co.symm), readVal_of_block_eq' (hne12 _ hne_D_Co.symm), readVal_of_block_eq' (hne11 _ hne_D_Co.symm), readVal_of_block_eq' (hne10 _ hne_D_Co.symm), readVal_of_block_eq' (hne9 _ hne_D_Co.symm), readVal_of_block_eq' (hne8 _ hne_D_Co.symm)]; exact hrdCo7)
    ((hne14 _ hbd_ne.2.1).trans ((hne13 _ hbd_ne.2.1).trans ((hne12 _ hbd_ne.2.1).trans ((hne11 _ hbd_ne.2.1).trans ((hne10 _ hbd_ne.2.1).trans ((hne9 _ hbd_ne.2.1).trans ((hne8 _ hbd_ne.2.1).trans hbd7))))))) hD14 hszD14 hpD14 halD14 hu0
    fun m15 blkD15 hD15 hszD15 hpD15 halD15 hby15 hnb15 hne15 => ?_
  -- Return `dVal`
  obtain ⟨bits, hdecBits, hfoldBits⟩ := decodeInt_u64_rev_eq_be u0 u1 u2 u3 u4 u5 u6 u7
  have hrdDVal : Sem.readVal prog.tags m15 bDVal 0 (.flt .f64) = some (.int .u64 bits) := by
    have hal8 : Mem.isAligned blkD15 0 IntKind.u64.align = true := mem_isAligned_zero_of_eq halD15
    have hin8 : Mem.inBounds blkD15 0 8 = true := by rw [inBounds_iff, hszD15]; exact ⟨by decide, by decide⟩
    have hrb : m15.readBytes bDVal 0 8 = some [.byte u7, .byte u6, .byte u5, .byte u4, .byte u3, .byte u2, .byte u1, .byte u0] := by
      unfold Mem.readBytes
      simp only [hD15, hin8, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
      change [blkD15.bytes 0, blkD15.bytes 1, blkD15.bytes 2, blkD15.bytes 3,
              blkD15.bytes 4, blkD15.bytes 5, blkD15.bytes 6, blkD15.bytes 7] = _
      simp [hby15, hby14, hby13, hby12, hby11, hby10, hby9, hby8]
    unfold Sem.readVal
    simp only [CTy.unqual, fltIntKind?, bind, Option.bind, hD15, hal8, guard_true, pure, Pure.pure]
    change (m15.readBytes bDVal 0 8 >>= fun bs => Mem.decodeInt .u64 bs >>= fun x => some (Val.int .u64 x)) = some (Val.int .u64 bits)
    rw [hrb]
    change (Mem.decodeInt .u64 [.byte u7, .byte u6, .byte u5, .byte u4, .byte u3, .byte u2, .byte u1, .byte u0] >>= fun x => some (Val.int .u64 x)) = some (Val.int .u64 bits)
    rw [hdecBits]; rfl
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
  refine wpt_var_rval (by rfl) trivial rfl hrdDVal ?_
  refine wpt_return_callFrame rfl rfl rfl (castVal_f64_u64 bits) ?_
  refine wpt_return_stop rfl (castVal_f64_u64 bits) ⟨⟨?_, fun b hb _ => ?_⟩, trivial, ?_⟩
  · simp only [Props.freeStack_nextBlock, hnb15, hnb14, hnb13, hnb12, hnb11, hnb10, hnb9, hnb8, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]
    exact blk_le_add_nat _ _
  · have hlt : b < m.nextBlock := by
      cases hmb : m.blocks b with | none => rw [hmb] at hb; cases hb | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
    have hneAll : b ≠ bData ∧ b ≠ bDVal ∧ b ≠ bCi ∧ b ≠ bCo :=
      ⟨by rw [hbData]; exact Nat.ne_of_lt hlt,
       by rw [hbDVal, hnb2]; exact blk_lt_ne_add hlt 1,
       by rw [hbCi, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2,
       by rw [hbCo, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hlt 3⟩
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneAll.1]),
      freeStack_blocks_of_not_mem (by simp [hneAll.2.1, hneAll.2.2.1, hneAll.2.2.2]),
      hne15 _ hneAll.2.1, hne14 _ hneAll.2.1, hne13 _ hneAll.2.1, hne12 _ hneAll.2.1,
      hne11 _ hneAll.2.1, hne10 _ hneAll.2.1, hne9 _ hneAll.2.1, hne8 _ hneAll.2.1,
      hne7 _ hneAll.2.2.2, hne6 _ hneAll.2.2.1, hne5 _ hneAll.2.2.2, hne4 _ hneAll.2.2.1,
      hne3 _ hneAll.2.1, hne2 _ hneAll.1]
  · have hbeq : (((m15.freeStack [bCo, bCi, bDVal]).freeStack [bData]).freeStack []).blocks bd = m.blocks bd := by
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hbd_ne.1]),
        freeStack_blocks_of_not_mem (by simp [hbd_ne.2.1, hbd_ne.2.2.1, hbd_ne.2.2.2]),
        hne15 _ hbd_ne.2.1, hne14 _ hbd_ne.2.1, hne13 _ hbd_ne.2.1, hne12 _ hbd_ne.2.1,
        hne11 _ hbd_ne.2.1, hne10 _ hbd_ne.2.1, hne9 _ hbd_ne.2.1, hne8 _ hbd_ne.2.1,
        hne7 _ hbd_ne.2.2.2, hne6 _ hbd_ne.2.2.1, hne5 _ hbd_ne.2.2.2, hne4 _ hbd_ne.2.2.1,
        hne3 _ hbd_ne.2.1, hne2 _ hbd_ne.1]
    refine ⟨bits, rfl, bd, od, [u0, u1, u2, u3, u4, u5, u6, u7], rfl, ?_, rfl, hfoldBits⟩
    rw [readBytes_of_block_eq hbeq]
    unfold Mem.readBytes
    simp only [hbd, hind, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    change [blkd.bytes (od.toInt.toNat + 0), blkd.bytes (od.toInt.toNat + 1),
            blkd.bytes (od.toInt.toNat + 2), blkd.bytes (od.toInt.toNat + 3),
            blkd.bytes (od.toInt.toNat + 4), blkd.bytes (od.toInt.toNat + 5),
            blkd.bytes (od.toInt.toNat + 6), blkd.bytes (od.toInt.toNat + 7)] = _
    simp only [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]; rfl

/-! ## 6. Bit-Extraction & Big-Endian Byte Write Helpers for `AMF_EncodeInt16/24/32` -/

theorem applyBinary_bitAnd255_i16 (nVal : BitVec 16) :
    applyBinary strict tags m .bitAnd (.int .i16 nVal) (CTy.int .i16).decay (ofIntCast .i32 255) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 nVal.toInt &&& 255#32), .int .i32) := by
  simp only [applyBinary, evalIntBinary, ofIntCast, CTy.decay, CTy.isPtr, CTy.unqual,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, valAsInt?, IntKind.usualArith, IntKind.promote,
    IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  rfl

theorem applyBinary_bitAnd255_i32 (nVal : BitVec 32) :
    applyBinary strict tags m .bitAnd (.int .i32 nVal) (CTy.int .i32).decay (ofIntCast .i32 255) (.int .i32) =
      some (.int .i32 (nVal &&& 255#32), .int .i32) := by
  simp only [applyBinary, evalIntBinary, ofIntCast, CTy.decay, CTy.isPtr, CTy.unqual,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, valAsInt?, IntKind.usualArith, IntKind.promote,
    IntKind.rank, IntKind.signed, IntKind.bits, bind, Option.bind, pure, Pure.pure]
  change some (Val.int .i32 (BitVec.ofInt 32 nVal.toInt &&& BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt), CTy.int .i32) = _
  rw [BitVec.ofInt_toInt, show BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt = 255#32 by decide]

theorem applyBinary_shr_i16 (nVal : BitVec 16) (sh : Nat) (hsh : sh < 32) :
    applyBinary strict tags m .shr (.int .i16 nVal) (CTy.int .i16).decay (ofIntCast .i32 sh) (.int .i32) =
      some (.int .i32 ((BitVec.ofInt 32 nVal.toInt).sshiftRight sh), .int .i32) := by
  have hshTo : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) :=
    BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
  have h1 : applyBinary strict tags m .shr (.int .i16 nVal) (CTy.int .i16).decay (ofIntCast .i32 sh) (.int .i32) =
      evalIntBinary .shr (.int .i16 nVal) (.int .i32 (BitVec.ofInt 32 sh)) := by
    unfold applyBinary; simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [h1]; unfold evalIntBinary
  simp only [valAsInt?, show IntKind.i16.promote = .i32 from rfl, IntKind.signed, IntKind.bits, hshTo,
    bind, Option.bind, pure, Pure.pure, ↓reduceIte]
  have hgd : (decide ((0 : Int) ≤ (sh : Int)) && decide ((sh : Int) < (32 : Nat))) = true := by
    rw [decide_eq_true (Int.natCast_nonneg sh), decide_eq_true (by omega)]; rfl
  change (guard ((decide ((0 : Int) ≤ (sh : Int)) && decide ((sh : Int) < (32 : Nat))) = true) >>= fun _ =>
    some (Val.int .i32 ((BitVec.ofInt 32 nVal.toInt).sshiftRight (sh : Int).toNat), CTy.int .i32)) = _
  rw [hgd]; simp only [guard_true, bind, Option.bind, Int.toNat_natCast]

theorem applyBinary_shr_i32 (nVal : BitVec 32) (sh : Nat) (hsh : sh < 32) :
    applyBinary strict tags m .shr (.int .i32 nVal) (CTy.int .i32).decay (ofIntCast .i32 sh) (.int .i32) =
      some (.int .i32 (nVal.sshiftRight sh), .int .i32) := by
  have hshTo : (BitVec.ofInt 32 (sh : Int)).toInt = (sh : Int) :=
    BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
  have h1 : applyBinary strict tags m .shr (.int .i32 nVal) (CTy.int .i32).decay (ofIntCast .i32 sh) (.int .i32) =
      evalIntBinary .shr (.int .i32 nVal) (.int .i32 (BitVec.ofInt 32 sh)) := by
    unfold applyBinary; simp only [CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [h1]; unfold evalIntBinary
  simp only [valAsInt?, show IntKind.i32.promote = .i32 from rfl, IntKind.signed, IntKind.bits, hshTo,
    bind, Option.bind, pure, Pure.pure, ↓reduceIte]
  have hgd : (decide ((0 : Int) ≤ (sh : Int)) && decide ((sh : Int) < (32 : Nat))) = true := by
    rw [decide_eq_true (Int.natCast_nonneg sh), decide_eq_true (by omega)]; rfl
  change (guard ((decide ((0 : Int) ≤ (sh : Int)) && decide ((sh : Int) < (32 : Nat))) = true) >>= fun _ =>
    some (Val.int .i32 ((BitVec.ofInt 32 nVal.toInt).sshiftRight (sh : Int).toNat), CTy.int .i32)) = _
  rw [hgd]; simp only [guard_true, bind, Option.bind, Int.toNat_natCast, BitVec.ofInt_toInt]

private theorem bv8_ofInt_toInt_eq_truncate (x : BitVec 32) :
    BitVec.ofInt 8 x.toInt = x.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  split
  · change ((x.toNat : Int) % 256).toNat = x.toNat % 256; omega
  · have hlt := x.isLt
    change (((x.toNat : Int) - 4294967296) % 256).toNat = x.toNat % 256; omega

private theorem bv32_and255_truncate8 (x : BitVec 32) :
    (x &&& 255#32).truncate 8 = x.truncate 8 := by
  have hmask : ∀ j < 8, (255#32 : BitVec 32).getLsbD j = true := fun j hj =>
    List.all_eq_true.mp (by decide : (List.range 8).all (fun k => (255#32 : BitVec 32).getLsbD k) = true)
      j (List.mem_range.mpr hj)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_and, hmask i hi, Bool.and_true]

private theorem bv32_ofInt_i16_toInt (n : BitVec 16) :
    (BitVec.ofInt 32 n.toInt).toInt = n.toInt := by
  have hlt := n.isLt
  have h1 : -(2 ^ 15 : Int) ≤ n.toInt := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h2 : n.toInt < 2 ^ 15 := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  exact BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)

theorem bv8_ofInt_i16_lo (n : BitVec 16) :
    (UInt8.ofBitVec (BitVec.ofInt 8 (BitVec.ofInt 32 n.toInt &&& 255#32).toInt)).toNat = n.toNat % 256 := by
  rw [bv8_ofInt_toInt_eq_truncate, bv32_and255_truncate8]
  simp only [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
  have hlt := n.isLt
  split
  · change ((n.toNat : Int) % 4294967296).toNat % 256 = n.toNat % 256; omega
  · change (((n.toNat : Int) - 65536) % 4294967296).toNat % 256 = n.toNat % 256; omega

theorem bv8_ofInt_i16_hi (n : BitVec 16) :
    (UInt8.ofBitVec (BitVec.ofInt 8 ((BitVec.ofInt 32 n.toInt).sshiftRight 8).toInt)).toNat = n.toNat / 256 := by
  have hlt := n.isLt
  rw [UInt8.toNat_ofBitVec, BitVec.toNat_ofInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    bv32_ofInt_i16_toInt, BitVec.toInt_eq_toNat_cond]
  split
  · change (((n.toNat : Int) / 256) % 256).toNat = n.toNat / 256; omega
  · change ((((n.toNat : Int) - 65536) / 256) % 256).toNat = n.toNat / 256; omega

theorem bv8_ofInt_i32_b0 (n : BitVec 32) :
    (UInt8.ofBitVec (BitVec.ofInt 8 (n &&& 255#32).toInt)).toNat = n.toNat % 256 := by
  rw [bv8_ofInt_toInt_eq_truncate, bv32_and255_truncate8]
  simp [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth]

theorem bv8_ofInt_i32_b1 (n : BitVec 32) :
    (UInt8.ofBitVec (BitVec.ofInt 8 (n.sshiftRight 8).toInt)).toNat = (n.toNat / 256) % 256 := by
  have hlt := n.isLt
  rw [UInt8.toNat_ofBitVec, BitVec.toNat_ofInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    BitVec.toInt_eq_toNat_cond]
  split
  · change (((n.toNat : Int) / 256) % 256).toNat = (n.toNat / 256) % 256; omega
  · change ((((n.toNat : Int) - 4294967296) / 256) % 256).toNat = (n.toNat / 256) % 256; omega

theorem bv8_ofInt_i32_b2 (n : BitVec 32) :
    (UInt8.ofBitVec (BitVec.ofInt 8 (n.sshiftRight 16).toInt)).toNat = (n.toNat / 65536) % 256 := by
  have hlt := n.isLt
  rw [UInt8.toNat_ofBitVec, BitVec.toNat_ofInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    BitVec.toInt_eq_toNat_cond]
  split
  · change (((n.toNat : Int) / 65536) % 256).toNat = (n.toNat / 65536) % 256; omega
  · change ((((n.toNat : Int) - 4294967296) / 65536) % 256).toNat = (n.toNat / 65536) % 256; omega

theorem bv8_ofInt_i32_b3 (n : BitVec 32) :
    (UInt8.ofBitVec (BitVec.ofInt 8 (n.sshiftRight 24).toInt)).toNat = n.toNat / 16777216 := by
  have hlt := n.isLt
  rw [UInt8.toNat_ofBitVec, BitVec.toNat_ofInt, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    BitVec.toInt_eq_toNat_cond]
  split
  · change (((n.toNat : Int) / 16777216) % 256).toNat = n.toNat / 16777216; omega
  · change ((((n.toNat : Int) - 4294967296) / 16777216) % 256).toNat = n.toNat / 16777216; omega

/-! ## 7. `AMF_EncodeInt16` (Continuation-Polymorphic + Linked) -/

theorem wpt_call_EncodeInt16 {prog : Prog} {ext : ExtHandler}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {output outend : Val} {nVal : BitVec 16} {argVals : List (Val × CTy)}
    {Φ : Val → Mem → OSState → Prop}
    (hfn : prog.fns "AMF_EncodeInt16" = some amfTU_fn_AMF_EncodeInt16)
    (hd : stepDet prog strict s = some (.callFn "AMF_EncodeInt16" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_EncodeInt16 argVals =
      some [output, outend, .int .i16 nVal])
    (hvOut : output = .null ∨ ∃ b o, output = .ptr b o)
    (hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o)
    (hOutBuf : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
        0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int))
    (hkFail : (∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + 2) →
      ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
        WPTermSep prog strict ext (.running (.expr (.ret (.rval .null (.ptr (.int .i8))) fs) rctx []) env0 blks0 m' os k0) Φ)
    (hkOk : ∀ b o1 o2 blk m' blk',
      output = .ptr b o1 → outend = .ptr b o2 → m.blocks b = some blk → blk.perm = .rw →
      0 ≤ o1.toInt → o1.toInt + 2 ≤ o2.toInt → o2.toInt ≤ (blk.size : Int) →
      m.nextBlock ≤ m'.nextBlock →
      m'.blocks b = some blk' → blk'.size = blk.size → blk'.perm = .rw → blk'.align = blk.align →
      blk'.baseAddr = blk.baseAddr →
      (∀ x, (m.blocks x).isSome → x ≠ b → m'.blocks x = m.blocks x) →
      (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 2 ≤ i → blk'.bytes i = blk.bytes i) →
      BeBytes m' (.ptr b o1) 2 nVal.toNat →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o1.toInt + 2))) (.ptr (.int .i8))) fs) rctx [])
          env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict ext s Φ := by
  refine wpt_call_internal hd hfn hco (pushCallParams_ptr2_i16_exists hvOut hvEnd) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hne2, hpush1⟩ := pushCallParams_ptr_step (el := .int .i8) hvOut hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) hvEnd hpush1
  obtain ⟨bN, m4, hbN, hnb4, hrdN, hne4, hpush3⟩ := pushCallParams_i16_step hpush2
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m4 = m1 := by simpa [pushCallParams] using hpush3
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bN := by rw [hbOut, hbN, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bN := by rw [hbEnd, hbN, hnb3]; exact Nat.ne_of_lt (by omega)
  have hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some output := by
    rw [readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some outend := by
    rw [readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hOutBuf4 : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m4.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by
    rcases hOutBuf with h | h | ⟨b, o1, o2, blk, h1, h2, hb, hp, h3, h4, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hlt := C99.Proof.lt_nextBlock_of_some hb
      have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
         by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
      exact Or.inr (Or.inr ⟨b, o1, o2, blk, h1, h2,
        (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans hb)), hp, h3, h4, h5, h6⟩)
  refine WPTermSep.of_det rfl ?_
  refine wpt_outbuf_guard hvOut hOutBuf4 ?_ ?_ hrdOut4 hrdEnd4
    (kExpr := .lit 2 .i32 .none .dec none) (k := 2) (by decide) (fun _ _ _ hw => WPTermSep.of_exprPure rfl hw) ?_ ?_
  · rfl
  · rfl
  · intro hfail
    refine hkFail hfail _ (by simp only [Props.freeStack_nextBlock, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
    have hlt : x < m.nextBlock := by
      cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
    have hne : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bN :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
       by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
    rw [freeStack_blocks_of_not_mem (by simp [hne.1, hne.2.1, hne.2.2]),
      freeStack_blocks_of_not_mem (by simp), hne4 _ hne.2.2, hne3 _ hne.2.1, hne2 _ hne.1]
  · intro b o1 o2 blk rfl rfl hb4 hp4 ho1lo hroom ho2hi
    have hbOrig : m.blocks b = some blk := by
      rcases hOutBuf with h | h | ⟨b', o1', o2', blk', h1, h2, hb0, _⟩
      · cases h
      · cases h
      · cases h1; cases h2
        have hlt := C99.Proof.lt_nextBlock_of_some hb0
        have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
          ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
           by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
           by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
        have heq : m4.blocks b = m.blocks b := (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans rfl))
        rw [heq, hb0] at hb4; cases hb4; exact hb0
    have hltB := C99.Proof.lt_nextBlock_of_some hbOrig
    have hneB : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltB,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltB 1,
       by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltB 2⟩
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have h1_64 : (Int64.ofInt (o1.toInt + (1 : Int))).toInt = o1.toInt + 1 :=
      int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have h0_64 : (Int64.ofInt (o1.toInt + (0 : Int))).toInt = o1.toInt := by
      rw [Int.add_zero, Props.int64_ofInt_toInt]
    -- `output[1] = nVal & 255;`
    have hadd1 : evalPtrAdd strict prog.tags m4 (.ptr b o1) (.int .i8) (BitVec.ofInt 32 1).toInt =
        some (.ptr b (Int64.ofInt (o1.toInt + 1))) := by
      rw [show (BitVec.ofInt 32 1).toInt = 1 by decide]
      exact evalPtrAdd_byte hb4 hszI8 (by omega) (by omega)
    let u1_bv : BitVec 8 := BitVec.ofInt 8 (BitVec.ofInt 32 nVal.toInt &&& 255#32).toInt
    obtain ⟨m5, blk5, hwr5, _, hb5, hsz5, hp5, hal5, hba5, hby5, hnb5, hne5⟩ :=
      writeVal_i8_some u1_bv hb4 hp4 (by rw [h1_64]; omega) (by rw [h1_64]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl hadd1 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_bitAnd255_i16 nVal) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr5 ?_
    refine wpt_discard ?_
    -- `output[0] = nVal >> 8;`
    have hrdOut5 : Sem.readVal prog.tags m5 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne5 _ hneB.1.symm)]; exact hrdOut4
    have hrdN5 : Sem.readVal prog.tags m5 bN 0 (.int .i16) = some (.int .i16 nVal) := by
      rw [readVal_of_block_eq' (hne5 _ hneB.2.2.symm)]; exact hrdN
    have hadd0 : evalPtrAdd strict prog.tags m5 (.ptr b o1) (.int .i8) (BitVec.ofInt 32 0).toInt =
        some (.ptr b (Int64.ofInt (o1.toInt + 0))) := by
      rw [show (BitVec.ofInt 32 0).toInt = 0 by decide]
      exact evalPtrAdd_byte hb5 hszI8 (by omega) (by rw [hsz5]; omega)
    let u0_bv : BitVec 8 := BitVec.ofInt 8 ((BitVec.ofInt 32 nVal.toInt).sshiftRight 8).toInt
    obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, hal6, hba6, hby6, hnb6, hne6⟩ :=
      writeVal_i8_some u0_bv hb5 hp5 (by rw [h0_64]; omega) (by rw [h0_64, hsz5]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut5 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl hadd0 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN5 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_shr_i16 nVal 8 (by decide)) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr6 ?_
    refine wpt_discard ?_
    -- `return output + 2;`
    have hrdOut6 : Sem.readVal prog.tags m6 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdOut5
    have hadd2 : applyBinary strict prog.tags m6 .add (.ptr b o1) (.ptr (.int .i8)) (ofIntCast .i32 2) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 2)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, ofIntCast, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 2).toInt = 2 by decide,
        evalPtrAdd_byte hb6 hszI8 (by omega) (by rw [hsz6, hsz5]; omega)]
      rfl
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut6 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin hadd2 ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_
    have hbm' : ((m6.freeStack []).freeStack [bN, bEnd, bOut]).blocks b = some blk6 := by
      rw [freeStack_blocks_of_not_mem (by simp [hneB.1, hneB.2.1, hneB.2.2]),
        freeStack_blocks_of_not_mem (by simp)]; exact hb6
    refine hkOk b o1 o2 blk _ blk6 rfl rfl hbOrig hp4 ho1lo hroom ho2hi
      (by simp only [Props.freeStack_nextBlock, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hbm' (hsz6.trans hsz5) hp6 (hal6.trans hal5) (hba6.trans hba5)
      (fun x hx hxb => ?_) (fun i hi => ?_) ?_
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bN :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hltx,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltx 1,
         by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltx 2⟩
      rw [freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2.1, hnex.2.2]),
        freeStack_blocks_of_not_mem (by simp), hne6 _ hxb, hne5 _ hxb, hne4 _ hnex.2.2, hne3 _ hnex.2.1, hne2 _ hnex.1]
    · have htn0 : (Int64.ofInt (o1.toInt + 0)).toInt.toNat = o1.toInt.toNat := by rw [h0_64]
      have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
      rw [hby6 i, htn0, ite_eq_right (by omega), hby5 i, htn1, ite_eq_right (by omega)]
    · refine ⟨b, o1, [UInt8.ofBitVec u0_bv, UInt8.ofBitVec u1_bv], rfl, ?_, rfl, ?_⟩
      · unfold Mem.readBytes
        have hin2 : Mem.inBounds blk6 o1 2 = true := by rw [inBounds_iff, hsz6, hsz5]; omega
        simp only [hbm', hin2, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blk6.bytes (o1.toInt.toNat + 0), blk6.bytes (o1.toInt.toNat + 1)] = _
        have htn0 : (Int64.ofInt (o1.toInt + 0)).toInt.toNat = o1.toInt.toNat := by rw [h0_64]
        have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
        simp only [Nat.add_zero, hby6, hby5, htn0, htn1, show o1.toInt.toNat + 1 ≠ o1.toInt.toNat by omega, ↓reduceIte]; rfl
      · simp only [List.foldl, u0_bv, u1_bv, bv8_ofInt_i16_hi, bv8_ofInt_i16_lo]
        omega

theorem encodeInt16_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeInt16_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeInt16_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeInt16_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeInt16" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeInt16_contract.retTy rv ∧
        AMF_EncodeInt16_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeInt16" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeInt16" b ∨
          AMF_EncodeInt16_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, nValV, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases hlen
  obtain ⟨(nVal : BitVec 16), rfl⟩ : ValHasCTy (.int .i16) nValV := htyped _ _ (.tail _ (.tail _ (.head _)))
  have hvOut : output = .null ∨ ∃ b o, output = .ptr b o := htyped _ _ (.head _)
  have hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o := htyped _ _ (.tail _ (.head _))
  obtain ⟨hdisjOut, hOutBuf⟩ := hpre
  have hdisj : ∀ b, AMF_EncodeInt16_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i16 nVal] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_EncodeInt16_contract, writes, List.mem_singleton, exists_eq_left] at hm
    exact hdisjOut b hm
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeInt16.params.map (·.ty)) false
      [(output, .void), (outend, .void), (.int .i16 nVal, .void)] = some [output, outend, .int .i16 nVal] := by
    simp only [amfTU_fn_AMF_EncodeInt16, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal_ptr_self hvOut, castVal_ptr_self hvEnd, castVal_i16_self, bind, Option.bind, pure, Pure.pure,
      List.reverse, List.reverseAux]
  refine amf_empty_bridge (allowed := AMF_EncodeInt16_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i16 nVal])
    hInit hdbg hlg hdisj proto_AMF_EncodeInt16 ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_EncodeInt16 (hInit.2.2.1 ▸ fn_AMF_EncodeInt16) hd hco hvOut hvEnd hOutBuf ?_ ?_
  · intro hfail m' hnb heq
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ⟨⟨by simp [hnb], fun x hx _ => by
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx⟩, Or.inl rfl, Or.inr ⟨hfail, rfl⟩⟩
  · intro b o1 o2 blk m' blk' rfl rfl _ _ _ hroom _ hnb _ _ _ _ _ heq _ hbe
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ⟨⟨by simp [hnb], fun x hx hna => ?_⟩,
      Or.inr ⟨_, _, rfl⟩, Or.inl ⟨b, o1, o2, rfl, rfl, hroom, rfl, ?_⟩⟩
    · have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeInt16_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx hxb
    · rwa [show m'.freeStack [] = m' from by cases m'; simp [Mem.freeStack]]

/-! ## 8. `AMF_EncodeInt24` -/

theorem encodeInt24_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeInt24_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeInt24_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeInt24_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeInt24" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeInt24_contract.retTy rv ∧
        AMF_EncodeInt24_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeInt24" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeInt24" b ∨
          AMF_EncodeInt24_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, nValV, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases hlen
  obtain ⟨(nVal : BitVec 32), rfl⟩ : ValHasCTy (.int .i32) nValV := htyped _ _ (.tail _ (.tail _ (.head _)))
  have hvOut : output = .null ∨ ∃ b o, output = .ptr b o := htyped _ _ (.head _)
  have hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o := htyped _ _ (.tail _ (.head _))
  obtain ⟨hdisjOut, hOutBuf⟩ := hpre
  have hdisj : ∀ b, AMF_EncodeInt24_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i32 nVal] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_EncodeInt24_contract, writes, List.mem_singleton, exists_eq_left] at hm
    exact hdisjOut b hm
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeInt24.params.map (·.ty)) false
      [(output, .void), (outend, .void), (.int .i32 nVal, .void)] = some [output, outend, .int .i32 nVal] := by
    simp only [amfTU_fn_AMF_EncodeInt24, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal_ptr_self hvOut, castVal_ptr_self hvEnd, castVal_i32_self, bind, Option.bind, pure, Pure.pure,
      List.reverse, List.reverseAux]
  refine amf_empty_bridge (allowed := AMF_EncodeInt24_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i32 nVal])
    hInit hdbg hlg hdisj proto_AMF_EncodeInt24 ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeInt24) hd (hInit.2.2.1 ▸ fn_AMF_EncodeInt24) hco (pushCallParams_ptr2_i32_exists hvOut hvEnd)
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hne2, hpush1⟩ := pushCallParams_ptr_step (el := .int .i8) hvOut hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) hvEnd hpush1
  obtain ⟨bN, m4, hbN, hnb4, hrdN, hne4, hpush3⟩ := pushCallParams_i32_step hpush2
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m4 = m1 := by simpa [pushCallParams] using hpush3
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bN := by rw [hbOut, hbN, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bN := by rw [hbEnd, hbN, hnb3]; exact Nat.ne_of_lt (by omega)
  have hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some output := by
    rw [readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some outend := by
    rw [readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hOutBuf4 : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m4.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by
    rcases hOutBuf with h | h | ⟨b, o1, o2, blk, h1, h2, hb, hp, h3, h4, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hlt := C99.Proof.lt_nextBlock_of_some hb
      have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
         by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
      exact Or.inr (Or.inr ⟨b, o1, o2, blk, h1, h2,
        (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans hb)), hp, h3, h4, h5, h6⟩)
  refine WPTermSep.of_det rfl ?_
  refine wpt_outbuf_guard hvOut hOutBuf4 ?_ ?_ hrdOut4 hrdEnd4
    (kExpr := .lit 3 .i32 .none .dec none) (k := 3) (by decide) (fun _ _ _ hw => WPTermSep.of_exprPure rfl hw) ?_ ?_
  · rfl
  · rfl
  · intro hfail
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl))
      ⟨⟨by simp only [Props.freeStack_nextBlock, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _, fun x hx _ => ?_⟩, Or.inl rfl, Or.inr ⟨hfail, rfl⟩⟩
    have hlt : x < m.nextBlock := by
      cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
    have hne : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bN :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
       by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
    rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hne.1, hne.2.1, hne.2.2]),
      freeStack_blocks_of_not_mem (by simp), hne4 _ hne.2.2, hne3 _ hne.2.1, hne2 _ hne.1]
  · intro b o1 o2 blk rfl rfl hb4 hp4 ho1lo hroom ho2hi
    have hbOrig : m.blocks b = some blk := by
      rcases hOutBuf with h | h | ⟨b', o1', o2', blk', h1, h2, hb0, _⟩
      · cases h
      · cases h
      · cases h1; cases h2
        have hlt := C99.Proof.lt_nextBlock_of_some hb0
        have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
          ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
           by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
           by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
        have heq : m4.blocks b = m.blocks b := (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans rfl))
        rw [heq, hb0] at hb4; cases hb4; exact hb0
    have hltB := C99.Proof.lt_nextBlock_of_some hbOrig
    have hneB : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltB,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltB 1,
       by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltB 2⟩
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have h2_64 : (Int64.ofInt (o1.toInt + (2 : Int))).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
    have h1_64 : (Int64.ofInt (o1.toInt + (1 : Int))).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have h0_64 : (Int64.ofInt (o1.toInt + (0 : Int))).toInt = o1.toInt := by rw [Int.add_zero, Props.int64_ofInt_toInt]
    -- `output[2] = nVal & 255;`
    let u2_bv : BitVec 8 := BitVec.ofInt 8 (nVal &&& 255#32).toInt
    obtain ⟨m5, blk5, hwr5, _, hb5, hsz5, hp5, _, _, hby5, hnb5, hne5⟩ :=
      writeVal_i8_some u2_bv hb4 hp4 (by rw [h2_64]; omega) (by rw [h2_64]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 2).toInt = 2 by decide]; exact evalPtrAdd_byte hb4 hszI8 (by omega) (by omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_bitAnd255_i32 nVal) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr5 ?_
    refine wpt_discard ?_
    -- `output[1] = nVal >> 8;`
    have hrdOut5 : Sem.readVal prog.tags m5 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne5 _ hneB.1.symm)]; exact hrdOut4
    have hrdN5 : Sem.readVal prog.tags m5 bN 0 (.int .i32) = some (.int .i32 nVal) := by
      rw [readVal_of_block_eq' (hne5 _ hneB.2.2.symm)]; exact hrdN
    let u1_bv : BitVec 8 := BitVec.ofInt 8 (nVal.sshiftRight 8).toInt
    obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, _, _, hby6, hnb6, hne6⟩ :=
      writeVal_i8_some u1_bv hb5 hp5 (by rw [h1_64]; omega) (by rw [h1_64, hsz5]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut5 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 1).toInt = 1 by decide]; exact evalPtrAdd_byte hb5 hszI8 (by omega) (by rw [hsz5]; omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN5 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_shr_i32 nVal 8 (by decide)) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr6 ?_
    refine wpt_discard ?_
    -- `output[0] = nVal >> 16;`
    have hrdOut6 : Sem.readVal prog.tags m6 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdOut5
    have hrdN6 : Sem.readVal prog.tags m6 bN 0 (.int .i32) = some (.int .i32 nVal) := by
      rw [readVal_of_block_eq' (hne6 _ hneB.2.2.symm)]; exact hrdN5
    let u0_bv : BitVec 8 := BitVec.ofInt 8 (nVal.sshiftRight 16).toInt
    obtain ⟨m7, blk7, hwr7, _, hb7, hsz7, hp7, _, _, hby7, hnb7, hne7⟩ :=
      writeVal_i8_some u0_bv hb6 hp6 (by rw [h0_64]; omega) (by rw [h0_64, hsz6, hsz5]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut6 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact evalPtrAdd_byte hb6 hszI8 (by omega) (by rw [hsz6, hsz5]; omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN6 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_shr_i32 nVal 16 (by decide)) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr7 ?_
    refine wpt_discard ?_
    -- `return output + 3;`
    have hrdOut7 : Sem.readVal prog.tags m7 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne7 _ hneB.1.symm)]; exact hrdOut6
    have hadd3 : applyBinary strict prog.tags m7 .add (.ptr b o1) (.ptr (.int .i8)) (ofIntCast .i32 3) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 3)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, ofIntCast, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 3).toInt = 3 by decide,
        evalPtrAdd_byte hb7 hszI8 (by omega) (by rw [hsz7, hsz6, hsz5]; omega)]; rfl
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut7 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin hadd3 ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩))
      ⟨⟨by simp only [Props.freeStack_nextBlock, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _, fun x hx hna => ?_⟩, Or.inr ⟨_, _, rfl⟩,
        Or.inl ⟨b, o1, o2, rfl, rfl, hroom, rfl, ?_⟩⟩
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bN :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hltx,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltx 1,
         by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltx 2⟩
      have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeInt24_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2.1, hnex.2.2]),
        freeStack_blocks_of_not_mem (by simp), hne7 _ hxb, hne6 _ hxb, hne5 _ hxb,
        hne4 _ hnex.2.2, hne3 _ hnex.2.1, hne2 _ hnex.1]
    · have hbm' : (((m7.freeStack []).freeStack [bN, bEnd, bOut]).freeStack []).blocks b = some blk7 := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneB.1, hneB.2.1, hneB.2.2]),
          freeStack_blocks_of_not_mem (by simp)]; exact hb7
      refine ⟨b, o1, [UInt8.ofBitVec u0_bv, UInt8.ofBitVec u1_bv, UInt8.ofBitVec u2_bv], rfl, ?_, rfl, ?_⟩
      · unfold Mem.readBytes
        have hin3 : Mem.inBounds blk7 o1 3 = true := by rw [inBounds_iff, hsz7, hsz6, hsz5]; omega
        simp only [hbm', hin3, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blk7.bytes (o1.toInt.toNat + 0), blk7.bytes (o1.toInt.toNat + 1), blk7.bytes (o1.toInt.toNat + 2)] = _
        have htn0 : (Int64.ofInt (o1.toInt + 0)).toInt.toNat = o1.toInt.toNat := by rw [h0_64]
        have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
        have htn2 : (Int64.ofInt (o1.toInt + 2)).toInt.toNat = o1.toInt.toNat + 2 := by rw [h2_64]; omega
        simp only [Nat.add_zero, hby7, hby6, hby5, htn0, htn1, htn2,
          show o1.toInt.toNat + 1 ≠ o1.toInt.toNat by omega,
          show o1.toInt.toNat + 2 ≠ o1.toInt.toNat by omega,
          show o1.toInt.toNat + 2 ≠ o1.toInt.toNat + 1 by omega, ↓reduceIte]; rfl
      · simp only [List.foldl, u0_bv, u1_bv, u2_bv, bv8_ofInt_i32_b2, bv8_ofInt_i32_b1, bv8_ofInt_i32_b0,
          Int32.toBitVec_ofBitVec]
        omega

/-! ## 9. `AMF_EncodeInt32` (Continuation-Polymorphic + Linked) -/

theorem wpt_call_EncodeInt32 {prog : Prog} {ext : ExtHandler}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {output outend : Val} {nVal : BitVec 32} {argVals : List (Val × CTy)}
    {Φ : Val → Mem → OSState → Prop}
    (hfn : prog.fns "AMF_EncodeInt32" = some amfTU_fn_AMF_EncodeInt32)
    (hd : stepDet prog strict s = some (.callFn "AMF_EncodeInt32" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_EncodeInt32 argVals =
      some [output, outend, .int .i32 nVal])
    (hvOut : output = .null ∨ ∃ b o, output = .ptr b o)
    (hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o)
    (hOutBuf : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
        0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int))
    (hkFail : (∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + 4) →
      ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
        WPTermSep prog strict ext (.running (.expr (.ret (.rval .null (.ptr (.int .i8))) fs) rctx []) env0 blks0 m' os k0) Φ)
    (hkOk : ∀ b o1 o2 blk m' blk',
      output = .ptr b o1 → outend = .ptr b o2 → m.blocks b = some blk → blk.perm = .rw →
      0 ≤ o1.toInt → o1.toInt + 4 ≤ o2.toInt → o2.toInt ≤ (blk.size : Int) →
      m.nextBlock ≤ m'.nextBlock →
      m'.blocks b = some blk' → blk'.size = blk.size → blk'.perm = .rw → blk'.align = blk.align →
      blk'.baseAddr = blk.baseAddr →
      (∀ x, (m.blocks x).isSome → x ≠ b → m'.blocks x = m.blocks x) →
      (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 4 ≤ i → blk'.bytes i = blk.bytes i) →
      BeBytes m' (.ptr b o1) 4 nVal.toNat →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o1.toInt + 4))) (.ptr (.int .i8))) fs) rctx [])
          env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict ext s Φ := by
  refine wpt_call_internal hd hfn hco (pushCallParams_ptr2_i32_exists hvOut hvEnd) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hne2, hpush1⟩ := pushCallParams_ptr_step (el := .int .i8) hvOut hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) hvEnd hpush1
  obtain ⟨bN, m4, hbN, hnb4, hrdN, hne4, hpush3⟩ := pushCallParams_i32_step hpush2
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m4 = m1 := by simpa [pushCallParams] using hpush3
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bN := by rw [hbOut, hbN, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bN := by rw [hbEnd, hbN, hnb3]; exact Nat.ne_of_lt (by omega)
  have hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some output := by
    rw [readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some outend := by
    rw [readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hOutBuf4 : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m4.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by
    rcases hOutBuf with h | h | ⟨b, o1, o2, blk, h1, h2, hb, hp, h3, h4, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hlt := C99.Proof.lt_nextBlock_of_some hb
      have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
         by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
      exact Or.inr (Or.inr ⟨b, o1, o2, blk, h1, h2,
        (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans hb)), hp, h3, h4, h5, h6⟩)
  refine WPTermSep.of_det rfl ?_
  refine wpt_outbuf_guard hvOut hOutBuf4 ?_ ?_ hrdOut4 hrdEnd4
    (kExpr := .lit 4 .i32 .none .dec none) (k := 4) (by decide) (fun _ _ _ hw => WPTermSep.of_exprPure rfl hw) ?_ ?_
  · rfl
  · rfl
  · intro hfail
    refine hkFail hfail _ (by simp only [Props.freeStack_nextBlock, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
    have hlt : x < m.nextBlock := by
      cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
    have hne : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bN :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
       by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
    rw [freeStack_blocks_of_not_mem (by simp [hne.1, hne.2.1, hne.2.2]),
      freeStack_blocks_of_not_mem (by simp), hne4 _ hne.2.2, hne3 _ hne.2.1, hne2 _ hne.1]
  · intro b o1 o2 blk rfl rfl hb4 hp4 ho1lo hroom ho2hi
    have hbOrig : m.blocks b = some blk := by
      rcases hOutBuf with h | h | ⟨b', o1', o2', blk', h1, h2, hb0, _⟩
      · cases h
      · cases h
      · cases h1; cases h2
        have hlt := C99.Proof.lt_nextBlock_of_some hb0
        have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
          ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
           by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
           by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
        have heq : m4.blocks b = m.blocks b := (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans rfl))
        rw [heq, hb0] at hb4; cases hb4; exact hb0
    have hltB := C99.Proof.lt_nextBlock_of_some hbOrig
    have hneB : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bN :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltB,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltB 1,
       by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltB 2⟩
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have h3_64 : (Int64.ofInt (o1.toInt + (3 : Int))).toInt = o1.toInt + 3 := int64_add_nat_toInt (k := 3) ho1lo (by omega) blk.sizeLt
    have h2_64 : (Int64.ofInt (o1.toInt + (2 : Int))).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
    have h1_64 : (Int64.ofInt (o1.toInt + (1 : Int))).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have h0_64 : (Int64.ofInt (o1.toInt + (0 : Int))).toInt = o1.toInt := by rw [Int.add_zero, Props.int64_ofInt_toInt]
    -- `output[3] = nVal & 255;`
    let u3_bv : BitVec 8 := BitVec.ofInt 8 (nVal &&& 255#32).toInt
    obtain ⟨m5, blk5, hwr5, _, hb5, hsz5, hp5, hal5, hba5, hby5, hnb5, hne5⟩ :=
      writeVal_i8_some u3_bv hb4 hp4 (by rw [h3_64]; omega) (by rw [h3_64]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut4 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 3).toInt = 3 by decide]; exact evalPtrAdd_byte hb4 hszI8 (by omega) (by omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_bitAnd255_i32 nVal) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr5 ?_
    refine wpt_discard ?_
    -- `output[2] = nVal >> 8;`
    have hrdOut5 : Sem.readVal prog.tags m5 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne5 _ hneB.1.symm)]; exact hrdOut4
    have hrdN5 : Sem.readVal prog.tags m5 bN 0 (.int .i32) = some (.int .i32 nVal) := by
      rw [readVal_of_block_eq' (hne5 _ hneB.2.2.symm)]; exact hrdN
    let u2_bv : BitVec 8 := BitVec.ofInt 8 (nVal.sshiftRight 8).toInt
    obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, hal6, hba6, hby6, hnb6, hne6⟩ :=
      writeVal_i8_some u2_bv hb5 hp5 (by rw [h2_64]; omega) (by rw [h2_64, hsz5]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut5 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 2).toInt = 2 by decide]; exact evalPtrAdd_byte hb5 hszI8 (by omega) (by rw [hsz5]; omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN5 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_shr_i32 nVal 8 (by decide)) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr6 ?_
    refine wpt_discard ?_
    -- `output[1] = nVal >> 16;`
    have hrdOut6 : Sem.readVal prog.tags m6 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdOut5
    have hrdN6 : Sem.readVal prog.tags m6 bN 0 (.int .i32) = some (.int .i32 nVal) := by
      rw [readVal_of_block_eq' (hne6 _ hneB.2.2.symm)]; exact hrdN5
    let u1_bv : BitVec 8 := BitVec.ofInt 8 (nVal.sshiftRight 16).toInt
    obtain ⟨m7, blk7, hwr7, _, hb7, hsz7, hp7, hal7, hba7, hby7, hnb7, hne7⟩ :=
      writeVal_i8_some u1_bv hb6 hp6 (by rw [h1_64]; omega) (by rw [h1_64, hsz6, hsz5]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut6 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 1).toInt = 1 by decide]; exact evalPtrAdd_byte hb6 hszI8 (by omega) (by rw [hsz6, hsz5]; omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN6 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_shr_i32 nVal 16 (by decide)) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr7 ?_
    refine wpt_discard ?_
    -- `output[0] = nVal >> 24;`
    have hrdOut7 : Sem.readVal prog.tags m7 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne7 _ hneB.1.symm)]; exact hrdOut6
    have hrdN7 : Sem.readVal prog.tags m7 bN 0 (.int .i32) = some (.int .i32 nVal) := by
      rw [readVal_of_block_eq' (hne7 _ hneB.2.2.symm)]; exact hrdN6
    let u0_bv : BitVec 8 := BitVec.ofInt 8 (nVal.sshiftRight 24).toInt
    obtain ⟨m8, blk8, hwr8, _, hb8, hsz8, hp8, hal8, hba8, hby8, hnb8, hne8⟩ :=
      writeVal_i8_some u0_bv hb7 hp7 (by rw [h0_64]; omega) (by rw [h0_64, hsz7, hsz6, hsz5]; omega)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut7 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_index_lval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact evalPtrAdd_byte hb7 hszI8 (by omega) (by rw [hsz7, hsz6, hsz5]; omega)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdN7 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin (applyBinary_shr_i32 nVal 24 (by decide)) ?_
    refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr8 ?_
    refine wpt_discard ?_
    -- `return output + 4;`
    have hrdOut8 : Sem.readVal prog.tags m8 bOut 0 (.ptr (.int .i8)) = some (.ptr b o1) := by
      rw [readVal_of_block_eq' (hne8 _ hneB.1.symm)]; exact hrdOut7
    have hadd4 : applyBinary strict prog.tags m8 .add (.ptr b o1) (.ptr (.int .i8)) (ofIntCast .i32 4) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 4)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, ofIntCast, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 4).toInt = 4 by decide,
        evalPtrAdd_byte hb8 hszI8 (by omega) (by rw [hsz8, hsz7, hsz6, hsz5]; omega)]; rfl
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_rval (by rfl) trivial rfl hrdOut8 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin hadd4 ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_
    have hbm' : ((m8.freeStack []).freeStack [bN, bEnd, bOut]).blocks b = some blk8 := by
      rw [freeStack_blocks_of_not_mem (by simp [hneB.1, hneB.2.1, hneB.2.2]),
        freeStack_blocks_of_not_mem (by simp)]; exact hb8
    refine hkOk b o1 o2 blk _ blk8 rfl rfl hbOrig hp4 ho1lo hroom ho2hi
      (by simp only [Props.freeStack_nextBlock, hnb8, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hbm' (hsz8.trans (hsz7.trans (hsz6.trans hsz5)))
      hp8 (hal8.trans (hal7.trans (hal6.trans hal5))) (hba8.trans (hba7.trans (hba6.trans hba5)))
      (fun x hx hxb => ?_) (fun i hi => ?_) ?_
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bN :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hltx,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltx 1,
         by rw [hbN, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltx 2⟩
      rw [freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2.1, hnex.2.2]),
        freeStack_blocks_of_not_mem (by simp), hne8 _ hxb, hne7 _ hxb, hne6 _ hxb, hne5 _ hxb,
        hne4 _ hnex.2.2, hne3 _ hnex.2.1, hne2 _ hnex.1]
    · have htn0 : (Int64.ofInt (o1.toInt + 0)).toInt.toNat = o1.toInt.toNat := by rw [h0_64]
      have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
      have htn2 : (Int64.ofInt (o1.toInt + 2)).toInt.toNat = o1.toInt.toNat + 2 := by rw [h2_64]; omega
      have htn3 : (Int64.ofInt (o1.toInt + 3)).toInt.toNat = o1.toInt.toNat + 3 := by rw [h3_64]; omega
      rw [hby8 i, htn0, ite_eq_right (by omega), hby7 i, htn1, ite_eq_right (by omega),
        hby6 i, htn2, ite_eq_right (by omega), hby5 i, htn3, ite_eq_right (by omega)]
    · refine ⟨b, o1, [UInt8.ofBitVec u0_bv, UInt8.ofBitVec u1_bv, UInt8.ofBitVec u2_bv, UInt8.ofBitVec u3_bv],
        rfl, ?_, rfl, ?_⟩
      · unfold Mem.readBytes
        have hin4 : Mem.inBounds blk8 o1 4 = true := by rw [inBounds_iff, hsz8, hsz7, hsz6, hsz5]; omega
        simp only [hbm', hin4, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blk8.bytes (o1.toInt.toNat + 0), blk8.bytes (o1.toInt.toNat + 1),
                blk8.bytes (o1.toInt.toNat + 2), blk8.bytes (o1.toInt.toNat + 3)] = _
        have htn0 : (Int64.ofInt (o1.toInt + 0)).toInt.toNat = o1.toInt.toNat := by rw [h0_64]
        have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
        have htn2 : (Int64.ofInt (o1.toInt + 2)).toInt.toNat = o1.toInt.toNat + 2 := by rw [h2_64]; omega
        have htn3 : (Int64.ofInt (o1.toInt + 3)).toInt.toNat = o1.toInt.toNat + 3 := by rw [h3_64]; omega
        simp only [Nat.add_zero, hby8, hby7, hby6, hby5, htn0, htn1, htn2, htn3,
          show o1.toInt.toNat + 1 ≠ o1.toInt.toNat by omega,
          show o1.toInt.toNat + 2 ≠ o1.toInt.toNat by omega,
          show o1.toInt.toNat + 3 ≠ o1.toInt.toNat by omega,
          show o1.toInt.toNat + 2 ≠ o1.toInt.toNat + 1 by omega,
          show o1.toInt.toNat + 3 ≠ o1.toInt.toNat + 1 by omega,
          show o1.toInt.toNat + 3 ≠ o1.toInt.toNat + 2 by omega, ↓reduceIte]; rfl
      · simp only [List.foldl, u0_bv, u1_bv, u2_bv, u3_bv,
          bv8_ofInt_i32_b3, bv8_ofInt_i32_b2, bv8_ofInt_i32_b1, bv8_ofInt_i32_b0]
        have hlt := nVal.isLt
        omega

theorem encodeInt32_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeInt32_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeInt32_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeInt32_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeInt32" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeInt32_contract.retTy rv ∧
        AMF_EncodeInt32_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeInt32" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeInt32" b ∨
          AMF_EncodeInt32_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, nValV, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases hlen
  obtain ⟨(nVal : BitVec 32), rfl⟩ : ValHasCTy (.int .i32) nValV := htyped _ _ (.tail _ (.tail _ (.head _)))
  have hvOut : output = .null ∨ ∃ b o, output = .ptr b o := htyped _ _ (.head _)
  have hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o := htyped _ _ (.tail _ (.head _))
  obtain ⟨hdisjOut, hOutBuf⟩ := hpre
  have hdisj : ∀ b, AMF_EncodeInt32_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i32 nVal] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_EncodeInt32_contract, writes, List.mem_singleton, exists_eq_left] at hm
    exact hdisjOut b hm
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeInt32.params.map (·.ty)) false
      [(output, .void), (outend, .void), (.int .i32 nVal, .void)] = some [output, outend, .int .i32 nVal] := by
    simp only [amfTU_fn_AMF_EncodeInt32, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal_ptr_self hvOut, castVal_ptr_self hvEnd, castVal_i32_self, bind, Option.bind, pure, Pure.pure,
      List.reverse, List.reverseAux]
  refine amf_empty_bridge (allowed := AMF_EncodeInt32_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i32 nVal])
    hInit hdbg hlg hdisj proto_AMF_EncodeInt32 ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_EncodeInt32 (hInit.2.2.1 ▸ fn_AMF_EncodeInt32) hd hco hvOut hvEnd hOutBuf ?_ ?_
  · intro hfail m' hnb heq
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ⟨⟨by simp [hnb], fun x hx _ => by
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx⟩, Or.inl rfl, Or.inr ⟨hfail, rfl⟩⟩
  · intro b o1 o2 blk m' blk' rfl rfl _ _ _ hroom _ hnb _ _ _ _ _ heq _ hbe
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ⟨⟨by simp [hnb], fun x hx hna => ?_⟩,
      Or.inr ⟨_, _, rfl⟩, Or.inl ⟨b, o1, o2, rfl, rfl, hroom, rfl, ?_⟩⟩
    · have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeInt32_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx hxb
    · rwa [show m'.freeStack [] = m' from by cases m'; simp [Mem.freeStack]]

/-! ## 10. `AMF_EncodeBoolean` (Continuation-Polymorphic + Linked) -/

theorem wpt_call_EncodeBoolean {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState} {ext : ExtHandler}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {output outend : Val} {bVal : BitVec 32} {argVals : List (Val × CTy)}
    {Φ : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hd : stepDet prog strict s = some (.callFn "AMF_EncodeBoolean" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_EncodeBoolean argVals =
      some [output, outend, .int .i32 bVal])
    (hvOut : output = .null ∨ ∃ b o, output = .ptr b o)
    (hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o)
    (hOutBuf : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
        0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int))
    (hkFail : (∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + 2) →
      ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
        WPTermSep prog strict ext (.running (.expr (.ret (.rval .null (.ptr (.int .i8))) fs) rctx []) env0 blks0 m' os k0) Φ)
    (hkOk : ∀ b o1 o2 blk m' blk',
      output = .ptr b o1 → outend = .ptr b o2 → m.blocks b = some blk → blk.perm = .rw →
      0 ≤ o1.toInt → o1.toInt + 2 ≤ o2.toInt → o2.toInt ≤ (blk.size : Int) →
      m.nextBlock ≤ m'.nextBlock →
      m'.blocks b = some blk' → blk'.size = blk.size → blk'.perm = .rw → blk'.align = blk.align →
      (∀ x, (m.blocks x).isSome → x ≠ b → m'.blocks x = m.blocks x) →
      (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 2 ≤ i → blk'.bytes i = blk.bytes i) →
      m'.readBytes b o1 2 = some [.byte 1, .byte (if bVal == 0 then 0 else 1)] →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o1.toInt + 2))) (.ptr (.int .i8))) fs) rctx [])
          env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict ext s Φ := by
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeBoolean) hd (hInit.2.2.1 ▸ fn_AMF_EncodeBoolean) hco (pushCallParams_ptr2_i32_exists hvOut hvEnd)
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hblkOut2, hne2, hpush1⟩ := pushCallParams_ptr_step_rw (el := .int .i8) hvOut hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) hvEnd hpush1
  obtain ⟨bB, m4, hbB, hnb4, hrdB, hne4, hpush3⟩ := pushCallParams_i32_step hpush2
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m4 = m1 := by simpa [pushCallParams] using hpush3
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bB := by rw [hbOut, hbB, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bB := by rw [hbEnd, hbB, hnb3]; exact Nat.ne_of_lt (by omega)
  have hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some output := by
    rw [readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some outend := by
    rw [readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hOutBuf4 : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m4.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by
    rcases hOutBuf with h | h | ⟨b, o1, o2, blk, h1, h2, hb, hp, h3, h4, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hlt := C99.Proof.lt_nextBlock_of_some hb
      have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bB :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
         by rw [hbB, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
      exact Or.inr (Or.inr ⟨b, o1, o2, blk, h1, h2,
        (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans hb)), hp, h3, h4, h5, h6⟩)
  refine WPTermSep.of_det rfl ?_
  refine wpt_outbuf_guard hvOut hOutBuf4 ?_ ?_ hrdOut4 hrdEnd4
    (kExpr := .lit 2 .i32 .none .dec none) (k := 2) (by decide) (fun _ _ _ hw => WPTermSep.of_exprPure rfl hw) ?_ ?_
  · rfl
  · rfl
  · intro hfail
    refine hkFail hfail _ (by simp only [Props.freeStack_nextBlock, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
    have hlt : x < m.nextBlock := by
      cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
    have hne : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bB :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
       by rw [hbB, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
    rw [freeStack_blocks_of_not_mem (by simp [hne.1, hne.2.1, hne.2.2]),
      freeStack_blocks_of_not_mem (by simp), hne4 _ hne.2.2, hne3 _ hne.2.1, hne2 _ hne.1]
  · intro b o1 o2 blk rfl rfl hb4 hp4 ho1lo hroom ho2hi
    have hbOrig : m.blocks b = some blk := by
      rcases hOutBuf with h | h | ⟨b', o1', o2', blk', h1, h2, hb0, _⟩
      · cases h
      · cases h
      · cases h1; cases h2
        have hlt := C99.Proof.lt_nextBlock_of_some hb0
        have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bB :=
          ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
           by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
           by rw [hbB, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
        have heq : m4.blocks b = m.blocks b := (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans rfl))
        rw [heq, hb0] at hb4; cases hb4; exact hb0
    have hltB := C99.Proof.lt_nextBlock_of_some hbOrig
    have hneB : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bB :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltB,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltB 1,
       by rw [hbB, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltB 2⟩
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    obtain ⟨blkO2, hbo2, hszO, hpO, halO⟩ := hblkOut2
    have hbo4 : m4.blocks bOut = some blkO2 := (hne4 _ hne13).trans ((hne3 _ hne12).trans hbo2)
    have h1_64 : (Int64.ofInt (o1.toInt + 1)).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    have h2_64 : (Int64.ofInt (o1.toInt + 2)).toInt = o1.toInt + 2 := int64_add_nat_toInt (k := 2) ho1lo (by omega) blk.sizeLt
    have h1_plus_1 : Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + 1) = Int64.ofInt (o1.toInt + 2) := by
      rw [h1_64, Int.add_assoc]; rfl
    -- `*output++ = AMF_BOOLEAN;`
    have hadd1 : applyBinary strict prog.tags m4 .add (.ptr b o1) (.ptr (.int .i8)) (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 1).toInt = 1 by decide, evalPtrAdd_byte hb4 hszI8 (by omega) (by omega)]; rfl
    obtain ⟨m5, blkO5, hwrO5, hrdO5, hbo5, hszO5, hpO5, halO5, hnb5, hne5⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo4 hpO hszO halO (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), rfl⟩)
    have hb5 : m5.blocks b = some blk := (hne5 _ hneB.1).trans hb4
    obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, hal6, _, hby6, hnb6, hne6⟩ :=
      writeVal_i8_some (BitVec.ofInt 8 (BitVec.ofInt 32 1).toInt) hb5 hp4 ho1lo (by omega)
    have hlu_bool : (("bVal", bB, .int .i32) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
        (prog.fnStatics "AMF_EncodeBoolean" ++ prog.globalEnv)).lookup "AMF_BOOLEAN" = none := by
      rw [hstat, List.nil_append, hgenv]
      have h1 : ("AMF_BOOLEAN" == "bVal") = false := by decide
      have h2 : ("AMF_BOOLEAN" == "outend") = false := by decide
      have h3 : ("AMF_BOOLEAN" == "output") = false := by decide
      simp only [List.lookup, h1, h2, h3]; exact hno "AMF_BOOLEAN" (by decide)
    have henumB : enumConst? prog.tags "AMF_BOOLEAN" = some 1 := by rw [htags]; exact enumConst_AMF_BOOLEAN
    have hconfB : ModSet.conflicts [⟨bOut, 0, sizeofTy prog.tags (.ptr (.int .i8))⟩] b o1 (sizeofTy prog.tags (.int .i8)) = false := by
      simp [ModSet.conflicts, beq_false_of_ne hneB.1.symm]
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
    refine wpt_var_lval (by rfl) ?_
    refine wpt_incDec rfl hrdOut4 hadd1 hwrO5 ?_
    refine wpt_deref_lval rfl ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_enum hlu_bool henumB ?_
    refine wpt_assign_scalar hconfB (castVal_i8_of_i32 _) hwr6 ?_
    refine wpt_discard ?_
    -- `*output++ = bVal ? 1 : 0;`
    have hrdO6 : Sem.readVal prog.tags m6 bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 1))) := by
      rw [readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdO5
    have hbo6 : m6.blocks bOut = some blkO5 := (hne6 _ hneB.1.symm).trans hbo5
    have hadd2 : applyBinary strict prog.tags m6 .add (.ptr b (Int64.ofInt (o1.toInt + 1))) (.ptr (.int .i8))
        (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 2)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 1).toInt = 1 by decide,
        evalPtrAdd_byte hb6 hszI8 (by rw [h1_64]; omega) (by rw [h1_64, hsz6]; omega), h1_plus_1]; rfl
    obtain ⟨m7, blkO7, hwrO7, hrdO7, _, _, _, _, hnb7, hne7⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo6 hpO5 hszO5 halO5 (Or.inr ⟨b, Int64.ofInt (o1.toInt + 2), rfl⟩)
    have hb7 : m7.blocks b = some blk6 := (hne7 _ hneB.1).trans hb6
    have hrdB7 : Sem.readVal prog.tags m7 bB 0 (.int .i32) = some (.int .i32 bVal) := by
      rw [readVal_of_block_eq' (hne7 _ hne13.symm), readVal_of_block_eq' (hne6 _ hneB.2.2.symm),
        readVal_of_block_eq' (hne5 _ hne13.symm)]; exact hrdB
    let bByte : UInt8 := if bVal == 0 then 0 else 1
    let bBit32 : BitVec 32 := BitVec.ofInt 32 (if bVal == 0 then 0 else 1)
    obtain ⟨m8, blk8, hwr8, _, hb8, hsz8, hp8, hal8, _, hby8, hnb8, hne8⟩ :=
      writeVal_i8_some (BitVec.ofInt 8 bBit32.toInt) hb7 hp6 (by rw [h1_64]; omega) (by rw [h1_64, hsz6]; omega)
    have hconfB2 : ModSet.conflicts [⟨bOut, 0, sizeofTy prog.tags (.ptr (.int .i8))⟩] b (Int64.ofInt (o1.toInt + 1)) (sizeofTy prog.tags (.int .i8)) = false := by
      simp [ModSet.conflicts, beq_false_of_ne hneB.1.symm]
    have hconfBVal : ModSet.conflicts [⟨bOut, 0, sizeofTy prog.tags (.ptr (.int .i8))⟩] bB 0 (sizeofTy prog.tags (.int .i32)) = false := by
      simp [ModSet.conflicts, beq_false_of_ne hne13]
    have htrB : isTruthy (.int .i32 bVal) = some (decide (bVal ≠ 0)) := by
      unfold isTruthy; simp only [Option.some.injEq]
      by_cases h : bVal = 0
      · subst h; decide
      · have hne : bVal.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
        rw [decide_eq_true h]
        change (!(bVal.toNat == 0)) = true
        rw [beq_false_of_ne hne]; rfl
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
    refine wpt_var_lval (by rfl) ?_
    refine wpt_incDec rfl hrdO6 hadd2 hwrO7 ?_
    refine wpt_deref_lval rfl ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial hconfBVal hrdB7 ?_
    refine wpt_cond htrB ?_
    have hcondStep : WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.int .i32 bBit32) (.int .i32)) [.assignRhsF .eq b (Int64.ofInt (o1.toInt + 1)) (.int .i8)]) .discard [])
          (("bVal", bB, .int .i32) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
            (prog.fnStatics "AMF_EncodeBoolean" ++ prog.globalEnv)) [] m7 os
          (.stmts [.returnStmt (some (.var "output"))]
            (.blockEnd (("bVal", bB, .int .i32) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
              (prog.fnStatics "AMF_EncodeBoolean" ++ prog.globalEnv)) [bB, bEnd, bOut]
              (.callFrame env0 blks0 (.ptr (.int .i8)) amfTU_fn_AMF_EncodeBoolean.body fs rctx k0)))) Φ := by
      refine wpt_assign_scalar rfl (castVal_i8_of_i32 _) hwr8 ?_
      refine wpt_discard ?_
      have hrdO8 : Sem.readVal prog.tags m8 bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 2))) := by
        rw [readVal_of_block_eq' (hne8 _ hneB.1.symm)]; exact hrdO7
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hrdO8 ?_
      refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_
      have hbm' : ((m8.freeStack []).freeStack [bB, bEnd, bOut]).blocks b = some blk8 := by
        rw [freeStack_blocks_of_not_mem (by simp [hneB.1, hneB.2.1, hneB.2.2]),
          freeStack_blocks_of_not_mem (by simp)]; exact hb8
      refine hkOk b o1 o2 blk _ blk8 rfl rfl hbOrig hp4 ho1lo hroom ho2hi
        (by simp only [Props.freeStack_nextBlock, hnb8, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hbm' (hsz8.trans hsz6) hp8 (hal8.trans hal6)
        (fun x hx hxb => ?_) (fun i hi => ?_) ?_
      · have hltx : x < m.nextBlock := by
          cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
        have hnex : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bB :=
          ⟨by rw [hbOut]; exact Nat.ne_of_lt hltx,
           by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltx 1,
           by rw [hbB, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltx 2⟩
        rw [freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2.1, hnex.2.2]),
          freeStack_blocks_of_not_mem (by simp), hne8 _ hxb, hne7 _ hnex.1, hne6 _ hxb, hne5 _ hnex.1,
          hne4 _ hnex.2.2, hne3 _ hnex.2.1, hne2 _ hnex.1]
      · have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
        rw [hby8 i, htn1, ite_eq_right (by omega), hby6 i, ite_eq_right (by omega)]
      · unfold Mem.readBytes
        have hin2 : Mem.inBounds blk8 o1 2 = true := by rw [inBounds_iff, hsz8, hsz6]; omega
        simp only [hbm', hin2, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blk8.bytes (o1.toInt.toNat + 0), blk8.bytes (o1.toInt.toNat + 1)] = _
        have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
        simp only [Nat.add_zero, hby8, hby6, htn1, show o1.toInt.toNat ≠ o1.toInt.toNat + 1 by omega, ↓reduceIte]
        have hb1eq : UInt8.ofBitVec (BitVec.ofInt 8 (BitVec.ofInt 32 1).toInt) = 1 := by decide
        have hb2eq : UInt8.ofBitVec (BitVec.ofInt 8 bBit32.toInt) = (if bVal == 0 then 0 else 1) := by
          by_cases h0 : bVal = 0
          · subst h0; simp [bBit32]
          · have hbf : (bVal == 0) = false := beq_false_of_ne h0
            simp only [bBit32, hbf]; decide
        rw [hb1eq, hb2eq]
    by_cases h0 : bVal = 0
    · have hcondF : decide (bVal ≠ 0) = false := by simp [h0]
      rw [hcondF]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine WPTermSep.of_exprPure rfl ?_
      have heq0 : ofIntCast .i32 0 = .int .i32 bBit32 := by subst h0; rfl
      rw [heq0]; exact hcondStep
    · have hcondT : decide (bVal ≠ 0) = true := decide_eq_true h0
      rw [hcondT]; simp only [↓reduceIte]
      refine WPTermSep.of_exprPure rfl ?_
      have hbf : (bVal == 0) = false := beq_false_of_ne h0
      have heq1 : ofIntCast .i32 1 = .int .i32 bBit32 := by simp only [bBit32, hbf]; rfl
      rw [heq1]; exact hcondStep

theorem encodeBoolean_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeBoolean_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeBoolean_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeBoolean_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeBoolean" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeBoolean_contract.retTy rv ∧
        AMF_EncodeBoolean_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeBoolean" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeBoolean" b ∨
          AMF_EncodeBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, bValV, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases hlen
  obtain ⟨(bVal : BitVec 32), rfl⟩ : ValHasCTy (.int .i32) bValV := htyped _ _ (.tail _ (.tail _ (.head _)))
  have hvOut : output = .null ∨ ∃ b o, output = .ptr b o := htyped _ _ (.head _)
  have hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o := htyped _ _ (.tail _ (.head _))
  obtain ⟨hdisjOut, hOutBuf⟩ := hpre
  have hdisj : ∀ b, AMF_EncodeBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i32 bVal] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_EncodeBoolean_contract, writes, List.mem_singleton, exists_eq_left] at hm
    exact hdisjOut b hm
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeBoolean.params.map (·.ty)) false
      [(output, .void), (outend, .void), (.int .i32 bVal, .void)] = some [output, outend, .int .i32 bVal] := by
    simp only [amfTU_fn_AMF_EncodeBoolean, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal_ptr_self hvOut, castVal_ptr_self hvEnd, castVal_i32_self, bind, Option.bind, pure, Pure.pure,
      List.reverse, List.reverseAux]
  refine amf_empty_bridge (allowed := AMF_EncodeBoolean_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .i32 bVal])
    hInit hdbg hlg hdisj proto_AMF_EncodeBoolean ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_EncodeBoolean hInit hd hco hvOut hvEnd hOutBuf ?_ ?_
  · intro hfail m' hnb heq
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ⟨⟨by simp [hnb], fun x hx _ => by
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx⟩, Or.inl rfl, Or.inr ⟨hfail, rfl⟩⟩
  · intro b o1 o2 blk m' blk' rfl rfl _ _ _ hroom _ hnb _ _ _ _ heq _ hrb
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ⟨⟨by simp [hnb], fun x hx hna => ?_⟩,
      Or.inr ⟨_, _, rfl⟩, Or.inl ⟨b, o1, o2, rfl, rfl, hroom, rfl, ?_⟩⟩
    · have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeBoolean_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx hxb
    · rw [show m'.freeStack [] = m' from by cases m'; simp [Mem.freeStack]]
      have hbeq : (Int32.ofBitVec bVal == 0) = (bVal == 0) := by
        by_cases h0 : bVal = 0
        · subst h0; decide
        · have hf1 : (bVal == 0) = false := beq_false_of_ne h0
          have hf2 : (Int32.ofBitVec bVal == 0) = false := beq_false_of_ne (fun h => h0 (by
            have := congrArg Int32.toBitVec h; exact this))
          rw [hf1, hf2]
      rwa [hbeq]

/-! ## 11. `AMF_EncodeNumber` (Continuation-Polymorphic + Linked) -/

theorem wpt_call_EncodeNumber {prog : Prog} {env : Env} {m0 : Mem} {os0 : OSState} {ext : ExtHandler}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {output outend : Val} {bits : BitVec 64} {argVals : List (Val × CTy)}
    {Φ : Val → Mem → OSState → Prop}
    (hInit : AmfInit prog env m0 os0)
    (hd : stepDet prog strict s = some (.callFn "AMF_EncodeNumber" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_EncodeNumber argVals =
      some [output, outend, .int .u64 bits])
    (hvOut : output = .null ∨ ∃ b o, output = .ptr b o)
    (hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o)
    (hOutBuf : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧
        0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int))
    (hkFail : (∀ b o1 o2, output = .ptr b o1 → outend = .ptr b o2 → o2.toInt < o1.toInt + 9) →
      ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
        WPTermSep prog strict ext (.running (.expr (.ret (.rval .null (.ptr (.int .i8))) fs) rctx []) env0 blks0 m' os k0) Φ)
    (hkOk : ∀ b o1 o2 blk m' blk',
      output = .ptr b o1 → outend = .ptr b o2 → m.blocks b = some blk → blk.perm = .rw →
      0 ≤ o1.toInt → o1.toInt + 9 ≤ o2.toInt → o2.toInt ≤ (blk.size : Int) →
      m.nextBlock ≤ m'.nextBlock →
      m'.blocks b = some blk' → blk'.size = blk.size → blk'.perm = .rw → blk'.align = blk.align →
      (∀ x, (m.blocks x).isSome → x ≠ b → m'.blocks x = m.blocks x) →
      (∀ i, i < o1.toInt.toNat ∨ o1.toInt.toNat + 9 ≤ i → blk'.bytes i = blk.bytes i) →
      m'.readBytes b o1 1 = some [.byte 0] →
      BeBytes m' (.ptr b (Int64.ofInt (o1.toInt + 1))) 8 bits.toNat →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.ptr b (Int64.ofInt (o1.toInt + 9))) (.ptr (.int .i8))) fs) rctx [])
          env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict ext s Φ := by
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  refine wpt_call_internal (fn := amfTU_fn_AMF_EncodeNumber) hd (hInit.2.2.1 ▸ fn_AMF_EncodeNumber) hco (pushCallParams_ptr2_f64_exists hvOut hvEnd)
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bOut, m2, hbOut, hnb2, hrdOut, hblkOut2, hne2, hpush1⟩ := pushCallParams_ptr_step_rw (el := .int .i8) hvOut hpush
  obtain ⟨bEnd, m3, hbEnd, hnb3, hrdEnd, hne3, hpush2⟩ := pushCallParams_ptr_step (el := .int .i8) hvEnd hpush1
  obtain ⟨bD, m4, hbD, hnb4, _, hrbD, hblkD4, hne4, hpush3⟩ := pushCallParams_f64_step hpush2
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m4 = m1 := by simpa [pushCallParams] using hpush3
  have hne12 : bOut ≠ bEnd := by rw [hbOut, hbEnd, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne13 : bOut ≠ bD := by rw [hbOut, hbD, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
  have hne23 : bEnd ≠ bD := by rw [hbEnd, hbD, hnb3]; exact Nat.ne_of_lt (by omega)
  have hrdOut4 : Sem.readVal prog.tags m4 bOut 0 (.ptr (.int .i8)) = some output := by
    rw [readVal_of_block_eq' (hne4 _ hne13), readVal_of_block_eq' (hne3 _ hne12)]; exact hrdOut
  have hrdEnd4 : Sem.readVal prog.tags m4 bEnd 0 (.ptr (.int .i8)) = some outend := by
    rw [readVal_of_block_eq' (hne4 _ hne23)]; exact hrdEnd
  have hOutBuf4 : output = .null ∨ outend = .null ∨
      ∃ b o1 o2 blk, output = .ptr b o1 ∧ outend = .ptr b o2 ∧
        m4.blocks b = some blk ∧ blk.perm = .rw ∧
        0 ≤ o1.toInt ∧ o1.toInt ≤ (blk.size : Int) ∧ 0 ≤ o2.toInt ∧ o2.toInt ≤ (blk.size : Int) := by
    rcases hOutBuf with h | h | ⟨b, o1, o2, blk, h1, h2, hb, hp, h3, h4, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hlt := C99.Proof.lt_nextBlock_of_some hb
      have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bD :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
         by rw [hbD, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
      exact Or.inr (Or.inr ⟨b, o1, o2, blk, h1, h2,
        (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans hb)), hp, h3, h4, h5, h6⟩)
  refine WPTermSep.of_det rfl ?_
  have h1plus8 : applyBinary strict prog.tags m4 .add (ofIntCast .i32 1) (.int .i32) (ofIntCast .i32 8) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 9), .int .i32) := by
    unfold applyBinary; simp only [CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
  refine wpt_outbuf_guard hvOut hOutBuf4 ?_ ?_ hrdOut4 hrdEnd4
    (kExpr := .binary .add (.lit 1 .i32 .none .dec none) (.lit 8 .i32 .none .dec none)) (k := 9) (by decide)
    (fun _ _ _ hw => WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (wpt_bin h1plus8 hw))))) ?_ ?_
  · rfl
  · rfl
  · intro hfail
    refine hkFail hfail _ (by simp only [Props.freeStack_nextBlock, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
    have hlt : x < m.nextBlock := by
      cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
    have hne : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bD :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
       by rw [hbD, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
    rw [freeStack_blocks_of_not_mem (by simp [hne.1, hne.2.1, hne.2.2]),
      freeStack_blocks_of_not_mem (by simp), hne4 _ hne.2.2, hne3 _ hne.2.1, hne2 _ hne.1]
  · intro b o1 o2 blk rfl rfl hb4 hp4 ho1lo hroom ho2hi
    have hbOrig : m.blocks b = some blk := by
      rcases hOutBuf with h | h | ⟨b', o1', o2', blk', h1, h2, hb0, _⟩
      · cases h
      · cases h
      · cases h1; cases h2
        have hlt := C99.Proof.lt_nextBlock_of_some hb0
        have hne : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bD :=
          ⟨by rw [hbOut]; exact Nat.ne_of_lt hlt,
           by rw [hbEnd, hnb2]; exact blk_lt_ne_add hlt 1,
           by rw [hbD, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
        have heq : m4.blocks b = m.blocks b := (hne4 _ hne.2.2).trans ((hne3 _ hne.2.1).trans ((hne2 _ hne.1).trans rfl))
        rw [heq, hb0] at hb4; cases hb4; exact hb0
    have hltB := C99.Proof.lt_nextBlock_of_some hbOrig
    have hneB : b ≠ bOut ∧ b ≠ bEnd ∧ b ≠ bD :=
      ⟨by rw [hbOut]; exact Nat.ne_of_lt hltB,
       by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltB 1,
       by rw [hbD, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltB 2⟩
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have hszU8 : sizeofTy prog.tags (.int .u8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have hszPU8 : max 1 (sizeofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold sizeofTy sizeofAux; rfl
    have halPU8 : max 1 (alignofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold alignofTy alignofAux; rfl
    obtain ⟨blkO2, hbo2, hszO, hpO, halO⟩ := hblkOut2
    have hbo4 : m4.blocks bOut = some blkO2 := (hne4 _ hne13).trans ((hne3 _ hne12).trans hbo2)
    have h1_64 : (Int64.ofInt (o1.toInt + 1)).toInt = o1.toInt + 1 := int64_add_nat_toInt (k := 1) ho1lo (by omega) blk.sizeLt
    -- `*output++ = AMF_NUMBER;`
    have hadd1 : applyBinary strict prog.tags m4 .add (.ptr b o1) (.ptr (.int .i8)) (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
        some (.ptr b (Int64.ofInt (o1.toInt + 1)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 1).toInt = 1 by decide, evalPtrAdd_byte hb4 hszI8 (by omega) (by omega)]; rfl
    obtain ⟨m5, blkO5, hwrO5, hrdO5, hbo5, hszO5, hpO5, halO5, hnb5, hne5⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .i8) hbo4 hpO hszO halO (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), rfl⟩)
    have hb5 : m5.blocks b = some blk := (hne5 _ hneB.1).trans hb4
    obtain ⟨m6, blk6, hwr6, _, hb6, hsz6, hp6, hal6, _, hby6, hnb6, hne6⟩ :=
      writeVal_i8_some (BitVec.ofInt 8 (BitVec.ofInt 32 0).toInt) hb5 hp4 ho1lo (by omega)
    have hlu_num : (("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
        (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv)).lookup "AMF_NUMBER" = none := by
      rw [hstat, List.nil_append, hgenv]
      have h1 : ("AMF_NUMBER" == "dVal") = false := by decide
      have h2 : ("AMF_NUMBER" == "outend") = false := by decide
      have h3 : ("AMF_NUMBER" == "output") = false := by decide
      simp only [List.lookup, h1, h2, h3]; exact hno "AMF_NUMBER" (by decide)
    have henumN : enumConst? prog.tags "AMF_NUMBER" = some 0 := by rw [htags]; exact enumConst_AMF_NUMBER
    have hconfB : ModSet.conflicts [⟨bOut, 0, sizeofTy prog.tags (.ptr (.int .i8))⟩] b o1 (sizeofTy prog.tags (.int .i8)) = false := by
      simp [ModSet.conflicts, beq_false_of_ne hneB.1.symm]
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
    refine wpt_var_lval (by rfl) ?_
    refine wpt_incDec rfl hrdOut4 hadd1 hwrO5 ?_
    refine wpt_deref_lval rfl ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_var_enum hlu_num henumN ?_
    refine wpt_assign_scalar hconfB (castVal_i8_of_i32 _) hwr6 ?_
    refine wpt_discard ?_
    -- Enter inner block `{ unsigned char * ci; unsigned char * co; ci = ...; co = ...; co[0..7] = ci[7..0]; }`
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
    refine wpt_local_uninit rfl rfl (by rw [hszPU8]; decide) (by rw [halPU8]; decide) fun baseCi bCi m7 hbaCi hallCi => ?_
    obtain ⟨hbCi, hnb7, hblkCi7', hne7⟩ := alloc_eq_prop hallCi
    have hblkCi7 : ∃ blkCi, m7.blocks bCi = some blkCi ∧ blkCi.size = 8 ∧ blkCi.perm = .rw ∧ blkCi.align = 8 :=
      ⟨_, hblkCi7', hszPU8, rfl, halPU8⟩
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
    refine wpt_local_uninit rfl rfl (by rw [hszPU8]; decide) (by rw [halPU8]; decide) fun baseCo bCo m8 hbaCo hallCo => ?_
    obtain ⟨hbCo, hnb8, hblkCo8', hne8⟩ := alloc_eq_prop hallCo
    have hblkCo8 : ∃ blkCo, m8.blocks bCo = some blkCo ∧ blkCo.size = 8 ∧ blkCo.perm = .rw ∧ blkCo.align = 8 :=
      ⟨_, hblkCo8', hszPU8, rfl, halPU8⟩
    have hneCiCo : bCi ≠ bCo := by rw [hbCi, hbCo, hnb7]; exact Nat.ne_of_lt (by omega)
    have hneOutCi : bOut ≠ bCi := by rw [hbOut, hbCi, hnb6, hnb5, hnb4, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
    have hneOutCo : bOut ≠ bCo := by rw [hbOut, hbCo, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2]; exact Nat.ne_of_lt (by omega)
    have hneEndCi : bEnd ≠ bCi := by rw [hbEnd, hbCi, hnb6, hnb5, hnb4, hnb3]; exact Nat.ne_of_lt (by omega)
    have hneEndCo : bEnd ≠ bCo := by rw [hbEnd, hbCo, hnb7, hnb6, hnb5, hnb4, hnb3]; exact Nat.ne_of_lt (by omega)
    have hneDCi : bD ≠ bCi := by rw [hbD, hbCi, hnb6, hnb5, hnb4]; exact Nat.ne_of_lt (by omega)
    have hneDCo : bD ≠ bCo := by rw [hbD, hbCo, hnb7, hnb6, hnb5, hnb4]; exact Nat.ne_of_lt (by omega)
    have hneBCi : b ≠ bCi := by rw [hbCi, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hltB 3
    have hneBCo : b ≠ bCo := by rw [hbCo, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hltB 4
    -- `ci = (unsigned char *)&dVal;`
    obtain ⟨blkCi, hCi7, hszCi, hpCi, halCi⟩ := hblkCi7
    have hCi8 : m8.blocks bCi = some blkCi := (hne8 _ hneCiCo).trans hCi7
    obtain ⟨m9, _, hwrCi9, hrdCi9, _, _, _, _, hnb9, hne9⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .u8) hCi8 hpCi hszCi halCi (Or.inr ⟨bD, 0, rfl⟩)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_)))
    refine wpt_var_lval (by rfl) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_lval (by rfl) ?_
    refine WPTermSep.of_exprPure rfl ?_
    refine wpt_cast (castVal_ptr_self (Or.inr ⟨bD, 0, rfl⟩)) ?_
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨bD, 0, rfl⟩)) hwrCi9 ?_
    refine wpt_discard ?_
    -- `co = (unsigned char *)output;`
    obtain ⟨blkCo, hCo8, hszCo, hpCo, halCo⟩ := hblkCo8
    have hCo9 : m9.blocks bCo = some blkCo := (hne9 _ hneCiCo.symm).trans hCo8
    have hrdO9 : Sem.readVal prog.tags m9 bOut 0 (.ptr (.int .i8)) = some (.ptr b (Int64.ofInt (o1.toInt + 1))) := by
      rw [readVal_of_block_eq' (hne9 _ hneOutCi), readVal_of_block_eq' (hne8 _ hneOutCo),
        readVal_of_block_eq' (hne7 _ hneOutCi), readVal_of_block_eq' (hne6 _ hneB.1.symm)]; exact hrdO5
    obtain ⟨m10, _, hwrCo10, hrdCo10, _, _, _, _, hnb10, hne10⟩ :=
      writeVal_stack_ptr_update (tags := prog.tags) (el := .int .u8) hCo9 hpCo hszCo halCo
        (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), rfl⟩)
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_var_lval (by rfl) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdO9 ?_
    refine wpt_cast (castVal_ptr_self (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), rfl⟩)) ?_
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨b, Int64.ofInt (o1.toInt + 1), rfl⟩)) hwrCo10 ?_
    refine wpt_discard ?_
    -- Extract bytes of `bD` from `hrbD`
    obtain ⟨blkD, hbD4, hszD4, _⟩ := hblkD4
    have hbyD : ∀ j (hj : j < 8), blkD.bytes j = .byte (UInt8.ofNat ((bits.toNat >>> (8 * j)) % 256)) := by
      intro j hj
      unfold Mem.readBytes at hrbD
      have hinD : Mem.inBounds blkD 0 8 = true := by rw [inBounds_iff, hszD4]; decide
      simp only [hbD4, hinD, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hrbD
      have hget := congrArg (fun l => l[j]?) hrbD
      simp only [List.getElem?_map, List.getElem?_range hj, Int64.toInt_zero, Int.toNat_zero, Nat.zero_add,
        Option.map_some] at hget
      rw [List.getElem?_eq_getElem (by rw [encodeInt_length (k := .u64) (v := bits)]; exact hj), encodeInt_u64_get bits j hj] at hget
      exact Option.some.inj hget
    -- Helper for one byte-copy statement `co[dst] = ci[src];` inside the inner block
    let u (i : Nat) : UInt8 := UInt8.ofNat ((bits.toNat >>> (8 * i)) % 256)
    have hstepCopy : ∀ {mA : Mem} {blkBA : Block} (dst src : Nat) {rest : List CStmt}
        (hdst : dst < 8) (hsrc : src < 8)
        (hCiA : Sem.readVal prog.tags mA bCi 0 (.ptr (.int .u8)) = some (.ptr bD 0))
        (hCoA : Sem.readVal prog.tags mA bCo 0 (.ptr (.int .u8)) = some (.ptr b (Int64.ofInt (o1.toInt + 1))))
        (hDA : mA.blocks bD = some blkD)
        (hBA : mA.blocks b = some blkBA) (hszBA : blkBA.size = blk.size) (hpBA : blkBA.perm = .rw) (halBA : blkBA.align = blk.align),
        (∀ mB blkBB,
          mB.blocks b = some blkBB → blkBB.size = blk.size → blkBB.perm = .rw → blkBB.align = blk.align →
          (∀ i, blkBB.bytes i = if i = o1.toInt.toNat + 1 + dst then .byte (u src) else blkBA.bytes i) →
          mB.nextBlock = mA.nextBlock → (∀ x, x ≠ b → mB.blocks x = mA.blocks x) →
          WPTermSep prog strict ext
            (.running (.stmt .nop) (("co", bCo, .ptr (.int .u8)) :: ("ci", bCi, .ptr (.int .u8)) ::
              ("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
              (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv))
              [bCo, bCi] mB os
              (.stmts rest
                (.blockEnd (("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
                  (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv)) []
                  (.stmts [.returnStmt (some (.binary .add (.var "output") (.lit 8 .i32 .none .dec none)))]
                    (.blockEnd (("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
                      (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv)) [bD, bEnd, bOut]
                      (.callFrame env0 blks0 (.ptr (.int .i8)) amfTU_fn_AMF_EncodeNumber.body fs rctx k0)))))) Φ) →
        WPTermSep prog strict ext
          (.running (.stmt .nop) (("co", bCo, .ptr (.int .u8)) :: ("ci", bCi, .ptr (.int .u8)) ::
            ("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
            (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv))
            [bCo, bCi] mA os
            (.stmts (.expr (.assign .eq (.index (.var "co") (.lit dst .i32 .none .dec none))
              (.index (.var "ci") (.lit src .i32 .none .dec none))) :: rest)
              (.blockEnd (("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
                (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv)) []
                (.stmts [.returnStmt (some (.binary .add (.var "output") (.lit 8 .i32 .none .dec none)))]
                  (.blockEnd (("dVal", bD, .flt .f64) :: ("outend", bEnd, .ptr (.int .i8)) :: ("output", bOut, .ptr (.int .i8)) ::
                    (prog.fnStatics "AMF_EncodeNumber" ++ prog.globalEnv)) [bD, bEnd, bOut]
                    (.callFrame env0 blks0 (.ptr (.int .i8)) amfTU_fn_AMF_EncodeNumber.body fs rctx k0)))))) Φ := by
      intro mA blkBA dst src rest hdst hsrc hCiA hCoA hDA hBA hszBA hpBA halBA hk
      have hdst32 : (BitVec.ofInt 32 (dst : Int)).toInt = (dst : Int) :=
        BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
      have hsrc32 : (BitVec.ofInt 32 (src : Int)).toInt = (src : Int) :=
        BitVec.toInt_ofInt_eq_self (w := 32) (by decide) (by omega) (by omega)
      have hdst64 : (Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + (dst : Int))).toInt = o1.toInt + 1 + dst := by
        rw [h1_64]
        have : o1.toInt + 1 + (dst : Int) = ((o1.toInt.toNat + 1 + dst : Nat) : Int) := by omega
        rw [this, int64_ofNat_toInt (by have := blk.sizeLt; omega)]
      have hsrc64 : (Int64.ofInt ((0 : Int64).toInt + (src : Int))).toInt = (src : Int) := by
        rw [Int64.toInt_zero, Int.zero_add]; exact int64_ofNat_toInt (by unfold ptrDiffLimit; omega)
      have haddDst : evalPtrAdd strict prog.tags mA (.ptr b (Int64.ofInt (o1.toInt + 1))) (.int .u8) (BitVec.ofInt 32 dst).toInt =
          some (.ptr b (Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + (dst : Int)))) := by
        rw [hdst32]; exact evalPtrAdd_byte hBA hszU8 (by rw [h1_64]; omega) (by rw [h1_64, hszBA]; omega)
      have haddSrc : evalPtrAdd strict prog.tags mA (.ptr bD 0) (.int .u8) (BitVec.ofInt 32 src).toInt =
          some (.ptr bD (Int64.ofInt ((0 : Int64).toInt + (src : Int)))) := by
        rw [hsrc32]; exact evalPtrAdd_byte hDA hszU8 (by simp) (by simp [hszD4]; omega)
      have hrdSrc : Sem.readVal prog.tags mA bD (Int64.ofInt ((0 : Int64).toInt + (src : Int))) (.int .u8) =
          some (.int .u8 (u src).toBitVec) := by
        refine readVal_u8_at hDA (by rw [hsrc64]; omega) (by rw [hsrc64, hszD4]; omega) ?_
        have : (Int64.ofInt ((0 : Int64).toInt + (src : Int))).toInt.toNat = src := by rw [hsrc64]; omega
        rw [this]; exact hbyD src hsrc
      obtain ⟨mB, blkBB, hwrB, _, hBB, hszBB, hpBB, halBB, _, hbyB, hnbB, hneB⟩ :=
        writeVal_u8_some (u src).toBitVec hBA hpBA (by rw [hdst64]; omega) (by rw [hdst64, hszBA]; omega)
      refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
      refine wpt_var_rval (by rfl) trivial rfl hCoA ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_index_lval rfl haddDst ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_var_rval (by rfl) trivial rfl hCiA ?_
      refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
      refine wpt_index_rval rfl haddSrc trivial rfl hrdSrc ?_
      refine wpt_assign_scalar rfl (castVal_u8_self _) hwrB ?_
      refine wpt_discard ?_
      refine hk mB blkBB hBB (hszBB.trans hszBA) hpBB (halBB.trans halBA) (fun i => ?_) hnbB hneB
      have htn : (Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + (dst : Int))).toInt.toNat = o1.toInt.toNat + 1 + dst := by
        rw [hdst64]; omega
      rw [hbyB i, htn]
    have hCi10 : Sem.readVal prog.tags m10 bCi 0 (.ptr (.int .u8)) = some (.ptr bD 0) := by
      rw [readVal_of_block_eq' (hne10 _ hneCiCo)]; exact hrdCi9
    have hD10 : m10.blocks bD = some blkD :=
      (hne10 _ hneDCo).trans ((hne9 _ hneDCi).trans ((hne8 _ hneDCo).trans
        ((hne7 _ hneDCi).trans ((hne6 _ hneB.2.2.symm).trans ((hne5 _ hne13.symm).trans hbD4)))))
    have hB10 : m10.blocks b = some blk6 :=
      (hne10 _ hneBCo).trans ((hne9 _ hneBCi).trans ((hne8 _ hneBCo).trans ((hne7 _ hneBCi).trans hb6)))
    refine hstepCopy 0 7 (by decide) (by decide) hCi10 hrdCo10 hD10 hB10 hsz6 hp6 hal6
      fun m11 blk11 hB11 hsz11 hp11 hal11 hby11 hnb11 hne11 => ?_
    refine hstepCopy 1 6 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne11 _ hneB.2.2.symm).trans hD10) hB11 hsz11 hp11 hal11
      fun m12 blk12 hB12 hsz12 hp12 hal12 hby12 hnb12 hne12 => ?_
    refine hstepCopy 2 5 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne12 _ hneBCi.symm), readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne12 _ hneBCo.symm), readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne12 _ hneB.2.2.symm).trans ((hne11 _ hneB.2.2.symm).trans hD10)) hB12 hsz12 hp12 hal12
      fun m13 blk13 hB13 hsz13 hp13 hal13 hby13 hnb13 hne13 => ?_
    refine hstepCopy 3 4 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne13 _ hneBCi.symm), readVal_of_block_eq' (hne12 _ hneBCi.symm), readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne13 _ hneBCo.symm), readVal_of_block_eq' (hne12 _ hneBCo.symm), readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne13 _ hneB.2.2.symm).trans ((hne12 _ hneB.2.2.symm).trans ((hne11 _ hneB.2.2.symm).trans hD10))) hB13 hsz13 hp13 hal13
      fun m14 blk14 hB14 hsz14 hp14 hal14 hby14 hnb14 hne14 => ?_
    refine hstepCopy 4 3 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne14 _ hneBCi.symm), readVal_of_block_eq' (hne13 _ hneBCi.symm), readVal_of_block_eq' (hne12 _ hneBCi.symm), readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne14 _ hneBCo.symm), readVal_of_block_eq' (hne13 _ hneBCo.symm), readVal_of_block_eq' (hne12 _ hneBCo.symm), readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne14 _ hneB.2.2.symm).trans ((hne13 _ hneB.2.2.symm).trans ((hne12 _ hneB.2.2.symm).trans ((hne11 _ hneB.2.2.symm).trans hD10)))) hB14 hsz14 hp14 hal14
      fun m15 blk15 hB15 hsz15 hp15 hal15 hby15 hnb15 hne15 => ?_
    refine hstepCopy 5 2 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne15 _ hneBCi.symm), readVal_of_block_eq' (hne14 _ hneBCi.symm), readVal_of_block_eq' (hne13 _ hneBCi.symm), readVal_of_block_eq' (hne12 _ hneBCi.symm), readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne15 _ hneBCo.symm), readVal_of_block_eq' (hne14 _ hneBCo.symm), readVal_of_block_eq' (hne13 _ hneBCo.symm), readVal_of_block_eq' (hne12 _ hneBCo.symm), readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne15 _ hneB.2.2.symm).trans ((hne14 _ hneB.2.2.symm).trans ((hne13 _ hneB.2.2.symm).trans ((hne12 _ hneB.2.2.symm).trans ((hne11 _ hneB.2.2.symm).trans hD10))))) hB15 hsz15 hp15 hal15
      fun m16 blk16 hB16 hsz16 hp16 hal16 hby16 hnb16 hne16 => ?_
    refine hstepCopy 6 1 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne16 _ hneBCi.symm), readVal_of_block_eq' (hne15 _ hneBCi.symm), readVal_of_block_eq' (hne14 _ hneBCi.symm), readVal_of_block_eq' (hne13 _ hneBCi.symm), readVal_of_block_eq' (hne12 _ hneBCi.symm), readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne16 _ hneBCo.symm), readVal_of_block_eq' (hne15 _ hneBCo.symm), readVal_of_block_eq' (hne14 _ hneBCo.symm), readVal_of_block_eq' (hne13 _ hneBCo.symm), readVal_of_block_eq' (hne12 _ hneBCo.symm), readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne16 _ hneB.2.2.symm).trans ((hne15 _ hneB.2.2.symm).trans ((hne14 _ hneB.2.2.symm).trans ((hne13 _ hneB.2.2.symm).trans ((hne12 _ hneB.2.2.symm).trans ((hne11 _ hneB.2.2.symm).trans hD10)))))) hB16 hsz16 hp16 hal16
      fun m17 blk17 hB17 hsz17 hp17 hal17 hby17 hnb17 hne17 => ?_
    refine hstepCopy 7 0 (by decide) (by decide)
      (by rw [readVal_of_block_eq' (hne17 _ hneBCi.symm), readVal_of_block_eq' (hne16 _ hneBCi.symm), readVal_of_block_eq' (hne15 _ hneBCi.symm), readVal_of_block_eq' (hne14 _ hneBCi.symm), readVal_of_block_eq' (hne13 _ hneBCi.symm), readVal_of_block_eq' (hne12 _ hneBCi.symm), readVal_of_block_eq' (hne11 _ hneBCi.symm)]; exact hCi10)
      (by rw [readVal_of_block_eq' (hne17 _ hneBCo.symm), readVal_of_block_eq' (hne16 _ hneBCo.symm), readVal_of_block_eq' (hne15 _ hneBCo.symm), readVal_of_block_eq' (hne14 _ hneBCo.symm), readVal_of_block_eq' (hne13 _ hneBCo.symm), readVal_of_block_eq' (hne12 _ hneBCo.symm), readVal_of_block_eq' (hne11 _ hneBCo.symm)]; exact hrdCo10)
      ((hne17 _ hneB.2.2.symm).trans ((hne16 _ hneB.2.2.symm).trans ((hne15 _ hneB.2.2.symm).trans ((hne14 _ hneB.2.2.symm).trans ((hne13 _ hneB.2.2.symm).trans ((hne12 _ hneB.2.2.symm).trans ((hne11 _ hneB.2.2.symm).trans hD10))))))) hB17 hsz17 hp17 hal17
      fun m18 blk18 hB18 hsz18 hp18 hal18 hby18 hnb18 hne18 => ?_
    -- Exit inner block & execute `return output + 8;`
    have hO18 : Sem.readVal prog.tags (m18.freeStack [bCo, bCi]) bOut 0 (.ptr (.int .i8)) =
        some (.ptr b (Int64.ofInt (o1.toInt + 1))) := by
      rw [readVal_of_block_eq' (freeStack_blocks_of_not_mem (by simp [hneOutCi, hneOutCo])),
        readVal_of_block_eq' (hne18 _ hneB.1.symm), readVal_of_block_eq' (hne17 _ hneB.1.symm),
        readVal_of_block_eq' (hne16 _ hneB.1.symm), readVal_of_block_eq' (hne15 _ hneB.1.symm),
        readVal_of_block_eq' (hne14 _ hneB.1.symm), readVal_of_block_eq' (hne13 _ hneB.1.symm),
        readVal_of_block_eq' (hne12 _ hneB.1.symm), readVal_of_block_eq' (hne11 _ hneB.1.symm),
        readVal_of_block_eq' (hne10 _ hneOutCo)]; exact hrdO9
    have hB18f : (m18.freeStack [bCo, bCi]).blocks b = some blk18 := by
      rw [freeStack_blocks_of_not_mem (by simp [hneBCi, hneBCo])]; exact hB18
    have h1_plus_8 : Int64.ofInt ((Int64.ofInt (o1.toInt + 1)).toInt + 8) = Int64.ofInt (o1.toInt + 9) := by
      rw [h1_64, Int.add_assoc]; rfl
    have hadd8 : applyBinary strict prog.tags (m18.freeStack [bCo, bCi]) .add (.ptr b (Int64.ofInt (o1.toInt + 1))) (.ptr (.int .i8))
        (ofIntCast .i32 8) (.int .i32) = some (.ptr b (Int64.ofInt (o1.toInt + 9)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, ofIntCast, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 8).toInt = 8 by decide,
        evalPtrAdd_byte hB18f hszI8 (by rw [h1_64]; omega) (by rw [h1_64, hsz18]; omega), h1_plus_8]; rfl
    refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_))))
    refine wpt_var_rval (by rfl) trivial rfl hO18 ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin hadd8 ?_
    refine wpt_return_callFrame rfl rfl rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ?_
    have hbm' : (((m18.freeStack [bCo, bCi]).freeStack []).freeStack [bD, bEnd, bOut]).blocks b = some blk18 := by
      rw [freeStack_blocks_of_not_mem (by simp [hneB.1, hneB.2.1, hneB.2.2]),
        freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneBCi, hneBCo])]; exact hB18
    refine hkOk b o1 o2 blk _ blk18 rfl rfl hbOrig hp4 ho1lo hroom ho2hi
      (by simp only [Props.freeStack_nextBlock, hnb18, hnb17, hnb16, hnb15, hnb14, hnb13, hnb12, hnb11, hnb10, hnb9, hnb8, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hbm' hsz18 hp18 hal18
      (fun x hx hxb => ?_) (fun i hi => ?_) ?_ ?_
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bOut ∧ x ≠ bEnd ∧ x ≠ bD ∧ x ≠ bCi ∧ x ≠ bCo :=
        ⟨by rw [hbOut]; exact Nat.ne_of_lt hltx,
         by rw [hbEnd, hnb2]; exact blk_lt_ne_add hltx 1,
         by rw [hbD, hnb3, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltx 2,
         by rw [hbCi, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hltx 3,
         by rw [hbCo, hnb7, hnb6, hnb5, hnb4, hnb3, hnb2, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact blk_lt_ne_add hltx 4⟩
      rw [freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2.1, hnex.2.2.1]),
        freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hnex.2.2.2.1, hnex.2.2.2.2]),
        hne18 _ hxb, hne17 _ hxb, hne16 _ hxb, hne15 _ hxb, hne14 _ hxb, hne13 _ hxb, hne12 _ hxb, hne11 _ hxb,
        hne10 _ hnex.2.2.2.2, hne9 _ hnex.2.2.2.1, hne8 _ hnex.2.2.2.2, hne7 _ hnex.2.2.2.1,
        hne6 _ hxb, hne5 _ hnex.1, hne4 _ hnex.2.2.1, hne3 _ hnex.2.1, hne2 _ hnex.1]
    · rw [hby18 i, ite_eq_right (by omega), hby17 i, ite_eq_right (by omega), hby16 i, ite_eq_right (by omega),
        hby15 i, ite_eq_right (by omega), hby14 i, ite_eq_right (by omega), hby13 i, ite_eq_right (by omega),
        hby12 i, ite_eq_right (by omega), hby11 i, ite_eq_right (by omega), hby6 i, ite_eq_right (by omega)]
    · unfold Mem.readBytes
      have hin1 : Mem.inBounds blk18 o1 1 = true := by rw [inBounds_iff, hsz18]; omega
      simp only [hbm', hin1, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
      change [blk18.bytes (o1.toInt.toNat + 0)] = _
      simp only [Nat.add_zero, hby18, hby17, hby16, hby15, hby14, hby13, hby12, hby11, hby6]
      have hneq : ∀ k : Nat, o1.toInt.toNat ≠ o1.toInt.toNat + 1 + k := fun k => by omega
      simp only [hneq, show o1.toInt.toNat ≠ o1.toInt.toNat + 1 by omega, ↓reduceIte]
      have hz : UInt8.ofBitVec (BitVec.ofInt 8 (BitVec.ofInt 32 0).toInt) = 0 := by decide
      rw [hz]
    · refine ⟨b, Int64.ofInt (o1.toInt + 1), [u 7, u 6, u 5, u 4, u 3, u 2, u 1, u 0], rfl, ?_, rfl, encodeInt_u64_rev_be bits⟩
      unfold Mem.readBytes
      have hin8 : Mem.inBounds blk18 (Int64.ofInt (o1.toInt + 1)) 8 = true := by
        rw [inBounds_iff, h1_64, hsz18]; omega
      simp only [hbm', hin8, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
      have htn1 : (Int64.ofInt (o1.toInt + 1)).toInt.toNat = o1.toInt.toNat + 1 := by rw [h1_64]; omega
      change [blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 0),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 1),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 2),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 3),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 4),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 5),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 6),
              blk18.bytes ((Int64.ofInt (o1.toInt + 1)).toInt.toNat + 7)] = _
      rw [htn1]
      simp [hby18, hby17, hby16, hby15, hby14, hby13, hby12, hby11]

theorem encodeNumber_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_EncodeNumber_contract.paramTys.length)
    (htyped : ∀ ty v, (ty, v) ∈ AMF_EncodeNumber_contract.paramTys.zip args → ValHasCTy ty v)
    (hpre : AMF_EncodeNumber_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_EncodeNumber" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_EncodeNumber_contract.retTy rv ∧
        AMF_EncodeNumber_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_EncodeNumber" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_EncodeNumber" b ∨
          AMF_EncodeNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨output, outend, dVal, rfl⟩ : ∃ a b c, args = [a, b, c] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases hlen
  obtain ⟨⟨hdisjOut, hOutBuf⟩, bits, rfl⟩ := hpre
  have hvOut : output = .null ∨ ∃ b o, output = .ptr b o := htyped _ _ (.head _)
  have hvEnd : outend = .null ∨ ∃ b o, outend = .ptr b o := htyped _ _ (.tail _ (.head _))
  have hdisj : ∀ b, AMF_EncodeNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .u64 bits] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_EncodeNumber_contract, writes, List.mem_singleton, exists_eq_left] at hm
    exact hdisjOut b hm
  have hco : coerceCallArgs m (amfTU_fn_AMF_EncodeNumber.params.map (·.ty)) false
      [(output, .void), (outend, .void), (.int .u64 bits, .void)] = some [output, outend, .int .u64 bits] := by
    simp only [amfTU_fn_AMF_EncodeNumber, List.map, coerceCallArgs, Bool.false_eq_true, ↓reduceIte,
      List.length, beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      castVal_ptr_self hvOut, castVal_ptr_self hvEnd, castVal_f64_u64, bind, Option.bind, pure, Pure.pure,
      List.reverse, List.reverseAux]
  refine amf_empty_bridge (allowed := AMF_EncodeNumber_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [output, outend, .int .u64 bits])
    hInit hdbg hlg hdisj proto_AMF_EncodeNumber ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_EncodeNumber hInit hd hco hvOut hvEnd hOutBuf ?_ ?_
  · intro hfail m' hnb heq
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inl rfl)) ⟨⟨by simp [hnb], fun x hx _ => by
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx⟩, Or.inl rfl, Or.inr ⟨hfail, rfl⟩⟩
  · intro b o1 o2 blk m' blk' rfl rfl _ _ _ hroom _ hnb _ _ _ _ heq _ htag hbe
    refine wpt_return_stop rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) ⟨⟨by simp [hnb], fun x hx hna => ?_⟩,
      Or.inr ⟨_, _, rfl⟩, Or.inl ⟨b, o1, o2, bits, rfl, rfl, rfl, hroom, rfl, ?_, ?_⟩⟩
    · have hxb : x ≠ b := fun h => hna (by subst h; simp [AMF_EncodeNumber_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp)]; exact heq x hx hxb
    · rwa [show m'.freeStack [] = m' from by cases m'; simp [Mem.freeStack]]
    · rwa [show m'.freeStack [] = m' from by cases m'; simp [Mem.freeStack]]

/-! ## 12. `AMF_DecodeString` & `AMF_DecodeLongString` (with `wpt_call_DecodeInt16/32`) -/

theorem wpt_call_DecodeInt16 {prog : Prog} {ext : ExtHandler}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {bd : BlockId} {od : Int64} {blkd : Block} {b0 b1 : UInt8} {argVals : List (Val × CTy)}
    {Φ : Val → Mem → OSState → Prop}
    (hfn : prog.fns "AMF_DecodeInt16" = some amfTU_fn_AMF_DecodeInt16)
    (hd : stepDet prog strict s = some (.callFn "AMF_DecodeInt16" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_DecodeInt16 argVals = some [.ptr bd od])
    (hbd : m.blocks bd = some blkd) (hlo : 0 ≤ od.toInt) (hhi : od.toInt.toNat + 2 ≤ blkd.size)
    (hb0 : blkd.bytes od.toInt.toNat = .byte b0) (hb1 : blkd.bytes (od.toInt.toNat + 1) = .byte b1)
    (hk : ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.int .u16 (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat))) (.int .u16)) fs) rctx [])
          env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict ext s Φ := by
  refine wpt_call_internal hd hfn hco (pushCallParams_ptr_exists (Or.inr ⟨bd, od, rfl⟩))
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bData, m2, hbData, hnb2, hrdData, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := .const_ (.int .i8)) (Or.inr ⟨bd, od, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by simpa [pushCallParams] using hpush'
  have hszPU8 : max 1 (sizeofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold sizeofTy sizeofAux; rfl
  have halPU8 : max 1 (alignofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold alignofTy alignofAux; rfl
  have hszU16 : max 1 (sizeofTy prog.tags (.int .u16)) = 2 := by unfold sizeofTy sizeofAux; rfl
  have halU16 : max 1 (alignofTy prog.tags (.int .u16)) = 2 := by unfold alignofTy alignofAux; rfl
  have hszU8 : sizeofTy prog.tags (.int .u8) = 1 := by unfold sizeofTy sizeofAux; rfl
  -- `unsigned char * c = (unsigned char *)data;`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by rfl) trivial rfl hrdData ?_
  refine wpt_cast (castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)) ?_
  refine wpt_local_init (by rw [hszPU8]; decide) (by rw [halPU8]; decide) fun baseC bC m3 hbaC hallC => ?_
  obtain ⟨hbC, hnb3, _, _⟩ := alloc_eq_prop hallC
  have hbaC8 : baseC.toNat % 8 = 0 := by rwa [halPU8] at hbaC
  obtain ⟨m4, hwrC, hrdC4, _, hnb4, _, hne4⟩ :=
    writeVal_readVal_stack_ptr_rw (tags := prog.tags) (m := m2) (el := .int .u8) hbaC8 (Or.inr ⟨bd, od, rfl⟩)
  have hallC' : m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8 = (bC, m3) := by
    simpa [hszPU8, halPU8] using hallC
  have hwrC' : writePlace prog.tags m3 bC 0 (.ptr (.int .u8)) (.rval (.ptr bd od) (.ptr (.int .u8))) =
      some (.rval (.ptr bd od) (.ptr (.int .u8)), m4) := by
    dsimp only [writePlace, CTy.unqual]; rw [castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)]
    simp only [bind, Option.bind, pure, Pure.pure]
    have hm3 : m3 = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).2 := by
      rw [hallC']
    have hbC' : bC = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).1 := by
      rw [hallC']
    rw [hm3, hbC', hwrC]
  refine ⟨_, m4, hwrC', ?_⟩
  have hrdC4' : Sem.readVal prog.tags m4 bC 0 (.ptr (.int .u8)) = some (.ptr bd od) := by
    have hbC' : bC = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).1 := by rw [hallC']
    rwa [hbC']
  have hne4' : ∀ x, x ≠ bC → m4.blocks x = m2.blocks x := fun x hx => by
    have hbC' : bC = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).1 := by rw [hallC']
    exact hne4 x (hbC' ▸ hx)
  -- `unsigned short val;`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine wpt_local_uninit rfl rfl (by rw [hszU16]; decide) (by rw [halU16]; decide) fun baseV bV m5 hbaV hallV => ?_
  obtain ⟨hbV, hnb5, hblkV5', hne5⟩ := alloc_eq_prop hallV
  obtain ⟨blkV, hblkV5, hszV, hpV, halV⟩ : ∃ blkV, m5.blocks bV = some blkV ∧ blkV.size = 2 ∧ blkV.perm = .rw ∧ blkV.align = 2 :=
    ⟨_, hblkV5', hszU16, rfl, halU16⟩
  have hneCV : bC ≠ bV := by rw [hbC, hbV, hnb4]; exact blk_ne_add_pos _ (by decide)
  have hltD := C99.Proof.lt_nextBlock_of_some hbd
  have hneD : bd ≠ bData ∧ bd ≠ bC ∧ bd ≠ bV :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hltD,
     by rw [hbC, hnb2]; exact blk_lt_ne_add hltD 1,
     by rw [hbV, hnb4, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltD 2⟩
  have hbd5 : m5.blocks bd = some blkd := (hne5 _ hneD.2.2).trans ((hne4' _ hneD.2.1).trans ((hne2 _ hneD.1).trans hbd))
  have hrdC5 : Sem.readVal prog.tags m5 bC 0 (.ptr (.int .u8)) = some (.ptr bd od) := by
    rw [readVal_of_block_eq' (hne5 _ hneCV)]; exact hrdC4'
  -- `val = (c[0] << 8) | c[1];`
  have h0_64 : Int64.ofInt (od.toInt + 0) = od := by rw [Int.add_zero, Props.int64_ofInt_toInt]
  have h1_64 : (Int64.ofInt (od.toInt + 1)).toInt = od.toInt + 1 := int64_add_nat_toInt (k := 1) hlo (by omega) blkd.sizeLt
  have hrdB0 : Sem.readVal prog.tags m5 bd (Int64.ofInt (od.toInt + 0)) (.int .u8) = some (.int .u8 b0.toBitVec) := by
    rw [h0_64]; exact readVal_u8_at hbd5 hlo (by omega) hb0
  have hrdB1 : Sem.readVal prog.tags m5 bd (Int64.ofInt (od.toInt + 1)) (.int .u8) = some (.int .u8 b1.toBitVec) := by
    refine readVal_u8_at hbd5 (by rw [h1_64]; omega) (by rw [h1_64]; omega) ?_
    have : (Int64.ofInt (od.toInt + 1)).toInt.toNat = od.toInt.toNat + 1 := by rw [h1_64]; omega
    rw [this]; exact hb1
  have hshl : applyBinary strict prog.tags m5 .shl (.int .u8 b0.toBitVec) (CTy.int .u8).decay (ofIntCast .i32 8) (.int .i32) =
      some (.int .i32 (BitVec.ofInt 32 (b0.toNat * 256)), .int .i32) := by
    have hb0lt : b0.toNat < 256 := b0.toBitVec.isLt
    have hge : -(2 ^ 31 : Int) ≤ (b0.toBitVec.toNat : Int) * 256 := by change _ ≤ (b0.toNat : Int) * 256; omega
    have hle : (b0.toBitVec.toNat : Int) * 256 ≤ 2 ^ 31 - 1 := by change (b0.toNat : Int) * 256 ≤ _; omega
    have h0' : (0 : Int) ≤ (b0.toBitVec.toNat : Int) := Int.natCast_nonneg _
    have hr : (decide (-(2 ^ 31 : Int) ≤ (b0.toBitVec.toNat : Int) * 256) &&
        decide ((b0.toBitVec.toNat : Int) * 256 ≤ 2 ^ 31 - 1)) = true := by
      rw [decide_eq_true hge, decide_eq_true hle]; rfl
    have h1 : ofIntExact .i32 ((b0.toBitVec.toNat : Int) * 256) =
        some (.int .i32 (BitVec.ofInt 32 ((b0.toBitVec.toNat : Int) * 256))) := by
      change (if (decide (-(2 ^ 31 : Int) ≤ (b0.toBitVec.toNat : Int) * 256) &&
          decide ((b0.toBitVec.toNat : Int) * 256 ≤ 2 ^ 31 - 1)) = true then _ else _) = _
      rw [hr]; rfl
    change (((guard (0 ≤ (b0.toBitVec.toNat : Int)) : Option Unit) >>= fun _ =>
      ofIntExact .i32 ((b0.toBitVec.toNat : Int) * 256)) >>= fun v => some (v, CTy.int .i32)) = _
    simp only [h0', guard_true, h1, bind, Option.bind]; rfl
  have hbor : applyBinary strict prog.tags m5 .bitOr (.int .i32 (BitVec.ofInt 32 (b0.toNat * 256))) (.int .i32)
      (.int .u8 b1.toBitVec) (CTy.int .u8).decay =
      some (.int .i32 (BitVec.ofInt 32 (b0.toNat * 256) ||| BitVec.ofInt 32 b1.toNat), .int .i32) := by
    change some (Val.int .i32 (BitVec.ofInt 32 (BitVec.ofInt 32 (b0.toNat * 256)).toInt ||| BitVec.ofInt 32 (b1.toBitVec.toNat : Int)), CTy.int .i32) = _
    rw [BitVec.ofInt_toInt]; rfl
  have hcast16 : castVal m5 (.int .u16) (.int .i32 (BitVec.ofInt 32 (b0.toNat * 256) ||| BitVec.ofInt 32 b1.toNat)) =
      some (.int .u16 (BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat))) := by
    have hb0lt : b0.toNat < 256 := b0.toBitVec.isLt
    have hb1lt : b1.toNat < 256 := b1.toBitVec.isLt
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits]
    congr 2
    have hlor : (b0.toNat * 256) ||| b1.toNat = b0.toNat * 256 + b1.toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      have h1 : b1.toNat < 2 ^ 8 := by omega
      rw [Nat.testBit_or, show b0.toNat * 256 = b0.toNat * 2 ^ 8 by omega,
        Nat.testBit_mul_two_pow, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ h1]
      by_cases hi : 8 ≤ i
      · have hf : b1.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hi))
        simp [hi, hf]
      · simp [hi]
    have hnat : (BitVec.ofInt 32 (b0.toNat * 256) ||| BitVec.ofInt 32 b1.toNat).toNat = b0.toNat * 256 + b1.toNat := by
      have heq0 : BitVec.ofInt 32 ((b0.toNat : Int) * 256) = BitVec.ofNat 32 (b0.toNat * 256) := by
        rw [show ((b0.toNat : Int) * 256) = ((b0.toNat * 256 : Nat) : Int) by omega, BitVec.ofInt_natCast]
      rw [heq0, BitVec.ofInt_natCast, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hlor]
    have hint : (BitVec.ofInt 32 (b0.toNat * 256) ||| BitVec.ofInt 32 b1.toNat).toInt = ((b0.toNat * 256 + b1.toNat : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, hnat]; split <;> omega
    rw [hint, BitVec.ofInt_natCast]
  -- Write to stack slot `bV`
  let rv16 : BitVec 16 := BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat)
  have hlen16 : (Mem.encodeInt .u16 rv16).length = 2 := encodeInt_length .u16 rv16
  have hinV : Mem.inBounds blkV 0 (Mem.encodeInt .u16 rv16).length = true := by
    rw [hlen16, inBounds_iff, hszV]; exact ⟨by decide, by change (0 : Int).toNat + 2 ≤ 2; omega⟩
  obtain ⟨m6, hwrV⟩ := writeBytes_eq_some hblkV5 hpV hinV
  have hwrV_val : Sem.writeVal m5 bV 0 (.int .u16) (.int .u16 rv16) = some m6 := by
    unfold Sem.writeVal
    have hal2 : Mem.isAligned blkV 0 IntKind.u16.align = true := mem_isAligned_zero_of_eq halV
    have hbv : BitVec.ofInt 16 (rv16.toNat : Int) = rv16 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt rv16.isLt
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hblkV5, CTy.unqual, CTy.intKind?,
      hal2, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, hbv, hwrV]
  have hrdV6 : Sem.readVal prog.tags m6 bV 0 (.int .u16) = some (.int .u16 rv16) := by
    obtain ⟨blkV6, hbV6, halV6⟩ := writeBytes_blocks_isAligned_zero hblkV5 hwrV (a := IntKind.u16.align) halV
    have hrb6 : m6.readBytes bV 0 IntKind.u16.bytes = some (Mem.encodeInt .u16 rv16) := by
      have := readBytes_writeBytes_same hblkV5 hwrV; rwa [hlen16] at this
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hbV6, halV6, guard_true, hrb6, pure, Pure.pure]
    rw [decodeInt_encodeInt .u16 rv16]
  have hnb6 : m6.nextBlock = m5.nextBlock := writeBytes_nextBlock_eq hwrV
  have hne6 : ∀ x, x ≠ bV → m6.blocks x = m5.blocks x := fun x hx => writeBytes_blocks_ne hwrV hx
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_lval (by rfl) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval (by rfl) trivial rfl hrdC5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_index_rval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact evalPtrAdd_byte hbd5 hszU8 (by omega) (by omega)) trivial rfl hrdB0 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_bin hshl ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_var_rval (by rfl) trivial rfl hrdC5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_index_rval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 1).toInt = 1 by decide]; exact evalPtrAdd_byte hbd5 hszU8 (by omega) (by omega)) trivial rfl hrdB1 ?_
  refine wpt_bin hbor ?_
  refine wpt_assign_scalar rfl hcast16 hwrV_val ?_
  refine wpt_discard ?_
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
  refine wpt_var_rval (by rfl) trivial rfl hrdV6 ?_
  refine wpt_return_callFrame rfl rfl rfl (castVal_u16_self rv16) ?_
  refine hk _ (by simp only [Props.freeStack_nextBlock, hnb6, hnb5, hnb4, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
  have hlt : x < m.nextBlock := by
    cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
  have hne : x ≠ bData ∧ x ≠ bC ∧ x ≠ bV :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hlt,
     by rw [hbC, hnb2]; exact blk_lt_ne_add hlt 1,
     by rw [hbV, hnb4, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
  rw [freeStack_blocks_of_not_mem (by simp [hne.1]),
    freeStack_blocks_of_not_mem (by simp [hne.2.1, hne.2.2]),
    hne6 _ hne.2.2, hne5 _ hne.2.2, hne4' _ hne.2.1, hne2 _ hne.1]

theorem wpt_call_DecodeInt32 {prog : Prog} {ext : ExtHandler}
    {s : RunState} {env0 : Env} {blks0 : List BlockId} {m : Mem} {os : OSState}
    {fs : List ExprFrame} {rctx : ExprCtx} {k0 : Cont} {fnTy : CTy}
    {bd : BlockId} {od : Int64} {blkd : Block} {b0 b1 b2 b3 : UInt8} {argVals : List (Val × CTy)}
    {Φ : Val → Mem → OSState → Prop}
    (hfn : prog.fns "AMF_DecodeInt32" = some amfTU_fn_AMF_DecodeInt32)
    (hd : stepDet prog strict s = some (.callFn "AMF_DecodeInt32" fnTy argVals fs rctx env0 blks0 m os k0))
    (hco : coerceInternalArgs m fnTy amfTU_fn_AMF_DecodeInt32 argVals = some [.ptr bd od])
    (hbd : m.blocks bd = some blkd) (hlo : 0 ≤ od.toInt) (hhi : od.toInt.toNat + 4 ≤ blkd.size)
    (hb0 : blkd.bytes od.toInt.toNat = .byte b0) (hb1 : blkd.bytes (od.toInt.toNat + 1) = .byte b1)
    (hb2 : blkd.bytes (od.toInt.toNat + 2) = .byte b2) (hb3 : blkd.bytes (od.toInt.toNat + 3) = .byte b3)
    (hk : ∀ m', m.nextBlock ≤ m'.nextBlock → (∀ x, (m.blocks x).isSome → m'.blocks x = m.blocks x) →
      WPTermSep prog strict ext
        (.running (.expr (.ret (.rval (.int .u32 (BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat))) (.int .u32)) fs) rctx [])
          env0 blks0 m' os k0) Φ) :
    WPTermSep prog strict ext s Φ := by
  refine wpt_call_internal hd hfn hco (pushCallParams_ptr_exists (Or.inr ⟨bd, od, rfl⟩))
    fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bData, m2, hbData, hnb2, hrdData, hne2, hpush'⟩ :=
    pushCallParams_ptr_step (el := .const_ (.int .i8)) (Or.inr ⟨bd, od, rfl⟩) hpush
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m2 = m1 := by simpa [pushCallParams] using hpush'
  have hszPU8 : max 1 (sizeofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold sizeofTy sizeofAux; rfl
  have halPU8 : max 1 (alignofTy prog.tags (.ptr (.int .u8))) = 8 := by unfold alignofTy alignofAux; rfl
  have hszU32 : max 1 (sizeofTy prog.tags (.int .u32)) = 4 := by unfold sizeofTy sizeofAux; rfl
  have halU32 : max 1 (alignofTy prog.tags (.int .u32)) = 4 := by unfold alignofTy alignofAux; rfl
  have hszU8 : sizeofTy prog.tags (.int .u8) = 1 := by unfold sizeofTy sizeofAux; rfl
  -- `unsigned char * c = (unsigned char *)data;`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by rfl) trivial rfl hrdData ?_
  refine wpt_cast (castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)) ?_
  refine wpt_local_init (by rw [hszPU8]; decide) (by rw [halPU8]; decide) fun baseC bC m3 hbaC hallC => ?_
  obtain ⟨hbC, hnb3, _, _⟩ := alloc_eq_prop hallC
  have hbaC8 : baseC.toNat % 8 = 0 := by rwa [halPU8] at hbaC
  obtain ⟨m4, hwrC, hrdC4, _, hnb4, _, hne4⟩ :=
    writeVal_readVal_stack_ptr_rw (tags := prog.tags) (m := m2) (el := .int .u8) hbaC8 (Or.inr ⟨bd, od, rfl⟩)
  have hallC' : m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8 = (bC, m3) := by
    simpa [hszPU8, halPU8] using hallC
  have hwrC' : writePlace prog.tags m3 bC 0 (.ptr (.int .u8)) (.rval (.ptr bd od) (.ptr (.int .u8))) =
      some (.rval (.ptr bd od) (.ptr (.int .u8)), m4) := by
    dsimp only [writePlace, CTy.unqual]; rw [castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)]
    simp only [bind, Option.bind, pure, Pure.pure]
    have hm3 : m3 = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).2 := by rw [hallC']
    have hbC' : bC = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).1 := by rw [hallC']
    rw [hm3, hbC', hwrC]
  refine ⟨_, m4, hwrC', ?_⟩
  have hrdC4' : Sem.readVal prog.tags m4 bC 0 (.ptr (.int .u8)) = some (.ptr bd od) := by
    have hbC' : bC = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).1 := by rw [hallC']
    rwa [hbC']
  have hne4' : ∀ x, x ≠ bC → m4.blocks x = m2.blocks x := fun x hx => by
    have hbC' : bC = (m2.alloc 8 8 .rw .stack baseC (fun _ => .undef) (by decide) (by decide) hbaC8).1 := by rw [hallC']
    exact hne4 x (hbC' ▸ hx)
  -- `unsigned int val;`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_))
  refine wpt_local_uninit rfl rfl (by rw [hszU32]; decide) (by rw [halU32]; decide) fun baseV bV m5 hbaV hallV => ?_
  obtain ⟨hbV, hnb5, hblkV5', hne5⟩ := alloc_eq_prop hallV
  obtain ⟨blkV, hblkV5, hszV, hpV, halV⟩ : ∃ blkV, m5.blocks bV = some blkV ∧ blkV.size = 4 ∧ blkV.perm = .rw ∧ blkV.align = 4 :=
    ⟨_, hblkV5', hszU32, rfl, halU32⟩
  have hneCV : bC ≠ bV := by rw [hbC, hbV, hnb4]; exact blk_ne_add_pos _ (by decide)
  have hltD := C99.Proof.lt_nextBlock_of_some hbd
  have hneD : bd ≠ bData ∧ bd ≠ bC ∧ bd ≠ bV :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hltD,
     by rw [hbC, hnb2]; exact blk_lt_ne_add hltD 1,
     by rw [hbV, hnb4, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hltD 2⟩
  have hbd5 : m5.blocks bd = some blkd := (hne5 _ hneD.2.2).trans ((hne4' _ hneD.2.1).trans ((hne2 _ hneD.1).trans hbd))
  have hrdC5 : Sem.readVal prog.tags m5 bC 0 (.ptr (.int .u8)) = some (.ptr bd od) := by
    rw [readVal_of_block_eq' (hne5 _ hneCV)]; exact hrdC4'
  have h0_64 : Int64.ofInt (od.toInt + 0) = od := by rw [Int.add_zero, Props.int64_ofInt_toInt]
  have h1_64 : (Int64.ofInt (od.toInt + 1)).toInt = od.toInt + 1 := int64_add_nat_toInt (k := 1) hlo (by omega) blkd.sizeLt
  have h2_64 : (Int64.ofInt (od.toInt + 2)).toInt = od.toInt + 2 := int64_add_nat_toInt (k := 2) hlo (by omega) blkd.sizeLt
  have h3_64 : (Int64.ofInt (od.toInt + 3)).toInt = od.toInt + 3 := int64_add_nat_toInt (k := 3) hlo (by omega) blkd.sizeLt
  have hrdB0 : Sem.readVal prog.tags m5 bd (Int64.ofInt (od.toInt + 0)) (.int .u8) = some (.int .u8 b0.toBitVec) := by
    rw [h0_64]; exact readVal_u8_at hbd5 hlo (by omega) hb0
  have hrdB1 : Sem.readVal prog.tags m5 bd (Int64.ofInt (od.toInt + 1)) (.int .u8) = some (.int .u8 b1.toBitVec) := by
    refine readVal_u8_at hbd5 (by rw [h1_64]; omega) (by rw [h1_64]; omega) ?_
    have : (Int64.ofInt (od.toInt + 1)).toInt.toNat = od.toInt.toNat + 1 := by rw [h1_64]; omega
    rw [this]; exact hb1
  have hrdB2 : Sem.readVal prog.tags m5 bd (Int64.ofInt (od.toInt + 2)) (.int .u8) = some (.int .u8 b2.toBitVec) := by
    refine readVal_u8_at hbd5 (by rw [h2_64]; omega) (by rw [h2_64]; omega) ?_
    have : (Int64.ofInt (od.toInt + 2)).toInt.toNat = od.toInt.toNat + 2 := by rw [h2_64]; omega
    rw [this]; exact hb2
  have hrdB3 : Sem.readVal prog.tags m5 bd (Int64.ofInt (od.toInt + 3)) (.int .u8) = some (.int .u8 b3.toBitVec) := by
    refine readVal_u8_at hbd5 (by rw [h3_64]; omega) (by rw [h3_64]; omega) ?_
    have : (Int64.ofInt (od.toInt + 3)).toInt.toNat = od.toInt.toNat + 3 := by rw [h3_64]; omega
    rw [this]; exact hb3
  have hcastU32 : ∀ u : UInt8, castVal m5 (.int .u32) (.int .u8 u.toBitVec) = some (.int .u32 (BitVec.ofNat 32 u.toNat)) := fun u => by
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits, BitVec.ofInt_natCast]; rfl
  have hshlU32 : ∀ (u : UInt8) (sh : Nat), sh = 8 ∨ sh = 16 ∨ sh = 24 →
      applyBinary strict prog.tags m5 .shl (.int .u32 (BitVec.ofNat 32 u.toNat)) (.int .u32) (ofIntCast .i32 sh) (.int .i32) =
        some (.int .u32 (BitVec.ofNat 32 u.toNat <<< sh), .int .u32) := by
    intro u sh hsh
    have hbv : BitVec.ofNat 32 (BitVec.ofNat 32 u.toNat).toNat = BitVec.ofNat 32 u.toNat := by apply BitVec.eq_of_toNat_eq; simp
    rcases hsh with rfl | rfl | rfl
    · change some (Val.int .u32 (BitVec.ofInt 32 ((BitVec.ofNat 32 u.toNat).toNat : Int) <<< 8), CTy.int .u32) = _; rw [BitVec.ofInt_natCast, hbv]
    · change some (Val.int .u32 (BitVec.ofInt 32 ((BitVec.ofNat 32 u.toNat).toNat : Int) <<< 16), CTy.int .u32) = _; rw [BitVec.ofInt_natCast, hbv]
    · change some (Val.int .u32 (BitVec.ofInt 32 ((BitVec.ofNat 32 u.toNat).toNat : Int) <<< 24), CTy.int .u32) = _; rw [BitVec.ofInt_natCast, hbv]
  have hborU32 : ∀ a b : BitVec 32,
      applyBinary strict prog.tags m5 .bitOr (.int .u32 a) (.int .u32) (.int .u32 b) (.int .u32) =
        some (.int .u32 (a ||| b), .int .u32) := fun a b => by
    change some (Val.int .u32 (BitVec.ofInt 32 (a.toNat : Int) ||| BitVec.ofInt 32 (b.toNat : Int)), CTy.int .u32) = _
    have ha : BitVec.ofNat 32 a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp
    have hb : BitVec.ofNat 32 b.toNat = b := by apply BitVec.eq_of_toNat_eq; simp
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, ha, hb]
  have hborU8 : ∀ (a : BitVec 32) (u : UInt8),
      applyBinary strict prog.tags m5 .bitOr (.int .u32 a) (.int .u32) (.int .u8 u.toBitVec) (CTy.int .u8).decay =
        some (.int .u32 (a ||| BitVec.ofNat 32 u.toNat), .int .u32) := fun a u => by
    change some (Val.int .u32 (BitVec.ofInt 32 (a.toNat : Int) ||| BitVec.ofInt 32 (u.toBitVec.toNat : Int)), CTy.int .u32) = _
    have ha : BitVec.ofNat 32 a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, ha]; rfl
  let rv32 : BitVec 32 := BitVec.ofNat 32 (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat)
  have hrvEq : (((BitVec.ofNat 32 b0.toNat <<< 24) ||| (BitVec.ofNat 32 b1.toNat <<< 16)) |||
      (BitVec.ofNat 32 b2.toNat <<< 8)) ||| BitVec.ofNat 32 b3.toNat = rv32 := by
    have h0 : b0.toNat < 256 := b0.toBitVec.isLt
    have h1 : b1.toNat < 256 := b1.toBitVec.isLt
    have h2 : b2.toNat < 256 := b2.toBitVec.isLt
    have h3 : b3.toNat < 256 := b3.toBitVec.isLt
    have hlor : ∀ a c k : Nat, a % 2 ^ k = 0 → c < 2 ^ k → a ||| c = a + c := by
      intro a c k ha hc
      have ha' : a = (a / 2 ^ k) * 2 ^ k := by have := Nat.div_add_mod a (2 ^ k); rw [ha, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
      rw [ha']; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hc]
      by_cases hi : k ≤ i
      · have hf : c.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hi))
        simp [hi, hf]
      · simp [hi]
    apply BitVec.eq_of_toNat_eq
    simp only [rv32, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 24 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) < 2 ^ 32)]
    have h12 : (b0.toNat * 2 ^ 24) ||| (b1.toNat * 2 ^ 16) = b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 := hlor _ _ 24 (by omega) (by omega)
    have h123 : (b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16) ||| (b2.toNat * 2 ^ 8) = b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 := hlor _ _ 16 (by omega) (by omega)
    have h1234 : (b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8) ||| b3.toNat = b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat := hlor _ _ 8 (by omega) (by omega)
    rw [h12, h123, h1234]; omega
  -- Write to stack slot `bV`
  have hlen32 : (Mem.encodeInt .u32 rv32).length = 4 := encodeInt_length .u32 rv32
  have hinV : Mem.inBounds blkV 0 (Mem.encodeInt .u32 rv32).length = true := by
    rw [hlen32, inBounds_iff, hszV]; exact ⟨by decide, by change (0 : Int).toNat + 4 ≤ 4; omega⟩
  obtain ⟨m6, hwrV⟩ := writeBytes_eq_some hblkV5 hpV hinV
  have hwrV_val : Sem.writeVal m5 bV 0 (.int .u32) (.int .u32 rv32) = some m6 := by
    unfold Sem.writeVal
    have hal4 : Mem.isAligned blkV 0 IntKind.u32.align = true := mem_isAligned_zero_of_eq halV
    have hbv : BitVec.ofInt 32 (rv32.toNat : Int) = rv32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt rv32.isLt
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hblkV5, CTy.unqual, CTy.intKind?,
      hal4, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, IntKind.bits, hbv, hwrV]
  have hrdV6 : Sem.readVal prog.tags m6 bV 0 (.int .u32) = some (.int .u32 rv32) := by
    obtain ⟨blkV6, hbV6, halV6⟩ := writeBytes_blocks_isAligned_zero hblkV5 hwrV (a := IntKind.u32.align) halV
    have hrb6 : m6.readBytes bV 0 IntKind.u32.bytes = some (Mem.encodeInt .u32 rv32) := by
      have := readBytes_writeBytes_same hblkV5 hwrV; rwa [hlen32] at this
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hbV6, halV6, guard_true, hrb6, pure, Pure.pure]
    rw [decodeInt_encodeInt .u32 rv32]
  have hnb6 : m6.nextBlock = m5.nextBlock := writeBytes_nextBlock_eq hwrV
  have hne6 : ∀ x, x ≠ bV → m6.blocks x = m5.blocks x := fun x hx => writeBytes_blocks_ne hwrV hx
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_lval (by rfl) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl
    (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))))))
  refine wpt_var_rval (by rfl) trivial rfl hrdC5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_index_rval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact evalPtrAdd_byte hbd5 hszU8 (by omega) (by omega)) trivial rfl hrdB0 ?_
  refine wpt_cast (hcastU32 b0) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_bin (hshlU32 b0 24 (Or.inr (Or.inr rfl))) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval (by rfl) trivial rfl hrdC5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_index_rval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 1).toInt = 1 by decide]; exact evalPtrAdd_byte hbd5 hszU8 (by omega) (by omega)) trivial rfl hrdB1 ?_
  refine wpt_cast (hcastU32 b1) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_bin (hshlU32 b1 16 (Or.inr (Or.inl rfl))) ?_
  refine wpt_bin (hborU32 _ _) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval (by rfl) trivial rfl hrdC5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_index_rval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 2).toInt = 2 by decide]; exact evalPtrAdd_byte hbd5 hszU8 (by omega) (by omega)) trivial rfl hrdB2 ?_
  refine wpt_cast (hcastU32 b2) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_bin (hshlU32 b2 8 (Or.inl rfl)) ?_
  refine wpt_bin (hborU32 _ _) ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_var_rval (by rfl) trivial rfl hrdC5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_index_rval rfl (by simp only [IntKind.signed, ↓reduceIte, IntKind.bits, show (BitVec.ofInt 32 3).toInt = 3 by decide]; exact evalPtrAdd_byte hbd5 hszU8 (by omega) (by omega)) trivial rfl hrdB3 ?_
  refine wpt_bin (hborU8 _ b3) ?_
  rw [hrvEq]
  refine wpt_assign_scalar rfl (castVal_u32_self rfl rv32) hwrV_val ?_
  refine wpt_discard ?_
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl ?_)
  refine wpt_var_rval (by rfl) trivial rfl hrdV6 ?_
  refine wpt_return_callFrame rfl rfl rfl (castVal_u32_self rfl rv32) ?_
  refine hk _ (by simp only [Props.freeStack_nextBlock, hnb6, hnb5, hnb4, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) (fun x hx => ?_)
  have hlt : x < m.nextBlock := by
    cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
  have hne : x ≠ bData ∧ x ≠ bC ∧ x ≠ bV :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hlt,
     by rw [hbC, hnb2]; exact blk_lt_ne_add hlt 1,
     by rw [hbV, hnb4, hnb2, Nat.add_assoc]; exact blk_lt_ne_add hlt 2⟩
  rw [freeStack_blocks_of_not_mem (by simp [hne.1]),
    freeStack_blocks_of_not_mem (by simp [hne.2.1, hne.2.2]),
    hne6 _ hne.2.2, hne5 _ hne.2.2, hne4' _ hne.2.1, hne2 _ hne.1]

/-- Write `AVal` fields `av_len` (+8) and `av_val` (+0) inside an aligned `TypedCell ... "AVal"`. -/
theorem writeAVal_len_then_val {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (hp : blk.perm = .rw)
    (hin : Mem.inBounds blk o 16 = true) (hal : Mem.isAligned blk o 8 = true)
    (len : BitVec 32) (val : Val) (hval : val = .null ∨ ∃ pb po, val = .ptr pb po) :
    ∃ m1 m2 blk2,
      Sem.writeVal m b (Int64.ofInt (o.toInt + (8 : Nat))) (.int .i32) (.int .i32 len) = some m1 ∧
      Sem.readVal tags m1 b (Int64.ofInt (o.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) ∧
      (∀ x, x ≠ b → m1.blocks x = m.blocks x) ∧
      m1.nextBlock = m.nextBlock ∧
      (∃ blk1, m1.blocks b = some blk1 ∧ blk1.size = blk.size) ∧
      Sem.writeVal m1 b (Int64.ofInt (o.toInt + (0 : Nat))) (.ptr (.int .i8)) val = some m2 ∧
      Sem.readVal tags m2 b (Int64.ofInt (o.toInt + (0 : Nat))) (.ptr (.int .i8)) = some val ∧
      Sem.readVal tags m2 b (Int64.ofInt (o.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) ∧
      m2.blocks b = some blk2 ∧ m2.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ b → m2.blocks x = m.blocks x) := by
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have h8_toInt : (Int64.ofInt (o.toInt + (8 : Nat))).toInt = o.toInt + 8 := int64_add_nat_toInt hlo (by omega) blk.sizeLt
  have h0_eq : Int64.ofInt (o.toInt + (0 : Nat)) = o := by rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, Props.int64_ofInt_toInt]
  have hal4_8 : Mem.isAligned blk (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.align = true := by
    unfold Mem.isAligned at hal ⊢
    simp only [h8_toInt, IntKind.align, IntKind.bytes, IntKind.bits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal ⊢
    refine ⟨⟨by omega, by decide⟩, ?_⟩
    have hmod8 : (blk.baseAddr.toNat + o.toInt.toNat) % 8 = 0 := hal.2
    have : (o.toInt + 8).toNat = o.toInt.toNat + 8 := by omega
    rw [this]; omega
  have hlen4 : (Mem.encodeInt .i32 len).length = 4 := encodeInt_length .i32 len
  have hin4 : Mem.inBounds blk (Int64.ofInt (o.toInt + (8 : Nat))) (Mem.encodeInt .i32 len).length = true := by
    rw [hlen4, inBounds_iff, h8_toInt]; omega
  obtain ⟨m1, hw1⟩ := writeBytes_eq_some hb hp hin4
  obtain ⟨blk1, hb1, hsz1, hba1, hp1⟩ : ∃ blk1, m1.blocks b = some blk1 ∧ blk1.size = blk.size ∧ blk1.baseAddr = blk.baseAddr ∧ blk1.perm = .rw :=
    ⟨_, writeBytes_blocks_eq hb hw1, rfl, rfl, hp⟩
  have hal4_8' : Mem.isAligned blk1 (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.align = true := by
    unfold Mem.isAligned at hal4_8 ⊢; rwa [hba1]
  have hrb1 : m1.readBytes b (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.bytes = some (Mem.encodeInt .i32 len) := by
    have := readBytes_writeBytes_same hb hw1; rwa [hlen4] at this
  have hwr1 : Sem.writeVal m b (Int64.ofInt (o.toInt + (8 : Nat))) (.int .i32) (.int .i32 len) = some m1 := by
    unfold Sem.writeVal
    simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb, CTy.unqual, CTy.intKind?,
      hal4_8, valAsInt?, IntKind.signed, ↓reduceIte, IntKind.bits, BitVec.ofInt_toInt, hw1]
  have hrd1 : Sem.readVal tags m1 b (Int64.ofInt (o.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) := by
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb1, hal4_8', guard_true, hrb1, pure, Pure.pure]
    rw [decodeInt_encodeInt .i32 len]
  have hal8_1 : Mem.isAligned blk1 o 8 = true := by unfold Mem.isAligned at hal ⊢; rwa [hba1]
  have hin8_1 : Mem.inBounds blk1 o 8 = true := by rw [inBounds_iff, hsz1]; omega
  let bsPtr : List MemByte := match val with | .ptr pb po => Mem.encodePtr pb po | _ => Mem.encodeNull
  have hbsLen : bsPtr.length = 8 := by rcases hval with rfl | ⟨pb, po, rfl⟩ <;> simp [bsPtr]
  obtain ⟨m2, hw2⟩ := writeBytes_eq_some hb1 hp1 (bs := bsPtr) (by rw [hbsLen]; exact hin8_1)
  have hb2 := writeBytes_blocks_eq hb1 hw2
  let blk2 : Block := { blk1 with
    bytes := fun i =>
      if o.toInt.toNat ≤ i ∧ i < o.toInt.toNat + bsPtr.length then
        (bsPtr[i - o.toInt.toNat]?).getD .undef
      else blk1.bytes i }
  have hb2' : m2.blocks b = some blk2 := hb2
  have hwr2 : Sem.writeVal m1 b o (.ptr (.int .i8)) val = some m2 := by
    rcases hval with rfl | ⟨pb, po, rfl⟩ <;> (
      unfold Sem.writeVal
      simp only [CTy.isConst, Bool.not_false, guard_true, bind, Option.bind, hb1, CTy.unqual, hal8_1]
      exact hw2)
  have hrd2_val : Sem.readVal tags m2 b o (.ptr (.int .i8)) = some val := by
    have hrb2 : m2.readBytes b o 8 = some bsPtr := by have := readBytes_writeBytes_same hb1 hw2; rwa [hbsLen] at this
    have hal8_2 : Mem.isAligned blk2 o 8 = true := by unfold Mem.isAligned at hal ⊢; exact hba1.symm ▸ hal
    rcases hval with rfl | ⟨pb, po, rfl⟩ <;> (
      unfold Sem.readVal
      simp only [CTy.unqual, bind, Option.bind, hb2', hal8_2, guard_true, hrb2, bsPtr,
        decodePtr_encodeNull, decodePtr_encodePtr, pure, Pure.pure])
  have hrd2_len : Sem.readVal tags m2 b (Int64.ofInt (o.toInt + (8 : Nat))) (.int .i32) = some (.int .i32 len) := by
    have hrb2_8 : m2.readBytes b (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.bytes = some (Mem.encodeInt .i32 len) := by
      unfold Mem.readBytes at hrb1 ⊢
      have hin4_1 : Mem.inBounds blk1 (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.bytes = true := by
        rw [inBounds_iff, h8_toInt, hsz1]; exact ⟨by omega, by change _ + 4 ≤ _; omega⟩
      have hin4_2 : Mem.inBounds blk2 (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.bytes = true := by
        rw [inBounds_iff, h8_toInt]; change _ ∧ _ + 4 ≤ blk1.size; omega
      simp only [hb1, hin4_1, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq] at hrb1
      simp only [hb2', hin4_2, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
      rw [← hrb1]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi4 : i < 4 := by simp [IntKind.bytes] at hi1; exact hi1
        have hcond : ¬ (o.toInt.toNat ≤ (Int64.ofInt (o.toInt + (8 : Nat))).toInt.toNat + i ∧
            (Int64.ofInt (o.toInt + (8 : Nat))).toInt.toNat + i < o.toInt.toNat + bsPtr.length) := by
          rw [h8_toInt, hbsLen]; omega
        simp only [blk2, hcond, ↓reduceIte]
    have hal4_8'' : Mem.isAligned blk2 (Int64.ofInt (o.toInt + (8 : Nat))) IntKind.i32.align = true := by
      unfold Mem.isAligned at hal4_8 ⊢; exact hba1.symm ▸ hal4_8
    unfold Sem.readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb2', hal4_8'', guard_true, hrb2_8, pure, Pure.pure]
    rw [decodeInt_encodeInt .i32 len]
  refine ⟨m1, m2, blk2, hwr1, hrd1, fun x hx => writeBytes_blocks_ne hw1 hx, writeBytes_nextBlock_eq hw1, ⟨blk1, hb1, hsz1⟩,
    by rw [h0_eq]; exact hwr2, by rw [h0_eq]; exact hrd2_val, hrd2_len, hb2', (writeBytes_nextBlock_eq hw2).trans (writeBytes_nextBlock_eq hw1),
    fun x hx => (writeBytes_blocks_ne hw2 hx).trans (writeBytes_blocks_ne hw1 hx)⟩

theorem decodeString_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeString_contract.paramTys.length)
    (hpre : AMF_DecodeString_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeString" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeString_contract.retTy rv ∧
        AMF_DecodeString_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeString" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeString" b ∨
          AMF_DecodeString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, bv, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨⟨bd, od, blkd, rfl, hbd, hind, hbyd⟩, ⟨bbv, obv, blkbv, rfl, hbbv, hp_bv, hinbv, halbv⟩, hdisjBv⟩ := hpre
  obtain ⟨hodLo, hodHi⟩ := inBounds_iff.mp hind
  obtain ⟨u0, hu0⟩ := hbyd 0 (by decide)
  obtain ⟨u1, hu1⟩ := hbyd 1 (by decide)
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  have halA : alignofTy prog.tags (.structTy "AVal") = 8 := by rw [htags]; exact alignof_AVal
  rw [hszA] at hinbv; rw [halA] at halbv
  have hdisj : ∀ b, AMF_DecodeString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bd od, .ptr bbv obv] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_DecodeString_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjBv bbv rfl
  have hco : coerceCallArgs m (amfTU_fn_AMF_DecodeString.params.map (·.ty)) false
      [(.ptr bd od, .void), (.ptr bbv obv, .void)] = some [.ptr bd od, .ptr bbv obv] := by
    simp [amfTU_fn_AMF_DecodeString, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_empty_bridge (allowed := AMF_DecodeString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bd od, .ptr bbv obv])
    hInit hdbg hlg hdisj proto_AMF_DecodeString ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_DecodeString) hd (hInit.2.2.1 ▸ fn_AMF_DecodeString) hco
    (pushCallParams_ptr2_exists (Or.inr ⟨bd, od, rfl⟩) (Or.inr ⟨bbv, obv, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bData, m2, hbData, hnb2, hrdData, hne2, hpush1⟩ := pushCallParams_ptr_step (el := .const_ (.int .i8)) (Or.inr ⟨bd, od, rfl⟩) hpush
  obtain ⟨bBv, m3, hbBv, hnb3, hrdBv, hne3, hpush2⟩ := pushCallParams_ptr_step (el := avalTy) (Or.inr ⟨bbv, obv, rfl⟩) hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by simpa [pushCallParams] using hpush2
  have hne12 : bData ≠ bBv := by rw [hbData, hbBv, hnb2]; exact Nat.ne_of_lt (by omega)
  have hrdData3 : Sem.readVal prog.tags m3 bData 0 (.ptr (.const_ (.int .i8))) = some (.ptr bd od) := by
    rw [readVal_of_block_eq' (hne3 _ hne12)]; exact hrdData
  have hltD := C99.Proof.lt_nextBlock_of_some hbd
  have hltBv := C99.Proof.lt_nextBlock_of_some hbbv
  have hneD : bd ≠ bData ∧ bd ≠ bBv :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hltD, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltD 1⟩
  have hneBv : bbv ≠ bData ∧ bbv ≠ bBv :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hltBv, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltBv 1⟩
  have hflLen : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := by rw [htags]; exact field_AVal_len
  have hflVal : fieldLayout? prog.tags avalTy "av_val" = some (0, .ptr (.int .i8)) := by rw [htags]; exact field_AVal_val
  have hlu16 : (("bv", bBv, .ptr avalTy) :: ("data", bData, .ptr (.const_ (.int .i8))) ::
      (prog.fnStatics "AMF_DecodeString" ++ prog.globalEnv)).lookup "AMF_DecodeInt16" = none := by
    rw [hstat, List.nil_append, hgenv]
    have h1 : ("AMF_DecodeInt16" == "bv") = false := by decide
    have h2 : ("AMF_DecodeInt16" == "data") = false := by decide
    simp only [List.lookup, h1, h2]; exact hno "AMF_DecodeInt16" (by decide)
  have henum16 : enumConst? prog.tags "AMF_DecodeInt16" = none := by rw [htags]; cbv
  have hpr16 : prog.fnProtos "AMF_DecodeInt16" = some (amfTU_fn_AMF_DecodeInt16.retTy, amfTU_fn_AMF_DecodeInt16.params.map (·.ty), false) :=
    hInit.2.2.2.1 ▸ proto_AMF_DecodeInt16
  -- Step 1: `bv->av_len = AMF_DecodeInt16(data);`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by rfl) trivial rfl hrdBv ?_
  refine wpt_arrow_lval rfl hflLen ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_var_fn hlu16 henum16 hpr16 ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine wpt_var_rval (by rfl) trivial rfl hrdData3 ?_
  have hbd3 : m3.blocks bd = some blkd := (hne3 _ hneD.2).trans ((hne2 _ hneD.1).trans hbd)
  have hco16 : coerceCallArgs m3 (amfTU_fn_AMF_DecodeInt16.params.map (·.ty)) false
      [(Val.ptr bd od, (CTy.ptr (.const_ (.int .i8))).decay)] = some [Val.ptr bd od] := by
    simp [amfTU_fn_AMF_DecodeInt16, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine wpt_call_DecodeInt16 (hInit.2.2.1 ▸ fn_AMF_DecodeInt16) rfl hco16 hbd3 hodLo hodHi hu0 hu1 fun m4 hnb4 heq4 => ?_
  let lenNat : Nat := u0.toNat * 256 + u1.toNat
  have hlenLt : lenNat < 65536 := by have : u0.toNat < 256 := u0.toBitVec.isLt; have : u1.toNat < 256 := u1.toBitVec.isLt; omega
  have hcastLen : castVal m4 (.int .i32) (.int .u16 (BitVec.ofNat 16 lenNat)) =
      some (.int .i32 (BitVec.ofNat 32 lenNat)) := by
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt, BitVec.ofInt_natCast]
  have hbbv4 : m4.blocks bbv = some blkbv := by
    have hlive : (m3.blocks bbv).isSome := by rw [(hne3 _ hneBv.2).trans ((hne2 _ hneBv.1).trans hbbv)]; rfl
    exact (heq4 bbv hlive).trans ((hne3 _ hneBv.2).trans ((hne2 _ hneBv.1).trans hbbv))
  let targetVal : Val := if lenNat > 0 then .ptr bd (Int64.ofInt (od.toInt + 2)) else .null
  have htVal : targetVal = .null ∨ ∃ pb po, targetVal = .ptr pb po := by
    by_cases h : lenNat > 0 <;> simp [targetVal, h]
  obtain ⟨m5, m6, _, hwrLen, hrdLen5, hne5, hnb5, ⟨blkBv5, hbbv5, hszBv5⟩, hwrVal, hrdVal6, hrdLen6, _, hnb6, hne6⟩ :=
    writeAVal_len_then_val (tags := prog.tags) hbbv4 hp_bv hinbv halbv (BitVec.ofNat 32 lenNat) targetVal htVal
  refine wpt_assign_scalar rfl hcastLen hwrLen ?_
  refine wpt_discard ?_
  -- Step 2: `bv->av_val = (bv->av_len > 0) ? (char *)data + 2 : ((void *)0);`
  have hrdBv4 : Sem.readVal prog.tags m4 bBv 0 (.ptr avalTy) = some (.ptr bbv obv) := by
    have hlive : (m3.blocks bBv).isSome := by
      unfold Sem.readVal Mem.readBytes at hrdBv; simp only [CTy.unqual, bind, Option.bind] at hrdBv
      cases hb : m3.blocks bBv with | none => rw [hb] at hrdBv; cases hrdBv | some _ => rfl
    rw [readVal_of_block_eq' (heq4 bBv hlive)]; exact hrdBv
  have hrdBv5 : Sem.readVal prog.tags m5 bBv 0 (.ptr avalTy) = some (.ptr bbv obv) := by
    rw [readVal_of_block_eq' (hne5 _ hneBv.2.symm)]; exact hrdBv4
  have hgt0 : applyBinary strict prog.tags m5 .gt (.int .i32 (BitVec.ofNat 32 lenNat)) (CTy.int .i32).decay
      (ofIntCast .i32 0) (.int .i32) = some (.int .i32 (if lenNat > 0 then 1 else 0), .int .i32) := by
    have h1 : applyBinary strict prog.tags m5 .gt (.int .i32 (BitVec.ofNat 32 lenNat)) (CTy.int .i32).decay
        (ofIntCast .i32 0) (.int .i32) = evalIntBinary .gt (.int .i32 (BitVec.ofNat 32 lenNat)) (.int .i32 0) := by
      simp only [applyBinary, ofIntCast, CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h1]
    have h2 : evalIntBinary .gt (.int .i32 (BitVec.ofNat 32 lenNat)) (.int .i32 0) =
        some (.int .i32 (if decide ((BitVec.ofInt 32 (BitVec.ofNat 32 lenNat).toInt).toInt >
          (BitVec.ofInt 32 (0#32).toInt).toInt) = true then 1 else 0), .int .i32) := rfl
    rw [h2, BitVec.ofInt_toInt]
    have hto : (BitVec.ofNat 32 lenNat).toInt = (lenNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
    have h0' : (BitVec.ofInt 32 (0#32).toInt).toInt = 0 := by decide
    rw [hto, h0']
    by_cases h : lenNat > 0 <;> simp [h]
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by rfl) trivial rfl hrdBv5 ?_
  refine wpt_arrow_lval rfl hflVal ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval (by rfl) trivial rfl hrdBv5 ?_
  refine wpt_arrow_rval rfl hflLen trivial rfl hrdLen5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_bin hgt0 ?_
  by_cases hpos : lenNat > 0
  · refine wpt_cond (b := true) (by simp [hpos]; exact isTruthy_i32_one) ?_
    have hrdData5 : Sem.readVal prog.tags m5 bData 0 (.ptr (.const_ (.int .i8))) = some (.ptr bd od) := by
      have hlive : (m3.blocks bData).isSome := by
        unfold Sem.readVal Mem.readBytes at hrdData3; simp only [CTy.unqual, bind, Option.bind] at hrdData3
        cases hb : m3.blocks bData with | none => rw [hb] at hrdData3; cases hrdData3 | some _ => rfl
      rw [readVal_of_block_eq' (hne5 _ hneBv.1.symm), readVal_of_block_eq' (heq4 bData hlive)]; exact hrdData3
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have hadd2 : applyBinary strict prog.tags m5 .add (.ptr bd od) (.ptr (.int .i8)) (ofIntCast .i32 2) (.int .i32) =
        some (.ptr bd (Int64.ofInt (od.toInt + 2)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, ofIntCast, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 2).toInt = 2 by decide]
      by_cases heqB : bd = bbv
      · subst heqB
        have hblkeq : blkd = blkbv := Option.some.inj (hbd.symm.trans hbbv)
        subst hblkeq
        rw [evalPtrAdd_byte hbbv5 hszI8 (by omega) (by rw [hszBv5]; omega)]; rfl
      · have hbd5 : m5.blocks bd = some blkd := (hne5 _ heqB).trans ((heq4 bd (by rw [hbd3]; rfl)).trans hbd3)
        rw [evalPtrAdd_byte hbd5 hszI8 (by omega) (by omega)]; rfl
    have htv : targetVal = .ptr bd (Int64.ofInt (od.toInt + 2)) := by simp [targetVal, hpos]
    rw [htv] at hwrVal hrdVal6
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdData5 ?_
    refine wpt_cast (castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin hadd2 ?_
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrVal ?_
    refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (wpt_return_void_stop ?_))))
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb6]; exact Nat.le_trans (by rw [hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hnb4, fun x hx hna => ?_⟩, rfl, ?_⟩
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bData ∧ x ≠ bBv :=
        ⟨by rw [hbData]; exact Nat.ne_of_lt hltx, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltx 1⟩
      have hlive3 : (m3.blocks x).isSome := by rw [hne3 _ hnex.2, hne2 _ hnex.1]; exact hx
      have hxne : x ≠ bbv := fun h => hna (by subst h; simp [AMF_DecodeString_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2]),
        freeStack_blocks_of_not_mem (by simp), hne6 _ hxne, heq4 x hlive3, hne3 _ hnex.2, hne2 _ hnex.1]
    · have hbeqBv : (((m6.freeStack []).freeStack [bBv, bData]).freeStack []).blocks bbv = m6.blocks bbv := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneBv.1, hneBv.2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bd, od, lenNat, rfl, ⟨bd, od, [u0, u1], rfl, ?_, rfl, by simp [lenNat]⟩, ?_, ?_⟩
      · unfold Mem.readBytes
        simp only [hbd, hind, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blkd.bytes (od.toInt.toNat + 0), blkd.bytes (od.toInt.toNat + 1)] = _
        simp only [hu0, hu1]; rfl
      · simp only [readField?, htags, field_AVal_len, bind, Option.bind]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdLen6
      · simp only [readField?, htags, field_AVal_val, bind, Option.bind, hpos, ↓reduceIte]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdVal6
  · refine wpt_cond (b := false) (by simp [hpos]; exact isTruthy_i32_zero) ?_
    have htv : targetVal = .null := by simp [targetVal, hpos]
    rw [htv] at hwrVal hrdVal6
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_cast (cv := .null) (by simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inl rfl)) hwrVal ?_
    refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (wpt_return_void_stop ?_))))
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb6]; exact Nat.le_trans (by rw [hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hnb4, fun x hx hna => ?_⟩, rfl, ?_⟩
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bData ∧ x ≠ bBv :=
        ⟨by rw [hbData]; exact Nat.ne_of_lt hltx, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltx 1⟩
      have hlive3 : (m3.blocks x).isSome := by rw [hne3 _ hnex.2, hne2 _ hnex.1]; exact hx
      have hxne : x ≠ bbv := fun h => hna (by subst h; simp [AMF_DecodeString_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2]),
        freeStack_blocks_of_not_mem (by simp), hne6 _ hxne, heq4 x hlive3, hne3 _ hnex.2, hne2 _ hnex.1]
    · have hbeqBv : (((m6.freeStack []).freeStack [bBv, bData]).freeStack []).blocks bbv = m6.blocks bbv := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneBv.1, hneBv.2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bd, od, lenNat, rfl, ⟨bd, od, [u0, u1], rfl, ?_, rfl, by simp [lenNat]⟩, ?_, ?_⟩
      · unfold Mem.readBytes
        simp only [hbd, hind, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
        change [blkd.bytes (od.toInt.toNat + 0), blkd.bytes (od.toInt.toNat + 1)] = _
        simp only [hu0, hu1]; rfl
      · simp only [readField?, htags, field_AVal_len, bind, Option.bind]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdLen6
      · simp only [readField?, htags, field_AVal_val, bind, Option.bind, hpos, ↓reduceIte]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdVal6

theorem decodeLongString_linked {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState} {args : List Val}
    (hInit : AmfInit prog env m0 os0)
    (hdbg : ∀ bd td, env.lookup "RTMP_debuglevel" = some (bd, td) → LibGlobals os0.errnoBlk m0 bd)
    (hlg : LogGlobals prog.tags env os0.errnoBlk m0 m)
    (hlen : args.length = AMF_DecodeLongString_contract.paramTys.length)
    (hpre : AMF_DecodeLongString_contract.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os "AMF_DecodeLongString" args = some s ∧
      Safe prog strict parseurlExt s ∧ TerminatesSafely prog strict parseurlExt s ∧
      ∀ rv m' os', Star (Step prog strict parseurlExt) s (.returned rv m' os') →
        ValHasCTy AMF_DecodeLongString_contract.retTy rv ∧
        AMF_DecodeLongString_contract.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        LogEffect prog.tags env m m' "AMF_DecodeLongString" args rv ∧
        FramePreserved m m' (fun b => LogModified env "AMF_DecodeLongString" b ∨
          AMF_DecodeLongString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args b) ∧
        LogGlobals prog.tags env os0.errnoBlk m0 m' := by
  obtain ⟨data, bv, rfl⟩ : ∃ a b, args = [a, b] := by
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases hlen
  obtain ⟨⟨bd, od, blkd, rfl, hbd, hind, hbyd⟩, ⟨bbv, obv, blkbv, rfl, hbbv, hp_bv, hinbv, halbv⟩, hdisjBv⟩ := hpre
  obtain ⟨hodLo, hodHi⟩ := inBounds_iff.mp hind
  obtain ⟨u0, hu0⟩ := hbyd 0 (by decide)
  obtain ⟨u1, hu1⟩ := hbyd 1 (by decide)
  obtain ⟨u2, hu2⟩ := hbyd 2 (by decide)
  obtain ⟨u3, hu3⟩ := hbyd 3 (by decide)
  have htags := hInit.1
  have hgenv := hInit.2.1
  have hstat := hInit.2.2.2.2.1
  have hno := hInit.2.2.2.2.2.2.1
  have hszA : sizeofTy prog.tags (.structTy "AVal") = 16 := by rw [htags]; exact sizeof_AVal
  have halA : alignofTy prog.tags (.structTy "AVal") = 8 := by rw [htags]; exact alignof_AVal
  rw [hszA] at hinbv; rw [halA] at halbv
  have hdisj : ∀ b, AMF_DecodeLongString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bd od, .ptr bbv obv] b → ¬ LibGlobals os0.errnoBlk m0 b := by
    intro b hm
    simp only [AMF_DecodeLongString_contract, writes, List.mem_singleton, exists_eq_left, PtrBlock, Option.some.injEq] at hm
    subst hm; exact hdisjBv bbv rfl
  have hco : coerceCallArgs m (amfTU_fn_AMF_DecodeLongString.params.map (·.ty)) false
      [(.ptr bd od, .void), (.ptr bbv obv, .void)] = some [.ptr bd od, .ptr bbv obv] := by
    simp [amfTU_fn_AMF_DecodeLongString, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine amf_empty_bridge (allowed := AMF_DecodeLongString_contract.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m
      [.ptr bd od, .ptr bbv obv])
    hInit hdbg hlg hdisj proto_AMF_DecodeLongString ?_ (by decide) (by decide) (by decide) (by decide)
  intro s _ hd
  refine wpt_call_internal (fn := amfTU_fn_AMF_DecodeLongString) hd (hInit.2.2.1 ▸ fn_AMF_DecodeLongString) hco
    (pushCallParams_ptr2_exists (Or.inr ⟨bd, od, rfl⟩) (Or.inr ⟨bbv, obv, rfl⟩)) fun base callEnv callBlks m1 hpush => ?_
  obtain ⟨bData, m2, hbData, hnb2, hrdData, hne2, hpush1⟩ := pushCallParams_ptr_step (el := .const_ (.int .i8)) (Or.inr ⟨bd, od, rfl⟩) hpush
  obtain ⟨bBv, m3, hbBv, hnb3, hrdBv, hne3, hpush2⟩ := pushCallParams_ptr_step (el := avalTy) (Or.inr ⟨bbv, obv, rfl⟩) hpush1
  obtain ⟨rfl, rfl, rfl⟩ : _ = callEnv ∧ _ = callBlks ∧ m3 = m1 := by simpa [pushCallParams] using hpush2
  have hne12 : bData ≠ bBv := by rw [hbData, hbBv, hnb2]; exact Nat.ne_of_lt (by omega)
  have hrdData3 : Sem.readVal prog.tags m3 bData 0 (.ptr (.const_ (.int .i8))) = some (.ptr bd od) := by
    rw [readVal_of_block_eq' (hne3 _ hne12)]; exact hrdData
  have hltD := C99.Proof.lt_nextBlock_of_some hbd
  have hltBv := C99.Proof.lt_nextBlock_of_some hbbv
  have hneD : bd ≠ bData ∧ bd ≠ bBv :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hltD, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltD 1⟩
  have hneBv : bbv ≠ bData ∧ bbv ≠ bBv :=
    ⟨by rw [hbData]; exact Nat.ne_of_lt hltBv, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltBv 1⟩
  have hflLen : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := by rw [htags]; exact field_AVal_len
  have hflVal : fieldLayout? prog.tags avalTy "av_val" = some (0, .ptr (.int .i8)) := by rw [htags]; exact field_AVal_val
  have hlu32 : (("bv", bBv, .ptr avalTy) :: ("data", bData, .ptr (.const_ (.int .i8))) ::
      (prog.fnStatics "AMF_DecodeLongString" ++ prog.globalEnv)).lookup "AMF_DecodeInt32" = none := by
    rw [hstat, List.nil_append, hgenv]
    have h1 : ("AMF_DecodeInt32" == "bv") = false := by decide
    have h2 : ("AMF_DecodeInt32" == "data") = false := by decide
    simp only [List.lookup, h1, h2]; exact hno "AMF_DecodeInt32" (by decide)
  have henum32 : enumConst? prog.tags "AMF_DecodeInt32" = none := by rw [htags]; cbv
  have hpr32 : prog.fnProtos "AMF_DecodeInt32" = some (amfTU_fn_AMF_DecodeInt32.retTy, amfTU_fn_AMF_DecodeInt32.params.map (·.ty), false) :=
    hInit.2.2.2.1 ▸ proto_AMF_DecodeInt32
  -- Step 1: `bv->av_len = AMF_DecodeInt32(data);`
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by rfl) trivial rfl hrdBv ?_
  refine wpt_arrow_lval rfl hflLen ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_var_fn hlu32 henum32 hpr32 ?_
  refine WPTermSep.of_exprPure rfl ?_
  refine wpt_var_rval (by rfl) trivial rfl hrdData3 ?_
  have hbd3 : m3.blocks bd = some blkd := (hne3 _ hneD.2).trans ((hne2 _ hneD.1).trans hbd)
  have hco32 : coerceCallArgs m3 (amfTU_fn_AMF_DecodeInt32.params.map (·.ty)) false
      [(Val.ptr bd od, (CTy.ptr (.const_ (.int .i8))).decay)] = some [Val.ptr bd od] := by
    simp [amfTU_fn_AMF_DecodeInt32, coerceCallArgs, castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine wpt_call_DecodeInt32 (hInit.2.2.1 ▸ fn_AMF_DecodeInt32) rfl hco32 hbd3 hodLo hodHi hu0 hu1 hu2 hu3 fun m4 hnb4 heq4 => ?_
  let lenNat : Nat := ((u0.toNat * 256 + u1.toNat) * 256 + u2.toNat) * 256 + u3.toNat
  let lenBv : BitVec 32 := BitVec.ofNat 32 lenNat
  have hcastLen : castVal m4 (.int .i32) (.int .u32 lenBv) = some (.int .i32 lenBv) := by
    unfold castVal ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, IntKind.signed, IntKind.bits,
      BitVec.ofInt_natCast]
    congr 2; apply BitVec.eq_of_toNat_eq; simp
  have hbbv4 : m4.blocks bbv = some blkbv := by
    have hlive : (m3.blocks bbv).isSome := by rw [(hne3 _ hneBv.2).trans ((hne2 _ hneBv.1).trans hbbv)]; rfl
    exact (heq4 bbv hlive).trans ((hne3 _ hneBv.2).trans ((hne2 _ hneBv.1).trans hbbv))
  let targetVal : Val := if lenBv.toInt > 0 then .ptr bd (Int64.ofInt (od.toInt + 4)) else .null
  have htVal : targetVal = .null ∨ ∃ pb po, targetVal = .ptr pb po := by
    by_cases h : lenBv.toInt > 0 <;> simp [targetVal, h]
  obtain ⟨m5, m6, _, hwrLen, hrdLen5, hne5, hnb5, ⟨blkBv5, hbbv5, hszBv5⟩, hwrVal, hrdVal6, hrdLen6, _, hnb6, hne6⟩ :=
    writeAVal_len_then_val (tags := prog.tags) hbbv4 hp_bv hinbv halbv lenBv targetVal htVal
  refine wpt_assign_scalar rfl hcastLen hwrLen ?_
  refine wpt_discard ?_
  -- Step 2: `bv->av_val = (bv->av_len > 0) ? (char *)data + 4 : ((void *)0);`
  have hrdBv4 : Sem.readVal prog.tags m4 bBv 0 (.ptr avalTy) = some (.ptr bbv obv) := by
    have hlive : (m3.blocks bBv).isSome := by
      unfold Sem.readVal Mem.readBytes at hrdBv; simp only [CTy.unqual, bind, Option.bind] at hrdBv
      cases hb : m3.blocks bBv with | none => rw [hb] at hrdBv; cases hrdBv | some _ => rfl
    rw [readVal_of_block_eq' (heq4 bBv hlive)]; exact hrdBv
  have hrdBv5 : Sem.readVal prog.tags m5 bBv 0 (.ptr avalTy) = some (.ptr bbv obv) := by
    rw [readVal_of_block_eq' (hne5 _ hneBv.2.symm)]; exact hrdBv4
  have hgt0 : applyBinary strict prog.tags m5 .gt (.int .i32 lenBv) (CTy.int .i32).decay
      (ofIntCast .i32 0) (.int .i32) = some (.int .i32 (if lenBv.toInt > 0 then 1 else 0), .int .i32) := by
    have h1 : applyBinary strict prog.tags m5 .gt (.int .i32 lenBv) (CTy.int .i32).decay
        (ofIntCast .i32 0) (.int .i32) = evalIntBinary .gt (.int .i32 lenBv) (.int .i32 0) := by
      simp only [applyBinary, ofIntCast, CTy.decay, CTy.isPtr, CTy.unqual, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h1]
    have h2 : evalIntBinary .gt (.int .i32 lenBv) (.int .i32 0) =
        some (.int .i32 (if decide ((BitVec.ofInt 32 lenBv.toInt).toInt >
          (BitVec.ofInt 32 (0#32).toInt).toInt) = true then 1 else 0), .int .i32) := rfl
    rw [h2, BitVec.ofInt_toInt, show (BitVec.ofInt 32 (0#32).toInt).toInt = 0 by decide]
    by_cases h : lenBv.toInt > 0 <;> simp [h]
  refine WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)))
  refine wpt_var_rval (by rfl) trivial rfl hrdBv5 ?_
  refine wpt_arrow_lval rfl hflVal ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))))
  refine wpt_var_rval (by rfl) trivial rfl hrdBv5 ?_
  refine wpt_arrow_rval rfl hflLen trivial rfl hrdLen5 ?_
  refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
  refine wpt_bin hgt0 ?_
  have hbe4 : BeBytes m (.ptr bd od) 4 lenNat := by
    refine ⟨bd, od, [u0, u1, u2, u3], rfl, ?_, rfl, by simp [lenNat]⟩
    unfold Mem.readBytes
    simp only [hbd, hind, guard_true, bind, Option.bind, pure, Pure.pure, Option.some.injEq]
    change [blkd.bytes (od.toInt.toNat + 0), blkd.bytes (od.toInt.toNat + 1),
            blkd.bytes (od.toInt.toNat + 2), blkd.bytes (od.toInt.toNat + 3)] = _
    simp only [hu0, hu1, hu2, hu3]; rfl
  by_cases hpos : lenBv.toInt > 0
  · refine wpt_cond (b := true) (by simp [hpos]; exact isTruthy_i32_one) ?_
    have hrdData5 : Sem.readVal prog.tags m5 bData 0 (.ptr (.const_ (.int .i8))) = some (.ptr bd od) := by
      have hlive : (m3.blocks bData).isSome := by
        unfold Sem.readVal Mem.readBytes at hrdData3; simp only [CTy.unqual, bind, Option.bind] at hrdData3
        cases hb : m3.blocks bData with | none => rw [hb] at hrdData3; cases hrdData3 | some _ => rfl
      rw [readVal_of_block_eq' (hne5 _ hneBv.1.symm), readVal_of_block_eq' (heq4 bData hlive)]; exact hrdData3
    have hszI8 : sizeofTy prog.tags (.int .i8) = 1 := by unfold sizeofTy sizeofAux; rfl
    have hadd4 : applyBinary strict prog.tags m5 .add (.ptr bd od) (.ptr (.int .i8)) (ofIntCast .i32 4) (.int .i32) =
        some (.ptr bd (Int64.ofInt (od.toInt + 4)), .ptr (.int .i8)) := by
      unfold applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.or_false, ↓reduceIte, ofIntCast, valAsInt?, IntKind.signed, IntKind.bits]
      rw [show (BitVec.ofInt 32 4).toInt = 4 by decide]
      by_cases heqB : bd = bbv
      · subst heqB
        have hblkeq : blkd = blkbv := Option.some.inj (hbd.symm.trans hbbv)
        subst hblkeq
        rw [evalPtrAdd_byte hbbv5 hszI8 (by omega) (by rw [hszBv5]; omega)]; rfl
      · have hbd5 : m5.blocks bd = some blkd := (hne5 _ heqB).trans ((heq4 bd (by rw [hbd3]; rfl)).trans hbd3)
        rw [evalPtrAdd_byte hbd5 hszI8 (by omega) (by omega)]; rfl
    have htv : targetVal = .ptr bd (Int64.ofInt (od.toInt + 4)) := by simp [targetVal, hpos]
    rw [htv] at hwrVal hrdVal6
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_var_rval (by rfl) trivial rfl hrdData5 ?_
    refine wpt_cast (castVal_ptr_self (Or.inr ⟨bd, od, rfl⟩)) ?_
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_)
    refine wpt_bin hadd4 ?_
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inr ⟨_, _, rfl⟩)) hwrVal ?_
    refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (wpt_return_void_stop ?_))))
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb6]; exact Nat.le_trans (by rw [hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hnb4, fun x hx hna => ?_⟩, rfl, ?_⟩
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bData ∧ x ≠ bBv :=
        ⟨by rw [hbData]; exact Nat.ne_of_lt hltx, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltx 1⟩
      have hlive3 : (m3.blocks x).isSome := by rw [hne3 _ hnex.2, hne2 _ hnex.1]; exact hx
      have hxne : x ≠ bbv := fun h => hna (by subst h; simp [AMF_DecodeLongString_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2]),
        freeStack_blocks_of_not_mem (by simp), hne6 _ hxne, heq4 x hlive3, hne3 _ hnex.2, hne2 _ hnex.1]
    · have hbeqBv : (((m6.freeStack []).freeStack [bBv, bData]).freeStack []).blocks bbv = m6.blocks bbv := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneBv.1, hneBv.2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bd, od, lenNat, rfl, hbe4, ?_, ?_⟩
      · simp only [readField?, htags, field_AVal_len, bind, Option.bind]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdLen6
      · simp only [readField?, htags, field_AVal_val, bind, Option.bind]
        have hif : (if (BitVec.ofNat 32 lenNat).toInt > 0 then Val.ptr bd (Int64.ofInt (od.toInt + 4)) else Val.null) =
            (if lenBv.toInt > 0 then Val.ptr bd (Int64.ofInt (od.toInt + 4)) else Val.null) := rfl
        rw [hif, show (if lenBv.toInt > 0 then Val.ptr bd (Int64.ofInt (od.toInt + 4)) else Val.null) = targetVal from rfl, htv]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdVal6
  · refine wpt_cond (b := false) (by simp [hpos]; exact isTruthy_i32_zero) ?_
    have htv : targetVal = .null := by simp [targetVal, hpos]
    rw [htv] at hwrVal hrdVal6
    refine WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl (WPTermSep.of_exprPure rfl ?_))
    refine wpt_cast (cv := .null) (by simp [castVal, ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?]) ?_
    refine wpt_assign_scalar rfl (castVal_ptr_self (Or.inl rfl)) hwrVal ?_
    refine wpt_discard (WPTermSep.of_det rfl (WPTermSep.of_det rfl (WPTermSep.of_det rfl (wpt_return_void_stop ?_))))
    refine ⟨⟨by simp only [Props.freeStack_nextBlock, hnb6]; exact Nat.le_trans (by rw [hnb3, hnb2, Nat.add_assoc]; exact blk_le_add_nat _ _) hnb4, fun x hx hna => ?_⟩, rfl, ?_⟩
    · have hltx : x < m.nextBlock := by
        cases hmb : m.blocks x with | none => rw [hmb] at hx; cases hx | some _ => exact C99.Proof.lt_nextBlock_of_some hmb
      have hnex : x ≠ bData ∧ x ≠ bBv :=
        ⟨by rw [hbData]; exact Nat.ne_of_lt hltx, by rw [hbBv, hnb2]; exact blk_lt_ne_add hltx 1⟩
      have hlive3 : (m3.blocks x).isSome := by rw [hne3 _ hnex.2, hne2 _ hnex.1]; exact hx
      have hxne : x ≠ bbv := fun h => hna (by subst h; simp [AMF_DecodeLongString_contract, writes, PtrBlock])
      rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hnex.1, hnex.2]),
        freeStack_blocks_of_not_mem (by simp), hne6 _ hxne, heq4 x hlive3, hne3 _ hnex.2, hne2 _ hnex.1]
    · have hbeqBv : (((m6.freeStack []).freeStack [bBv, bData]).freeStack []).blocks bbv = m6.blocks bbv := by
        rw [freeStack_blocks_of_not_mem (by simp), freeStack_blocks_of_not_mem (by simp [hneBv.1, hneBv.2]),
          freeStack_blocks_of_not_mem (by simp)]
      refine ⟨bd, od, lenNat, rfl, hbe4, ?_, ?_⟩
      · simp only [readField?, htags, field_AVal_len, bind, Option.bind]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdLen6
      · simp only [readField?, htags, field_AVal_val, bind, Option.bind]
        have hif : (if (BitVec.ofNat 32 lenNat).toInt > 0 then Val.ptr bd (Int64.ofInt (od.toInt + 4)) else Val.null) =
            (if lenBv.toInt > 0 then Val.ptr bd (Int64.ofInt (od.toInt + 4)) else Val.null) := rfl
        rw [hif, show (if lenBv.toInt > 0 then Val.ptr bd (Int64.ofInt (od.toInt + 4)) else Val.null) = targetVal from rfl, htv]
        rw [readVal_of_block_eq' hbeqBv]; exact htags ▸ hrdVal6

end Rtmpdump.Proof.Amf.Codec
