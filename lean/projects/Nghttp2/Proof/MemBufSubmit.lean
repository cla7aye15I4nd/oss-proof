import Nghttp2.Proof.Frame
import VCGen.AutoCore

/-!
# Verified Safety & Termination Proofs for `lib/nghttp2_mem.c`, `lib/nghttp2_buf.c`,
and `lib/nghttp2_submit.c` (`Nghttp2.Proof.MemBufSubmit`)

Proves 5 exported APIs on the real linked program (`Nghttp2.Proof.linked`):
1. `nghttp2_mem_default` (`lib/nghttp2_mem.c`)
2. `nghttp2_submit_priority` (`lib/nghttp2_submit.c`)
3. `nghttp2_buf_reset` (`lib/nghttp2_buf.c`)
4. `nghttp2_buf_wrap_init` (`lib/nghttp2_buf.c`)
5. `nghttp2_bufs_next_present` (`lib/nghttp2_buf.c`)
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.MemBufSubmit

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen VCGen.Call SepLogic.PCM
open Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.Callbacks
open Nghttp2.Proof.Simple Nghttp2.Proof.LoopFreeTerm Nghttp2.Proof.DataStructs
open Nghttp2.Proof.OutboundItem Nghttp2.Proof.Frame
open Nghttp2.Lib.Mem Nghttp2.Lib.Buf Nghttp2.Lib.Submit Nghttp2.Lib.Session

/-! ## 1. `nghttp2_mem_default` (`lib/nghttp2_mem.c`) -/

private theorem mem_default_body (prog : Prog)
    (lookup : (prog.fnStatics "nghttp2_mem_default" ++ prog.globalEnv).lookup "mem_default" =
      some (4, memDefaultTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) memTU_fn_nghttp2_mem_default
      (annotateCStmt {} memTU_fn_nghttp2_mem_default.body)
      (fun _ _ args => args = [])
      (fun m _ _ rv m' _ => rv = .ptr 4 0 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [memTU_fn_nghttp2_mem_default, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_nil, List.take_zero, List.zip, List.zipWith,
    List.reverse, List.reverseAux, List.map]
  vc_unfold
  vc_unfold
  rw [lookup]

theorem mem_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ memTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (_hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (_hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  obtain ⟨hlook, hmemFields⟩ := init_mem_default_facts hi
  simp only [memTUContracts, List.mem_singleton] at hc
  subst c
  dsimp only [nghttp2_mem_default_contract] at hlen ⊢
  rcases args with _ | _ <;> try cases hlen
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_mem_default" [] = some s := by
    unfold callState; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have wp := WPTerm.callState_of_vcFn (fn := memTU_fn_nghttp2_mem_default) rfl rfl rfl
    (erase_annotateCStmt {} _) (fun _ h => by cases h)
    (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact Or.inr ⟨4, 0, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
    (mem_default_body linked hlook) rfl (fun _ h => by cases h) rfl hcs
  refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
  obtain ⟨rfl, hunch⟩ := wp.post hr
  have kept' : GlobalsKept 0 m0 m' := fun b blk hb hne hk => (hunch b).trans (kept b blk hb hne hk)
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hmemFields m' kept'
  exact ⟨fun h => absurd h (by decide), Or.inr ⟨4, 0, rfl⟩,
    ⟨by decide, hf0, hf1, hf2, hf3, hf4⟩,
    FramePreserved.of_unchanged (fun b _ => hunch b), kept'⟩

/-! ## 2. `nghttp2_submit_priority` (`lib/nghttp2_submit.c`) -/

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)

private abbrev submitPriParams := submitTU_fn_nghttp2_submit_priority.params

private theorem submit_priority_body (prog : Prog)
    (v0 : Val) (v1 : BitVec 8) (v2 : BitVec 32) (v3 : Val)
    (ht0 : ValHasCTy (match submitTU_fn_nghttp2_submit_priority.params with | p :: _ => p.ty | _ => .void) v0)
    (ht3 : ValHasCTy (match submitTU_fn_nghttp2_submit_priority.params with | _ :: _ :: _ :: p :: _ => p.ty | _ => .void) v3) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) submitTU_fn_nghttp2_submit_priority
      (annotateCStmt {} submitTU_fn_nghttp2_submit_priority.body)
      (fun _ _ args => args = [v0, .int .u8 v1, .int .i32 v2, v3])
      (fun m _ _ rv m' _ => rv = .int .i32 0#32 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [submitTU_fn_nghttp2_submit_priority, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map]
  iterate 20 vc_unfold
  rcases ht0 with rfl | ⟨_, _, rfl⟩ <;> rcases ht3 with rfl | ⟨_, _, rfl⟩ <;>
    (simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid]; rfl)

theorem submit_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ submitTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (_hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [submitTUContracts, List.mem_singleton] at hc
  subst c
  dsimp only [nghttp2_submit_priority_contract] at hlen hty ⊢
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try cases hlen
  have ht0 := hty _ _ (List.Mem.head _)
  obtain ⟨v1, rfl⟩ : ∃ v, a1 = .int .u8 v := by
    simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨v2, rfl⟩ : ∃ v, a2 = .int .i32 v := by
    simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have ht3 := hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_submit_priority"
      [a0, .int .u8 v1, .int .i32 v2, a3] = some s := by
    unfold callState; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hscalar : ∀ p ∈ submitTU_fn_nghttp2_submit_priority.params, isScalarPlaceTy p.ty = true := by
    intro p hp; simp only [submitTU_fn_nghttp2_submit_priority, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  have htyped : ∀ pv ∈ submitTU_fn_nghttp2_submit_priority.params.zip [a0, .int .u8 v1, .int .i32 v2, a3],
      ValScalarTyped pv.1.ty pv.2 := by
    intro pv hpv
    simp only [submitTU_fn_nghttp2_submit_priority, List.zip_cons_cons, List.zip_nil_left,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl | rfl
    · exact ht0
    · exact ⟨v1, rfl⟩
    · exact ⟨v2, rfl⟩
    · exact ht3
  have wp := WPTerm.callState_of_vcFn (fn := submitTU_fn_nghttp2_submit_priority) rfl rfl rfl
    (erase_annotateCStmt {} _) hscalar
    (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact ⟨0#32, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
    (submit_priority_body linked a0 v1 v2 a3 ht0 ht3) rfl htyped rfl hcs
  refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
  obtain ⟨rfl, hunch⟩ := wp.post hr
  have kept' : GlobalsKept 0 m0 m' := fun b blk hb hne hk => (hunch b).trans (kept b blk hb hne hk)
  exact ⟨fun h => absurd h (by decide), ⟨0#32, rfl⟩, rfl,
    FramePreserved.of_unchanged (fun b _ => hunch b), kept'⟩

/-! ## 3. `lib/nghttp2_buf.c` Layout Lemmas -/

private abbrev u8PtrTy : CTy := .ptr u8Td
private abbrev bufTy : CTy := match bufTU_fn_nghttp2_buf_reset.params with
  | ⟨_, .ptr t⟩ :: _ => t | _ => .void
private abbrev bufsTy : CTy := match bufTU_fn_nghttp2_bufs_next_present.params with
  | ⟨_, .ptr t⟩ :: _ => t | _ => .void
private abbrev bufChainTy : CTy := .typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")

private abbrev bufFields : List (String × CTy) :=
  [("begin", u8PtrTy), ("end", u8PtrTy), ("pos", u8PtrTy), ("last", u8PtrTy), ("mark", u8PtrTy)]
private abbrev bufChainFields : List (String × CTy) :=
  [("next", .ptr bufChainTy), ("buf", bufTy)]

private abbrev bufSmallEnv : TypeEnv := [
  ("nghttp2_buf", .structDef bufFields),
  ("nghttp2_buf_chain", .structDef bufChainFields),
  ("nghttp2_bufs", match bufsTy with | .typedef _ (.anonStruct fs) => .structDef fs | _ => .structDef [])
]

private theorem baseProg_tags_buf : baseProg.tags.lookup "nghttp2_buf" = some (.structDef bufFields) := rfl
private theorem baseProg_tags_bufChain : baseProg.tags.lookup "nghttp2_buf_chain" = some (.structDef bufChainFields) := rfl
private theorem baseProg_tags_bufs : baseProg.tags.lookup "nghttp2_bufs" =
    match bufsTy with | .typedef _ (.anonStruct fs) => some (.structDef fs) | _ => none := rfl

private theorem bufSmallEnv_sub : ∀ tag defn,
    bufSmallEnv.lookup tag = some defn → linked.tags.lookup tag = some defn := by
  intro tag defn h
  unfold bufSmallEnv at h; simp only [List.lookup] at h
  split at h
  · rename_i heq; have ht : tag = "nghttp2_buf" := beq_iff_eq.mp heq
    subst ht; injection h with hd; subst hd; exact baseProg_tags_buf
  · split at h
    · rename_i heq; have ht : tag = "nghttp2_buf_chain" := beq_iff_eq.mp heq
      subst ht; injection h with hd; subst hd; exact baseProg_tags_bufChain
    · split at h
      · rename_i heq; have ht : tag = "nghttp2_bufs" := beq_iff_eq.mp heq
        subst ht; injection h with hd; subst hd; exact baseProg_tags_bufs
      · cases h

private theorem buf_size : sizeofTy linked.tags (.structTy "nghttp2_buf") = 40 := by
  rw [LayoutFast.sizeofTy_eq_fast bufSmallEnv_sub (d := 1) (by rw [baseProg_tags_len]; omega) (by decide)]; decide

private theorem buf_align : alignofTy linked.tags (.structTy "nghttp2_buf") = 8 := by
  rw [LayoutFast.alignofTy_eq_fast bufSmallEnv_sub (d := 1) (by rw [baseProg_tags_len]; omega) (by decide)]; decide

private theorem buf_field_begin : fieldLayout? linked.tags (.structTy "nghttp2_buf") "begin" = some (0, u8PtrTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem buf_field_end : fieldLayout? linked.tags (.structTy "nghttp2_buf") "end" = some (8, u8PtrTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem buf_field_pos : fieldLayout? linked.tags (.structTy "nghttp2_buf") "pos" = some (16, u8PtrTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem buf_field_last : fieldLayout? linked.tags (.structTy "nghttp2_buf") "last" = some (24, u8PtrTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem buf_field_mark : fieldLayout? linked.tags (.structTy "nghttp2_buf") "mark" = some (32, u8PtrTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufTy_field_begin : fieldLayout? linked.tags bufTy "begin" = some (0, u8PtrTy) := by
  unfold fieldLayout?; simp only [bufTy, bufTU_fn_nghttp2_buf_reset, CTy.unqual]
  rw [LayoutFast.findStructField_eq_fast_small bufSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufTy_field_end : fieldLayout? linked.tags bufTy "end" = some (8, u8PtrTy) := by
  unfold fieldLayout?; simp only [bufTy, bufTU_fn_nghttp2_buf_reset, CTy.unqual]
  rw [LayoutFast.findStructField_eq_fast_small bufSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufTy_field_pos : fieldLayout? linked.tags bufTy "pos" = some (16, u8PtrTy) := by
  unfold fieldLayout?; simp only [bufTy, bufTU_fn_nghttp2_buf_reset, CTy.unqual]
  rw [LayoutFast.findStructField_eq_fast_small bufSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufTy_field_last : fieldLayout? linked.tags bufTy "last" = some (24, u8PtrTy) := by
  unfold fieldLayout?; simp only [bufTy, bufTU_fn_nghttp2_buf_reset, CTy.unqual]
  rw [LayoutFast.findStructField_eq_fast_small bufSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufTy_field_mark : fieldLayout? linked.tags bufTy "mark" = some (32, u8PtrTy) := by
  unfold fieldLayout?; simp only [bufTy, bufTU_fn_nghttp2_buf_reset, CTy.unqual]
  rw [LayoutFast.findStructField_eq_fast_small bufSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufs_field_cur : fieldLayout? linked.tags (.structTy "nghttp2_bufs") "cur" = some (8, .ptr bufChainTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufsTy_field_cur : fieldLayout? linked.tags bufsTy "cur" = some (8, .ptr bufChainTy) := by
  unfold fieldLayout?; simp only [bufsTy, bufTU_fn_nghttp2_bufs_next_present, CTy.unqual]
  rw [LayoutFast.findStructField_eq_fast_small bufSmallEnv_sub (d := 0) (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufChain_field_next : fieldLayout? linked.tags (.structTy "nghttp2_buf_chain") "next" = some (0, .ptr bufChainTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem bufChain_field_buf : fieldLayout? linked.tags (.structTy "nghttp2_buf_chain") "buf" = some (8, bufTy) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small bufSmallEnv_sub (d := 0) rfl (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem valHasCTy_ptr_of_canon {t : CTy} {v : Val} (h : Canon .ptr v) : ValHasCTy (.ptr t) v := by
  cases v with
  | null => exact Or.inl rfl
  | ptr b o => exact Or.inr ⟨b, o, rfl⟩
  | _ => simp [Canon] at h

private theorem pcmSt_dealloc_frame_live {m : Mem} {P : PProp} {F : Heaplet}
    {b sz : Nat} {kd : AllocKind}
    (hs : PCMSt m P F) (hd : F.dealloc b = some (sz, kd)) :
    ∃ blk, m.blocks b = some blk ∧ blk.size = sz := by
  obtain ⟨h, _, hcF, hv⟩ := hs
  have hvF := ((Heaplet.ValidIn.op_iff hcF).mp hv).2
  obtain ⟨blk, hb, hsz, _⟩ := hvF.2.2 b sz kd hd
  exact ⟨blk, hb, hsz⟩

private theorem readVal_u8Ptr_live {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (h : readVal tags m b off u8PtrTy = some v) : ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hb : m.blocks b with
  | none => simp [u8PtrTy, CTy.unqual, hb, bind, Option.bind] at h
  | some blk => exact ⟨blk, rfl⟩

private theorem wp_call_fixedF {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {s : RunState} {f : String} {fn : FnDef} {fnTy : CTy}
    {argVals : List (Val × CTy)} {args : List Val}
    {env : Env} {m : Mem} {os : OSState} {rt : CTy}
    {P : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn f fnTy argVals [] .returnVal env [] m os (.stop rt)))
    (hfn : prog.fns f = some fn)
    (hsig : internalCallCompatible fnTy fn = true)
    (hva : fn.variadic = false)
    (hco : coerceCallArgs m (fn.params.map (·.ty)) false argVals = some args)
    (hscalar : paramsAllScalar fn.params = true)
    (hpre : PCMSt m P F)
    (hbody : ∀ (i : Nat) (m1 : Mem) (newBlks : List BlockId),
      args.length = fn.params.length →
      ParamsCanon (fn.params.zip args) →
      PCMSt m1 (ParamSlots prog.tags (fn.params.zip args) newBlks ∗ P) F →
      WP prog cfg ext i
        (.running (.stmt fn.body)
          ((fn.params.zip args |>.zip newBlks).reverse.map (fun ((p, _), b) => (p.name, b, p.ty)) ++
            (prog.fnStatics f ++ prog.globalEnv))
          newBlks.reverse m1 os
          (.callFrame env [] fn.retTy fn.body [] .returnVal (.stop rt))) Φ) :
    WP prog cfg ext n s Φ := by
  have hnu : ¬s.isUB = true := by cases s with | ub => cases hd | _ => simp [RunState.isUB]
  have hnr : ∀ v m os, s ≠ .returned v m os := by intro v m os h; subst h; cases hd
  cases n with
  | zero => exact ⟨hnu, fun v m os heq => False.elim (hnr v m os heq)⟩
  | succ i =>
    have hco' : coerceCallArgs m (fn.params.map (·.ty)) fn.variadic argVals = some args := by
      rw [hva]; exact hco
    obtain ⟨hlen, hpc⟩ := coerceCallArgs_paramsCanon (paramsAllScalar_spec hscalar) hco
    have htake : args.take fn.params.length = args := List.take_of_length_le (Nat.le_of_eq hlen)
    obtain ⟨hwit, hpush⟩ := pushCallParams_pcm (tags := prog.tags) (idx := 0)
      (env0 := prog.fnStatics f ++ prog.globalEnv) (blks0 := []) hpc hpre
    rw [← htake] at hwit
    refine ⟨hnu, fun v m os heq => False.elim (hnr v m os heq), ?_⟩
    intro s' hstep
    obtain ⟨base, callEnv, callBlks, m1, hp, rfl⟩ := step_call_internal_inv hd hfn hsig hco' hwit hstep
    rw [htake] at hp
    obtain ⟨newBlks, rfl, rfl, hs1⟩ := hpush base callEnv callBlks m1 hp
    rw [List.append_nil]
    exact hbody i m1 newBlks hlen hpc hs1

/-! ## 4. `nghttp2_buf_reset` -/

private abbrev bufResetSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr bufTy]
  retTy := .void
  ghost := BlockId × Nat × Val
  pre g args :=
    let (b, o, vBeg) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ ValHasCTy u8PtrTy vBeg ∧ o + 40 < ptrDiffLimit⌝ ∗
    PointsToRW tags b o u8PtrTy vBeg ∗
    PointsToAny tags b (o + 16) u8PtrTy ∗
    PointsToAny tags b (o + 24) u8PtrTy ∗
    PointsToAny tags b (o + 32) u8PtrTy
  post g _ rv :=
    let (b, o, vBeg) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o u8PtrTy vBeg ∗
    PointsToRW tags b (o + 16) u8PtrTy vBeg ∗
    PointsToRW tags b (o + 24) u8PtrTy vBeg ∗
    PointsToRW tags b (o + 32) u8PtrTy vBeg

private theorem buf_reset_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflBeg : fieldLayout? prog.tags bufTy "begin" = some (0, u8PtrTy))
    (hflPos : fieldLayout? prog.tags bufTy "pos" = some (16, u8PtrTy))
    (hflLast : fieldLayout? prog.tags bufTy "last" = some (24, u8PtrTy))
    (hflMark : fieldLayout? prog.tags bufTy "mark" = some (32, u8PtrTy)) :
    PCMBodyValid prog cfg ext n "nghttp2_buf_reset"
      bufTU_fn_nghttp2_buf_reset (bufResetSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "buf", ty := .ptr bufTy }] .void bufTU_fn_nghttp2_buf_reset.body
    (bufResetSpec prog.tags).pre (bufResetSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m0 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, vBeg⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt ⊢
  obtain ⟨⟨hargs, hvBeg, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hParam : (("buf", b1, .ptr bufTy) :: (prog.fnStatics "nghttp2_buf_reset" ++ prog.globalEnv)).lookup "buf" =
      some (b1, .ptr bufTy) := rfl
  have hRdBuf : readVal prog.tags m0 b1 0 (.ptr bufTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr bufTy) (lty := .ptr bufTy) rfl (hSt.conseq (by pcm_frame))
  have hRdBeg : readVal prog.tags m0 b (Int64.ofInt (o : Int)) u8PtrTy = some vBeg :=
    PCMSt.readPointsToRW (tags := prog.tags) rfl (hSt.conseq (by pcm_frame))
  have hOff0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hOff16 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hOff24 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (24 : Nat)) = Int64.ofInt ((o + 24 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hOff32 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (32 : Nat)) = Int64.ofInt ((o + 32 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hsz8 : sizeofTy prog.tags u8PtrTy = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hcastV : castVal m0 u8PtrTy vBeg = some vBeg := castVal_ptr_of_valHasCTy m0 hvBeg
  have ⟨bsBeg, hencBeg⟩ : ∃ bs, encodeTyped? u8PtrTy vBeg = some bs := by
    rcases hvBeg with rfl | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
  dsimp only [bufTU_fn_nghttp2_buf_reset]
  refine WP.of_det rfl ?_ -- block -> expr
  refine WP.of_det rfl ?_ -- expr -> assign pos
  refine WP.of_det rfl ?_ -- assignLhs -> arrow pos
  refine WP.of_det rfl ?_ -- arrow -> var buf
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflPos]; dsimp only [bind, Option.bind]; rw [hOff16]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> eval (buf->last = ...)
  refine WP.of_det rfl ?_ -- assign last -> arrow last
  refine WP.of_det rfl ?_ -- arrow -> var buf
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflLast]; dsimp only [bind, Option.bind]; rw [hOff24]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> eval (buf->mark = ...)
  refine WP.of_det rfl ?_ -- assign mark -> arrow mark
  refine WP.of_det rfl ?_ -- arrow -> var buf
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflMark]; dsimp only [bind, Option.bind]; rw [hOff32]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> eval (buf->begin)
  refine WP.of_det rfl ?_ -- arrow begin -> var buf
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hParam, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflBeg]; dsimp only [bind, Option.bind]; rw [hOff0]
    simp only [readPlace, hRdBeg, u8PtrTy, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  -- Write mark (o + 32)
  obtain ⟨m1, hwr1, hSt1⟩ := PCMSt.writePointsToAny (o := o + 32) (hSt.conseq (by pcm_frame)) rfl rfl hencBeg
  have hwp1 : writePlace prog.tags m0 b (Int64.ofInt ((o + 32 : Nat) : Int)) u8PtrTy (.rval vBeg u8PtrTy) =
      some (.rval vBeg u8PtrTy, m1) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hcastV, hwr1, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, assignOpToBin?,
      hwp1, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Write last (o + 24), mods = [⟨b, o+32, 8⟩]
  have hnc24 : ModSet.conflicts [⟨b, Int64.ofInt ((o + 32 : Nat) : Int), 8⟩] b
      (Int64.ofInt ((o + 24 : Nat) : Int)) 8 = false := by
    simp only [ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false,
      int64_ofNat_toInt (by omega : o + 32 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 24 < ptrDiffLimit)]
    simp; omega
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.writePointsToAny (o := o + 24) (hSt1.conseq (by pcm_frame)) rfl rfl hencBeg
  have hcastV1 : castVal m1 u8PtrTy vBeg = some vBeg := castVal_ptr_of_valHasCTy m1 hvBeg
  have hwp2 : writePlace prog.tags m1 b (Int64.ofInt ((o + 24 : Nat) : Int)) u8PtrTy (.rval vBeg u8PtrTy) =
      some (.rval vBeg u8PtrTy, m2) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hcastV1, hwr2, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, hnc24, Bool.not_false, guard_true, assignOpToBin?,
      hwp2, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Write pos (o + 16), mods = [⟨b, o+24, 8⟩, ⟨b, o+32, 8⟩]
  have hnc16 : ModSet.conflicts [⟨b, Int64.ofInt ((o + 24 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 32 : Nat) : Int), 8⟩] b (Int64.ofInt ((o + 16 : Nat) : Int)) 8 = false := by
    simp only [ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false,
      int64_ofNat_toInt (by omega : o + 32 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 24 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 16 < ptrDiffLimit)]
    simp; omega
  obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToAny (o := o + 16) (hSt2.conseq (by pcm_frame)) rfl rfl hencBeg
  have hcastV2 : castVal m2 u8PtrTy vBeg = some vBeg := castVal_ptr_of_valHasCTy m2 hvBeg
  have hwp3 : writePlace prog.tags m2 b (Int64.ofInt ((o + 16 : Nat) : Int)) u8PtrTy (.rval vBeg u8PtrTy) =
      some (.rval vBeg u8PtrTy, m3) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hcastV2, hwr3, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, hnc16, Bool.not_false, guard_true, assignOpToBin?,
      hwp3, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- discard, blockEnd, callFrame return void
  refine WP.of_det stepDet_discard_rval ?_
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  rw [C99.Logic.freeStack_nil m3]
  have hsFree : PCMSt m3 (StackSlot prog.tags b1 (.ptr bufTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = .void⌝ ∗
       PointsToRW prog.tags b o u8PtrTy vBeg ∗
       PointsToRW prog.tags b (o + 16) u8PtrTy vBeg ∗
       PointsToRW prog.tags b (o + 24) u8PtrTy vBeg ∗
       PointsToRW prog.tags b (o + 32) u8PtrTy vBeg)) F :=
    (hSt3.conseq (by pcm_cancel)).conseq
      (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  exact hk .void (m3.freeStack [b1]) os
    (PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty) trivial

/-! ## 5. `nghttp2_buf_wrap_init` -/

private abbrev bufWrapInitSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr bufTy, u8PtrTy, sizeTd]
  retTy := .void
  ghost := BlockId × Nat × Val × BitVec 64 × Option (BlockId × Int64 × BlockMeta)
  pre g args :=
    let (b, o, beg, len, begMeta?) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len] ∧
      ValHasCTy u8PtrTy beg ∧ o + 40 < ptrDiffLimit ∧
      (len.toNat = 0 ∨ ∃ bB offB bmB, begMeta? = some (bB, offB, bmB) ∧
        beg = .ptr bB offB ∧ 0 ≤ offB.toInt ∧ offB.toInt + (len.toNat : Int) ≤ (bmB.size : Int))⌝ ∗
    (match begMeta? with | some (bB, _, bmB) => BlockInfo bB bmB | none => pemp) ∗
    PointsToAny tags b o u8PtrTy ∗
    PointsToAny tags b (o + 8) u8PtrTy ∗
    PointsToAny tags b (o + 16) u8PtrTy ∗
    PointsToAny tags b (o + 24) u8PtrTy ∗
    PointsToAny tags b (o + 32) u8PtrTy
  post g _ rv :=
    let (b, o, beg, len, begMeta?) := g
    let endVal := match len.toNat, begMeta? with
      | 0, _ => beg
      | _, some (bB, offB, _) => .ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))
      | _, none => beg
    ⌜rv = .void⌝ ∗
    (match begMeta? with | some (bB, _, bmB) => BlockInfo bB bmB | none => pemp) ∗
    PointsToRW tags b o u8PtrTy beg ∗
    PointsToRW tags b (o + 8) u8PtrTy endVal ∗
    PointsToRW tags b (o + 16) u8PtrTy beg ∗
    PointsToRW tags b (o + 24) u8PtrTy beg ∗
    PointsToRW tags b (o + 32) u8PtrTy beg

private theorem buf_wrap_init_body {prog : Prog} {n : Nat}
    (hflBeg : fieldLayout? prog.tags bufTy "begin" = some (0, u8PtrTy))
    (hflEnd : fieldLayout? prog.tags bufTy "end" = some (8, u8PtrTy))
    (hflPos : fieldLayout? prog.tags bufTy "pos" = some (16, u8PtrTy))
    (hflLast : fieldLayout? prog.tags bufTy "last" = some (24, u8PtrTy))
    (hflMark : fieldLayout? prog.tags bufTy "mark" = some (32, u8PtrTy))
    {b : BlockId} {o : Nat} {beg : Val} {len : BitVec 64}
    {begMeta? : Option (BlockId × Int64 × BlockMeta)}
    {F : Heaplet} {m0 : Mem} {os : OSState} {env : Env} {blks newBlks : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hLiveB : ∀ bB offB bmB, begMeta? = some (bB, offB, bmB) →
      bB = b ∨ ∃ kd, F.dealloc bB = some (bmB.size, kd))
    (hSt : PCMSt m0 (ParamSlots prog.tags
        (bufTU_fn_nghttp2_buf_wrap_init.params.zip [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len]) newBlks ∗
        (bufWrapInitSpec prog.tags).pre (b, o, beg, len, begMeta?) [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len]) F)
    (hk : ∀ rv m' os', PCMSt m' ((bufWrapInitSpec prog.tags).post (b, o, beg, len, begMeta?)
        [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len] rv) F →
      WP prog strict ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval rv .void) fs) ctx []) env blks m' os' k) Φ) :
    WP prog strict ng2ExtNoAlloc n
      (.running (.stmt bufTU_fn_nghttp2_buf_wrap_init.body)
        ((bufTU_fn_nghttp2_buf_wrap_init.params.zip [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len] |>.zip newBlks).reverse.map
          (fun ((p, _), b) => (p.name, b, p.ty)) ++ (prog.fnStatics "nghttp2_buf_wrap_init" ++ prog.globalEnv))
        newBlks.reverse m0 os
        (.callFrame env blks .void bufTU_fn_nghttp2_buf_wrap_init.body fs ctx k)) Φ := by
  have hps : bufTU_fn_nghttp2_buf_wrap_init.params =
      [{ name := "buf", ty := .ptr bufTy }, { name := "begin", ty := u8PtrTy }, { name := "len", ty := sizeTd }] := rfl
  rw [hps] at hSt ⊢
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt ⊢
  obtain ⟨⟨_, hbegTy, hlim, hlenOk⟩, hSt⟩ := hSt.elim_pure_sep_right
  have hP1 : (("len", b3, sizeTd) :: ("begin", b2, u8PtrTy) :: ("buf", b1, .ptr bufTy) ::
      (prog.fnStatics "nghttp2_buf_wrap_init" ++ prog.globalEnv)).lookup "buf" = some (b1, .ptr bufTy) := rfl
  have hP2 : (("len", b3, sizeTd) :: ("begin", b2, u8PtrTy) :: ("buf", b1, .ptr bufTy) ::
      (prog.fnStatics "nghttp2_buf_wrap_init" ++ prog.globalEnv)).lookup "begin" = some (b2, u8PtrTy) := rfl
  have hP3 : (("len", b3, sizeTd) :: ("begin", b2, u8PtrTy) :: ("buf", b1, .ptr bufTy) ::
      (prog.fnStatics "nghttp2_buf_wrap_init" ++ prog.globalEnv)).lookup "len" = some (b3, sizeTd) := rfl
  have hRdBuf : readVal prog.tags m0 b1 0 (.ptr bufTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr bufTy) (lty := .ptr bufTy) rfl (hSt.conseq (by pcm_frame))
  have hRdBeg : readVal prog.tags m0 b2 0 u8PtrTy = some beg :=
    PCMSt.read_stackSlot (ty := u8PtrTy) (lty := u8PtrTy) rfl (hSt.conseq (by pcm_frame))
  have hOff0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hOff8 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (8 : Nat)) = Int64.ofInt ((o + 8 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hOff16 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hOff24 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (24 : Nat)) = Int64.ofInt ((o + 24 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hOff32 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (32 : Nat)) = Int64.ofInt ((o + 32 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega)]; push_cast; rfl
  have hsz8 : sizeofTy prog.tags u8PtrTy = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hszU8 : sizeofTy prog.tags u8Td = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  have ⟨bsBeg, hencBeg⟩ : ∃ bs, encodeTyped? u8PtrTy beg = some bs := by
    rcases hbegTy with rfl | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
  dsimp only [bufTU_fn_nghttp2_buf_wrap_init]
  -- Stmt 1: buf->begin = buf->pos = buf->last = buf->mark = buf->end = begin;
  refine WP.of_det rfl ?_ -- block -> stmts[if]
  refine WP.of_det rfl ?_ -- expr -> assign begin
  refine WP.of_det rfl ?_ -- assignLhs -> arrow begin
  refine WP.of_det rfl ?_ -- arrow -> var buf
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP1, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflBeg]; dsimp only [bind, Option.bind]; rw [hOff0]; rfl) ?_
  refine WP.of_det rfl ?_ -- assign pos
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP1, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflPos]; dsimp only [bind, Option.bind]; rw [hOff16]; rfl) ?_
  refine WP.of_det rfl ?_ -- assign last
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP1, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflLast]; dsimp only [bind, Option.bind]; rw [hOff24]; rfl) ?_
  refine WP.of_det rfl ?_ -- assign mark
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP1, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflMark]; dsimp only [bind, Option.bind]; rw [hOff32]; rfl) ?_
  refine WP.of_det rfl ?_ -- assign end
  refine WP.of_det rfl ?_
  refine WP.of_det rfl ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP1, hRdBuf, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflEnd]; dsimp only [bind, Option.bind]; rw [hOff8]; rfl) ?_
  refine WP.of_det rfl ?_ -- eval var begin
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP2, hRdBeg, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  -- Write end (o+8)
  obtain ⟨m1, hwr1, hSt1⟩ := PCMSt.writePointsToAny (o := o + 8) (hSt.conseq (by pcm_frame)) rfl rfl hencBeg
  have hc0 : castVal m0 u8PtrTy beg = some beg := castVal_ptr_of_valHasCTy m0 hbegTy
  have hwp1 : writePlace prog.tags m0 b (Int64.ofInt ((o + 8 : Nat) : Int)) u8PtrTy (.rval beg u8PtrTy) =
      some (.rval beg u8PtrTy, m1) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hc0, hwr1, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, assignOpToBin?,
      hwp1, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Write mark (o+32)
  have hnc32 : ModSet.conflicts [⟨b, Int64.ofInt ((o + 8 : Nat) : Int), 8⟩] b
      (Int64.ofInt ((o + 32 : Nat) : Int)) 8 = false := by
    simp only [ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false,
      int64_ofNat_toInt (by omega : o + 8 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 32 < ptrDiffLimit)]
    simp; omega
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.writePointsToAny (o := o + 32) (hSt1.conseq (by pcm_frame)) rfl rfl hencBeg
  have hc1 : castVal m1 u8PtrTy beg = some beg := castVal_ptr_of_valHasCTy m1 hbegTy
  have hwp2 : writePlace prog.tags m1 b (Int64.ofInt ((o + 32 : Nat) : Int)) u8PtrTy (.rval beg u8PtrTy) =
      some (.rval beg u8PtrTy, m2) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hc1, hwr2, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, hnc32, Bool.not_false, guard_true, assignOpToBin?,
      hwp2, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Write last (o+24)
  have hnc24 : ModSet.conflicts [⟨b, Int64.ofInt ((o + 32 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 8 : Nat) : Int), 8⟩] b (Int64.ofInt ((o + 24 : Nat) : Int)) 8 = false := by
    simp only [ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false,
      int64_ofNat_toInt (by omega : o + 8 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 24 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 32 < ptrDiffLimit)]
    simp <;> omega
  obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToAny (o := o + 24) (hSt2.conseq (by pcm_frame)) rfl rfl hencBeg
  have hc2 : castVal m2 u8PtrTy beg = some beg := castVal_ptr_of_valHasCTy m2 hbegTy
  have hwp3 : writePlace prog.tags m2 b (Int64.ofInt ((o + 24 : Nat) : Int)) u8PtrTy (.rval beg u8PtrTy) =
      some (.rval beg u8PtrTy, m3) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hc2, hwr3, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, hnc24, Bool.not_false, guard_true, assignOpToBin?,
      hwp3, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Write pos (o+16)
  have hnc16 : ModSet.conflicts [⟨b, Int64.ofInt ((o + 24 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 32 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 8 : Nat) : Int), 8⟩] b (Int64.ofInt ((o + 16 : Nat) : Int)) 8 = false := by
    simp only [ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false,
      int64_ofNat_toInt (by omega : o + 8 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 16 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 24 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 32 < ptrDiffLimit)]
    simp <;> omega
  obtain ⟨m4, hwr4, hSt4⟩ := PCMSt.writePointsToAny (o := o + 16) (hSt3.conseq (by pcm_frame)) rfl rfl hencBeg
  have hc3 : castVal m3 u8PtrTy beg = some beg := castVal_ptr_of_valHasCTy m3 hbegTy
  have hwp4 : writePlace prog.tags m3 b (Int64.ofInt ((o + 16 : Nat) : Int)) u8PtrTy (.rval beg u8PtrTy) =
      some (.rval beg u8PtrTy, m4) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hc3, hwr4, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, hnc16, Bool.not_false, guard_true, assignOpToBin?,
      hwp4, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Write begin (o+0)
  have hnc0 : ModSet.conflicts [⟨b, Int64.ofInt ((o + 16 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 24 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 32 : Nat) : Int), 8⟩,
      ⟨b, Int64.ofInt ((o + 8 : Nat) : Int), 8⟩] b (Int64.ofInt (o : Int)) 8 = false := by
    simp only [ModSet.conflicts, List.any_cons, List.any_nil, Bool.or_false,
      int64_ofNat_toInt (by omega : o < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 8 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 16 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 24 < ptrDiffLimit),
      int64_ofNat_toInt (by omega : o + 32 < ptrDiffLimit)]
    simp <;> omega
  obtain ⟨m5, hwr5, hSt5⟩ := PCMSt.writePointsToAny (o := o) (hSt4.conseq (by pcm_frame)) rfl rfl hencBeg
  have hc4 : castVal m4 u8PtrTy beg = some beg := castVal_ptr_of_valHasCTy m4 hbegTy
  have hwp5 : writePlace prog.tags m4 b (Int64.ofInt (o : Int)) u8PtrTy (.rval beg u8PtrTy) =
      some (.rval beg u8PtrTy, m5) := by
    unfold writePlace; simp only [u8PtrTy, CTy.unqual, hc4, hwr5, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hsz8, hnc0, Bool.not_false, guard_true, assignOpToBin?,
      hwp5, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  -- Stmt 2: if (len) { buf->end += len; }
  refine WP.of_det stepDet_discard_rval ?_ -- discard
  refine WP.of_det rfl ?_ -- stmts -> ifStmt
  refine WP.of_det rfl ?_ -- ifStmt -> eval len
  have hRdLen5 : readVal prog.tags m5 b3 0 sizeTd = some (.int .u64 len) :=
    PCMSt.read_stackSlot (ty := sizeTd) (lty := sizeTd) rfl (hSt5.conseq (by pcm_frame))
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hP3, hRdLen5, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  by_cases hlen0 : len.toNat = 0
  · have htr : isTruthy (.int .u64 len) = some false := by
      change some (len.toNat != 0) = some false; simp [hlen0]
    refine WP.of_det (by unfold stepDet; simp only [Option.bind_some]; rw [htr]; rfl) ?_
    refine WP.of_det rfl ?_ -- nop -> stmts [] / blockEnd
    refine WP.of_det rfl ?_ -- blockEnd -> nop
    refine WP.of_det rfl ?_ -- callFrame -> ret
    rw [C99.Logic.freeStack_nil m5]
    have hsFree : PCMSt m5 (StackSlot prog.tags b3 sizeTd (.int .u64 len) ∗
        StackSlot prog.tags b2 u8PtrTy beg ∗
        StackSlot prog.tags b1 (.ptr bufTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (bufWrapInitSpec prog.tags).post (b, o, beg, len, begMeta?)
          [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len] .void) F := by
      simp only [hlen0]
      exact (hSt5.conseq (by pcm_cancel)).conseq
        (psep_mono_right (psep_mono_right (psep_mono_right (psep_pure_intro_left trivial (Entails.refl _)))))
    exact hk .void (m5.freeStack [b3, b2, b1]) os
      (PCMSt.freeStack_step_slot hsFree (fun h1 =>
        PCMSt.freeStack_step_slot h1 (fun h2 => PCMSt.freeStack_step_slot h2 PCMSt.freeStack_empty)))
  · obtain ⟨bB, offB, bmB, hmeta, hbegEq, hoffLo, hoffHi⟩ := hlenOk.resolve_left hlen0
    subst hmeta hbegEq
    have htr : isTruthy (.int .u64 len) = some true := by
      change some (len.toNat != 0) = some true; simp [hlen0]
    refine WP.of_det (by unfold stepDet; simp only [Option.bind_some]; rw [htr]; rfl) ?_
    refine WP.of_det rfl ?_ -- block -> expr
    refine WP.of_det rfl ?_ -- expr -> assign addEq
    refine WP.of_det rfl ?_ -- assignLhs -> arrow end
    refine WP.of_det rfl ?_ -- arrow -> var buf
    have hRdBuf5 : readVal prog.tags m5 b1 0 (.ptr bufTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
      PCMSt.read_stackSlot (ty := .ptr bufTy) (lty := .ptr bufTy) rfl (hSt5.conseq (by pcm_frame))
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hP1, hRdBuf5, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflEnd]; dsimp only [bind, Option.bind]; rw [hOff8]; rfl) ?_
    refine WP.of_det rfl ?_ -- assignLhsF -> eval var len
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hP3, hRdLen5, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    have hRdEnd5 : readVal prog.tags m5 b (Int64.ofInt ((o + 8 : Nat) : Int)) u8PtrTy = some (.ptr bB offB) :=
      PCMSt.readPointsToRW (tags := prog.tags) (o := o + 8) rfl (hSt5.conseq (by pcm_frame))
    obtain ⟨blkB, hblkB, hszB⟩ : ∃ blkB, m5.blocks bB = some blkB ∧ blkB.size = bmB.size := by
      rcases hLiveB bB offB bmB rfl with rfl | ⟨kd, hfd⟩
      · obtain ⟨blkB, hblkB⟩ := readVal_u8Ptr_live hRdEnd5
        exact ⟨blkB, hblkB, congrArg BlockMeta.size ((PCMSt.blockInfo_meta (hSt5.conseq (by pcm_frame))).2 blkB hblkB)⟩
      · exact pcmSt_dealloc_frame_live hSt5 hfd
    have hAdd : evalPtrAdd strict prog.tags m5 (.ptr bB offB) u8Td (len.toNat : Int) =
        some (.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))) := by
      unfold evalPtrAdd strict
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hblkB, hszU8, bind, Option.bind]
      have hmul : (len.toNat : Int) * max 1 ((1 : Nat) : Int) = (len.toNat : Int) := by
        change (len.toNat : Int) * 1 = (len.toNat : Int); omega
      have hlo' : 0 ≤ offB.toInt + (len.toNat : Int) := by omega
      have hhi' : offB.toInt + (len.toNat : Int) ≤ (blkB.size : Int) := by omega
      simp only [hmul, hlo', hhi', decide_true, Bool.and_self, guard_true, pure, Pure.pure]
    have hBin : applyBinary strict prog.tags m5 .add (.ptr bB offB) u8PtrTy (.int .u64 len) (.int .u64) =
        some (.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int))), u8PtrTy) := by
      unfold applyBinary
      simp only [u8PtrTy, CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte,
        show valAsInt? (.int .u64 len) = some (.u64, (len.toNat : Int)) from rfl, hAdd, Option.map]
    let endP : Val := .ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))
    have hencEnd : encodeTyped? u8PtrTy endP = some (Mem.encodePtr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))) := rfl
    obtain ⟨m6, hwr6, hSt6⟩ := PCMSt.writePointsToRW (o := o + 8) (hSt5.conseq (by pcm_frame)) rfl rfl hencEnd
    have hcEnd : castVal m5 u8PtrTy endP = some endP := rfl
    have hwp6 : writePlace prog.tags m5 b (Int64.ofInt ((o + 8 : Nat) : Int)) u8PtrTy
        (.rval (.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))) u8PtrTy) =
        some (.rval (.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))) u8PtrTy, m6) := by
      unfold writePlace
      change ((castVal m5 u8PtrTy endP).bind fun cv =>
        (writeVal m5 b (Int64.ofInt ((o + 8 : Nat) : Int)) u8PtrTy cv).bind fun m' =>
          some (ExprRes.rval cv u8PtrTy, m')) = some (ExprRes.rval endP u8PtrTy, m6)
      rw [hcEnd, Option.bind_some, hwr6]; rfl
    refine WP.of_exprPure (by
      dsimp only [stepExprPure, CTy.decay]
      simp only [hsz8, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, assignOpToBin?,
        hRdEnd5, hBin, hwp6, bind, Option.bind_some, pure, Pure.pure]
      rfl) ?_
    refine WP.of_det stepDet_discard_rval ?_ -- discard
    refine WP.of_det rfl ?_ -- inner blockEnd
    refine WP.of_det rfl ?_ -- outer stmts / blockEnd
    refine WP.of_det rfl ?_ -- outer blockEnd -> nop
    rw [C99.Logic.freeStack_nil m6, C99.Logic.freeStack_nil m6]
    refine WP.of_det rfl ?_ -- callFrame -> return void
    have hEndMatch : (match len.toNat, some (bB, offB, bmB) with
        | 0, _ => Val.ptr bB offB
        | _, some (bB, offB, _) => Val.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))
        | _, none => Val.ptr bB offB) = endP := by
      cases hln : len.toNat with
      | zero => exact absurd hln hlen0
      | succ _ => simp only [endP, hln]
    have hsFree : PCMSt m6 (StackSlot prog.tags b3 sizeTd (.int .u64 len) ∗
        StackSlot prog.tags b2 u8PtrTy (.ptr bB offB) ∗
        StackSlot prog.tags b1 (.ptr bufTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.void = .void⌝ ∗ BlockInfo bB bmB ∗
          PointsToRW prog.tags b o u8PtrTy (.ptr bB offB) ∗
          PointsToRW prog.tags b (o + 8) u8PtrTy
            (match len.toNat, some (bB, offB, bmB) with
              | 0, _ => Val.ptr bB offB
              | _, some (bB, offB, _) => Val.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))
              | _, none => Val.ptr bB offB) ∗
          PointsToRW prog.tags b (o + 16) u8PtrTy (.ptr bB offB) ∗
          PointsToRW prog.tags b (o + 24) u8PtrTy (.ptr bB offB) ∗
          PointsToRW prog.tags b (o + 32) u8PtrTy (.ptr bB offB))) F := by
      rw [hEndMatch]
      exact (hSt6.conseq (by pcm_cancel)).conseq
        (psep_mono_right (psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))))
    exact hk .void (m6.freeStack [b3, b2, b1]) os
      (PCMSt.freeStack_step_slot hsFree (fun h1 =>
        PCMSt.freeStack_step_slot h1 (fun h2 => PCMSt.freeStack_step_slot h2 PCMSt.freeStack_empty)))

/-! ## 6. `nghttp2_bufs_next_present` -/

private abbrev bufsNextPresentSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr bufsTy]
  retTy := .int .i32
  ghost :=
    BlockId × Int64 × Nat × BlockId × Int64 × Nat × Val ×
    Option (BlockId × Int64 × Nat × Nat × BlockId × BlockMeta × Int64 × Int64)
  pre g args :=
    let (bBs, offBs, oCur, bCur, offCur, oNext, nextV, ch?) := g
    ⌜args = [.ptr bBs offBs] ∧
      Int64.ofInt (offBs.toInt + (8 : Nat)) = Int64.ofInt (oCur : Int) ∧
      Int64.ofInt (offCur.toInt + (0 : Nat)) = Int64.ofInt (oNext : Int) ∧
      (nextV = .null ∨ ∃ bN offN oPos oLast bd bmD op ol,
        ch? = some (bN, offN, oPos, oLast, bd, bmD, op, ol) ∧
        nextV = .ptr bN offN ∧
        Int64.ofInt ((Int64.ofInt (offN.toInt + (8 : Nat))).toInt + (16 : Nat)) = Int64.ofInt (oPos : Int) ∧
        Int64.ofInt ((Int64.ofInt (offN.toInt + (8 : Nat))).toInt + (24 : Nat)) = Int64.ofInt (oLast : Int) ∧
        0 ≤ op.toInt ∧ op.toInt ≤ (bmD.size : Int) ∧
        0 ≤ ol.toInt ∧ ol.toInt ≤ (bmD.size : Int))⌝ ∗
    PointsTo tags bBs oCur frac16 (.ptr bufChainTy) (.ptr bCur offCur) ∗
    PointsTo tags bCur oNext frac16 (.ptr bufChainTy) nextV ∗
    (match ch? with
      | none => pemp
      | some (bN, _, oPos, oLast, bd, bmD, op, ol) =>
        BlockInfo bd bmD ∗
        PointsTo tags bN oPos frac16 u8PtrTy (.ptr bd op) ∗
        PointsTo tags bN oLast frac16 u8PtrTy (.ptr bd ol))
  post g _ rv :=
    let (bBs, _, oCur, bCur, offCur, oNext, nextV, ch?) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝ ∗
    PointsTo tags bBs oCur frac16 (.ptr bufChainTy) (.ptr bCur offCur) ∗
    PointsTo tags bCur oNext frac16 (.ptr bufChainTy) nextV ∗
    (match ch? with
      | none => pemp
      | some (bN, _, oPos, oLast, bd, bmD, op, ol) =>
        BlockInfo bd bmD ∗
        PointsTo tags bN oPos frac16 u8PtrTy (.ptr bd op) ∗
        PointsTo tags bN oLast frac16 u8PtrTy (.ptr bd ol))

private theorem bufs_next_present_body {prog : Prog} {n : Nat}
    (hflCur : fieldLayout? prog.tags bufsTy "cur" = some (8, .ptr bufChainTy))
    (hflNext : fieldLayout? prog.tags bufChainTy "next" = some (0, .ptr bufChainTy))
    (hflBuf : fieldLayout? prog.tags bufChainTy "buf" = some (8, bufTy))
    (hflPos : fieldLayout? prog.tags bufTy "pos" = some (16, u8PtrTy))
    (hflLast : fieldLayout? prog.tags bufTy "last" = some (24, u8PtrTy))
    {bBs : BlockId} {offBs : Int64} {oCur : Nat} {bCur : BlockId} {offCur : Int64}
    {oNext : Nat} {nextV : Val}
    {ch? : Option (BlockId × Int64 × Nat × Nat × BlockId × BlockMeta × Int64 × Int64)}
    {F : Heaplet} {m0 : Mem} {os : OSState} {env : Env} {blks newBlks : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    (hLiveD : ∀ bN offN oPos oLast bd bmD op ol,
      ch? = some (bN, offN, oPos, oLast, bd, bmD, op, ol) →
      ∃ kd, F.dealloc bd = some (bmD.size, kd))
    (hSt : PCMSt m0 (ParamSlots prog.tags
        (bufTU_fn_nghttp2_bufs_next_present.params.zip [.ptr bBs offBs]) newBlks ∗
        (bufsNextPresentSpec prog.tags).pre (bBs, offBs, oCur, bCur, offCur, oNext, nextV, ch?) [.ptr bBs offBs]) F)
    (hk : ∀ rv m' os', PCMSt m' ((bufsNextPresentSpec prog.tags).post
        (bBs, offBs, oCur, bCur, offCur, oNext, nextV, ch?) [.ptr bBs offBs] rv) F →
      WP prog strict ng2ExtNoAlloc n
        (.running (.expr (.ret (.rval rv (.int .i32)) fs) ctx []) env blks m' os' k) Φ) :
    WP prog strict ng2ExtNoAlloc n
      (.running (.stmt bufTU_fn_nghttp2_bufs_next_present.body)
        ((bufTU_fn_nghttp2_bufs_next_present.params.zip [Val.ptr bBs offBs] |>.zip newBlks).reverse.map
          (fun ((p, _), b) => (p.name, b, p.ty)) ++ (prog.fnStatics "nghttp2_bufs_next_present" ++ prog.globalEnv))
        newBlks.reverse m0 os
        (.callFrame env blks (.int .i32) bufTU_fn_nghttp2_bufs_next_present.body fs ctx k)) Φ := by
  have hps : bufTU_fn_nghttp2_bufs_next_present.params = [{ name := "bufs", ty := .ptr bufsTy }] := rfl
  rw [hps] at hSt ⊢
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots] at hSt ⊢
  obtain ⟨⟨_, hOffCur, hOffNext, hNextCases⟩, hSt⟩ := hSt.elim_pure_sep_right
  have hszPtr : sizeofTy prog.tags (.ptr bufChainTy) = 8 := sizeofTy_scalar prog.tags (sk := .ptr) rfl
  have hszU8 : sizeofTy prog.tags u8Td = 1 := sizeofTy_scalar prog.tags (sk := .int .u8) rfl
  dsimp only [bufTU_fn_nghttp2_bufs_next_present]
  -- Stmt 1: nghttp2_buf_chain * chain;
  refine WP.of_det rfl ?_ -- block -> decl
  refine WP.of_det rfl ?_ -- decl -> decls [d]
  refine WP.localDecl_none_pcm (sk := .ptr) rfl rfl rfl hSt ?_
  intro bCh m1 hSt1
  refine WP.of_det rfl ?_ -- decls [] -> nop
  refine WP.of_det rfl ?_ -- nop -> stmts [assign, return]
  -- Stmt 2: chain = bufs->cur->next;
  have hPCh : (("chain", bCh, .ptr bufChainTy) :: ("bufs", b1, .ptr bufsTy) ::
      (prog.fnStatics "nghttp2_bufs_next_present" ++ prog.globalEnv)).lookup "chain" = some (bCh, .ptr bufChainTy) := rfl
  have hPBs : (("chain", bCh, .ptr bufChainTy) :: ("bufs", b1, .ptr bufsTy) ::
      (prog.fnStatics "nghttp2_bufs_next_present" ++ prog.globalEnv)).lookup "bufs" = some (b1, .ptr bufsTy) := rfl
  have hRdBs : readVal prog.tags m1 b1 0 (.ptr bufsTy) = some (.ptr bBs offBs) :=
    PCMSt.read_stackSlot (ty := .ptr bufsTy) (lty := .ptr bufsTy) rfl (hSt1.conseq (by pcm_frame))
  have hRdCur : readVal prog.tags m1 bBs (Int64.ofInt (oCur : Int)) (.ptr bufChainTy) = some (.ptr bCur offCur) :=
    PCMSt.readVal (hSt1.conseq (by pcm_frame))
  have hRdNext : readVal prog.tags m1 bCur (Int64.ofInt (oNext : Int)) (.ptr bufChainTy) = some nextV :=
    PCMSt.readVal (hSt1.conseq (by pcm_frame))
  refine WP.of_det rfl ?_ -- expr -> assign
  refine WP.of_det rfl ?_ -- assignLhs -> var chain (lval)
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hPCh]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> eval bufs->cur->next
  refine WP.of_det rfl ?_ -- arrow next -> arrow cur
  refine WP.of_det rfl ?_ -- arrow cur -> var bufs
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPBs, hRdBs, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflCur]; dsimp only [bind, Option.bind]; rw [hOffCur]
    simp only [readPlace, hRdCur, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflNext]; dsimp only [bind, Option.bind]; rw [hOffNext]
    simp only [readPlace, hRdNext, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  have hNextTy : ValHasCTy (.ptr bufChainTy) nextV := by
    rcases hNextCases with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  have ⟨bsNext, hencNext⟩ : ∃ bs, encodeTyped? (.ptr bufChainTy) nextV = some bs := by
    rcases hNextTy with rfl | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
  have hcastNext : castVal m1 (.ptr bufChainTy) nextV = some nextV :=
    castVal_ptr_of_valHasCTy m1 hNextTy
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.write_stackSlotUninit hSt1 rfl rfl hencNext
  have hwp2 : writePlace prog.tags m1 bCh 0 (.ptr bufChainTy) (.rval nextV (.ptr bufChainTy)) =
      some (.rval nextV (.ptr bufChainTy), m2) := by
    unfold writePlace; simp only [CTy.unqual, hcastNext, hwr2, bind, Option.bind_some, pure, Pure.pure]
  refine WP.of_exprPure (by
    dsimp only [stepExprPure, CTy.decay]
    simp only [hszPtr, ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, assignOpToBin?,
      hwp2, bind, Option.bind_some, pure, Pure.pure]; rfl) ?_
  refine WP.of_det stepDet_discard_rval ?_ -- discard
  refine WP.of_det rfl ?_ -- stmts -> returnStmt
  refine WP.of_det rfl ?_ -- returnStmt -> logAnd
  refine WP.of_det rfl ?_ -- logAnd -> var chain
  have hRdCh2 : readVal prog.tags m2 bCh 0 (.ptr bufChainTy) = some nextV :=
    PCMSt.read_stackSlot (ty := .ptr bufChainTy) (lty := .ptr bufChainTy) rfl (hSt2.conseq (by pcm_frame))
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hPCh, hRdCh2, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  rcases hNextCases with rfl | ⟨bN, offN, oPos, oLast, bd, bmD, op, ol, hchEq, rfl, hOffPos, hOffLast, hopLo, hopHi, holLo, holHi⟩
  · -- nextV = .null -> short-circuit to 0
    refine WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) ?_
    refine WP.of_det (by
      unfold stepDet
      simp only [Cont.topRetTy, CTy.isVoid, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
        Option.map, unwindReturn]
      rfl) ?_
    have hsFree : PCMSt m2 (StackSlot prog.tags bCh (.ptr bufChainTy) .null ∗
        StackSlot prog.tags b1 (.ptr bufsTy) (.ptr bBs offBs) ∗
        (bufsNextPresentSpec prog.tags).post (bBs, offBs, oCur, bCur, offCur, oNext, .null, ch?)
          [.ptr bBs offBs] (.int .i32 0#32)) F :=
      (hSt2.conseq (by pcm_cancel)).conseq
        (psep_mono_right (psep_mono_right (psep_pure_intro_left (Or.inl rfl) (Entails.refl _))))
    have hfs1 := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
    have hfs2 := PCMSt.freeStack_step_slot hfs1 PCMSt.freeStack_empty
    exact hk (.int .i32 0#32) ((m2.freeStack [bCh]).freeStack [b1]) os hfs2
  · -- nextV = .ptr bN offN -> evaluate (&chain->buf)->last - (&chain->buf)->pos
    subst hchEq
    dsimp only at hSt2
    refine WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) ?_
    refine WP.of_det rfl ?_ -- paren
    refine WP.of_det rfl ?_ -- cast size_t
    refine WP.of_det rfl ?_ -- paren
    refine WP.of_det rfl ?_ -- binary sub -> eval lhs (&chain->buf)->last
    refine WP.of_det rfl ?_ -- arrow last -> paren
    refine WP.of_det rfl ?_ -- paren -> addrOf
    refine WP.of_det rfl ?_ -- addrOf -> arrow buf (lval)
    refine WP.of_det rfl ?_ -- arrow buf -> var chain
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPCh, hRdCh2, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflBuf]; rfl) ?_ -- arrowF .lval buf
    refine WP.of_exprPure rfl ?_ -- addrOfF
    have hRdLast : readVal prog.tags m2 bN (Int64.ofInt (oLast : Int)) u8PtrTy = some (.ptr bd ol) :=
      PCMSt.readVal (hSt2.conseq (by pcm_frame))
    refine WP.of_exprPure (by
      dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflLast]; dsimp only [bind, Option.bind]; rw [hOffLast]
      simp only [readPlace, hRdLast, u8PtrTy, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- binLhsF -> eval rhs (&chain->buf)->pos
    refine WP.of_det rfl ?_ -- arrow pos -> paren
    refine WP.of_det rfl ?_ -- paren -> addrOf
    refine WP.of_det rfl ?_ -- addrOf -> arrow buf (lval)
    refine WP.of_det rfl ?_ -- arrow buf -> var chain
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hPCh, hRdCh2, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflBuf]; rfl) ?_
    refine WP.of_exprPure rfl ?_
    have hRdPos : readVal prog.tags m2 bN (Int64.ofInt (oPos : Int)) u8PtrTy = some (.ptr bd op) :=
      PCMSt.readVal (hSt2.conseq (by pcm_frame))
    refine WP.of_exprPure (by
      dsimp only [stepExprPure, CTy.decay, CTy.unqual]; rw [hflPos]; dsimp only [bind, Option.bind]; rw [hOffPos]
      simp only [readPlace, hRdPos, u8PtrTy, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    obtain ⟨kdD, hfdD⟩ := hLiveD bN offN oPos oLast bd bmD op ol rfl
    obtain ⟨blkD, hblkD, hszD⟩ := pcmSt_dealloc_frame_live hSt2 hfdD
    have hDiff : evalPtrDiff strict prog.tags m2 (.ptr bd ol) (.ptr bd op) u8Td =
        some (.int .i64 (BitVec.ofInt 64 (ol.toInt - op.toInt))) := by
      have hszlt := blkD.sizeLt
      rw [ptrDiffLimit_val] at hszlt
      unfold evalPtrDiff strict
      simp only [beq_self_eq_true, guard_true, hblkD, hszU8,
        show 0 ≤ ol.toInt from holLo, show ol.toInt ≤ (blkD.size : Int) by omega,
        show 0 ≤ op.toInt from hopLo, show op.toInt ≤ (blkD.size : Int) by omega,
        decide_true, Bool.and_self, bind, Option.bind]
      have hmax1 : (max 1 (1 : Nat) : Int) = 1 := rfl
      simp only [hmax1, Int.emod_one, beq_self_eq_true, guard_true, Int.ediv_one, ofIntExact,
        IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.bits, IntKind.signed]
      have hloD : (-(2 ^ (64 - 1)) : Int) ≤ ol.toInt - op.toInt := by omega
      have hhiD : ol.toInt - op.toInt ≤ (2 ^ (64 - 1) - 1 : Int) := by omega
      simp only [hloD, hhiD, decide_true, Bool.and_self, ↓reduceIte]
    refine WP.of_exprPure (by
      unfold stepExprPure applyBinary
      simp only [CTy.isPtr, CTy.unqual, Bool.true_and, Bool.true_or, ↓reduceIte, hDiff, Option.map]; rfl) ?_
    let diffU64 : BitVec 64 := BitVec.ofInt 64 (BitVec.ofInt 64 (ol.toInt - op.toInt)).toInt
    have hCastU64 : castVal m2 sizeTd (.int .i64 (BitVec.ofInt 64 (ol.toInt - op.toInt))) =
        some (.int .u64 diffU64) := rfl
    refine WP.of_exprPure (by
      dsimp only [stepExprPure, CTy.decay]; rw [hCastU64]; rfl) ?_
    let bRes : Bool := diffU64.toNat != 0
    let rvBv : BitVec 32 := if bRes then 1#32 else 0#32
    have htr2 : isTruthy (.int .u64 diffU64) = some bRes := rfl
    refine WP.of_exprPure (by dsimp only [stepExprPure]; rw [htr2]; rfl) ?_
    have hCastRet : castVal m2 (.int .i32) (.int .i32 rvBv) = some (.int .i32 rvBv) := by
      dsimp only [rvBv]; cases bRes <;> rfl
    refine WP.of_det (by
      change Option.map (fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks ((m2.freeStack [bCh]).freeStack [b1]) os k))
        (castVal m2 (.int .i32) (.int .i32 rvBv)) =
        some (DetStep.next
          (.running (.expr (.ret (.rval (.int .i32 rvBv) (.int .i32)) fs) ctx []) env blks ((m2.freeStack [bCh]).freeStack [b1]) os k))
      rw [hCastRet]; rfl) ?_
    have hRvOr : Val.int .i32 rvBv = .int .i32 0#32 ∨ Val.int .i32 rvBv = .int .i32 1#32 := by
      dsimp only [rvBv]; cases bRes <;> simp
    have hsFree : PCMSt m2 (StackSlot prog.tags bCh (.ptr bufChainTy) (.ptr bN offN) ∗
        StackSlot prog.tags b1 (.ptr bufsTy) (.ptr bBs offBs) ∗
        (⌜Val.int .i32 rvBv = .int .i32 0#32 ∨ Val.int .i32 rvBv = .int .i32 1#32⌝ ∗
          PointsTo prog.tags bBs oCur frac16 (.ptr bufChainTy) (.ptr bCur offCur) ∗
          PointsTo prog.tags bCur oNext frac16 (.ptr bufChainTy) (.ptr bN offN) ∗
          (BlockInfo bd bmD ∗
            PointsTo prog.tags bN oPos frac16 u8PtrTy (.ptr bd op) ∗
            PointsTo prog.tags bN oLast frac16 u8PtrTy (.ptr bd ol)))) F :=
      (hSt2.conseq (by pcm_cancel)).conseq
        (psep_mono_right (psep_mono_right (psep_pure_intro_left hRvOr (Entails.refl _))))
    have hfs1 := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
    have hfs2 := PCMSt.freeStack_step_slot hfs1 PCMSt.freeStack_empty
    exact hk (.int .i32 rvBv) ((m2.freeStack [bCh]).freeStack [b1]) os hfs2

/-! ## 7. Full `buf_calls` Bridge -/

theorem buf_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ bufTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  change c ∈ [nghttp2_buf_reset_contract, nghttp2_buf_wrap_init_contract,
    nghttp2_bufs_next_present_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- 1. nghttp2_buf_reset
    dsimp only [nghttp2_buf_reset_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨buf, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, hfi⟩ := hpre
    obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
    rw [buf_size] at hhi
    rw [buf_align] at hal
    obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
    rw [← hoEq] at hhi
    have hlim : o + 40 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
    have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
    clear hoEq; subst hoffEq
    have halNat : (blk.baseAddr.toNat + o) % 8 = 0 := by
      have h := isAligned_iff.mp hal; rw [int64_ofNat_toInt (by omega)] at h; simpa using h
    obtain ⟨vBeg, hvBeg⟩ := Option.isSome_iff_exists.mp hfi
    unfold readField? at hvBeg; rw [buf_field_begin] at hvBeg
    simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit),
      Int.ofNat_zero, Int.add_zero] at hvBeg
    have hvBegTy : ValHasCTy u8PtrTy vBeg :=
      valHasCTy_ptr_of_canon (readVal_canon (sk := .ptr) rfl hvBeg)
    have hdisj4 : rangesPairwiseDisjoint [(o, 8), (o + 16, 8), (o + 24, 8), (o + 32, 8)] := by
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun _ hp => (by cases hp), trivial⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact Or.inl (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact Or.inl (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact Or.inl (by omega)
    have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
      (q := Frac.full) hb (Or.inr ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩)
      [(o, 8), (o + 16, 8), (o + 24, 8), (o + 32, 8)] hdisj4
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> omega)
    have hsz8 : sizeofTy linked.tags u8PtrTy = 8 := sizeofTy_scalar linked.tags (sk := .ptr) rfl
    have hal8 : alignofTy linked.tags u8PtrTy = 8 := alignofTy_scalar linked.tags (sk := .ptr) rfl
    have hp0 := raw_pointsToRW_len (tags := linked.tags) (sk := .ptr) rfl hsz8 hb hrw (by omega) hvBeg
    have hp16 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 16) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hp24 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 24) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hp32 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 32) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hSt0 : PCMSt m ((bufResetSpec linked.tags).pre (b, o, vBeg) [.ptr b (Int64.ofInt (o : Int))])
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      refine hSlices.conseq ?_
      simp only [slicesProp]
      calc BlockInfo b (BlockMeta.ofBlock blk) ∗
            PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
            PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
            PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
            PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) ∗ pemp
          ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
            (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
            (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8)) ∗
            (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8)) := by
            have hbi := (BlockInfo_dup_equiv b (BlockMeta.ofBlock blk)).mpr
            calc _ ⊢ BlockInfo b (BlockMeta.ofBlock blk) ∗
                      PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
                      PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
                      PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                      PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
              _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
                    PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
                    PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
                    PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                    PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := psep_mono_left hbi
              _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
                    BlockInfo b (BlockMeta.ofBlock blk) ∗
                    PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
                    PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                    PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
              _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
                    (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
                    PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
                    PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                    PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := psep_mono_right (psep_mono_left hbi)
              _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
                    (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
                    BlockInfo b (BlockMeta.ofBlock blk) ∗
                    PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                    PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
              _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
                    (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
                    (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
                    PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                    PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) :=
                      psep_mono_right (psep_mono_right (psep_mono_left hbi))
              _ ⊢ _ := by pcm_cancel
        _ ⊢ PointsToRW linked.tags b o u8PtrTy vBeg ∗
            PointsToAny linked.tags b (o + 16) u8PtrTy ∗
            PointsToAny linked.tags b (o + 24) u8PtrTy ∗
            PointsToAny linked.tags b (o + 32) u8PtrTy :=
          psep_mono hp0 (psep_mono hp16 (psep_mono hp24 hp32))
        _ ⊢ _ := psep_pure_intro_left ⟨trivial, hvBegTy, hlim⟩ (Entails.refl _)
    have hfn : linked.fns "nghttp2_buf_reset" = some bufTU_fn_nghttp2_buf_reset := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_buf_reset" (bufResetSpec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => buf_reset_body bufTy_field_begin bufTy_field_pos bufTy_field_last bufTy_field_mark (n := i)) n
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_buf_reset" [.ptr b (Int64.ofInt (o : Int))] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_buf_reset"
        (.fnPtr .void [.ptr bufTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)]
        [] .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcs; injection hcs with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr bufTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
        some [.ptr b (Int64.ofInt (o : Int))] := rfl
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
        (fun rv m' _ => PCMSt m'
          (PointsToRW linked.tags b o u8PtrTy vBeg ∗
           PointsToRW linked.tags b (o + 16) u8PtrTy vBeg ∗
           PointsToRW linked.tags b (o + 24) u8PtrTy vBeg ∗
           PointsToRW linked.tags b (o + 32) u8PtrTy vBeg)
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
      intro n
      refine wp_of_callState_void hd (hvalid n) rfl hco hSt0 trivial rfl ?_
      intro rv m' os' hsPost _
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      exact ⟨hsQ, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn (by rfl)
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hr0 := PCMSt.readPointsToRW (tags := linked.tags) (o := o) rfl (hsQ.conseq (by pcm_frame))
    have hr16 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 16) rfl (hsQ.conseq (by pcm_frame))
    have hr24 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 24) rfl (hsQ.conseq (by pcm_frame))
    have hr32 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 32) rfl (hsQ.conseq (by pcm_frame))
    refine ⟨fun h => absurd h (by decide), rfl, ⟨vBeg, ?_, ?_, ?_, ?_, ?_⟩, hfr,
      globalsKept_of_framePreserved_writes kept hdisj hfr⟩
    · unfold readField?; rw [buf_field_begin]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit),
        Int.ofNat_zero, Int.add_zero]; exact hvBeg
    · unfold readField?; rw [buf_field_begin]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit),
        Int.ofNat_zero, Int.add_zero]; exact hr0
    · unfold readField?; rw [buf_field_pos]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]
      simpa using hr16
    · unfold readField?; rw [buf_field_last]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]
      simpa using hr24
    · unfold readField?; rw [buf_field_mark]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]
      simpa using hr32
  · -- 2. nghttp2_buf_wrap_init
    dsimp only [nghttp2_buf_wrap_init_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨buf, _ | ⟨beg, _ | ⟨lenV, _ | _⟩⟩⟩ <;> try cases hlen
    have hbegTy : ValHasCTy u8PtrTy beg := hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨len, rfl⟩ : ∃ v, lenV = .int .u64 v := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩, hlenPre⟩ := hpre
    obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
    rw [buf_size] at hhi
    rw [buf_align] at hal
    obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
    rw [← hoEq] at hhi
    have hlim : o + 40 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
    have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
    clear hoEq; subst hoffEq
    have halNat : (blk.baseAddr.toNat + o) % 8 = 0 := by
      have h := isAligned_iff.mp hal; rw [int64_ofNat_toInt (by omega)] at h; simpa using h
    have hdisj5 : rangesPairwiseDisjoint [(o, 8), (o + 8, 8), (o + 16, 8), (o + 24, 8), (o + 32, 8)] := by
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun _ hp => (by cases hp), trivial⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact Or.inl (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact Or.inl (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact Or.inl (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact Or.inl (by omega)
    have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
      (q := Frac.full) hb (Or.inr ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩)
      [(o, 8), (o + 8, 8), (o + 16, 8), (o + 24, 8), (o + 32, 8)] hdisj5
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
    have hsz8 : sizeofTy linked.tags u8PtrTy = 8 := sizeofTy_scalar linked.tags (sk := .ptr) rfl
    have hal8 : alignofTy linked.tags u8PtrTy = 8 := alignofTy_scalar linked.tags (sk := .ptr) rfl
    have hp0 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hp8 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 8) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hp16 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 16) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hp24 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 24) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have hp32 := raw_pointsToAny_len (tags := linked.tags) (b := b) (o := o + 32) (ty := u8PtrTy) hsz8 hrw
      (by rw [hal8]; omega) (by omega)
    have h5Any : BlockInfo b (BlockMeta.ofBlock blk) ∗
        PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
        PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8) ∗
        PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
        PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
        PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) ∗ pemp ⊢
        PointsToAny linked.tags b o u8PtrTy ∗
        PointsToAny linked.tags b (o + 8) u8PtrTy ∗
        PointsToAny linked.tags b (o + 16) u8PtrTy ∗
        PointsToAny linked.tags b (o + 24) u8PtrTy ∗
        PointsToAny linked.tags b (o + 32) u8PtrTy := by
      have hbi := (BlockInfo_dup_equiv b (BlockMeta.ofBlock blk)).mpr
      calc _ ⊢ BlockInfo b (BlockMeta.ofBlock blk) ∗
                PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
                PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8) ∗
                PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
                PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
                PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
              PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
              PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8) ∗
              PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := psep_mono_left hbi
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              BlockInfo b (BlockMeta.ofBlock blk) ∗
              PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8) ∗
              PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
              PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8) ∗
              PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := psep_mono_right (psep_mono_left hbi)
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8)) ∗
              BlockInfo b (BlockMeta.ofBlock blk) ∗
              PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
              PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) :=
                psep_mono_right (psep_mono_right (psep_mono_left hbi))
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
              BlockInfo b (BlockMeta.ofBlock blk) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) := by pcm_cancel
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
              PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗
              PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8) :=
                psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_left hbi)))
        _ ⊢ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8)) ∗
              (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 32) Frac.full (blkSlice blk (o + 32) 8)) := by
                pcm_cancel
        _ ⊢ _ := psep_mono hp0 (psep_mono hp8 (psep_mono hp16 (psep_mono hp24 hp32)))
    have hSt5 : PCMSt m (PointsToAny linked.tags b o u8PtrTy ∗
        PointsToAny linked.tags b (o + 8) u8PtrTy ∗
        PointsToAny linked.tags b (o + 16) u8PtrTy ∗
        PointsToAny linked.tags b (o + 24) u8PtrTy ∗
        PointsToAny linked.tags b (o + 32) u8PtrTy)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      refine hSlices.conseq ?_; simp only [slicesProp]; exact h5Any
    have hPreEx : ∃ begMeta? : Option (BlockId × Int64 × BlockMeta),
        (len.toNat = 0 ∨ ∃ bB offB bmB, begMeta? = some (bB, offB, bmB) ∧
          beg = .ptr bB offB ∧ 0 ≤ offB.toInt ∧ offB.toInt + (len.toNat : Int) ≤ (bmB.size : Int)) ∧
        (∀ bB offB bmB, begMeta? = some (bB, offB, bmB) →
          bB = b ∨ ∃ kd, (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])).dealloc bB = some (bmB.size, kd)) ∧
        PCMSt m ((bufWrapInitSpec linked.tags).pre (b, o, beg, len, begMeta?)
          [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len])
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      rcases hlenPre with h0 | ⟨bB, blkB, offB, rfl, hbB, hloB, hhiB⟩
      · have hlenZ : len.toNat = 0 := h0
        refine ⟨none, Or.inl hlenZ, (fun _ _ _ h => by cases h), ?_⟩
        exact hSt5.conseq (psep_emp_left _).mpr |>.conseq
          (psep_pure_intro_left ⟨rfl, hbegTy, hlim, Or.inl hlenZ⟩ (Entails.refl _))
      · refine ⟨some (bB, offB, BlockMeta.ofBlock blkB),
          Or.inr ⟨bB, offB, BlockMeta.ofBlock blkB, rfl, rfl, hloB, hhiB⟩, ?_, ?_⟩
        · intro bB' offB' bmB' h
          injection h with hp; injection hp with hb' hp2; injection hp2 with _ hbm'; subst hb' hbm'
          by_cases heq : bB = b
          · exact Or.inl heq
          · refine Or.inr ⟨blkB.kind, ?_⟩
            have hnot : ¬writes [.ptr b (Int64.ofInt (o : Int))] bB := by
              intro hw; obtain ⟨_, hm, hp⟩ := hw; simp only [List.mem_singleton] at hm; subst hm
              simp only [PtrBlock] at hp; injection hp with hbe; exact heq hbe.symm
            simp [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hnot, hbB]; rfl
        · exact (add_blockInfo_frameHalf hbB hSt5).conseq (psep_pure_intro_left
            ⟨rfl, hbegTy, hlim, Or.inr ⟨bB, offB, BlockMeta.ofBlock blkB, rfl, rfl, hloB, hhiB⟩⟩
            (Entails.refl _))
    obtain ⟨begMeta?, hLenMeta, hLiveB, hSt0⟩ := hPreEx
    have hfn : linked.fns "nghttp2_buf_wrap_init" = some bufTU_fn_nghttp2_buf_wrap_init := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_buf_wrap_init"
        [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_buf_wrap_init"
        (.fnPtr .void [.ptr bufTy, u8PtrTy, sizeTd] false)
        [(.ptr b (Int64.ofInt (o : Int)), .void), (beg, .void), (.int .u64 len, .void)]
        [] .returnVal versionEnv [] m os (.stop .void)) := by
      unfold callState at hcs; injection hcs with hs; subst hs
      rcases hbegTy with rfl | ⟨_, _, rfl⟩ <;> rfl
    have hco : coerceCallArgs m [.ptr bufTy, u8PtrTy, sizeTd] false
        [(.ptr b (Int64.ofInt (o : Int)), .void), (beg, .void), (.int .u64 len, .void)] =
        some [.ptr b (Int64.ofInt (o : Int)), beg, .int .u64 len] := by
      have hc0 : castVal m (.ptr bufTy) (.ptr b (Int64.ofInt (o : Int))) =
          some (.ptr b (Int64.ofInt (o : Int))) := rfl
      have hc1 : castVal m u8PtrTy beg = some beg := castVal_ptr_of_valHasCTy m hbegTy
      have hc2 := castVal_int_self m sizeTd .u64 rfl len
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, hc0, hc1, hc2, pure, Pure.pure]
    let endVal := match len.toNat, begMeta? with
      | 0, _ => beg
      | _, some (bB, offB, _) => Val.ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int)))
      | _, none => beg
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
        (fun rv m' _ => PCMSt m'
          (PointsToRW linked.tags b o u8PtrTy beg ∗
           PointsToRW linked.tags b (o + 8) u8PtrTy endVal ∗
           PointsToRW linked.tags b (o + 16) u8PtrTy beg ∗
           PointsToRW linked.tags b (o + 24) u8PtrTy beg ∗
           PointsToRW linked.tags b (o + 32) u8PtrTy beg)
          (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
      intro n
      refine wp_call_fixedF hd hfn (by decide +kernel) rfl hco (by simp [bufTU_fn_nghttp2_buf_wrap_init, paramsAllScalar, scalarKind?, CTy.unqual]) hSt0 ?_
      intro i m1 newBlks _ _ hSt1
      refine buf_wrap_init_body bufTy_field_begin bufTy_field_end bufTy_field_pos bufTy_field_last bufTy_field_mark hLiveB hSt1 ?_
      intro rv m' os' hsPost
      obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
      refine WP.of_det (s' := .returned .void m' os') ?_ (WP.ret ⟨hsQ.drop_left, rfl⟩)
      unfold stepDet; simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn]
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn (by rfl)
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    have hr0 := PCMSt.readPointsToRW (tags := linked.tags) (o := o) rfl (hsQ.conseq (by pcm_frame))
    have hr8 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 8) rfl (hsQ.conseq (by pcm_frame))
    have hr16 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 16) rfl (hsQ.conseq (by pcm_frame))
    have hr24 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 24) rfl (hsQ.conseq (by pcm_frame))
    have hr32 := PCMSt.readPointsToRW (tags := linked.tags) (o := o + 32) rfl (hsQ.conseq (by pcm_frame))
    refine ⟨fun h => absurd h (by decide), rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hfr,
      globalsKept_of_framePreserved_writes kept hdisj hfr⟩
    · unfold readField?; rw [buf_field_begin]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit),
        Int.ofNat_zero, Int.add_zero]; exact hr0
    · unfold readField?; rw [buf_field_pos]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]; simpa using hr16
    · unfold readField?; rw [buf_field_last]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]; simpa using hr24
    · unfold readField?; rw [buf_field_mark]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]; simpa using hr32
    · intro hlenZ
      have hlen0 : len.toNat = 0 := hlenZ
      have he : endVal = beg := by dsimp only [endVal]; simp [hlen0]
      rw [he] at hr8
      unfold readField?; rw [buf_field_end]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]; simpa using hr8
    · intro bB offB hlenNz hbegEq
      have hlenN : len.toNat ≠ 0 := hlenNz
      obtain ⟨bB', offB', bmB', hmeta, hbegEq', _, _⟩ := hLenMeta.resolve_left hlenN
      rw [hbegEq] at hbegEq'; injection hbegEq' with hbEq hoEq; subst hbEq hoEq
      have he : endVal = .ptr bB (Int64.ofInt (offB.toInt + (len.toNat : Int))) := by
        dsimp only [endVal]; rw [hmeta]
        cases hln : len.toNat with
        | zero => exact absurd hln hlenN
        | succ _ => rfl
      rw [he] at hr8
      unfold readField?; rw [buf_field_end]
      simp only [bind, Option.bind, int64_ofNat_toInt (by omega : o < ptrDiffLimit)]
      have h8eq : (Int64.ofInt ((o : Int) + (8 : Nat))) = Int64.ofInt ((o + 8 : Nat) : Int) := by
        push_cast; rfl
      rw [h8eq]; exact hr8
  · -- 3. nghttp2_bufs_next_present
    dsimp only [nghttp2_bufs_next_present_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨bufs, _ | _⟩ <;> try cases hlen
    obtain ⟨cur, nextV, hRdCur0, hRdNext0, hNextCase⟩ := hpre
    obtain ⟨bBs, offBs, rfl⟩ : ∃ b off, bufs = .ptr b off := by
      rcases bufs with _ | _ | _ | ⟨b, off⟩ | _ | _ | _ <;> try (simp [readField?] at hRdCur0)
      exact ⟨b, off, rfl⟩
    obtain ⟨bCur, offCur, rfl⟩ : ∃ b off, cur = .ptr b off := by
      rcases cur with _ | _ | _ | ⟨b, off⟩ | _ | _ | _ <;> try (simp [readField?] at hRdNext0)
      exact ⟨b, off, rfl⟩
    unfold readField? at hRdCur0 hRdNext0
    rw [bufs_field_cur] at hRdCur0
    rw [bufChain_field_next] at hRdNext0
    simp only [bind, Option.bind] at hRdCur0 hRdNext0
    obtain ⟨blkBs, bsCur, hbBs, hloCur, hhiCur, _, _, hencCur⟩ := readVal_to_raw (sk := .ptr) rfl hRdCur0
    obtain ⟨blkCur, bsNext, hbCur, hloNext, hhiNext, _, _, hencNext⟩ := readVal_to_raw (sk := .ptr) rfl hRdNext0
    have hszP : sizeofTy linked.tags (.ptr bufChainTy) = 8 := sizeofTy_scalar linked.tags (sk := .ptr) rfl
    have hlenCur : bsCur.length = 8 := (encodeTyped?_length linked.tags hencCur).1.trans hszP
    have hlenNext : bsNext.length = 8 := (encodeTyped?_length linked.tags hencNext).1.trans hszP
    obtain ⟨oCur, hoCurEq⟩ : ∃ o : Nat, o = (Int64.ofInt (offBs.toInt + (8 : Nat))).toInt.toNat := ⟨_, rfl⟩
    have hOffCur : Int64.ofInt (offBs.toInt + (8 : Nat)) = Int64.ofInt (oCur : Int) := by
      rw [hoCurEq]; exact (int64_ofInt_toInt_toNat hloCur).symm
    rw [← hoCurEq, hlenCur] at hhiCur
    rw [hOffCur] at hRdCur0
    obtain ⟨oNext, hoNextEq⟩ : ∃ o : Nat, o = (Int64.ofInt (offCur.toInt + (0 : Nat))).toInt.toNat := ⟨_, rfl⟩
    have hOffNext : Int64.ofInt (offCur.toInt + (0 : Nat)) = Int64.ofInt (oNext : Int) := by
      rw [hoNextEq]; exact (int64_ofInt_toInt_toNat hloNext).symm
    rw [← hoNextEq, hlenNext] at hhiNext
    rw [hOffNext] at hRdNext0
    have hltBs := blkBs.sizeLt
    have hltCur := blkCur.sizeLt
    have hpCur := raw_pointsTo_of_readVal_gen (q := frac16) (sk := .ptr) rfl hbBs (by rw [hszP]; omega) hRdCur0
    have hpNext := raw_pointsTo_of_readVal_gen (q := frac16) (sk := .ptr) rfl hbCur (by rw [hszP]; omega) hRdNext0
    rw [hszP] at hpCur hpNext
    have hPreEx : ∃ ch?,
        (∀ bN offN oPos oLast bd bmD op ol,
          ch? = some (bN, offN, oPos, oLast, bd, bmD, op, ol) →
          ∃ kd, (frameHalfPCM m (writes [])).dealloc bd = some (bmD.size, kd)) ∧
        PCMSt m ((bufsNextPresentSpec linked.tags).pre
          (bBs, offBs, oCur, bCur, offCur, oNext, nextV, ch?) [.ptr bBs offBs])
          (frameHalfPCM m (writes [])) := by
      rcases hNextCase with rfl | ⟨bN, offN, foff, fty, bd, blkD, op, ol, rfl, hflB, hRdPos0, hRdLast0, hbD, hopLo, hopHi, holLo, holHi⟩
      · refine ⟨none, (fun _ _ _ _ _ _ _ _ h => by cases h), ?_⟩
        have hRo := of_frameHalf_ro_list (m := m) (allowed := writes [])
          [(bBs, blkBs, oCur, 8), (bCur, blkCur, oNext, 8)]
          (by simp) (fun e he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact ⟨hbBs, hhiCur⟩
            · exact ⟨hbCur, hhiNext⟩)
        refine hRo.conseq ?_
        simp only [roSliceProp]
        exact (psep_mono hpCur (psep_mono hpNext (Entails.refl _))).trans
          (psep_pure_intro_left ⟨trivial, hOffCur, hOffNext, Or.inl trivial⟩ (Entails.refl _))
      · rw [bufChain_field_buf] at hflB
        injection hflB with hpair; injection hpair with hfoff _; subst hfoff
        unfold readField? at hRdPos0 hRdLast0
        rw [buf_field_pos] at hRdPos0; rw [buf_field_last] at hRdLast0
        simp only [bind, Option.bind] at hRdPos0 hRdLast0
        obtain ⟨blkN, bsPos, hbN, hloPos, hhiPos, _, _, hencPos⟩ := readVal_to_raw (sk := .ptr) rfl hRdPos0
        obtain ⟨blkN2, bsLast, hbN2, hloLast, hhiLast, _, _, hencLast⟩ := readVal_to_raw (sk := .ptr) rfl hRdLast0
        rw [hbN] at hbN2; injection hbN2 with hbNeq; subst hbNeq
        have hszU8P : sizeofTy linked.tags u8PtrTy = 8 := sizeofTy_scalar linked.tags (sk := .ptr) rfl
        have hlenPos : bsPos.length = 8 := (encodeTyped?_length linked.tags hencPos).1.trans hszU8P
        have hlenLast : bsLast.length = 8 := (encodeTyped?_length linked.tags hencLast).1.trans hszU8P
        obtain ⟨oPos, hoPosEq⟩ : ∃ o : Nat, o = (Int64.ofInt ((Int64.ofInt (offN.toInt + (8 : Nat))).toInt + (16 : Nat))).toInt.toNat := ⟨_, rfl⟩
        have hOffPos : Int64.ofInt ((Int64.ofInt (offN.toInt + (8 : Nat))).toInt + (16 : Nat)) = Int64.ofInt (oPos : Int) := by
          rw [hoPosEq]; exact (int64_ofInt_toInt_toNat hloPos).symm
        rw [← hoPosEq, hlenPos] at hhiPos; rw [hOffPos] at hRdPos0
        obtain ⟨oLast, hoLastEq⟩ : ∃ o : Nat, o = (Int64.ofInt ((Int64.ofInt (offN.toInt + (8 : Nat))).toInt + (24 : Nat))).toInt.toNat := ⟨_, rfl⟩
        have hOffLast : Int64.ofInt ((Int64.ofInt (offN.toInt + (8 : Nat))).toInt + (24 : Nat)) = Int64.ofInt (oLast : Int) := by
          rw [hoLastEq]; exact (int64_ofInt_toInt_toNat hloLast).symm
        rw [← hoLastEq, hlenLast] at hhiLast; rw [hOffLast] at hRdLast0
        have hltN := blkN.sizeLt
        have hpPos := raw_pointsTo_of_readVal_gen (q := frac16) (sk := .ptr) rfl hbN (by rw [hszU8P]; omega) hRdPos0
        have hpLast := raw_pointsTo_of_readVal_gen (q := frac16) (sk := .ptr) rfl hbN (by rw [hszU8P]; omega) hRdLast0
        rw [hszU8P] at hpPos hpLast
        refine ⟨some (bN, offN, oPos, oLast, bd, BlockMeta.ofBlock blkD, op, ol), ?_, ?_⟩
        · intro _ _ _ _ bd' bmD' _ _ h
          injection h with hp
          simp only [Prod.mk.injEq] at hp
          obtain ⟨_, _, _, _, rfl, rfl, _, _⟩ := hp
          refine ⟨blkD.kind, ?_⟩
          have hnot : ¬writes [] bd := by intro hw; obtain ⟨_, hm, _⟩ := hw; cases hm
          simp [frameHalfPCM, C99.Logic.frameOutside_of_not_allowed hnot, hbD]; rfl
        · have hRo := add_blockInfo_frameHalf hbD (of_frameHalf_ro_list (m := m) (allowed := writes [])
            [(bBs, blkBs, oCur, 8), (bCur, blkCur, oNext, 8),
             (bN, blkN, oPos, 8), (bN, blkN, oLast, 8)]
            (by simp) (fun e he => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact ⟨hbBs, hhiCur⟩
              · exact ⟨hbCur, hhiNext⟩
              · exact ⟨hbN, hhiPos⟩
              · exact ⟨hbN, hhiLast⟩))
          refine hRo.conseq ?_
          simp only [roSliceProp]
          calc BlockInfo bd (BlockMeta.ofBlock blkD) ∗
                (BlockInfo bBs (BlockMeta.ofBlock blkBs) ∗ PointsToRaw bBs oCur frac16 (blkSlice blkBs oCur 8)) ∗
                (BlockInfo bCur (BlockMeta.ofBlock blkCur) ∗ PointsToRaw bCur oNext frac16 (blkSlice blkCur oNext 8)) ∗
                (BlockInfo bN (BlockMeta.ofBlock blkN) ∗ PointsToRaw bN oPos frac16 (blkSlice blkN oPos 8)) ∗
                (BlockInfo bN (BlockMeta.ofBlock blkN) ∗ PointsToRaw bN oLast frac16 (blkSlice blkN oLast 8)) ∗ pemp
              ⊢ BlockInfo bd (BlockMeta.ofBlock blkD) ∗
                PointsTo linked.tags bBs oCur frac16 (.ptr bufChainTy) (.ptr bCur offCur) ∗
                PointsTo linked.tags bCur oNext frac16 (.ptr bufChainTy) (.ptr bN offN) ∗
                PointsTo linked.tags bN oPos frac16 u8PtrTy (.ptr bd op) ∗
                PointsTo linked.tags bN oLast frac16 u8PtrTy (.ptr bd ol) ∗ pemp :=
                  psep_mono_right (psep_mono hpCur (psep_mono hpNext (psep_mono hpPos (psep_mono_left hpLast))))
            _ ⊢ PointsTo linked.tags bBs oCur frac16 (.ptr bufChainTy) (.ptr bCur offCur) ∗
                PointsTo linked.tags bCur oNext frac16 (.ptr bufChainTy) (.ptr bN offN) ∗
                BlockInfo bd (BlockMeta.ofBlock blkD) ∗
                PointsTo linked.tags bN oPos frac16 u8PtrTy (.ptr bd op) ∗
                PointsTo linked.tags bN oLast frac16 u8PtrTy (.ptr bd ol) := by pcm_cancel
            _ ⊢ _ := psep_pure_intro_left ⟨trivial, hOffCur, hOffNext,
              Or.inr ⟨bN, offN, oPos, oLast, bd, BlockMeta.ofBlock blkD, op, ol,
                rfl, rfl, hOffPos, hOffLast, hopLo, hopHi, holLo, holHi⟩⟩ (Entails.refl _)
    obtain ⟨ch?, hLiveD, hSt0⟩ := hPreEx
    have hflChainNext : fieldLayout? linked.tags bufChainTy "next" = some (0, .ptr bufChainTy) := by
      simpa [fieldLayout?, CTy.unqual] using bufChain_field_next
    have hflChainBuf : fieldLayout? linked.tags bufChainTy "buf" = some (8, bufTy) := by
      simpa [fieldLayout?, CTy.unqual] using bufChain_field_buf
    have hfn : linked.fns "nghttp2_bufs_next_present" = some bufTU_fn_nghttp2_bufs_next_present := rfl
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_bufs_next_present" [.ptr bBs offBs] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_bufs_next_present"
        (.fnPtr (.int .i32) [.ptr bufsTy] false) [(.ptr bBs offBs, .void)]
        [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
      unfold callState at hcs; injection hcs with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr bufsTy] false [(.ptr bBs offBs, .void)] = some [.ptr bBs offBs] := rfl
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
        (fun rv m' _ => PCMSt m' (fun _ => True) (frameHalfPCM m (writes [])) ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
      intro n
      refine wp_call_fixedF hd hfn (by decide +kernel) rfl hco (by simp [bufTU_fn_nghttp2_bufs_next_present, paramsAllScalar, scalarKind?, CTy.unqual]) hSt0 ?_
      intro i m1 newBlks _ _ hSt1
      refine bufs_next_present_body bufsTy_field_cur hflChainNext hflChainBuf bufTy_field_pos bufTy_field_last hLiveD hSt1 ?_
      intro rv m' os' hsPost
      obtain ⟨hrv, hsQ⟩ := hsPost.elim_pure_left
      rcases hrv with rfl | rfl
      · refine WP.of_det (s' := .returned (.int .i32 0#32) m' os') ?_ (WP.ret ⟨hsQ.conseq (fun _ _ => trivial), Or.inl rfl⟩)
        unfold stepDet; simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn, castVal_int_self m' (.int .i32) .i32 rfl 0#32]
      · refine WP.of_det (s' := .returned (.int .i32 1#32) m' os') ?_ (WP.ret ⟨hsQ.conseq (fun _ _ => trivial), Or.inr rfl⟩)
        unfold stepDet; simp [Cont.topRetTy, CTy.isVoid, CTy.unqual, unwindReturn, castVal_int_self m' (.int .i32) .i32 rfl 1#32]
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn (by rfl)
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    refine ⟨fun h => absurd h (by decide), ?_, ?_, framePreserved_false_of_writes_nil hfr,
      globalsKept_of_framePreserved_empty kept hfr⟩
    · rcases hrv with rfl | rfl <;> exact ⟨_, rfl⟩
    · rcases hrv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-! ## 8. Zero-Field Public APIs in `lib/nghttp2_session.c` (`session_calls`) -/

private theorem enumConst_err_fatal :
    enumConst? linked.tags "NGHTTP2_ERR_FATAL" = some (-900) := by
  rw [LayoutFast.enumConst_eq_aux]; decide +kernel

private theorem is_fatal_body (prog : Prog) (code : BitVec IntKind.i32.bits)
    (hnl : (prog.fnStatics "nghttp2_is_fatal" ++ prog.globalEnv).lookup "NGHTTP2_ERR_FATAL" = none)
    (henum : enumConst? prog.tags "NGHTTP2_ERR_FATAL" = some (-900)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) sessionTU_fn_nghttp2_is_fatal
      (annotateCStmt {} sessionTU_fn_nghttp2_is_fatal.body)
      (fun _ _ args => args = [.int .i32 code])
      (fun m _ _ rv m' _ =>
        rv = .int .i32 (if code.toInt < -900 then 1#32 else 0#32) ∧
        ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [sessionTU_fn_nghttp2_is_fatal, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map]
  iterate 8 vc_unfold
  rw [hnl, henum]
  iterate 6 vc_unfold
  rw [show (BitVec.ofInt IntKind.i32.bits (-900)).toInt = (-900 : Int) from rfl]
  by_cases h : code.toInt < -900 <;>
    (simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; rfl)

private theorem session_get_root_stream_body (prog : Prog) (v0 : Val)
    (ht0 : ValHasCTy (match sessionTU_fn_nghttp2_session_get_root_stream.params with | p :: _ => p.ty | _ => .void) v0)
    (lookup : (prog.fnStatics "nghttp2_session_get_root_stream" ++ prog.globalEnv).lookup "nghttp2_stream_root" =
      some (6, streamRootTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) sessionTU_fn_nghttp2_session_get_root_stream
      (annotateCStmt {} sessionTU_fn_nghttp2_session_get_root_stream.body)
      (fun _ _ args => args = [v0])
      (fun m _ _ rv m' _ => rv = .ptr 6 0 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [sessionTU_fn_nghttp2_session_get_root_stream, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost, List.length_cons, List.length_nil,
    List.take_succ_cons, List.take_zero, List.zip, List.zipWith, List.reverse,
    List.reverseAux, List.map]
  iterate 10 vc_unfold
  rw [lookup]
  rcases ht0 with rfl | ⟨_, _, rfl⟩ <;> simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid]

private theorem session_noop3_body (prog : Prog) (fn : FnDef)
    (hparams : fn.params = sessionTU_fn_nghttp2_session_change_stream_priority.params)
    (hret : fn.retTy = .int .i32)
    (hbody : fn.body = sessionTU_fn_nghttp2_session_change_stream_priority.body)
    (v0 : Val) (v1 : BitVec 32) (v2 : Val)
    (ht0 : ValHasCTy (match sessionTU_fn_nghttp2_session_change_stream_priority.params with | p :: _ => p.ty | _ => .void) v0)
    (ht2 : ValHasCTy (match sessionTU_fn_nghttp2_session_change_stream_priority.params with | _ :: _ :: p :: _ => p.ty | _ => .void) v2) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) fn
      (annotateCStmt {} fn.body)
      (fun _ _ args => args = [v0, .int .i32 v1, v2])
      (fun m _ _ rv m' _ => rv = .int .i32 0#32 ∧ ∀ b, m'.blocks b = m.blocks b) := by
  intro m os args _ _ hargs
  subst args
  rw [hbody]
  dsimp only [fnEntryState, fnEntryPost]
  rw [hparams, hret]
  dsimp only [sessionTU_fn_nghttp2_session_change_stream_priority, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 16 vc_unfold
  rcases ht0 with rfl | ⟨_, _, rfl⟩ <;> rcases ht2 with rfl | ⟨_, _, rfl⟩ <;>
    (simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid]; rfl)

theorem session_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit)
    (hc : c ∈ [nghttp2_is_fatal_contract, nghttp2_session_get_root_stream_contract,
      nghttp2_session_change_stream_priority_contract, nghttp2_session_create_idle_stream_contract])
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (_hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · -- 1. nghttp2_is_fatal
    dsimp only [nghttp2_is_fatal_contract] at hlen hty ⊢
    rcases args with _ | ⟨a0, _ | _⟩ <;> try cases hlen
    obtain ⟨code, rfl⟩ : ∃ v, a0 = .int .i32 v := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.head _)
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_is_fatal" [.int .i32 code] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hscalar : ∀ p ∈ sessionTU_fn_nghttp2_is_fatal.params, isScalarPlaceTy p.ty = true := by
      intro p hp; simp only [sessionTU_fn_nghttp2_is_fatal, List.mem_singleton] at hp; subst hp; rfl
    have htyped : ∀ pv ∈ sessionTU_fn_nghttp2_is_fatal.params.zip [.int .i32 code],
        ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      simp only [sessionTU_fn_nghttp2_is_fatal, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hpv
      subst hpv; exact ⟨code, rfl⟩
    have wp := WPTerm.callState_of_vcFn (fn := sessionTU_fn_nghttp2_is_fatal) rfl rfl rfl
      (erase_annotateCStmt {} _) hscalar
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact ⟨_, rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
      (is_fatal_body linked code rfl enumConst_err_fatal) rfl htyped rfl hcs
    refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hunch⟩ := wp.post hr
    have kept' : GlobalsKept 0 m0 m' := fun b blk hb hne hk => (hunch b).trans (kept b blk hb hne hk)
    refine ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, ?_,
      FramePreserved.of_unchanged (fun b _ => hunch b), kept'⟩
    change (if code.toInt < -900 then 1#32 else 0#32).toInt = if code.toInt < -900 then 1 else 0
    split <;> rfl
  · -- 2. nghttp2_session_get_root_stream
    dsimp only [nghttp2_session_get_root_stream_contract] at hlen hty ⊢
    rcases args with _ | ⟨a0, _ | _⟩ <;> try cases hlen
    have ht0 := hty _ _ (List.Mem.head _)
    obtain ⟨hlook, hrootFields⟩ := init_stream_root_facts hi
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_session_get_root_stream" [a0] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hscalar : ∀ p ∈ sessionTU_fn_nghttp2_session_get_root_stream.params, isScalarPlaceTy p.ty = true := by
      intro p hp; simp only [sessionTU_fn_nghttp2_session_get_root_stream, List.mem_singleton] at hp; subst hp; rfl
    have htyped : ∀ pv ∈ sessionTU_fn_nghttp2_session_get_root_stream.params.zip [a0],
        ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      simp only [sessionTU_fn_nghttp2_session_get_root_stream, List.zip_cons_cons, List.zip_nil_left,
        List.mem_singleton] at hpv
      subst hpv; exact ht0
    have wp := WPTerm.callState_of_vcFn (fn := sessionTU_fn_nghttp2_session_get_root_stream) rfl rfl rfl
      (erase_annotateCStmt {} _) hscalar
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact Or.inr ⟨6, 0, rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
      (session_get_root_stream_body linked a0 ht0 (hlook _)) rfl htyped rfl hcs
    refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hunch⟩ := wp.post hr
    have kept' : GlobalsKept 0 m0 m' := fun b blk hb hne hk => (hunch b).trans (kept b blk hb hne hk)
    obtain ⟨hfF, hfS, hfSt⟩ := hrootFields m' kept'
    exact ⟨fun h => absurd h (by decide), Or.inr ⟨6, 0, rfl⟩,
      ⟨by decide, hfF, hfS, hfSt⟩,
      FramePreserved.of_unchanged (fun b _ => hunch b), kept'⟩
  · -- 3. nghttp2_session_change_stream_priority
    dsimp only [nghttp2_session_change_stream_priority_contract] at hlen hty ⊢
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> try cases hlen
    have ht0 := hty _ _ (List.Mem.head _)
    obtain ⟨v1, rfl⟩ : ∃ v, a1 = .int .i32 v := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    have ht2 := hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_session_change_stream_priority"
        [a0, .int .i32 v1, a2] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hscalar : ∀ p ∈ sessionTU_fn_nghttp2_session_change_stream_priority.params, isScalarPlaceTy p.ty = true := by
      intro p hp; simp only [sessionTU_fn_nghttp2_session_change_stream_priority, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
    have htyped : ∀ pv ∈ sessionTU_fn_nghttp2_session_change_stream_priority.params.zip [a0, .int .i32 v1, a2],
        ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      simp only [sessionTU_fn_nghttp2_session_change_stream_priority, List.zip_cons_cons,
        List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact ht0
      · exact ⟨v1, rfl⟩
      · exact ht2
    have wp := WPTerm.callState_of_vcFn (fn := sessionTU_fn_nghttp2_session_change_stream_priority) rfl rfl rfl
      (erase_annotateCStmt {} _) hscalar
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact ⟨0#32, rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
      (session_noop3_body linked sessionTU_fn_nghttp2_session_change_stream_priority rfl rfl rfl a0 v1 a2 ht0 ht2)
      rfl htyped rfl hcs
    refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hunch⟩ := wp.post hr
    have kept' : GlobalsKept 0 m0 m' := fun b blk hb hne hk => (hunch b).trans (kept b blk hb hne hk)
    exact ⟨fun h => absurd h (by decide), ⟨0#32, rfl⟩, rfl,
      FramePreserved.of_unchanged (fun b _ => hunch b), kept'⟩
  · -- 4. nghttp2_session_create_idle_stream
    dsimp only [nghttp2_session_create_idle_stream_contract] at hlen hty ⊢
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> try cases hlen
    have ht0 := hty _ _ (List.Mem.head _)
    obtain ⟨v1, rfl⟩ : ∃ v, a1 = .int .i32 v := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    have ht2 := hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_session_create_idle_stream"
        [a0, .int .i32 v1, a2] = some s := by
      unfold callState; exact ⟨_, rfl⟩
    obtain ⟨s, hcs⟩ := hcall
    refine ⟨s, hcs, ?_⟩
    have hscalar : ∀ p ∈ sessionTU_fn_nghttp2_session_create_idle_stream.params, isScalarPlaceTy p.ty = true := by
      intro p hp; simp only [sessionTU_fn_nghttp2_session_create_idle_stream, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
    have htyped : ∀ pv ∈ sessionTU_fn_nghttp2_session_create_idle_stream.params.zip [a0, .int .i32 v1, a2],
        ValScalarTyped pv.1.ty pv.2 := by
      intro pv hpv
      simp only [sessionTU_fn_nghttp2_session_create_idle_stream, List.zip_cons_cons,
        List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact ht0
      · exact ⟨v1, rfl⟩
      · exact ht2
    have wp := WPTerm.callState_of_vcFn (fn := sessionTU_fn_nghttp2_session_create_idle_stream) rfl rfl rfl
      (erase_annotateCStmt {} _) hscalar
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact ⟨0#32, rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun b => (heq b).trans (h.2 b)⟩)
      (session_noop3_body linked sessionTU_fn_nghttp2_session_create_idle_stream rfl rfl rfl a0 v1 a2 ht0 ht2)
      rfl htyped rfl hcs
    refine ⟨wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
    obtain ⟨rfl, hunch⟩ := wp.post hr
    have kept' : GlobalsKept 0 m0 m' := fun b blk hb hne hk => (hunch b).trans (kept b blk hb hne hk)
    exact ⟨fun h => absurd h (by decide), ⟨0#32, rfl⟩, rfl,
      FramePreserved.of_unchanged (fun b _ => hunch b), kept'⟩

end Nghttp2.Proof.MemBufSubmit
