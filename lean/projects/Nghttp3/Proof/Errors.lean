import Nghttp3.Proof.Init
import VCGen.AutoCore

namespace Nghttp3.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Nghttp3.Spec Nghttp3.Err

private theorem findSwitch_block (n : Int) (ss : List AnnStmt) :
    AnnStmt.findSwitchAnnTarget n (.block ss) =
      ((AnnStmt.findSwitchAnnList n false ss).map .block).orElse
        (fun _ => (AnnStmt.findSwitchAnnList n true ss).map .block) := rfl

private theorem findSwitch_case (n v : Int) (d : Bool) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.caseStmt v .nop :: tl) =
      if !d && n == v then some (.nop :: tl) else AnnStmt.findSwitchAnnList n d tl := by
  rw [Bool.beq_comm (a := n) (b := v)]
  change (match (if !d && v == n then some AnnStmt.nop else none) with
    | some found => some (found :: tl) | none => AnnStmt.findSwitchAnnList n d tl) = _
  cases (!d && v == n) <;> rfl

private theorem findSwitch_case_hit (n : Int) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n false (.caseStmt n .nop :: tl) = some (.nop :: tl) := by
  simp [findSwitch_case]

private theorem findSwitch_case_miss (n v : Int) (tl : List AnnStmt) (h : n ≠ v) :
    AnnStmt.findSwitchAnnList n false (.caseStmt v .nop :: tl) = AnnStmt.findSwitchAnnList n false tl := by
  simp [findSwitch_case, h]

private theorem findSwitch_case_skip (n v : Int) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n true (.caseStmt v .nop :: tl) = AnnStmt.findSwitchAnnList n true tl := by
  simp [findSwitch_case]

private theorem findSwitch_default (n : Int) (d : Bool) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.defaultStmt .nop :: tl) =
      if d then some (.nop :: tl) else AnnStmt.findSwitchAnnList n d tl := by
  cases d <;> rfl

private theorem findSwitch_return (n : Int) (d : Bool) (e : Option C99.CExpr) (tl : List AnnStmt) :
    AnnStmt.findSwitchAnnList n d (.returnStmt e :: tl) = AnnStmt.findSwitchAnnList n d tl := rfl

private theorem findSwitch_nil (n : Int) (d : Bool) : AnnStmt.findSwitchAnnList n d [] = none := rfl

private abbrev NoWrites : BlockSet := fun _ => False

private abbrev ErrorBody (prog : Prog) (fn : FnDef) (x : BitVec IntKind.i32.bits)
    (result : Mem → Val → Prop) :=
  vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) fn (annotateCStmt {} fn.body)
    (fun _ _ args => args = [.int .i32 x])
    (fun m _ _ rv m' _ => result m' rv ∧ FramePreserved m m' NoWrites)

private theorem literal_result (m : Mem) (msg : String) (b : BlockId) (hle : m.nextBlock ≤ b)
    (base : UInt64) (hsz : msg.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m b hle (msg.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((msg.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ErrorMessage m' msg (.ptr b 0) ∧ FramePreserved m m' NoWrites := by
  dsimp only
  constructor
  · exact ⟨b, _, rfl, allocAt_blocks_eq .., rfl, rfl, rfl, fun _ _ => rfl⟩
  · constructor
    · intro old present _
      have hne : old ≠ b := by
        rintro rfl
        simp [m.fresh _ hle] at present
      apply allocAt_blocks_ne
      exact hne
    · intro new blk absent present _
      by_cases h : new = b
      · subst new
        rw [allocAt_blocks_eq] at present
        cases present
        exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne (hne := h), absent] at present
        cases present

private theorem fatal_body (prog : Prog) (x : BitVec IntKind.i32.bits) :
    ErrorBody prog errTU_fn_nghttp3_err_is_fatal x
      (fun _ rv => rv = .int .i32 (if x.toInt < -900 then 1 else 0)) := by
  intro m os args _ _ hargs
  subst args
  dsimp only [errTU_fn_nghttp3_err_is_fatal, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨by decide, ?_, FramePreserved.of_unchanged fun _ _ => rfl⟩
  change Val.int .i32 (if decide (x.toInt < -900) = true then 1 else 0) = _
  simp

local macro "enter_error_switch" fn:ident x:ident : tactic => `(tactic| (
  intro m os args _ _ hargs
  subst args
  unfold $fn:ident
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk]
  apply vcStmtGen_switch_dispatch
  vc_unfold
  vc_unfold
  refine ⟨.i32, ($x).toInt, rfl, ?_⟩
  dsimp only [List.append, annotateCStmtListAux, annotateCStmtAux]))

local macro "select_error_return" : tactic => `(tactic| (
  simp (config := {maxSteps := 300000}) (disch := first | assumption | decide) only [
    findSwitch_block, ↓findSwitch_case_hit, ↓findSwitch_case_miss,
    ↓findSwitch_case_skip, findSwitch_default, findSwitch_return,
    findSwitch_nil, Option.orElse, Option.map, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem quic_body (prog : Prog) (x : BitVec IntKind.i32.bits) :
    ErrorBody prog errTU_fn_nghttp3_err_infer_quic_app_error_code x
      (fun _ rv => rv = .int .u64 (BitVec.ofNat IntKind.u64.bits (errorResult x.toInt).2.toNat)) := by
  enter_error_switch errTU_fn_nghttp3_err_infer_quic_app_error_code x
  generalize x.toInt = n
  generalize h : errorResult n = result
  unfold errorResult at h
  split at h <;> cases h
  all_goals select_error_return
  all_goals exact ⟨rfl, FramePreserved.refl _ _⟩

private theorem text_body (prog : Prog) (x : BitVec IntKind.i32.bits) :
    ErrorBody prog errTU_fn_nghttp3_strerror x
      (fun m rv => ErrorMessage m (errorResult x.toInt).1 rv) := by
  enter_error_switch errTU_fn_nghttp3_strerror x
  generalize x.toInt = n
  generalize h : errorResult n = result
  unfold errorResult at h
  split at h <;> cases h
  all_goals select_error_return
  all_goals
    unfold vcStrLit
    refine ⟨by decide, ?_⟩
    intro b hle base
    exact literal_result _ _ b hle base (by decide)

private theorem run_error {prog : Prog} {fn : FnDef} {x : BitVec IntKind.i32.bits}
    {result : Mem → Val → Prop} (m : Mem) (os : OSState) (env : Env)
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (params : fn.params = [⟨"liberr", .int .i32⟩]) (fixed : fn.variadic = false)
    (value : fn.retTy.isVoid = false) (typed : ∀ m' rv, result m' rv → ValScalarTyped fn.retTy rv)
    (stable : ∀ m1 m2 rv, (∀ b, m2.blocks b = m1.blocks b) → result m1 rv → result m2 rv)
    (body : ErrorBody prog fn x result) (cert : internalContractOK fn = true := by rfl) :
    ∃ s, callState prog env m os fn.name [.int .i32 x] = some s ∧
      WPTerm prog strict Libc.ExtStep (fun rv m' _ => result m' rv ∧ FramePreserved m m' NoWrites) s := by
  have start : ∃ s, callState prog env m os fn.name [.int .i32 x] = some s := by
    unfold callState
    rw [hp, params]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := start
  refine ⟨s, hs, WPTerm.callState_of_vcFn hf hp fixed (erase_annotateCStmt {} _) ?_
    (Or.inr ⟨value, fun _ _ _ rv m' _ h => typed m' rv h.1⟩) ?_ body
    (by rw [params]; rfl) ?_ rfl hs cert⟩
  · intro p h
    rw [params, List.mem_singleton] at h
    subst p
    rfl
  · intro _ _ _ rv m1 m2 _ _ heq h
    exact ⟨stable m1 m2 rv heq h.1, h.2.of_blocks_eq heq⟩
  · intro pv h
    rw [params] at h
    change pv ∈ [(_, _)] at h
    rw [List.mem_singleton] at h
    subst pv
    exact ⟨x, rfl⟩

theorem error_params (c : FnContract Unit) (hc : c ∈ errTUContracts) :
    c.paramTys = [.int .i32] ∧ c.fnName ≠ "nghttp3_version" := by
  change c ∈ [nghttp3_strerror_contract, nghttp3_err_infer_quic_app_error_code_contract,
    nghttp3_err_is_fatal_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

theorem error_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (owned : BlockSet)
    (c : FnContract Unit) (hc : c ∈ errTUContracts) (m : Mem) (os : OSState)
    (x : BitVec IntKind.i32.bits) :
    let args := [Val.int .i32 x]
    ∃ s, callState prog env m os c.fnName args = some s ∧
      WPTerm prog strict Libc.ExtStep (fun rv m' _ =>
        ValHasCTy c.retTy rv ∧ c.post prog.tags owned () m args rv m' () ∧
        FramePreserved m m' NoWrites) s := by
  obtain ⟨hf, hp⟩ := error_link hi
  change c ∈ [nghttp3_strerror_contract, nghttp3_err_infer_quic_app_error_code_contract,
    nghttp3_err_is_fatal_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨s, hs, wp⟩ := run_error (fn := errTU_fn_nghttp3_strerror) m os env (by rw [hf]; rfl) (by rw [hp]; rfl)
        rfl rfl rfl (fun _ _ ⟨b, _, hv, _⟩ => Or.inr ⟨b, 0, hv⟩)
        (fun _ _ _ heq ⟨b, blk, hv, hb, rest⟩ => ⟨b, blk, hv, (heq b).trans hb, rest⟩)
        (text_body prog x)
    refine ⟨s, hs, wp.mono ?_⟩
    intro rv m' os' h
    obtain ⟨b, _, hv, _⟩ := h.1
    exact ⟨Or.inr ⟨b, 0, hv⟩, h.1, h.2⟩
  · obtain ⟨s, hs, wp⟩ := run_error (fn := errTU_fn_nghttp3_err_infer_quic_app_error_code) m os env (by rw [hf]; rfl) (by rw [hp]; rfl)
        rfl rfl rfl (fun _ _ h => ⟨_, h⟩) (fun _ _ _ _ h => h) (quic_body prog x)
    refine ⟨s, hs, wp.mono ?_⟩
    rintro _ _ _ ⟨rfl, frame⟩
    refine ⟨⟨_, rfl⟩, ?_, frame⟩
    change UInt64.ofNat (errorResult x.toInt).2.toNat = (errorResult x.toInt).2
    simp
  · obtain ⟨s, hs, wp⟩ := run_error (fn := errTU_fn_nghttp3_err_is_fatal) m os env (by rw [hf]; rfl) (by rw [hp]; rfl)
        rfl rfl rfl (fun _ _ h => ⟨_, h⟩) (fun _ _ _ _ h => h) (fatal_body prog x)
    refine ⟨s, hs, wp.mono ?_⟩
    rintro _ _ _ ⟨rfl, frame⟩
    refine ⟨⟨_, rfl⟩, ?_, frame⟩
    change Int32.ofBitVec (if x.toInt < -900 then 1 else 0) = if x.toInt < -900 then 1 else 0
    split <;> rfl

end Nghttp3.Proof
