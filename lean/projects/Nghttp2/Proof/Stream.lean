import Nghttp2.Proof.Option
import Nghttp2.Proof.Simple

/-!
# Verified Safety & Termination Proofs for `lib/nghttp2_stream.c` (`Nghttp2.Proof.Stream`)

Proves all 14 contracted public APIs in `lib/nghttp2_stream.c` on the real linked program
(`Nghttp2.Proof.linked`) using `SepLogic.PCM` + `LoopFreeTerm`:
1. `nghttp2_stream_free` (void no-op)
2. `nghttp2_stream_shutdown` (bitwise OR into `shut_flags`)
3. `nghttp2_stream_check_deferred_item` (`item && (flags & (4U | 8U))`)
4. `nghttp2_stream_check_deferred_by_flow_control` (`item && (flags & 4U)`)
5. `nghttp2_stream_update_remote_initial_window_size` (via static `update_initial_window_size`)
6. `nghttp2_stream_update_local_initial_window_size` (via static `update_initial_window_size`)
7. `nghttp2_stream_promise_fulfilled` (`state = NGHTTP2_STREAM_OPENED`, clear bit 0 of `flags`)
8. `nghttp2_stream_get_parent` (returns `NULL`)
9. `nghttp2_stream_get_next_sibling` (returns `NULL`)
10. `nghttp2_stream_get_previous_sibling` (returns `NULL`)
11. `nghttp2_stream_get_first_child` (returns `NULL`)
12. `nghttp2_stream_get_weight` (returns `16`)
13. `nghttp2_stream_get_sum_dependency_weight` (returns `0`)
14. `nghttp2_stream_get_stream_id` (returns `stream->stream_id`)
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Nghttp2.Proof.Stream

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.Callbacks
open Nghttp2.Proof.Option Nghttp2.Proof.Simple Nghttp2.Proof.LoopFreeTerm
open Nghttp2.Lib.Stream

/-! ## 1. `struct nghttp2_stream` Layout & Field Lemmas -/

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev i64Td : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)
private abbrev stateTd : CTy := .typedef "nghttp2_stream_state" (.int .u32)
private abbrev pqEntryTd : CTy := .typedef "nghttp2_pq_entry" (.anonStruct [("index", sizeTd)])
private abbrev streamTy : CTy := .typedef "nghttp2_stream" (.structTy "nghttp2_stream")
private abbrev outboundItemTy : CTy := .typedef "nghttp2_outbound_item" (.structTy "nghttp2_outbound_item")

private abbrev streamFields : List (String × CTy) :=
  match streamTU.items.find? (fun | .tagDecl false (some "nghttp2_stream") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_stream") _ fs _) => fs
  | _ => []

private abbrev streamFieldsTail : List (String × CTy) := streamFields.drop 2

private theorem stream_fields_eq :
    streamFields = ("state", stateTd) :: ("pq_entry", pqEntryTd) :: streamFieldsTail := rfl

private theorem stream_fields_lookup :
    linked.tags.lookup "nghttp2_stream" = some (.structDef streamFields 1) := rfl

private theorem stream_tail_tagFree :
    streamFieldsTail.all (fun p => isTagFreeTy p.2) = true := by decide +kernel

private theorem pqEntry_size (env : TypeEnv) (fl : Nat) :
    sizeofAux env fl pqEntryTd = 8 := by
  simp [sizeofStructFields, CTy.bitWidth?, memberBit, alignUp]; decide

private theorem pqEntry_align (env : TypeEnv) (fl : Nat) :
    alignofAux env fl pqEntryTd = 8 := by
  simp [alignofFields, CTy.bitWidth?]; decide

private theorem state_size (env : TypeEnv) (fl : Nat) :
    sizeofAux env fl stateTd = 4 := by
  unfold stateTd; rw [sizeofAux, sizeofAux]; rfl

private theorem state_align (env : TypeEnv) (fl : Nat) :
    alignofAux env fl stateTd = 4 := by
  unfold stateTd; rw [alignofAux, alignofAux]; rfl

private theorem stream_size_gen {env : TypeEnv}
    (hlook : env.lookup "nghttp2_stream" = some (.structDef streamFields 1)) :
    sizeofTy env (.structTy "nghttp2_stream") = 128 := by
  have hgo : ∀ (bo al : Nat) (l : List (String × CTy)),
      (∀ p ∈ l, isTagFreeTy p.2 = true) →
      sizeofStructFields env env.length bo al l = sizeofStructFast bo al l := by
    intro bo al l
    induction l generalizing bo al with
    | nil => intro _; simp [sizeofStructFields, sizeofStructFast]
    | cons hd tl ih =>
      intro hmem
      have ⟨hsz, hal⟩ := sizeofAux_alignofAux_tagFree_eq env env.length hd.2 (hmem hd (List.Mem.head _))
      unfold sizeofStructFields sizeofStructFast
      rw [hsz, hal]
      exact ih _ _ (fun p hp => hmem p (List.Mem.tail _ hp))
  unfold sizeofTy sizeofAux
  simp only [hlook, stream_fields_eq]
  unfold sizeofStructFields
  rw [state_size, state_align]
  dsimp only [CTy.bitWidth?, Option.isSome, Option.getD, memberBit, alignUp]
  unfold sizeofStructFields
  rw [pqEntry_size, pqEntry_align]
  dsimp only [CTy.bitWidth?, Option.isSome, Option.getD, memberBit, alignUp]
  change sizeofStructFields env env.length 128 8 streamFieldsTail = 128
  rw [hgo 128 8 streamFieldsTail (fun p hp => List.all_eq_true.mp stream_tail_tagFree p hp)]
  decide +kernel

private theorem stream_size : sizeofTy linked.tags (.structTy "nghttp2_stream") = 128 :=
  stream_size_gen stream_fields_lookup

private theorem stream_align_gen {env : TypeEnv}
    (hlook : env.lookup "nghttp2_stream" = some (.structDef streamFields 1)) :
    alignofTy env (.structTy "nghttp2_stream") = 8 := by
  have hgo : ∀ (al : Nat) (l : List (String × CTy)),
      (∀ p ∈ l, isTagFreeTy p.2 = true) →
      alignofFields env env.length l al = alignofStructFast l al := by
    intro al l
    induction l generalizing al with
    | nil => intro _; simp [alignofFields, alignofStructFast]
    | cons hd tl ih =>
      intro hmem
      have ⟨_, hal⟩ := sizeofAux_alignofAux_tagFree_eq env env.length hd.2 (hmem hd (List.Mem.head _))
      unfold alignofFields alignofStructFast
      rw [hal]
      exact ih _ (fun p hp => hmem p (List.Mem.tail _ hp))
  unfold alignofTy alignofAux
  simp only [hlook, stream_fields_eq]
  unfold alignofFields
  rw [state_align]
  dsimp only [CTy.bitWidth?, Option.isSome]
  unfold alignofFields
  rw [pqEntry_align]
  dsimp only [CTy.bitWidth?, Option.isSome]
  change alignofFields env env.length streamFieldsTail 8 = 8
  rw [hgo 8 streamFieldsTail (fun p hp => List.all_eq_true.mp stream_tail_tagFree p hp)]
  decide +kernel

private theorem stream_align : alignofTy linked.tags (.structTy "nghttp2_stream") = 8 :=
  stream_align_gen stream_fields_lookup

private theorem stream_field_state_gen {env : TypeEnv}
    (hlook : env.lookup "nghttp2_stream" = some (.structDef streamFields 1)) :
    fieldLayout? env (.structTy "nghttp2_stream") "state" = some (0, stateTd) := by
  unfold fieldLayout?
  simp only [CTy.unqual, hlook, stream_fields_eq]
  unfold findStructField
  have hsz : sizeofTy env stateTd = 4 := state_size _ _
  have hal : alignofTy env stateTd = 4 := state_align _ _
  rw [hsz, hal]; rfl

private theorem stream_field_state :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "state" = some (0, stateTd) :=
  stream_field_state_gen stream_fields_lookup

private theorem stream_field_tail_gen {env : TypeEnv}
    (hlook : env.lookup "nghttp2_stream" = some (.structDef streamFields 1))
    {fld : String} {foff fidx : Nat} {fty : CTy}
    (hne1 : ("state" == fld) = false)
    (hne2 : ("pq_entry" == fld) = false)
    (hidx : findStructFieldIdx 128 0 fld streamFieldsTail = some (foff, fidx))
    (hget : streamFieldsTail[fidx]? = some (fld, fty))
    (hnb : fty.bitWidth? = none) :
    fieldLayout? env (.structTy "nghttp2_stream") fld = some (foff, fty) := by
  have hgo : ∀ (bo : Nat) (l : List (String × CTy)),
      (∀ p ∈ l, isTagFreeTy p.2 = true) →
      findStructField env bo fld l = findStructFieldFast bo fld l := by
    intro bo l
    induction l generalizing bo with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hmem
      have ⟨hsz, hal⟩ := sizeofAux_alignofAux_tagFree_eq env (env.length + 1) hd.2
        (hmem hd (List.Mem.head _))
      have hsz' : sizeofTy env hd.2 = tagFreeSize hd.2 := hsz
      have hal' : alignofTy env hd.2 = tagFreeAlign hd.2 := hal
      unfold findStructField findStructFieldFast
      rw [hsz', hal']
      dsimp only
      by_cases hfn : (hd.1 == fld) = true
      · simp [hfn]; rfl
      · simp only [hfn, Bool.false_eq_true, ↓reduceIte]
        exact ih _ (fun p hp => hmem p (List.Mem.tail _ hp))
  unfold fieldLayout?
  simp only [CTy.unqual, hlook, stream_fields_eq]
  unfold findStructField
  have hsz1 : sizeofTy env stateTd = 4 := state_size _ _
  have hal1 : alignofTy env stateTd = 4 := state_align _ _
  rw [hsz1, hal1]; dsimp only
  simp only [hne1, Bool.false_eq_true, ↓reduceIte, CTy.bitWidth?, Option.getD, memberBit, alignUp]
  unfold findStructField
  have hsz2 : sizeofTy env pqEntryTd = 8 := pqEntry_size _ _
  have hal2 : alignofTy env pqEntryTd = 8 := pqEntry_align _ _
  rw [hsz2, hal2]; dsimp only
  simp only [hne2, Bool.false_eq_true, ↓reduceIte, CTy.bitWidth?, Option.getD, memberBit, alignUp]
  change findStructField env 128 fld streamFieldsTail = some (foff, fty)
  rw [hgo 128 streamFieldsTail (fun p hp => List.all_eq_true.mp stream_tail_tagFree p hp)]
  exact findStructFieldFast_of_idx hidx (by simpa using hget) hnb

private theorem stream_field_tail {fld : String} {foff fidx : Nat} {fty : CTy}
    (hne1 : ("state" == fld) = false)
    (hne2 : ("pq_entry" == fld) = false)
    (hidx : findStructFieldIdx 128 0 fld streamFieldsTail = some (foff, fidx))
    (hget : streamFieldsTail[fidx]? = some (fld, fty))
    (hnb : fty.bitWidth? = none) :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") fld = some (foff, fty) :=
  stream_field_tail_gen stream_fields_lookup hne1 hne2 hidx hget hnb

private theorem stream_field_item :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "item" = some (64, .ptr outboundItemTy) :=
  stream_field_tail (fidx := 6) rfl rfl (by decide +kernel) rfl rfl

private theorem stream_field_stream_id :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "stream_id" = some (80, i32Td) :=
  stream_field_tail (fidx := 8) rfl rfl (by decide +kernel) rfl rfl

private theorem stream_field_remote_ws :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "remote_window_size" = some (84, i32Td) :=
  stream_field_tail (fidx := 9) rfl rfl (by decide +kernel) rfl rfl

private theorem stream_field_local_ws :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "local_window_size" = some (100, i32Td) :=
  stream_field_tail (fidx := 13) rfl rfl (by decide +kernel) rfl rfl

private theorem stream_field_flags :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "flags" = some (116, u8Td) :=
  stream_field_tail (fidx := 17) rfl rfl (by decide +kernel) rfl rfl

private theorem stream_field_shut_flags :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "shut_flags" = some (117, u8Td) :=
  stream_field_tail (fidx := 18) rfl rfl (by decide +kernel) rfl rfl

private theorem enumConst_stream_opened :
    enumConst? linked.tags "NGHTTP2_STREAM_OPENED" = some 2 := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem enumConst_update_iws :
    enumConst? linked.tags "update_initial_window_size" = none := by
  rw [enumConst_eq_aux]; decide +kernel

private theorem linked_fn_update_iws :
    linked.fns "update_initial_window_size" = some streamTU_fn_update_initial_window_size := rfl

private theorem linked_proto_update_iws :
    linked.fnProtos "update_initial_window_size" = some (.int .i32, [.ptr i32Td, i32Td, i32Td], false) := rfl

private theorem bv32_ofInt_toNat (x : BitVec 32) : BitVec.ofInt 32 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _

private theorem bv64_ofInt_toInt_of_i32 (x : BitVec 32) :
    (BitVec.ofInt 64 x.toInt).toInt = x.toInt := by
  rw [BitVec.toInt_ofInt]
  have h1 := x.le_toInt; have h2 := x.toInt_lt
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_ofInt_toInt_exact {v : Int} (hlo : -(2 ^ 63 : Int) ≤ v) (hhi : v < (2 ^ 63 : Int)) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_add_small_eq {off : Int64} {k : Nat} (hk : k < 2 ^ 62)
    (hlo : 0 ≤ (Int64.ofInt (off.toInt + k)).toInt) :
    (Int64.ofInt (off.toInt + k)).toInt = off.toInt + k := by
  have h1 := off.le_toInt
  have h2 := off.toInt_lt
  have hmod : (Int64.ofInt (off.toInt + k)).toInt = (off.toInt + k).bmod (2 ^ 64) :=
    BitVec.toInt_ofInt (n := 64) (i := off.toInt + k)
  by_cases hge : off.toInt + k < (2 ^ 63 : Int)
  · rw [hmod]; exact Int.bmod_eq_of_le (by omega) (by omega)
  · exfalso
    have hwrap : (off.toInt + k).bmod (2 ^ 64) = off.toInt + k - (2 ^ 64 : Int) := by
      rw [Int.bmod_def]; omega
    rw [hmod, hwrap] at hlo
    omega

private theorem valHasCTy_i32Td_ret (bv : BitVec 32) : ValHasCTy i32Td (.int .i32 bv) :=
  ⟨bv, rfl⟩

/-! ## 2. `nghttp2_stream_free` (Void No-op) -/

private def streamFreeSpec : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := .void
  ghost := Val
  pre := fun g args => ⌜args = [g]⌝
  post := fun _ _ rv => ⌜rv = .void⌝

private theorem stream_free_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_stream_free"
      streamTU_fn_nghttp2_stream_free streamFreeSpec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }] .void
    streamTU_fn_nghttp2_stream_free.body
    streamFreeSpec.pre streamFreeSpec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamFreeSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; subst a1
  have hlook : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics "nghttp2_stream_free" ++ prog.globalEnv)).lookup "stream" = some (b1, .ptr streamTy) := rfl
  have hread : readVal prog.tags m1 b1 0 (.ptr streamTy) = some g :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl hSt
  dsimp only [streamTU_fn_nghttp2_stream_free]
  refine WP.of_det rfl ?_ -- block -> expr
  refine WP.of_det rfl ?_ -- expr -> cast
  refine WP.of_det rfl ?_ -- cast -> var
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hread, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure rfl ?_ -- castF .void
  refine WP.of_det rfl ?_ -- discard
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_ -- blockEnd []
  refine WP.of_det rfl ?_ -- callFrame [b1]
  rw [freeStack_nil m1]
  have hsPost : PCMSt (m1.freeStack [b1]) (⌜Val.void = Val.void⌝ ∗ pemp) F :=
    (PCMSt.freeStack_step_slot hSt PCMSt.freeStack_empty).intro_pure_left rfl
  exact hk .void (m1.freeStack [b1]) os (hsPost.conseq (psep_emp_right _).mp) trivial

private theorem stream_free_call_ok {m0 : Mem} {os0 : OSState}
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val) (ht1 : ValHasCTy (.ptr streamTy) stream) :
    ∃ s, callState linked versionEnv m os "nghttp2_stream_free" [stream] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ("nghttp2_stream_free" = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics "nghttp2_stream_free" ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧ True ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  have hfn : linked.fns "nghttp2_stream_free" = some streamTU_fn_nghttp2_stream_free := rfl
  have hproto : linked.fnProtos "nghttp2_stream_free" = some (.void, [.ptr streamTy], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_stream_free" streamFreeSpec :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => stream_free_body (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_stream_free" [stream] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_stream_free"
      (.fnPtr .void [.ptr streamTy] false) [(stream, .void)]
      [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs
    rcases ht1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hco : coerceCallArgs m [.ptr streamTy] false [(stream, .void)] = some [stream] := by
    have h1 : castVal m (.ptr streamTy) stream = some stream := by
      rcases ht1 with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, pure, Pure.pure]
  have hSt0 : PCMSt m (streamFreeSpec.pre stream [stream]) (frameHalfPCM m (writes [])) :=
    (of_frameHalf_emp m (writes [])).intro_pure_only rfl
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, hEmp⟩ := hsPost.elim_pure_only
    exact ⟨hEmp, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  exact ⟨fun h => absurd h (by decide), rfl, trivial,
    framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 3. Four Return-NULL Getters (`get_parent`, `get_next_sibling`, `get_previous_sibling`, `get_first_child`) -/

private def streamRetNullSpec : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := .ptr streamTy
  ghost := Val
  pre := fun g args => ⌜args = [g]⌝
  post := fun _ _ rv => ⌜rv = .null⌝

private theorem stream_ret_null_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (fname : String) (fn : FnDef)
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy }])
    (hret : fn.retTy = .ptr streamTy)
    (hbody : fn.body = streamTU_fn_nghttp2_stream_get_parent.body) :
    PCMBodyValid prog cfg ext n fname fn streamRetNullSpec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }] (.ptr streamTy)
    streamTU_fn_nghttp2_stream_get_parent.body
    streamRetNullSpec.pre streamRetNullSpec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    hparams hret hbody rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamRetNullSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; subst a1
  have hlook : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics fname ++ prog.globalEnv)).lookup "stream" = some (b1, .ptr streamTy) := rfl
  have hread : readVal prog.tags m1 b1 0 (.ptr streamTy) = some g :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl hSt
  dsimp only [streamTU_fn_nghttp2_stream_get_parent]
  refine WP.of_det rfl ?_ -- block -> expr (void)stream
  refine WP.of_det rfl ?_ -- expr -> cast
  refine WP.of_det rfl ?_ -- cast -> var
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hread, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure rfl ?_ -- castF .void
  refine WP.of_det rfl ?_ -- discard
  refine WP.of_det rfl ?_ -- stmts: return ((void *)0)
  refine WP.of_det rfl ?_ -- returnStmt
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- cast (void *)
  refine WP.of_det rfl ?_ -- lit 0
  refine WP.of_exprPure rfl ?_ -- castF (.ptr .void) -> .null
  have hcastRet : castVal m1 (.ptr streamTy) .null = some .null := rfl
  refine WP.of_det (by
    change ((castVal m1 (.ptr streamTy) .null).map fun cv => DetStep.next
      (.running (.expr (.ret (.rval cv (.ptr streamTy)) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
    rw [hcastRet]; rfl) ?_
  rw [freeStack_nil m1]
  have hsPost : PCMSt (m1.freeStack [b1]) (⌜Val.null = .null⌝ ∗ pemp) F :=
    (PCMSt.freeStack_step_slot hSt PCMSt.freeStack_empty).intro_pure_left rfl
  exact hk .null (m1.freeStack [b1]) os (hsPost.conseq (psep_emp_right _).mp) trivial

private theorem stream_ret_null_call_ok {m0 : Mem} {os0 : OSState}
    (fname : String) (fn : FnDef)
    (hneVer : fname ≠ "nghttp2_version")
    (hfn : linked.fns fname = some fn)
    (hproto : linked.fnProtos fname = some (.ptr streamTy, [.ptr streamTy], false))
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy }])
    (hret : fn.retTy = .ptr streamTy)
    (hvar : fn.variadic = false)
    (hbody : fn.body = streamTU_fn_nghttp2_stream_get_parent.body)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val) (ht1 : ValHasCTy (.ptr streamTy) stream) :
    ∃ s, callState linked versionEnv m os fname [stream] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        (fname = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics fname ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy (.ptr streamTy) rv ∧ rv = .null ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fname streamRetNullSpec :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨by simp [hparams, streamRetNullSpec], hvar, hret⟩
      (fun i => stream_ret_null_body fname fn hparams hret hbody (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os fname [stream] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fname
      (.fnPtr (.ptr streamTy) [.ptr streamTy] false) [(stream, .void)]
      [] .returnVal versionEnv [] m os (.stop (.ptr streamTy))) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs
    rcases ht1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hco : coerceCallArgs m [.ptr streamTy] false [(stream, .void)] = some [stream] := by
    have h1 : castVal m (.ptr streamTy) stream = some stream := by
      rcases ht1 with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, pure, Pure.pure]
  have hSt0 : PCMSt m (streamRetNullSpec.pre stream [stream]) (frameHalfPCM m (writes [])) :=
    (of_frameHalf_emp m (writes [])).intro_pure_only rfl
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .null) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, hEmp⟩ := hsPost.elim_pure_only
    exact ⟨.null, rfl, hEmp, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn (by rw [hbody]; rfl)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  exact ⟨fun h => absurd h hneVer, Or.inl rfl, rfl,
    framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 4. Two Constant-`int32_t` Getters (`get_weight`, `get_sum_dependency_weight`) -/

private def streamRetConstSpec (k : Int) : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := i32Td
  ghost := Val
  pre := fun g args => ⌜args = [g]⌝
  post := fun _ _ rv => ⌜rv = .int .i32 (BitVec.ofInt 32 k)⌝

private theorem stream_ret_const_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (fname : String) (fn : FnDef) (kval : Int)
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy }])
    (hret : fn.retTy = i32Td)
    (hbody : fn.body = .block [.expr (.cast .void (.var "stream")),
      .returnStmt (some (.lit kval .i32 .none .dec none))]) :
    PCMBodyValid prog cfg ext n fname fn (streamRetConstSpec kval) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }] i32Td
    (.block [.expr (.cast .void (.var "stream")),
      .returnStmt (some (.lit kval .i32 .none .dec none))])
    (streamRetConstSpec kval).pre (streamRetConstSpec kval).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    hparams hret hbody rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamRetConstSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; subst a1
  have hlook : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics fname ++ prog.globalEnv)).lookup "stream" = some (b1, .ptr streamTy) := rfl
  have hread : readVal prog.tags m1 b1 0 (.ptr streamTy) = some g :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl hSt
  refine WP.of_det rfl ?_ -- block -> expr (void)stream
  refine WP.of_det rfl ?_ -- expr -> cast
  refine WP.of_det rfl ?_ -- cast -> var
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hread, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure rfl ?_ -- castF .void
  refine WP.of_det rfl ?_ -- discard
  refine WP.of_det rfl ?_ -- stmts: return kval
  refine WP.of_det rfl ?_ -- returnStmt
  refine WP.of_det rfl ?_ -- lit kval
  have hlit : ofIntCast .i32 kval = .int .i32 (BitVec.ofInt 32 kval) := rfl
  have hcastRet := castVal_int_self m1 i32Td .i32 rfl (BitVec.ofInt 32 kval)
  refine WP.of_det (by
    rw [hlit]
    change ((castVal m1 i32Td (.int .i32 (BitVec.ofInt 32 kval))).map fun cv => DetStep.next
      (.running (.expr (.ret (.rval cv i32Td) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
    rw [hcastRet]; rfl) ?_
  rw [freeStack_nil m1]
  have hsPost : PCMSt (m1.freeStack [b1])
      (⌜Val.int .i32 (BitVec.ofInt 32 kval) = .int .i32 (BitVec.ofInt 32 kval)⌝ ∗ pemp) F :=
    (PCMSt.freeStack_step_slot hSt PCMSt.freeStack_empty).intro_pure_left rfl
  exact hk (.int .i32 (BitVec.ofInt 32 kval)) (m1.freeStack [b1]) os
    (hsPost.conseq (psep_emp_right _).mp) trivial

private theorem stream_ret_const_call_ok {m0 : Mem} {os0 : OSState}
    (fname : String) (fn : FnDef) (kval : Int)
    (hneVer : fname ≠ "nghttp2_version")
    (hfn : linked.fns fname = some fn)
    (hproto : linked.fnProtos fname = some (i32Td, [.ptr streamTy], false))
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy }])
    (hret : fn.retTy = i32Td)
    (hvar : fn.variadic = false)
    (hbody : fn.body = .block [.expr (.cast .void (.var "stream")),
      .returnStmt (some (.lit kval .i32 .none .dec none))])
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val) (ht1 : ValHasCTy (.ptr streamTy) stream) :
    ∃ s, callState linked versionEnv m os fname [stream] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        (fname = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics fname ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy i32Td rv ∧ rv = .int .i32 (BitVec.ofInt 32 kval) ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fname (streamRetConstSpec kval) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨by simp [hparams, streamRetConstSpec], hvar, hret⟩
      (fun i => stream_ret_const_body fname fn kval hparams hret hbody (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os fname [stream] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fname
      (.fnPtr i32Td [.ptr streamTy] false) [(stream, .void)]
      [] .returnVal versionEnv [] m os (.stop i32Td)) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs
    rcases ht1 with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hco : coerceCallArgs m [.ptr streamTy] false [(stream, .void)] = some [stream] := by
    have h1 : castVal m (.ptr streamTy) stream = some stream := by
      rcases ht1 with rfl | ⟨_, _, rfl⟩ <;> rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, pure, Pure.pure]
  have hSt0 : PCMSt m ((streamRetConstSpec kval).pre stream [stream]) (frameHalfPCM m (writes [])) :=
    (of_frameHalf_emp m (writes [])).intro_pure_only rfl
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .int .i32 (BitVec.ofInt 32 kval)) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, hEmp⟩ := hsPost.elim_pure_only
    exact ⟨.int .i32 (BitVec.ofInt 32 kval), castVal_int_self m' i32Td .i32 rfl _, hEmp, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn (by rw [hbody]; rfl)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  exact ⟨fun h => absurd h hneVer, valHasCTy_i32Td_ret _, rfl,
    framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 5. `nghttp2_stream_get_stream_id` -/

private def streamGetIdSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := i32Td
  ghost := BlockId × Int64 × Nat × BitVec 32
  pre := fun g args =>
    let (b, off, oId, sid) := g
    ⌜args = [.ptr b off] ∧ Int64.ofInt (off.toInt + (80 : Nat)) = Int64.ofInt (oId : Int)⌝ ∗
    PointsTo tags b oId Frac.half i32Td (.int .i32 sid)
  post := fun g _ rv =>
    let (b, _, oId, sid) := g
    ⌜rv = .int .i32 sid⌝ ∗
    PointsTo tags b oId Frac.half i32Td (.int .i32 sid)

private theorem stream_get_id_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflId : fieldLayout? prog.tags (.structTy "nghttp2_stream") "stream_id" = some (80, i32Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_stream_get_stream_id"
      streamTU_fn_nghttp2_stream_get_stream_id (streamGetIdSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }] i32Td
    streamTU_fn_nghttp2_stream_get_stream_id.body
    (streamGetIdSpec prog.tags).pre (streamGetIdSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oId, sid⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamGetIdSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddId⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hflId' : fieldLayout? prog.tags streamTy "stream_id" = some (80, i32Td) := by
    simpa [fieldLayout?, CTy.unqual] using hflId
  have hlook : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics "nghttp2_stream_get_stream_id" ++ prog.globalEnv)).lookup "stream" =
      some (b1, .ptr streamTy) := rfl
  have hreadS : readVal prog.tags m1 b1 0 (.ptr streamTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl (hSt.conseq (by pcm_frame))
  have hreadId : readVal prog.tags m1 b (Int64.ofInt (oId : Int)) i32Td = some (.int .i32 sid) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  dsimp only [streamTU_fn_nghttp2_stream_get_stream_id]
  refine WP.of_det rfl ?_ -- block -> returnStmt
  refine WP.of_det rfl ?_ -- returnStmt -> arrow
  refine WP.of_det rfl ?_ -- arrow -> var
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadS, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "stream_id").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt (off.toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflId']; dsimp only [Option.bind]; rw [haddId]
    simp only [readPlace, hreadId, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hcastRet := castVal_int_self m1 i32Td .i32 rfl sid
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det (by
    change ((castVal m1 i32Td (.int .i32 sid)).map fun cv => DetStep.next
      (.running (.expr (.ret (.rval cv i32Td) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
    rw [hcastRet]; rfl) ?_
  rw [freeStack_nil m1]
  have hsFree : PCMSt m1 (StackSlot prog.tags b1 (.ptr streamTy) (.ptr b off) ∗
      (⌜Val.int .i32 sid = .int .i32 sid⌝ ∗ PointsTo prog.tags b oId Frac.half i32Td (.int .i32 sid))) F :=
    (hSt.conseq (by pcm_cancel)).conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
  exact hk (.int .i32 sid) (m1.freeStack [b1]) os hsPost trivial

private theorem stream_get_id_call_ok {m0 : Mem} {os0 : OSState}
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val)
    (hfi : FieldInit linked.tags m stream "nghttp2_stream" "stream_id") :
    ∃ s, callState linked versionEnv m os "nghttp2_stream_get_stream_id" [stream] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ("nghttp2_stream_get_stream_id" = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics "nghttp2_stream_get_stream_id" ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy i32Td rv ∧
        (∃ sid : BitVec 32, rv = .int .i32 sid ∧
          FieldEq linked.tags m' stream "nghttp2_stream" "stream_id" (.int .i32 sid)) ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfi
  obtain ⟨b, off, rfl⟩ : ∃ b off, stream = .ptr b off := by
    rcases stream with _ | _ | _ | ⟨b, off⟩ | _ | _ | _ <;> try (simp [readField?] at hv)
    exact ⟨b, off, rfl⟩
  unfold readField? at hv
  rw [stream_field_stream_id] at hv
  simp only [bind, Option.bind] at hv
  have hcan := readVal_canon (sk := .int .i32) rfl hv
  rcases v with _ | _ | ⟨k, sid⟩ | _ | _ | _ | _ <;> try cases hcan
  obtain ⟨blk, bs, hb, hlo, hhi, _, _, henc⟩ := readVal_to_raw (sk := .int .i32) rfl hv
  have hsz4 : sizeofTy linked.tags i32Td = 4 := sizeofTy_scalar linked.tags (sk := .int .i32) rfl
  have hlen : bs.length = 4 := (encodeTyped?_length linked.tags henc).1.trans hsz4
  obtain ⟨oId, hoEq⟩ : ∃ oId : Nat, oId = (Int64.ofInt (off.toInt + (80 : Nat))).toInt.toNat := ⟨_, rfl⟩
  have haddId : Int64.ofInt (off.toInt + (80 : Nat)) = Int64.ofInt (oId : Int) := by
    rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  rw [← hoEq, hlen] at hhi
  have hlim : oId + 4 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  rw [haddId] at hv
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes []) (q := Frac.half) hb (Or.inl rfl)
    [(oId, 4)] ⟨(fun _ h => by cases h), trivial⟩ (fun p hp => by simp at hp; subst hp; exact hhi)
  have hpId := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .i32) rfl hb (by rw [hsz4]; omega) hv
  rw [hsz4] at hpId
  have hSt0 : PCMSt m ((streamGetIdSpec linked.tags).pre (b, off, oId, sid) [.ptr b off])
      (frameHalfPCM m (writes [])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, streamGetIdSpec]
    exact (psep_mono_right (psep_emp_right _).mp).trans
      (hpId.trans (psep_pure_intro_left ⟨trivial, haddId⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_stream_get_stream_id" = some streamTU_fn_nghttp2_stream_get_stream_id := rfl
  have hproto : linked.fnProtos "nghttp2_stream_get_stream_id" = some (i32Td, [.ptr streamTy], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_stream_get_stream_id"
      (streamGetIdSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => stream_get_id_body stream_field_stream_id (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_stream_get_stream_id" [.ptr b off] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_stream_get_stream_id"
      (.fnPtr i32Td [.ptr streamTy] false) [(.ptr b off, .void)]
      [] .returnVal versionEnv [] m os (.stop i32Td)) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr streamTy] false [(.ptr b off, .void)] = some [.ptr b off] := by
    have h1 : castVal m (.ptr streamTy) (.ptr b off) = some (.ptr b off) := rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsTo linked.tags b oId Frac.half i32Td (.int .i32 sid)) (frameHalfPCM m (writes [])) ∧
      rv = .int .i32 sid) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [streamGetIdSpec] at hsPost
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨.int .i32 sid, castVal_int_self m' i32Td .i32 rfl sid, hsQ, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hrdPost : readVal linked.tags m' b (Int64.ofInt (oId : Int)) i32Td = some (.int .i32 sid) :=
    PCMSt.readVal (hsQ.conseq (psep_emp_right _).mpr)
  have hfe : FieldEq linked.tags m' (.ptr b off) "nghttp2_stream" "stream_id" (.int .i32 sid) := by
    unfold FieldEq readField?
    rw [stream_field_stream_id]
    simp only [bind, Option.bind, haddId]
    exact hrdPost
  exact ⟨fun h => absurd h (by decide), valHasCTy_i32Td_ret sid, ⟨sid, rfl, hfe⟩,
    framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 6. `nghttp2_stream_shutdown` -/

private def streamShutdownSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr streamTy, u8Td]
  retTy := .void
  ghost := BlockId × Nat × BitVec 8 × BitVec 8
  pre := fun g args =>
    let (b, o, sf, flag) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u8 flag] ∧ o + 128 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 117) u8Td (.int .u8 sf)
  post := fun g _ rv =>
    let (b, o, sf, flag) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b (o + 117) u8Td
      (.int .u8 (BitVec.ofInt 8 ((BitVec.ofInt 32 (sf.toNat : Int) ||| BitVec.ofInt 32 (flag.toNat : Int)).toInt)))

private theorem stream_shutdown_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflSf : fieldLayout? prog.tags (.structTy "nghttp2_stream") "shut_flags" = some (117, u8Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_stream_shutdown"
      streamTU_fn_nghttp2_stream_shutdown (streamShutdownSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }, { name := "flag", ty := u8Td }] .void
    streamTU_fn_nghttp2_stream_shutdown.body
    (streamShutdownSpec prog.tags).pre (streamShutdownSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, u8Td]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, sf, flag⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamShutdownSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; subst a1; subst a2
  have hflSf' : fieldLayout? prog.tags streamTy "shut_flags" = some (117, u8Td) := by
    simpa [fieldLayout?, CTy.unqual] using hflSf
  have hadd117 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (117 : Nat)) =
      Int64.ofInt ((o + 117 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hlookS : (("flag", b2, u8Td) :: ("stream", b1, .ptr streamTy) ::
      (prog.fnStatics "nghttp2_stream_shutdown" ++ prog.globalEnv)).lookup "stream" =
      some (b1, .ptr streamTy) := rfl
  have hlookF : (("flag", b2, u8Td) :: ("stream", b1, .ptr streamTy) ::
      (prog.fnStatics "nghttp2_stream_shutdown" ++ prog.globalEnv)).lookup "flag" =
      some (b2, u8Td) := rfl
  have hreadS : readVal prog.tags m1 b1 0 (.ptr streamTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl (hSt.conseq (by pcm_frame))
  have hreadF : readVal prog.tags m1 b2 0 u8Td = some (.int .u8 flag) :=
    PCMSt.read_stackSlot (ty := u8Td) (lty := u8Td) rfl (hSt.conseq (by pcm_frame))
  have hreadSf : readVal prog.tags m1 b (Int64.ofInt ((o + 117 : Nat) : Int)) u8Td = some (.int .u8 sf) :=
    PCMSt.readPointsToRW rfl (hSt.conseq (by pcm_frame))
  dsimp only [streamTU_fn_nghttp2_stream_shutdown]
  refine WP.of_det rfl ?_ -- block -> expr
  refine WP.of_det rfl ?_ -- expr -> assign
  refine WP.of_det rfl ?_ -- assign -> arrow lval
  refine WP.of_det rfl ?_ -- arrow -> var stream
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookS, hreadS, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "shut_flags").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflSf']; dsimp only [Option.bind]; rw [hadd117]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> cast u8
  refine WP.of_det rfl ?_ -- cast -> paren
  refine WP.of_det rfl ?_ -- paren -> bitOr
  refine WP.of_det rfl ?_ -- bitOr -> arrow rval
  refine WP.of_det rfl ?_ -- arrow -> var stream
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookS, hreadS, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "shut_flags").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflSf']; dsimp only [Option.bind]; rw [hadd117]
    simp only [readPlace, hreadSf, u8Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF bitOr -> var flag
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookF, hreadF, u8Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  let or32 : BitVec 32 := BitVec.ofInt 32 (sf.toNat : Int) ||| BitVec.ofInt 32 (flag.toNat : Int)
  have hor : applyBinary cfg prog.tags m1 .bitOr (.int .u8 sf) u8Td.decay (.int .u8 flag) u8Td.decay =
      some (.int .i32 or32, .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hor, Option.map]; rfl) ?_
  let sf' : BitVec 8 := BitVec.ofInt 8 or32.toInt
  have hcast8 : castVal m1 u8Td (.int .i32 or32) = some (.int .u8 sf') := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hcast8, Option.map]; rfl) ?_
  obtain ⟨bs', henc'⟩ := encodeTyped?_of_canon (ty := u8Td) (sk := .int .u8) (v := .int .u8 sf') rfl rfl
  have hStW : PCMSt m1 (PointsToRW prog.tags b (o + 117) u8Td (.int .u8 sf) ∗
      (StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       StackSlot prog.tags b2 u8Td (.int .u8 flag))) F :=
    hSt.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.writePointsToRW hStW rfl rfl henc'
  have hcastW := castVal_int_self m1 u8Td .u8 rfl sf'
  refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval (tags := prog.tags) (ty := u8Td) (rty := u8Td) hcastW hwr2)) ?_
  refine WP.of_det rfl ?_ -- discard
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_ -- blockEnd []
  refine WP.of_det rfl ?_ -- callFrame [b2, b1]
  rw [freeStack_nil m2]
  have hsFree : PCMSt m2 (StackSlot prog.tags b2 u8Td (.int .u8 flag) ∗
      StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = Val.void⌝ ∗ PointsToRW prog.tags b (o + 117) u8Td (.int .u8 sf'))) F :=
    (hSt2.conseq (by pcm_cancel)).conseq (psep_mono_right (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _))))
  have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
  exact hk .void (m2.freeStack [b2, b1]) os hsPost trivial

private theorem stream_shutdown_call_ok {m0 : Mem} {os0 : OSState}
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val) (flag : BitVec 8)
    (hsc : StructCell linked.tags (LibGlobals os0.errnoBlk m0) m stream "nghttp2_stream")
    (hfi : FieldInit linked.tags m stream "nghttp2_stream" "shut_flags") :
    ∃ s, callState linked versionEnv m os "nghttp2_stream_shutdown" [stream, .int .u8 flag] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ("nghttp2_stream_shutdown" = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics "nghttp2_stream_shutdown" ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧
        FieldInit linked.tags m' stream "nghttp2_stream" "shut_flags" ∧
        FramePreserved m m' (writes [stream]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, _⟩, hdisj⟩ := hsc
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  rw [stream_size] at hhi
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi
  have hlim : o + 128 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfi
  unfold readField? at hv
  rw [stream_field_shut_flags] at hv
  simp only [bind, Option.bind] at hv
  have hadd117 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (117 : Nat)) =
      Int64.ofInt ((o + 117 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  rw [hadd117] at hv
  have hcan := readVal_canon (sk := .int .u8) rfl hv
  rcases v with _ | _ | ⟨_, sf⟩ | _ | _ | _ | _ <;> try cases hcan
  have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
    (q := Frac.full) hb (Or.inr hall) [(o + 117, 1)]
    ⟨(fun _ h => by cases h), trivial⟩ (fun p hp => by simp at hp; subst hp; omega)
  have hsz1 : sizeofTy linked.tags u8Td = 1 := sizeofTy_scalar linked.tags (sk := .int .u8) rfl
  have hpSf := raw_pointsToRW_of_readVal_gen (sk := .int .u8) rfl hb hrw (by rw [hsz1]; omega) hv
  rw [hsz1] at hpSf
  have hSt0 : PCMSt m ((streamShutdownSpec linked.tags).pre (b, o, sf, flag)
      [.ptr b (Int64.ofInt (o : Int)), .int .u8 flag])
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, streamShutdownSpec]
    exact (psep_mono_right (psep_emp_right _).mp).trans
      (hpSf.trans (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_stream_shutdown" = some streamTU_fn_nghttp2_stream_shutdown := rfl
  have hproto : linked.fnProtos "nghttp2_stream_shutdown" = some (.void, [.ptr streamTy, u8Td], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_stream_shutdown"
      (streamShutdownSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => stream_shutdown_body stream_field_shut_flags (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_stream_shutdown"
      [.ptr b (Int64.ofInt (o : Int)), .int .u8 flag] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_stream_shutdown"
      (.fnPtr .void [.ptr streamTy, u8Td] false)
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u8 flag, .void)]
      [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr streamTy, u8Td] false
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u8 flag, .void)] =
      some [.ptr b (Int64.ofInt (o : Int)), .int .u8 flag] := by
    have h1 : castVal m (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) = some (.ptr b (Int64.ofInt (o : Int))) := rfl
    have h2 := castVal_int_self m u8Td .u8 rfl flag
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, h2, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsToRW linked.tags b (o + 117) u8Td
        (.int .u8 (BitVec.ofInt 8 ((BitVec.ofInt 32 (sf.toNat : Int) ||| BitVec.ofInt 32 (flag.toNat : Int)).toInt))))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [streamShutdownSpec] at hsPost
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨hsQ, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have hnat' : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
  have hrf : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_stream" "shut_flags" =
      some (.int .u8 (BitVec.ofInt 8 ((BitVec.ofInt 32 (sf.toNat : Int) ||| BitVec.ofInt 32 (flag.toNat : Int)).toInt))) := by
    rw [← hnat'] at hsQ
    exact readField_of_pointsToRW stream_field_shut_flags hlo' (hsQ.conseq (psep_emp_right _).mpr)
  exact ⟨fun h => absurd h (by decide), rfl, by simp [FieldInit, hrf], hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ## 7. `nghttp2_stream_check_deferred_item` & `nghttp2_stream_check_deferred_by_flow_control` -/

private def streamCheckDeferredSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := .int .i32
  ghost := BlockId × Int64 × Nat × Nat × Val × BitVec 8
  pre := fun g args =>
    let (b, off, oItem, oFlags, itemV, flagsV) := g
    ⌜args = [.ptr b off] ∧
      Int64.ofInt (off.toInt + (64 : Nat)) = Int64.ofInt (oItem : Int) ∧
      Int64.ofInt (off.toInt + (116 : Nat)) = Int64.ofInt (oFlags : Int) ∧
      (itemV = .null ∨ ∃ ib ioff, itemV = .ptr ib ioff)⌝ ∗
    PointsTo tags b oItem Frac.half (.ptr outboundItemTy) itemV ∗
    PointsTo tags b oFlags Frac.half u8Td (.int .u8 flagsV)
  post := fun g _ rv =>
    let (b, _, oItem, oFlags, itemV, flagsV) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝ ∗
    PointsTo tags b oItem Frac.half (.ptr outboundItemTy) itemV ∗
    PointsTo tags b oFlags Frac.half u8Td (.int .u8 flagsV)

private theorem stream_check_deferred_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (fname : String) (fn : FnDef) (maskExpr : CExpr) (maskVal : BitVec 32)
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy }])
    (hret : fn.retTy = .int .i32)
    (hbody : fn.body = .block [.returnStmt (some (.logAnd (.arrow (.var "stream") "item")
      (.paren (.binary .bitAnd (.arrow (.var "stream") "flags") maskExpr))))])
    (hevalMask : ∀ env blks m os k fs ctx mods Φ,
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int .u32 maskVal) (.int .u32)) fs) ctx mods) env blks m os k) Φ →
      WP prog cfg ext n (.running (.expr (.eval .rval maskExpr fs) ctx mods) env blks m os k) Φ)
    (hflItem : fieldLayout? prog.tags (.structTy "nghttp2_stream") "item" = some (64, .ptr outboundItemTy))
    (hflFlags : fieldLayout? prog.tags (.structTy "nghttp2_stream") "flags" = some (116, u8Td)) :
    PCMBodyValid prog cfg ext n fname fn (streamCheckDeferredSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }] (.int .i32)
    (.block [.returnStmt (some (.logAnd (.arrow (.var "stream") "item")
      (.paren (.binary .bitAnd (.arrow (.var "stream") "flags") maskExpr))))])
    (streamCheckDeferredSpec prog.tags).pre (streamCheckDeferredSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    hparams hret hbody rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, off, oItem, oFlags, itemV, flagsV⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamCheckDeferredSpec] at hSt ⊢
  obtain ⟨⟨hargs, haddItem, haddFlags, hitemCan⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hflItem' : fieldLayout? prog.tags streamTy "item" = some (64, .ptr outboundItemTy) := by
    simpa [fieldLayout?, CTy.unqual] using hflItem
  have hflFlags' : fieldLayout? prog.tags streamTy "flags" = some (116, u8Td) := by
    simpa [fieldLayout?, CTy.unqual] using hflFlags
  have hlook : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics fname ++ prog.globalEnv)).lookup "stream" = some (b1, .ptr streamTy) := rfl
  have hreadS : readVal prog.tags m1 b1 0 (.ptr streamTy) = some (.ptr b off) :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl (hSt.conseq (by pcm_frame))
  have hreadItem : readVal prog.tags m1 b (Int64.ofInt (oItem : Int)) (.ptr outboundItemTy) = some itemV :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have hreadFlags : readVal prog.tags m1 b (Int64.ofInt (oFlags : Int)) u8Td = some (.int .u8 flagsV) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have finishRet : ∀ (rv : BitVec 32), (Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 1#32) →
      WP prog cfg ext n (.running (.expr (.ret (.rval (.int .i32 rv) (.int .i32)) []) .returnVal [])
        (("stream", b1, .ptr streamTy) :: (prog.fnStatics fname ++ prog.globalEnv)) [] m1 os
        (.blockEnd (("stream", b1, .ptr streamTy) :: (prog.fnStatics fname ++ prog.globalEnv)) [b1]
          (.callFrame env blks (.int .i32)
            (.block [.returnStmt (some (.logAnd (.arrow (.var "stream") "item")
              (.paren (.binary .bitAnd (.arrow (.var "stream") "flags") maskExpr))))]) fs ctx k))) Φ := by
    intro rv hrv
    have hcastRet := castVal_int_self m1 (.int .i32) .i32 rfl rv
    refine WP.of_det (by
      change ((castVal m1 (.int .i32) (.int .i32 rv)).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m1]
    have hsFree : PCMSt m1 (StackSlot prog.tags b1 (.ptr streamTy) (.ptr b off) ∗
        (⌜Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 1#32⌝ ∗
         PointsTo prog.tags b oItem Frac.half (.ptr outboundItemTy) itemV ∗
         PointsTo prog.tags b oFlags Frac.half u8Td (.int .u8 flagsV))) F :=
      (hSt.conseq (by pcm_cancel)).conseq (psep_mono_right (psep_pure_intro_left hrv (Entails.refl _)))
    have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
    exact hk (.int .i32 rv) (m1.freeStack [b1]) os hsPost trivial
  refine WP.of_det rfl ?_ -- block -> returnStmt
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_ -- returnStmt -> logAnd
  refine WP.of_det rfl ?_ -- logAnd -> arrow item
  refine WP.of_det rfl ?_ -- arrow -> var stream
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadS, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "item").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt (off.toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflItem']; dsimp only [Option.bind]; rw [haddItem]
    simp only [readPlace, hreadItem, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  rcases hitemCan with rfl | ⟨ib, ioff, rfl⟩
  · refine WP.of_det rfl ?_ -- logAndF false -> 0
    exact finishRet 0#32 (Or.inl rfl)
  · refine WP.of_det rfl ?_ -- logAndF true -> paren
    refine WP.of_det rfl ?_ -- paren -> bitAnd
    refine WP.of_det rfl ?_ -- bitAnd -> arrow flags
    refine WP.of_det rfl ?_ -- arrow -> var stream
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlook, hreadS, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags streamTy "flags").bind fun (foff, fty) =>
        (readPlace prog.tags m1 [] .rval b (Int64.ofInt (off.toInt + foff)) fty).bind fun r =>
          some (ExprState.ret r _, m1, [])) = _
      rw [hflFlags']; dsimp only [Option.bind]; rw [haddFlags]
      simp only [readPlace, hreadFlags, u8Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- binLhsF bitAnd -> maskExpr
    refine hevalMask _ _ _ _ _ _ _ _ _ ?_
    let res32 : BitVec IntKind.u32.bits := BitVec.ofInt 32 (flagsV.toNat : Int) &&& maskVal
    have hand : applyBinary cfg prog.tags m1 .bitAnd (.int .u8 flagsV) u8Td.decay (.int .u32 maskVal) (.int .u32) =
        some (.int .u32 res32, .int .u32) := by
      change some (Val.int .u32 (BitVec.ofInt 32 (flagsV.toNat : Int) &&& BitVec.ofInt 32 (maskVal.toNat : Int)),
        CTy.int .u32) = _
      rw [bv32_ofInt_toNat]
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hand, Option.map]; rfl) ?_
    by_cases hnz : (res32.toNat != 0) = true
    · refine WP.of_exprPure (by unfold stepExprPure isTruthy; simp only [bind, Option.bind_some]; rfl) ?_
      simp only [hnz, ↓reduceIte]
      exact finishRet 1#32 (Or.inr rfl)
    · have hz : (res32.toNat != 0) = false := Bool.eq_false_iff.mpr hnz
      refine WP.of_exprPure (by unfold stepExprPure isTruthy; simp only [bind, Option.bind_some]; rfl) ?_
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact finishRet 0#32 (Or.inl rfl)

private theorem stream_check_deferred_call_ok {m0 : Mem} {os0 : OSState}
    (fname : String) (fn : FnDef) (maskExpr : CExpr) (maskVal : BitVec 32)
    (hneVer : fname ≠ "nghttp2_version")
    (hfn : linked.fns fname = some fn)
    (hproto : linked.fnProtos fname = some (.int .i32, [.ptr streamTy], false))
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy }])
    (hret : fn.retTy = .int .i32)
    (hvar : fn.variadic = false)
    (hbody : fn.body = .block [.returnStmt (some (.logAnd (.arrow (.var "stream") "item")
      (.paren (.binary .bitAnd (.arrow (.var "stream") "flags") maskExpr))))])
    (hlf : stmtOk (fun _ => false) fn.body = true)
    (hevalMask : ∀ n env blks m os k fs ctx mods Φ,
      WP linked strict ng2ExtNoAlloc n (.running (.expr (.ret (.rval (.int .u32 maskVal) (.int .u32)) fs) ctx mods) env blks m os k) Φ →
      WP linked strict ng2ExtNoAlloc n (.running (.expr (.eval .rval maskExpr fs) ctx mods) env blks m os k) Φ)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val)
    (hfItem : FieldInit linked.tags m stream "nghttp2_stream" "item")
    (hfFlags : FieldInit linked.tags m stream "nghttp2_stream" "flags") :
    ∃ s, callState linked versionEnv m os fname [stream] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        (fname = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics fname ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy (.int .i32) rv ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32) ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨vI, hvI⟩ := Option.isSome_iff_exists.mp hfItem
  obtain ⟨vF, hvF⟩ := Option.isSome_iff_exists.mp hfFlags
  obtain ⟨b, off, rfl⟩ : ∃ b off, stream = .ptr b off := by
    rcases stream with _ | _ | _ | ⟨b, off⟩ | _ | _ | _ <;> try (simp [readField?] at hvI)
    exact ⟨b, off, rfl⟩
  unfold readField? at hvI hvF
  rw [stream_field_item] at hvI
  rw [stream_field_flags] at hvF
  simp only [bind, Option.bind] at hvI hvF
  have hcanI := readVal_canon (sk := .ptr) rfl hvI
  have hitemCan : vI = .null ∨ ∃ ib ioff, vI = .ptr ib ioff := by
    rcases vI with _ | _ | _ | ⟨ib, ioff⟩ | _ | _ | _ <;> try cases hcanI
    · exact Or.inr ⟨ib, ioff, rfl⟩
    · exact Or.inl rfl
  have hcanF := readVal_canon (sk := .int .u8) rfl hvF
  rcases vF with _ | _ | ⟨_, flagsV⟩ | _ | _ | _ | _ <;> try cases hcanF
  obtain ⟨blkI, bsI, hb, hloI, hhiI, _, _, hencI⟩ := readVal_to_raw (sk := .ptr) rfl hvI
  obtain ⟨blkF, bsF, hbF, hloF, hhiF, _, _, hencF⟩ := readVal_to_raw (sk := .int .u8) rfl hvF
  rw [hb, Option.some.injEq] at hbF; subst hbF
  have hsz8 : sizeofTy linked.tags (.ptr outboundItemTy) = 8 := sizeofTy_scalar linked.tags (sk := .ptr) rfl
  have hsz1 : sizeofTy linked.tags u8Td = 1 := sizeofTy_scalar linked.tags (sk := .int .u8) rfl
  have hlenI : bsI.length = 8 := (encodeTyped?_length linked.tags hencI).1.trans hsz8
  have hlenF : bsF.length = 1 := (encodeTyped?_length linked.tags hencF).1.trans hsz1
  obtain ⟨oItem, hoIEq⟩ : ∃ oItem : Nat, oItem = (Int64.ofInt (off.toInt + (64 : Nat))).toInt.toNat := ⟨_, rfl⟩
  obtain ⟨oFlags, hoFEq⟩ : ∃ oFlags : Nat, oFlags = (Int64.ofInt (off.toInt + (116 : Nat))).toInt.toNat := ⟨_, rfl⟩
  have haddI : Int64.ofInt (off.toInt + (64 : Nat)) = Int64.ofInt (oItem : Int) := by
    rw [hoIEq]; exact (int64_ofInt_toInt_toNat hloI).symm
  have haddF : Int64.ofInt (off.toInt + (116 : Nat)) = Int64.ofInt (oFlags : Int) := by
    rw [hoFEq]; exact (int64_ofInt_toInt_toNat hloF).symm
  have hIexact : (Int64.ofInt (off.toInt + (64 : Nat))).toInt = off.toInt + 64 :=
    int64_add_small_eq (k := 64) (by decide) hloI
  have hFexact : (Int64.ofInt (off.toInt + (116 : Nat))).toInt = off.toInt + 116 :=
    int64_add_small_eq (k := 116) (by decide) hloF
  have hgap : oFlags = oItem + 52 := by omega
  rw [← hoIEq, hlenI] at hhiI
  rw [← hoFEq, hlenF] at hhiF
  have hlimI : oItem + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiI blkI.sizeLt
  have hlimF : oFlags + 1 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiF blkI.sizeLt
  rw [haddI] at hvI; rw [haddF] at hvF
  have hpd : rangesPairwiseDisjoint [(oItem, 8), (oFlags, 1)] := by
    refine ⟨?_, (fun _ h => by cases h), trivial⟩
    intro q hq; simp at hq; subst hq; unfold rangeDisjoint; omega
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes []) (q := Frac.half) hb (Or.inl rfl)
    [(oItem, 8), (oFlags, 1)] hpd (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> omega)
  have hpI := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .ptr) rfl hb (by rw [hsz8]; omega) hvI
  have hpF := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .u8) rfl hb (by rw [hsz1]; omega) hvF
  rw [hsz8] at hpI; rw [hsz1] at hpF
  have hSt0 : PCMSt m ((streamCheckDeferredSpec linked.tags).pre (b, off, oItem, oFlags, vI, flagsV) [.ptr b off])
      (frameHalfPCM m (writes [])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, streamCheckDeferredSpec]
    have hdup : BlockInfo b (BlockMeta.ofBlock blkI) ∗
        (PointsToRaw b oItem Frac.half (blkSlice blkI oItem 8) ∗
         PointsToRaw b oFlags Frac.half (blkSlice blkI oFlags 1) ∗ pemp) ⊢
        (BlockInfo b (BlockMeta.ofBlock blkI) ∗ PointsToRaw b oItem Frac.half (blkSlice blkI oItem 8)) ∗
        (BlockInfo b (BlockMeta.ofBlock blkI) ∗ PointsToRaw b oFlags Frac.half (blkSlice blkI oFlags 1)) := by
      refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blkI)))).trans ?_
      pcm_cancel
    exact hdup.trans ((psep_mono hpI hpF).trans
      (psep_pure_intro_left ⟨trivial, haddI, haddF, hitemCan⟩ (Entails.refl _)))
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fname (streamCheckDeferredSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨by simp [hparams, streamCheckDeferredSpec], hvar, hret⟩
      (fun i => stream_check_deferred_body fname fn maskExpr maskVal hparams hret hbody
        (hevalMask i) stream_field_item stream_field_flags (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os fname [.ptr b off] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fname
      (.fnPtr (.int .i32) [.ptr streamTy] false) [(.ptr b off, .void)]
      [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr streamTy] false [(.ptr b off, .void)] = some [.ptr b off] := by
    have h1 : castVal m (.ptr streamTy) (.ptr b off) = some (.ptr b off) := rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [streamCheckDeferredSpec] at hsPost
    obtain ⟨hrv, hsQ⟩ := hsPost.elim_pure_left
    rcases hrv with rfl | rfl
    · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ.pemp_of_any, Or.inl rfl⟩
    · exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hsQ.pemp_of_any, Or.inr rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn hlf
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  refine ⟨fun h => absurd h hneVer, ?_, hrv,
    framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
  rcases hrv with rfl | rfl <;> exact valHasCTy_i32_ret _

/-! ## 8. `nghttp2_stream_promise_fulfilled` -/

private def streamPromiseSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    let (b, o, fl) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 128 < ptrDiffLimit⌝ ∗
    PointsToAny tags b o stateTd ∗
    PointsToRW tags b (o + 116) u8Td (.int .u8 fl)
  post := fun g _ rv =>
    let (b, o, fl) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o stateTd (.int .u32 2#32) ∗
    PointsToRW tags b (o + 116) u8Td
      (.int .u8 (BitVec.ofInt 8 (((BitVec.ofInt 32 (fl.toNat : Int) &&& (~~~(1#32))).toNat : Int))))

private theorem stream_promise_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflSt : fieldLayout? prog.tags (.structTy "nghttp2_stream") "state" = some (0, stateTd))
    (hflFl : fieldLayout? prog.tags (.structTy "nghttp2_stream") "flags" = some (116, u8Td))
    (henumOp : enumConst? prog.tags "NGHTTP2_STREAM_OPENED" = some 2)
    (hlookOp : (prog.fnStatics "nghttp2_stream_promise_fulfilled" ++ prog.globalEnv).lookup "NGHTTP2_STREAM_OPENED" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_stream_promise_fulfilled"
      streamTU_fn_nghttp2_stream_promise_fulfilled (streamPromiseSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy }] .void
    streamTU_fn_nghttp2_stream_promise_fulfilled.body
    (streamPromiseSpec prog.tags).pre (streamPromiseSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, fl⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamPromiseSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hflSt' : fieldLayout? prog.tags streamTy "state" = some (0, stateTd) := by
    simpa [fieldLayout?, CTy.unqual] using hflSt
  have hflFl' : fieldLayout? prog.tags streamTy "flags" = some (116, u8Td) := by
    simpa [fieldLayout?, CTy.unqual] using hflFl
  have hadd0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hadd116 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (116 : Nat)) =
      Int64.ofInt ((o + 116 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hlookS : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics "nghttp2_stream_promise_fulfilled" ++ prog.globalEnv)).lookup "stream" =
      some (b1, .ptr streamTy) := rfl
  have hlookOp' : (("stream", b1, .ptr streamTy) ::
      (prog.fnStatics "nghttp2_stream_promise_fulfilled" ++ prog.globalEnv)).lookup "NGHTTP2_STREAM_OPENED" = none := by
    simpa [List.lookup] using hlookOp
  have hreadS1 : readVal prog.tags m1 b1 0 (.ptr streamTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl (hSt.conseq (by pcm_frame))
  dsimp only [streamTU_fn_nghttp2_stream_promise_fulfilled]
  -- Stmt 1: stream->state = NGHTTP2_STREAM_OPENED;
  refine WP.of_det rfl ?_ -- block -> expr
  refine WP.of_det rfl ?_ -- expr -> assign
  refine WP.of_det rfl ?_ -- assign -> arrow lval
  refine WP.of_det rfl ?_ -- arrow -> var stream
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookS, hreadS1, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "state").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflSt']; dsimp only [Option.bind]; rw [hadd0]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> var NGHTTP2_STREAM_OPENED
  refine WP.of_exprPure (by
    unfold stepExprPure
    simp only [hlookOp', henumOp]; rfl) ?_
  obtain ⟨bsSt, hencSt⟩ := encodeTyped?_of_canon (ty := stateTd) (sk := .int .u32) (v := .int .u32 2#32) rfl rfl
  have hSt1 : PCMSt m1 (PointsToAny prog.tags b o stateTd ∗
      (StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToRW prog.tags b (o + 116) u8Td (.int .u8 fl))) F :=
    hSt.conseq (by pcm_cancel)
  obtain ⟨m2, hwr2, hSt2⟩ := PCMSt.writePointsToAny hSt1 rfl rfl hencSt
  have hcastSt : castVal m1 stateTd (ofIntCast .i32 2) = some (.int .u32 2#32) := rfl
  refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval (tags := prog.tags) (ty := stateTd) (rty := .int .i32) hcastSt hwr2)) ?_
  refine WP.of_det rfl ?_ -- discard
  -- Stmt 2: stream->flags = (uint8_t)(stream->flags & ~1U);
  have hreadS2 : readVal prog.tags m2 b1 0 (.ptr streamTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl (hSt2.conseq (by pcm_frame))
  have hreadFl2 : readVal prog.tags m2 b (Int64.ofInt ((o + 116 : Nat) : Int)) u8Td = some (.int .u8 fl) :=
    PCMSt.readPointsToRW rfl (hSt2.conseq (by pcm_frame))
  refine WP.of_det rfl ?_ -- stmts: stream->flags = ...
  refine WP.of_det rfl ?_ -- expr
  refine WP.of_det rfl ?_ -- assign
  refine WP.of_det rfl ?_ -- arrow lval
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookS, hreadS2, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "flags").bind fun (foff, fty) =>
      (readPlace prog.tags m2 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m2, [])) = _
    rw [hflFl']; dsimp only [Option.bind]; rw [hadd116]; rfl) ?_
  refine WP.of_det rfl ?_ -- assignLhsF -> cast u8
  refine WP.of_det rfl ?_ -- cast -> paren
  refine WP.of_det rfl ?_ -- paren -> bitAnd
  refine WP.of_det rfl ?_ -- bitAnd -> arrow rval
  refine WP.of_det rfl ?_ -- arrow -> var stream
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookS, hreadS2, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy "flags").bind fun (foff, fty) =>
      (readPlace prog.tags m2 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m2, [])) = _
    rw [hflFl']; dsimp only [Option.bind]; rw [hadd116]
    simp only [readPlace, hreadFl2, u8Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF bitAnd -> unary bitNot
  refine WP.of_det rfl ?_ -- unary -> lit 1U
  refine WP.of_det rfl ?_ -- lit 1U -> ret 1U
  have hnot1 : evalUnary .bitNot (ofIntCast .u32 1) = some (.int .u32 (~~~(1#32)), .int .u32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hnot1, Option.map]; rfl) ?_ -- unaryF bitNot -> ~~~1#32
  let and32 : BitVec 32 := BitVec.ofInt 32 (fl.toNat : Int) &&& (~~~(1#32))
  have hand : applyBinary cfg prog.tags m2 .bitAnd (.int .u8 fl) u8Td.decay (.int .u32 (~~~(1#32))) (.int .u32) =
      some (.int .u32 and32, .int .u32) := by
    change some (Val.int .u32 (BitVec.ofInt 32 (fl.toNat : Int) &&& BitVec.ofInt 32 ((~~~(1#32)).toNat : Int)),
      CTy.int .u32) = _
    rw [bv32_ofInt_toNat]
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hand, Option.map]; rfl) ?_
  let fl' : BitVec 8 := BitVec.ofInt 8 (and32.toNat : Int)
  have hcastFl : castVal m2 u8Td (.int .u32 and32) = some (.int .u8 fl') := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hcastFl, Option.map]; rfl) ?_
  obtain ⟨bsFl, hencFl⟩ := encodeTyped?_of_canon (ty := u8Td) (sk := .int .u8) (v := .int .u8 fl') rfl rfl
  have hSt2F : PCMSt m2 (PointsToRW prog.tags b (o + 116) u8Td (.int .u8 fl) ∗
      (PointsToRW prog.tags b o stateTd (.int .u32 2#32) ∗
       StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))))) F :=
    hSt2.conseq (by pcm_cancel)
  obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToRW hSt2F rfl rfl hencFl
  have hcastW := castVal_int_self m2 u8Td .u8 rfl fl'
  refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval (tags := prog.tags) (ty := u8Td) (rty := u8Td) hcastW hwr3)) ?_
  refine WP.of_det rfl ?_ -- discard
  refine WP.of_det rfl ?_ -- stmts []
  refine WP.of_det rfl ?_ -- blockEnd []
  refine WP.of_det rfl ?_ -- callFrame [b1]
  rw [freeStack_nil m3]
  have hsFree : PCMSt m3 (StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜Val.void = Val.void⌝ ∗
       PointsToRW prog.tags b o stateTd (.int .u32 2#32) ∗
       PointsToRW prog.tags b (o + 116) u8Td (.int .u8 fl'))) F :=
    (hSt3.conseq (by pcm_cancel)).conseq (psep_mono_right (psep_pure_intro_left rfl (Entails.refl _)))
  have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
  exact hk .void (m3.freeStack [b1]) os hsPost trivial

private theorem stream_promise_call_ok {m0 : Mem} {os0 : OSState}
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val)
    (hsc : StructCell linked.tags (LibGlobals os0.errnoBlk m0) m stream "nghttp2_stream")
    (hfi : FieldInit linked.tags m stream "nghttp2_stream" "flags") :
    ∃ s, callState linked versionEnv m os "nghttp2_stream_promise_fulfilled" [stream] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ("nghttp2_stream_promise_fulfilled" = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics "nghttp2_stream_promise_fulfilled" ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy .void rv ∧
        (FieldEq linked.tags m' stream "nghttp2_stream" "state" (.int .u32 2) ∧
         FieldInit linked.tags m' stream "nghttp2_stream" "flags") ∧
        FramePreserved m m' (writes [stream]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hal⟩, hdisj⟩ := hsc
  have hszS := stream_size
  have halS := stream_align
  have hszSt : sizeofTy linked.tags stateTd = 4 := state_size _ _
  have halSt : alignofTy linked.tags stateTd = 4 := state_align _ _
  have hszFl : sizeofTy linked.tags u8Td = 1 := sizeofTy_scalar linked.tags (sk := .int .u8) rfl
  obtain ⟨hlo, hhiSt, _, halSt'⟩ := field_align_bounds_of_structCell hin hal stream_field_state
    (by omega) (by rw [halSt, halS]; decide) (by rw [halSt]; decide)
  obtain ⟨_, hhi⟩ := inBounds_iff.mp hin
  rw [hszS] at hhi
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi hhiSt halSt'
  have hlim : o + 128 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfi
  unfold readField? at hv
  rw [stream_field_flags] at hv
  simp only [bind, Option.bind] at hv
  have hadd116 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (116 : Nat)) =
      Int64.ofInt ((o + 116 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  rw [hadd116] at hv
  have hcan := readVal_canon (sk := .int .u8) rfl hv
  rcases v with _ | _ | ⟨_, fl⟩ | _ | _ | _ | _ <;> try cases hcan
  have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
  have hpd : rangesPairwiseDisjoint [(o, 4), (o + 116, 1)] := by
    refine ⟨?_, (fun _ h => by cases h), trivial⟩
    intro q hq; simp at hq; subst hq; unfold rangeDisjoint; omega
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
    (q := Frac.full) hb (Or.inr hall) [(o, 4), (o + 116, 1)] hpd
    (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> omega)
  have hpSt : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 4) ⊢
      PointsToAny linked.tags b o stateTd := by
    have h := pointsToAny_of_raw_slice (tags := linked.tags) (b := b) (ty := stateTd) (o := o) hrw
      (by simpa using halSt') (by rw [hszSt]; omega)
    rwa [hszSt] at h
  have hpFl := raw_pointsToRW_of_readVal_gen (sk := .int .u8) rfl hb hrw (by rw [hszFl]; omega) hv
  rw [hszFl] at hpFl
  have hSt0 : PCMSt m ((streamPromiseSpec linked.tags).pre (b, o, fl) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, streamPromiseSpec]
    have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗
        (PointsToRaw b o Frac.full (blkSlice blk o 4) ∗
         PointsToRaw b (o + 116) Frac.full (blkSlice blk (o + 116) 1) ∗ pemp) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 4)) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 116) Frac.full (blkSlice blk (o + 116) 1)) := by
      refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))).trans ?_
      pcm_cancel
    exact hdup.trans ((psep_mono hpSt hpFl).trans
      (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_stream_promise_fulfilled" = some streamTU_fn_nghttp2_stream_promise_fulfilled := rfl
  have hproto : linked.fnProtos "nghttp2_stream_promise_fulfilled" = some (.void, [.ptr streamTy], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_stream_promise_fulfilled"
      (streamPromiseSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => stream_promise_body stream_field_state stream_field_flags enumConst_stream_opened rfl (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_stream_promise_fulfilled"
      [.ptr b (Int64.ofInt (o : Int))] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_stream_promise_fulfilled"
      (.fnPtr .void [.ptr streamTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)]
      [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr streamTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    have h1 : castVal m (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) = some (.ptr b (Int64.ofInt (o : Int))) := rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (PointsToRW linked.tags b o stateTd (.int .u32 2#32) ∗
          PointsToRW linked.tags b (o + 116) u8Td
            (.int .u8 (BitVec.ofInt 8 (((BitVec.ofInt 32 (fl.toNat : Int) &&& (~~~(1#32))).toNat : Int)))))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [streamPromiseSpec] at hsPost
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨hsQ, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsQ, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have hnat' : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
  have hrfSt : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_stream" "state" =
      some (.int .u32 2#32) := by
    have hq1 : PCMSt m' (PointsToRW linked.tags b ((Int64.ofInt (o : Int)).toInt.toNat + 0) stateTd (.int .u32 2#32) ∗
        PointsToRW linked.tags b (o + 116) u8Td
          (.int .u8 (BitVec.ofInt 8 (((BitVec.ofInt 32 (fl.toNat : Int) &&& (~~~(1#32))).toNat : Int)))))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
      rw [hnat', Nat.add_zero]; exact hsQ
    exact readField_of_pointsToRW stream_field_state hlo' hq1
  have hrfFl : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_stream" "flags" =
      some (.int .u8 (BitVec.ofInt 8 (((BitVec.ofInt 32 (fl.toNat : Int) &&& (~~~(1#32))).toNat : Int)))) := by
    have hq2 := hsQ.conseq (psep_comm _ _).mp
    rw [← hnat'] at hq2
    exact readField_of_pointsToRW stream_field_flags hlo' hq2
  exact ⟨fun h => absurd h (by decide), rfl, ⟨hrfSt, by simp [FieldInit, hrfFl]⟩, hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ## 9. Static `update_initial_window_size` & `update_{remote,local}_initial_window_size` -/

private def updateIwsSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr i32Td, i32Td, i32Td]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (b, o, w, newIws, oldIws) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 newIws, .int .i32 oldIws]⌝ ∗
    PointsToRW tags b o i32Td (.int .i32 w)
  post := fun g _ rv =>
    let (b, o, _, _, _) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 (-1#32)⌝ ∗
    (pexists fun (w' : BitVec 32) => PointsToRW tags b o i32Td (.int .i32 w'))

private theorem update_iws_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "update_initial_window_size"
      streamTU_fn_update_initial_window_size (updateIwsSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "window_size_ptr", ty := .ptr i32Td },
     { name := "new_initial_window_size", ty := i32Td },
     { name := "old_initial_window_size", ty := i32Td }]
    (.int .i32)
    streamTU_fn_update_initial_window_size.body
    (updateIwsSpec prog.tags).pre (updateIwsSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, i32Td]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, w, newIws, oldIws⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, updateIwsSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3
  subst a1; subst a2; subst a3
  have hlookP1 : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("window_size_ptr", b1, .ptr i32Td) ::
      (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)).lookup "window_size_ptr" =
      some (b1, .ptr i32Td) := rfl
  have hlookN1 : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("window_size_ptr", b1, .ptr i32Td) ::
      (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)).lookup "new_initial_window_size" =
      some (b2, i32Td) := rfl
  have hlookO1 : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("window_size_ptr", b1, .ptr i32Td) ::
      (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)).lookup "old_initial_window_size" =
      some (b3, i32Td) := rfl
  have hreadP1 : readVal prog.tags m1 b1 0 (.ptr i32Td) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr i32Td) (lty := .ptr i32Td) rfl (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadN1 : readVal prog.tags m1 b2 0 i32Td = some (.int .i32 newIws) :=
    PCMSt.read_stackSlot (ty := i32Td) (lty := i32Td) rfl
      (((hSt.conseq (psep_assoc _ _ _).mp).drop_left).conseq (psep_assoc _ _ _).mp)
  have hreadO1 : readVal prog.tags m1 b3 0 i32Td = some (.int .i32 oldIws) :=
    PCMSt.read_stackSlot (ty := i32Td) (lty := i32Td) rfl
      (((((hSt.conseq (psep_assoc _ _ _).mp).drop_left).conseq (psep_assoc _ _ _).mp).drop_left).conseq (psep_assoc _ _ _).mp)
  have hreadW1 : readVal prog.tags m1 b (Int64.ofInt (o : Int)) i32Td = some (.int .i32 w) :=
    PCMSt.readPointsToRW rfl (hSt.conseq (psep_comm _ _).mp)
  dsimp only [streamTU_fn_update_initial_window_size]
  -- int64_t new_window_size = (int64_t)(*window_size_ptr) + new_initial_window_size - old_initial_window_size;
  refine WP.of_det rfl ?_ -- block -> decl
  refine WP.of_det rfl ?_ -- decl -> decls [new_window_size]
  refine WP.of_det rfl ?_ -- decls init -> expr sub
  refine WP.of_det rfl ?_ -- sub -> add
  refine WP.of_det rfl ?_ -- add -> cast i64
  refine WP.of_det rfl ?_ -- cast -> paren
  refine WP.of_det rfl ?_ -- paren -> deref
  refine WP.of_det rfl ?_ -- deref -> var window_size_ptr
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookP1, hreadP1, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hreadW1, i32Td, CTy.decay, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  let w64 : BitVec 64 := BitVec.ofInt 64 w.toInt
  have hw64 : castVal m1 i64Td (.int .i32 w) = some (.int .i64 w64) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hw64, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF add -> var new_initial_window_size
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookN1, hreadN1, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  have hwLo := w.le_toInt; have hwHi := w.toInt_lt
  have hnLo := newIws.le_toInt; have hnHi := newIws.toInt_lt
  have hoLo := oldIws.le_toInt; have hoHi := oldIws.toInt_lt
  let s64 : BitVec 64 := BitVec.ofInt 64 (w.toInt + newIws.toInt)
  have hadd64 : applyBinary cfg prog.tags m1 .add (.int .i64 w64) i64Td (.int .i32 newIws) i32Td.decay =
      some (.int .i64 s64, .int .i64) := by
    have h1 : (BitVec.ofInt 64 w64.toInt).toInt = w.toInt := by
      rw [bv64_ofInt_toInt_of_i32, bv64_ofInt_toInt_of_i32]
    have h2 : (BitVec.ofInt 64 newIws.toInt).toInt = newIws.toInt := bv64_ofInt_toInt_of_i32 newIws
    have hrng : IntKind.i64.inRange (w.toInt + newIws.toInt) = true := by
      unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.bits IntKind.signed
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
    change ((if IntKind.i64.inRange ((BitVec.ofInt 64 w64.toInt).toInt + (BitVec.ofInt 64 newIws.toInt).toInt)
      then some (Val.int .i64 (BitVec.ofInt 64 ((BitVec.ofInt 64 w64.toInt).toInt + (BitVec.ofInt 64 newIws.toInt).toInt)))
      else none).bind fun x => some (x, CTy.int .i64)) = _
    rw [h1, h2, hrng]; rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hadd64, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF sub -> var old_initial_window_size
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookO1, hreadO1, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  obtain ⟨nws, hnwsEq⟩ : ∃ x : BitVec 64, x = BitVec.ofInt 64 (w.toInt + newIws.toInt - oldIws.toInt) := ⟨_, rfl⟩
  have hsub64 : applyBinary cfg prog.tags m1 .sub (.int .i64 s64) (.int .i64) (.int .i32 oldIws) i32Td.decay =
      some (.int .i64 nws, .int .i64) := by
    rw [hnwsEq]
    have hs1 : s64.toInt = w.toInt + newIws.toInt := bv64_ofInt_toInt_exact (by omega) (by omega)
    have h1 : (BitVec.ofInt 64 s64.toInt).toInt = w.toInt + newIws.toInt := by
      rw [hs1]; exact bv64_ofInt_toInt_exact (by omega) (by omega)
    have h2 : (BitVec.ofInt 64 oldIws.toInt).toInt = oldIws.toInt := bv64_ofInt_toInt_of_i32 oldIws
    have hrng : IntKind.i64.inRange (w.toInt + newIws.toInt - oldIws.toInt) = true := by
      unfold IntKind.inRange IntKind.minVal IntKind.maxVal IntKind.bits IntKind.signed
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
    change ((if IntKind.i64.inRange ((BitVec.ofInt 64 s64.toInt).toInt - (BitVec.ofInt 64 oldIws.toInt).toInt)
      then some (Val.int .i64 (BitVec.ofInt 64 ((BitVec.ofInt 64 s64.toInt).toInt - (BitVec.ofInt 64 oldIws.toInt).toInt)))
      else none).bind fun x => some (x, CTy.int .i64)) = _
    rw [h1, h2, hrng]; rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hsub64, Option.map]; rfl) ?_
  have hcastInit := castVal_int_self m1 i64Td .i64 rfl nws
  refine WP.localDecl_init_pcm (sk := .int .i64) rfl hcastInit hSt ?_
  intro bNws m2 hSt2
  refine WP.of_det rfl ?_ -- decls []
  have hlookNws : (("new_window_size", bNws, i64Td) :: ("old_initial_window_size", b3, i32Td) ::
      ("new_initial_window_size", b2, i32Td) :: ("window_size_ptr", b1, .ptr i32Td) ::
      (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)).lookup "new_window_size" =
      some (bNws, i64Td) := rfl
  have hlookP2 : (("new_window_size", bNws, i64Td) :: ("old_initial_window_size", b3, i32Td) ::
      ("new_initial_window_size", b2, i32Td) :: ("window_size_ptr", b1, .ptr i32Td) ::
      (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)).lookup "window_size_ptr" =
      some (b1, .ptr i32Td) := rfl
  have hreadNws : readVal prog.tags m2 bNws 0 i64Td = some (.int .i64 nws) :=
    PCMSt.read_stackSlot (ty := i64Td) (lty := i64Td) rfl hSt2
  have hreadP2 : readVal prog.tags m2 b1 0 (.ptr i32Td) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr i32Td) (lty := .ptr i32Td) rfl (hSt2.drop_left.conseq (psep_assoc _ _ _).mp)
  have hnwsInt : nws.toInt = w.toInt + newIws.toInt - oldIws.toInt := by
    rw [hnwsEq]; exact bv64_ofInt_toInt_exact (by omega) (by omega)
  have hfreeAll : ∀ (rv : BitVec 32) (w' : BitVec 32) (mZ : Mem),
      (Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 (-1#32)) →
      PCMSt mZ (StackSlot prog.tags bNws i64Td (.int .i64 nws) ∗
        StackSlot prog.tags b3 i32Td (.int .i32 oldIws) ∗
        StackSlot prog.tags b2 i32Td (.int .i32 newIws) ∗
        StackSlot prog.tags b1 (.ptr i32Td) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b o i32Td (.int .i32 w')) F →
      PCMSt ((mZ.freeStack [bNws]).freeStack [b3, b2, b1])
        (⌜Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 (-1#32)⌝ ∗
         (pexists fun (v' : BitVec 32) => PointsToRW prog.tags b o i32Td (.int .i32 v'))) F := by
    intro rv w' mZ hrv hsZ
    have hs1 : PCMSt (mZ.freeStack [bNws])
        (StackSlot prog.tags b3 i32Td (.int .i32 oldIws) ∗
         StackSlot prog.tags b2 i32Td (.int .i32 newIws) ∗
         StackSlot prog.tags b1 (.ptr i32Td) (.ptr b (Int64.ofInt (o : Int))) ∗
         (⌜Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 (-1#32)⌝ ∗
          (pexists fun (v' : BitVec 32) => PointsToRW prog.tags b o i32Td (.int .i32 v')))) F :=
      PCMSt.freeStack_step_slot
        (hsZ.conseq (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right
          (psep_pure_intro_left hrv (pexists_intro w' (Entails.refl _))))))))
        PCMSt.freeStack_empty
    exact PCMSt.freeStack_step_slot hs1 (fun h2 =>
      PCMSt.freeStack_step_slot h2 (fun h3 => PCMSt.freeStack_step_slot h3 PCMSt.freeStack_empty))
  have finishNeg1 :
      WP prog cfg ext n (.running (.stmt (.block [.returnStmt (some (.unary .neg (.lit 1 .i32 .none .dec none)))]))
        (("new_window_size", bNws, i64Td) :: ("old_initial_window_size", b3, i32Td) ::
         ("new_initial_window_size", b2, i32Td) :: ("window_size_ptr", b1, .ptr i32Td) ::
         (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)) [bNws] m2 os
        (.stmts [.expr (.assign .eq (.deref (.var "window_size_ptr")) (.cast i32Td (.var "new_window_size"))),
                 .returnStmt (some (.lit 0 .i32 .none .dec none))]
          (.blockEnd (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
            ("window_size_ptr", b1, .ptr i32Td) :: (prog.fnStatics "update_initial_window_size" ++ prog.globalEnv)) [b3, b2, b1]
            (.callFrame env blks (.int .i32) streamTU_fn_update_initial_window_size.body fs ctx k)))) Φ := by
    refine WP.of_det rfl ?_ -- block -> returnStmt -1
    refine WP.of_det rfl ?_ -- returnStmt -> unary neg
    refine WP.of_det rfl ?_ -- unary -> lit 1
    refine WP.of_det rfl ?_ -- lit 1 -> ret 1
    have hneg1 : evalUnary .neg (ofIntCast .i32 1) = some (.int .i32 (-1#32), .int .i32) := rfl
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hneg1, Option.map]; rfl) ?_ -- unaryF neg -> -1#32
    have hcastRet := castVal_int_self m2 (.int .i32) .i32 rfl (-1#32)
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det (by
      change ((castVal m2 (.int .i32) (.int .i32 (-1#32))).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks
          (((m2.freeStack []).freeStack [bNws]).freeStack [b3, b2, b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m2]
    exact hk (.int .i32 (-1#32)) ((m2.freeStack [bNws]).freeStack [b3, b2, b1]) os
      (hfreeAll (-1#32) w m2 (Or.inr rfl) (hSt2.conseq (by pcm_cancel))) trivial
  -- if ((-2147483647 - 1) > new_window_size || new_window_size > ((int32_t)((1U << 31) - 1)))
  refine WP.of_det rfl ?_ -- stmts -> ifStmt
  refine WP.of_det rfl ?_ -- ifStmt -> logOr
  refine WP.of_det rfl ?_ -- logOr -> gt
  refine WP.of_det rfl ?_ -- gt -> paren
  refine WP.of_det rfl ?_ -- paren -> sub
  refine WP.of_det rfl ?_ -- sub -> unary neg
  refine WP.of_det rfl ?_ -- unary -> lit 2147483647
  refine WP.of_det rfl ?_ -- lit 2147483647 -> ret 2147483647
  have hnegMax : evalUnary .neg (ofIntCast .i32 2147483647) = some (.int .i32 (-2147483647#32), .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hnegMax, Option.map]; rfl) ?_ -- unaryF neg -> -2147483647
  refine WP.of_det rfl ?_ -- binLhsF sub -> lit 1
  refine WP.of_det rfl ?_ -- lit 1 -> ret 1
  have hsubMin : applyBinary cfg prog.tags m2 .sub (.int .i32 (-2147483647#32)) (.int .i32) (ofIntCast .i32 1) (.int .i32) =
      some (.int .i32 (-2147483648#32), .int .i32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hsubMin, Option.map]; rfl) ?_ -- binRhsF sub -> -2147483648#32
  refine WP.of_det rfl ?_ -- binLhsF gt -> var new_window_size
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookNws, hreadNws, i64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hgtLo : applyBinary cfg prog.tags m2 .gt (.int .i32 (-2147483648#32)) (.int .i32) (.int .i64 nws) i64Td.decay =
      some (.int .i32 (if decide ((-2147483648 : Int) > nws.toInt) then 1#32 else 0#32), .int .i32) := by
    have h1 : (BitVec.ofInt 64 (-2147483648#32 : BitVec 32).toInt).toInt = (-2147483648 : Int) := by decide
    have h2 : (BitVec.ofInt 64 nws.toInt).toInt = nws.toInt := by
      rw [hnwsInt]; exact bv64_ofInt_toInt_exact (by omega) (by omega)
    change some (Val.int .i32 (if decide ((BitVec.ofInt 64 (-2147483648#32 : BitVec 32).toInt).toInt >
      (BitVec.ofInt 64 nws.toInt).toInt) then 1#32 else 0#32), CTy.int .i32) = _
    rw [h1, h2]
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hgtLo, Option.map]; rfl) ?_
  by_cases hlow : (-2147483648 : Int) > nws.toInt
  · have hc : decide ((-2147483648 : Int) > nws.toInt) = true := by simp [hlow]
    simp only [hc, ↓reduceIte]
    refine WP.of_det rfl ?_ -- logOrF true -> 1
    refine WP.of_det rfl ?_ -- branch true
    exact finishNeg1
  · have hc : decide ((-2147483648 : Int) > nws.toInt) = false := by simp [hlow]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_ -- logOrF false -> rhs gt
    refine WP.of_det rfl ?_ -- gt -> var new_window_size
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlookNws, hreadNws, i64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- binLhsF gt -> paren
    refine WP.of_det rfl ?_ -- paren -> cast i32
    refine WP.of_det rfl ?_ -- cast -> paren
    refine WP.of_det rfl ?_ -- paren -> sub
    refine WP.of_det rfl ?_ -- sub -> paren
    refine WP.of_det rfl ?_ -- paren -> shl
    refine WP.of_det rfl ?_ -- shl -> lit 1U
    refine WP.of_det rfl ?_ -- lit 1U -> ret 1U
    refine WP.of_det rfl ?_ -- binLhsF shl -> lit 31
    refine WP.of_det rfl ?_ -- lit 31 -> ret 31
    have hshl31 : applyBinary cfg prog.tags m2 .shl (ofIntCast .u32 1) (.int .u32) (ofIntCast .i32 31) (.int .i32) =
        some (.int .u32 (1#32 <<< 31), .int .u32) := rfl
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hshl31, Option.map]; rfl) ?_ -- binRhsF shl -> 1U << 31
    refine WP.of_det rfl ?_ -- binLhsF sub -> lit 1
    refine WP.of_det rfl ?_ -- lit 1 -> ret 1
    have hsubHi : applyBinary cfg prog.tags m2 .sub (.int .u32 (1#32 <<< 31)) (.int .u32) (ofIntCast .i32 1) (.int .i32) =
        some (.int .u32 2147483647#32, .int .u32) := rfl
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hsubHi, Option.map]; rfl) ?_ -- binRhsF sub -> 2147483647U
    have hcastHi : castVal m2 i32Td (.int .u32 2147483647#32) = some (.int .i32 2147483647#32) := rfl
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hcastHi, Option.map]; rfl) ?_ -- castF i32Td -> 2147483647#32
    have hgtHi : applyBinary cfg prog.tags m2 .gt (.int .i64 nws) i64Td.decay (.int .i32 2147483647#32) i32Td =
        some (.int .i32 (if decide (nws.toInt > (2147483647 : Int)) then 1#32 else 0#32), .int .i32) := by
      have h1 : (BitVec.ofInt 64 nws.toInt).toInt = nws.toInt := by
        rw [hnwsInt]; exact bv64_ofInt_toInt_exact (by omega) (by omega)
      have h2 : (BitVec.ofInt 64 (2147483647#32 : BitVec 32).toInt).toInt = (2147483647 : Int) := by decide
      change some (Val.int .i32 (if decide ((BitVec.ofInt 64 nws.toInt).toInt >
        (BitVec.ofInt 64 (2147483647#32 : BitVec 32).toInt).toInt) then 1#32 else 0#32), CTy.int .i32) = _
      rw [h1, h2]
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hgtHi, Option.map]; rfl) ?_
    by_cases hhigh : nws.toInt > (2147483647 : Int)
    · have hc2 : decide (nws.toInt > (2147483647 : Int)) = true := by simp [hhigh]
      simp only [hc2, ↓reduceIte]
      refine WP.of_det rfl ?_ -- logOrEndF true -> 1
      refine WP.of_det rfl ?_ -- branch true
      exact finishNeg1
    · have hc2 : decide (nws.toInt > (2147483647 : Int)) = false := by simp [hhigh]
      simp only [hc2, Bool.false_eq_true, ↓reduceIte]
      refine WP.of_det rfl ?_ -- logOrEndF false -> 0
      refine WP.of_det rfl ?_ -- branch false -> skip
      -- *window_size_ptr = (int32_t)new_window_size;
      refine WP.of_det rfl ?_ -- skip -> stmts
      refine WP.of_det rfl ?_ -- expr -> assign
      refine WP.of_det rfl ?_ -- assign -> deref lval
      refine WP.of_det rfl ?_ -- deref lval -> var window_size_ptr
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookP2, hreadP2, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by unfold stepExprPure readPlace; simp only [CTy.decay, CTy.unqual]; rfl) ?_ -- derefF .lval
      refine WP.of_det rfl ?_ -- assignLhsF -> cast i32
      refine WP.of_det rfl ?_ -- cast i32 -> var new_window_size
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookNws, hreadNws, i64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      let w' : BitVec 32 := BitVec.ofInt 32 nws.toInt
      have hcastW' : castVal m2 i32Td (.int .i64 nws) = some (.int .i32 w') := rfl
      refine WP.of_exprPure (by unfold stepExprPure; simp only [hcastW', Option.map]; rfl) ?_
      obtain ⟨bsW', hencW'⟩ := encodeTyped?_of_canon (ty := i32Td) (sk := .int .i32) (v := .int .i32 w') rfl rfl
      have hSt2W : PCMSt m2 (PointsToRW prog.tags b o i32Td (.int .i32 w) ∗
          (StackSlot prog.tags bNws i64Td (.int .i64 nws) ∗
           StackSlot prog.tags b1 (.ptr i32Td) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 i32Td (.int .i32 newIws) ∗
           StackSlot prog.tags b3 i32Td (.int .i32 oldIws))) F :=
        hSt2.conseq (by pcm_cancel)
      obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToRW hSt2W rfl rfl hencW'
      have hcastSelf := castVal_int_self m2 i32Td .i32 rfl w'
      refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval (tags := prog.tags) (ty := i32Td) (rty := i32Td) hcastSelf hwr3)) ?_
      refine WP.of_det rfl ?_ -- discard
      refine WP.of_det rfl ?_ -- stmts -> return 0
      refine WP.of_det rfl ?_ -- returnStmt -> lit 0
      refine WP.of_det rfl ?_ -- lit 0
      have hlit0 : ofIntCast .i32 0 = .int .i32 0#32 := rfl
      have hcastRet := castVal_int_self m3 (.int .i32) .i32 rfl 0#32
      refine WP.of_det (by
        rw [hlit0]
        change ((castVal m3 (.int .i32) (.int .i32 0#32)).map fun cv => DetStep.next
          (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks
            ((m3.freeStack [bNws]).freeStack [b3, b2, b1]) os k)) = _
        rw [hcastRet]; rfl) ?_
      exact hk (.int .i32 0#32) ((m3.freeStack [bNws]).freeStack [b3, b2, b1]) os
        (hfreeAll 0#32 w' m3 (Or.inl rfl) (hSt3.conseq (by pcm_cancel))) trivial

private def streamUpdateIwsSpec (tags : TypeEnv) (foff : Nat) : PCMFnSpec where
  paramTys := [.ptr streamTy, i32Td, i32Td]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (b, o, w, newIws, oldIws) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i32 newIws, .int .i32 oldIws] ∧ o + 128 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + foff) i32Td (.int .i32 w)
  post := fun g _ rv =>
    let (b, o, _, _, _) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 (-1#32)⌝ ∗
    (pexists fun (w' : BitVec 32) => PointsToRW tags b (o + foff) i32Td (.int .i32 w'))

private theorem stream_update_iws_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (fname fld : String) (foff : Nat) (fn : FnDef)
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy },
      { name := "new_initial_window_size", ty := i32Td },
      { name := "old_initial_window_size", ty := i32Td }])
    (hret : fn.retTy = .int .i32)
    (hbody : fn.body = .block [.returnStmt (some (.call (.var "update_initial_window_size")
      [.addrOf (.arrow (.var "stream") fld), .var "new_initial_window_size", .var "old_initial_window_size"]))])
    (hfl : fieldLayout? prog.tags (.structTy "nghttp2_stream") fld = some (foff, i32Td))
    (hupdValid : PCMFnValid prog cfg ext n "update_initial_window_size" (updateIwsSpec prog.tags))
    (hupdProto : prog.fnProtos "update_initial_window_size" = some (.int .i32, [.ptr i32Td, i32Td, i32Td], false))
    (hupdEnum : enumConst? prog.tags "update_initial_window_size" = none)
    (hupdLookup : (prog.fnStatics fname ++ prog.globalEnv).lookup "update_initial_window_size" = none) :
    PCMBodyValid prog cfg ext n fname fn (streamUpdateIwsSpec prog.tags foff) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "stream", ty := .ptr streamTy },
     { name := "new_initial_window_size", ty := i32Td },
     { name := "old_initial_window_size", ty := i32Td }]
    (.int .i32)
    (.block [.returnStmt (some (.call (.var "update_initial_window_size")
      [.addrOf (.arrow (.var "stream") fld), .var "new_initial_window_size", .var "old_initial_window_size"]))])
    (streamUpdateIwsSpec prog.tags foff).pre (streamUpdateIwsSpec prog.tags foff).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    hparams hret hbody rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, i32Td]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, w, newIws, oldIws⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, streamUpdateIwsSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2 ha34; injection ha34 with ha3
  subst a1; subst a2; subst a3
  have hfl' : fieldLayout? prog.tags streamTy fld = some (foff, i32Td) := by
    simpa [fieldLayout?, CTy.unqual] using hfl
  have haddF : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Nat)) =
      Int64.ofInt ((o + foff : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hlookS : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("stream", b1, .ptr streamTy) :: (prog.fnStatics fname ++ prog.globalEnv)).lookup "stream" =
      some (b1, .ptr streamTy) := rfl
  have hlookN : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("stream", b1, .ptr streamTy) :: (prog.fnStatics fname ++ prog.globalEnv)).lookup "new_initial_window_size" =
      some (b2, i32Td) := rfl
  have hlookO : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("stream", b1, .ptr streamTy) :: (prog.fnStatics fname ++ prog.globalEnv)).lookup "old_initial_window_size" =
      some (b3, i32Td) := rfl
  have hlookUpd : (("old_initial_window_size", b3, i32Td) :: ("new_initial_window_size", b2, i32Td) ::
      ("stream", b1, .ptr streamTy) :: (prog.fnStatics fname ++ prog.globalEnv)).lookup "update_initial_window_size" =
      none := by simpa [List.lookup] using hupdLookup
  have hreadS : readVal prog.tags m1 b1 0 (.ptr streamTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr streamTy) (lty := .ptr streamTy) rfl (hSt.conseq (psep_assoc _ _ _).mp)
  have hreadN : readVal prog.tags m1 b2 0 i32Td = some (.int .i32 newIws) :=
    PCMSt.read_stackSlot (ty := i32Td) (lty := i32Td) rfl
      (((hSt.conseq (psep_assoc _ _ _).mp).drop_left).conseq (psep_assoc _ _ _).mp)
  have hreadO : readVal prog.tags m1 b3 0 i32Td = some (.int .i32 oldIws) :=
    PCMSt.read_stackSlot (ty := i32Td) (lty := i32Td) rfl
      (((((hSt.conseq (psep_assoc _ _ _).mp).drop_left).conseq (psep_assoc _ _ _).mp).drop_left).conseq (psep_assoc _ _ _).mp)
  refine WP.of_det rfl ?_ -- block -> returnStmt
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_ -- returnStmt -> call
  refine WP.of_det rfl ?_ -- call -> var update_initial_window_size
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hlookUpd, hupdEnum, hupdProto]; rfl) ?_
  refine WP.of_det rfl ?_ -- callFnF -> arg 1: addrOf
  refine WP.of_det rfl ?_ -- addrOf -> arrow lval
  refine WP.of_det rfl ?_ -- arrow -> var stream
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookS, hreadS, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags streamTy fld).bind fun (fo, ft) =>
      (readPlace prog.tags m1 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + fo)) ft).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hfl']; dsimp only [Option.bind]; rw [haddF]; rfl) ?_
  refine WP.of_det rfl ?_ -- addrOfF -> .ptr b (o + foff)
  refine WP.of_det rfl ?_ -- callArgF -> arg 2
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookN, hreadN, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- callArgF -> arg 3
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookO, hreadO, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  have hcoCall : coerceCallArgs m1 [.ptr i32Td, i32Td, i32Td] false
      [(.ptr b (Int64.ofInt ((o + foff : Nat) : Int)), .ptr i32Td),
       (.int .i32 newIws, i32Td), (.int .i32 oldIws, i32Td)] =
      some [.ptr b (Int64.ofInt ((o + foff : Nat) : Int)), .int .i32 newIws, .int .i32 oldIws] := by
    have h1 : castVal m1 (.ptr i32Td) (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) =
        some (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) := rfl
    have h2 := castVal_int_self m1 i32Td .i32 rfl newIws
    have h3 := castVal_int_self m1 i32Td .i32 rfl oldIws
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, h2, h3, pure, Pure.pure]
  have hStCall : PCMSt m1 ((updateIwsSpec prog.tags).pre (b, o + foff, w, newIws, oldIws)
      [.ptr b (Int64.ofInt ((o + foff : Nat) : Int)), .int .i32 newIws, .int .i32 oldIws] ∗
      (StackSlot prog.tags b3 i32Td (.int .i32 oldIws) ∗
       StackSlot prog.tags b2 i32Td (.int .i32 newIws) ∗
       StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))))) F := by
    simp only [updateIwsSpec]
    exact (hSt.conseq (by pcm_cancel)).conseq (psep_mono_left (psep_pure_intro_left trivial (Entails.refl _)))
  refine WP.call (b, o + foff, w, newIws, oldIws) rfl hupdValid rfl hcoCall hStCall trivial ?_
  intro rvC m2 os2 hSt2 _
  simp only [updateIwsSpec] at hSt2
  obtain ⟨hrv, hSt2'⟩ := (hSt2.conseq (psep_assoc _ _ _).mp).elim_pure_left
  rcases hrv with rfl | rfl
  · have hcastRet := castVal_int_self m2 (.int .i32) .i32 rfl 0#32
    refine WP.of_det (by
      change ((castVal m2 (.int .i32) (.int .i32 0#32)).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks
          (m2.freeStack [] |>.freeStack [b3, b2, b1]) os2 k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m2]
    have hsFree : PCMSt m2 (StackSlot prog.tags b3 i32Td (.int .i32 oldIws) ∗
        StackSlot prog.tags b2 i32Td (.int .i32 newIws) ∗
        StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.int .i32 0#32 = .int .i32 0#32 ∨ Val.int .i32 0#32 = .int .i32 (-1#32)⌝ ∗
         (pexists fun (w' : BitVec 32) => PointsToRW prog.tags b (o + foff) i32Td (.int .i32 w')))) F :=
      (hSt2'.conseq (by pcm_cancel)).conseq
        (psep_mono_right (psep_mono_right (psep_mono_right (psep_pure_intro_left (Or.inl rfl) (Entails.refl _)))))
    have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 =>
      PCMSt.freeStack_step_slot h1 (fun h2 => PCMSt.freeStack_step_slot h2 PCMSt.freeStack_empty))
    exact hk (.int .i32 0#32) (m2.freeStack [b3, b2, b1]) os2 hsPost trivial
  · have hcastRet := castVal_int_self m2 (.int .i32) .i32 rfl (-1#32)
    refine WP.of_det (by
      change ((castVal m2 (.int .i32) (.int .i32 (-1#32))).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks
          (m2.freeStack [] |>.freeStack [b3, b2, b1]) os2 k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m2]
    have hsFree : PCMSt m2 (StackSlot prog.tags b3 i32Td (.int .i32 oldIws) ∗
        StackSlot prog.tags b2 i32Td (.int .i32 newIws) ∗
        StackSlot prog.tags b1 (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.int .i32 (-1#32) = .int .i32 0#32 ∨ Val.int .i32 (-1#32) = .int .i32 (-1#32)⌝ ∗
         (pexists fun (w' : BitVec 32) => PointsToRW prog.tags b (o + foff) i32Td (.int .i32 w')))) F :=
      (hSt2'.conseq (by pcm_cancel)).conseq
        (psep_mono_right (psep_mono_right (psep_mono_right (psep_pure_intro_left (Or.inr rfl) (Entails.refl _)))))
    have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 =>
      PCMSt.freeStack_step_slot h1 (fun h2 => PCMSt.freeStack_step_slot h2 PCMSt.freeStack_empty))
    exact hk (.int .i32 (-1#32)) (m2.freeStack [b3, b2, b1]) os2 hsPost trivial

private theorem stream_update_iws_call_ok {m0 : Mem} {os0 : OSState}
    (fname fld : String) (foff : Nat) (fn : FnDef)
    (hneVer : fname ≠ "nghttp2_version")
    (hfoffLe : foff ≤ 124)
    (hfn : linked.fns fname = some fn)
    (hproto : linked.fnProtos fname = some (.int .i32, [.ptr streamTy, i32Td, i32Td], false))
    (hparams : fn.params = [{ name := "stream", ty := .ptr streamTy },
      { name := "new_initial_window_size", ty := i32Td },
      { name := "old_initial_window_size", ty := i32Td }])
    (hret : fn.retTy = .int .i32)
    (hvar : fn.variadic = false)
    (hbody : fn.body = .block [.returnStmt (some (.call (.var "update_initial_window_size")
      [.addrOf (.arrow (.var "stream") fld), .var "new_initial_window_size", .var "old_initial_window_size"]))])
    (hfl : fieldLayout? linked.tags (.structTy "nghttp2_stream") fld = some (foff, i32Td))
    (hupdLookup : (linked.fnStatics fname ++ linked.globalEnv).lookup "update_initial_window_size" = none)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState)
    (stream : Val) (newIws oldIws : BitVec 32)
    (hsc : StructCell linked.tags (LibGlobals os0.errnoBlk m0) m stream "nghttp2_stream")
    (hfi : FieldInit linked.tags m stream "nghttp2_stream" fld) :
    ∃ s, callState linked versionEnv m os fname [stream, .int .i32 newIws, .int .i32 oldIws] = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        (fname = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (linked.fnStatics fname ++ linked.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy (.int .i32) rv ∧
        ((rv = .int .i32 0#32 ∨ rv = .int .i32 (-1#32)) ∧
         FieldInit linked.tags m' stream "nghttp2_stream" fld) ∧
        FramePreserved m m' (writes [stream]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, _⟩, hdisj⟩ := hsc
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  rw [stream_size] at hhi
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi
  have hlim : o + 128 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfi
  unfold readField? at hv
  rw [hfl] at hv
  simp only [bind, Option.bind] at hv
  have haddF : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Nat)) =
      Int64.ofInt ((o + foff : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  rw [haddF] at hv
  have hcan := readVal_canon (sk := .int .i32) rfl hv
  rcases v with _ | _ | ⟨_, w⟩ | _ | _ | _ | _ <;> try cases hcan
  have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
    (q := Frac.full) hb (Or.inr hall) [(o + foff, 4)]
    ⟨(fun _ h => by cases h), trivial⟩ (fun p hp => by simp at hp; subst hp; omega)
  have hsz4 : sizeofTy linked.tags i32Td = 4 := sizeofTy_scalar linked.tags (sk := .int .i32) rfl
  have hpW := raw_pointsToRW_of_readVal_gen (sk := .int .i32) rfl hb hrw (by rw [hsz4]; omega) hv
  rw [hsz4] at hpW
  have hSt0 : PCMSt m ((streamUpdateIwsSpec linked.tags foff).pre (b, o, w, newIws, oldIws)
      [.ptr b (Int64.ofInt (o : Int)), .int .i32 newIws, .int .i32 oldIws])
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, streamUpdateIwsSpec]
    exact (psep_mono_right (psep_emp_right _).mp).trans
      (hpW.trans (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hupdValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "update_initial_window_size"
      (updateIwsSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid linked_fn_update_iws ⟨rfl, rfl, rfl⟩
      (fun i => update_iws_body (n := i)) n
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n fname
      (streamUpdateIwsSpec linked.tags foff) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨by simp [hparams, streamUpdateIwsSpec], hvar, hret⟩
      (fun i => stream_update_iws_body fname fld foff fn hparams hret hbody hfl
        (hupdValid i) linked_proto_update_iws enumConst_update_iws hupdLookup (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os fname
      [.ptr b (Int64.ofInt (o : Int)), .int .i32 newIws, .int .i32 oldIws] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcs⟩ := hcall
  refine ⟨s, hcs, ?_⟩
  have hd : stepDet linked strict s = some (.callFn fname
      (.fnPtr (.int .i32) [.ptr streamTy, i32Td, i32Td] false)
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .i32 newIws, .void), (.int .i32 oldIws, .void)]
      [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
    unfold callState at hcs; rw [hproto] at hcs; injection hcs with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr streamTy, i32Td, i32Td] false
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .i32 newIws, .void), (.int .i32 oldIws, .void)] =
      some [.ptr b (Int64.ofInt (o : Int)), .int .i32 newIws, .int .i32 oldIws] := by
    have h1 : castVal m (.ptr streamTy) (.ptr b (Int64.ofInt (o : Int))) = some (.ptr b (Int64.ofInt (o : Int))) := rfl
    have h2 := castVal_int_self m i32Td .i32 rfl newIws
    have h3 := castVal_int_self m i32Td .i32 rfl oldIws
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1, h2, h3, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (pexists fun (w' : BitVec 32) => PointsToRW linked.tags b (o + foff) i32Td (.int .i32 w'))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧
      (rv = .int .i32 0#32 ∨ rv = .int .i32 (-1#32))) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [streamUpdateIwsSpec] at hsPost
    obtain ⟨hrv, hsQ⟩ := hsPost.elim_pure_left
    rcases hrv with rfl | rfl
    · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
    · exact ⟨.int .i32 (-1#32), castVal_int_self m' (.int .i32) .i32 rfl (-1#32), hsQ, Or.inr rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hctUpd : CalleeTerminates linked strict Libc.ExtStep "update_initial_window_size" :=
    calleeTerminates_internal (fun _ => false) linked_fn_update_iws rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun g => g == "update_initial_window_size") hd hfn
      (by rw [hbody]; rfl)
      (fun p hp => by rw [hparams] at hp; simp at hp; rcases hp with rfl | rfl | rfl <;> rfl)
      (fun sym hsym => by simp at hsym; subst hsym; exact hupdLookup)
      (fun g hg => by simp at hg; subst hg; exact enumConst_update_iws)
      (fun g hg => by simp at hg; subst hg; exact hctUpd) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsQ, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  obtain ⟨w', hsW'⟩ := hsQ.elim_exists
  have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have hnat' : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
  have hrf : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_stream" fld =
      some (.int .i32 w') := by
    rw [← hnat'] at hsW'
    exact readField_of_pointsToRW hfl hlo' (hsW'.conseq (psep_emp_right _).mpr)
  refine ⟨fun h => absurd h hneVer, ?_, ⟨hrv, by simp [FieldInit, hrf]⟩, hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩
  rcases hrv with rfl | rfl <;> exact valHasCTy_i32_ret _

/-! ## 10. Unified TU Dispatch (`stream_calls`) -/

private theorem check_deferred_item_mask : ∀ n env blks m os k fs ctx mods Φ,
    WP linked strict ng2ExtNoAlloc n (.running (.expr (.ret (.rval (.int .u32 12#32) (.int .u32)) fs) ctx mods) env blks m os k) Φ →
    WP linked strict ng2ExtNoAlloc n (.running (.expr (.eval .rval
      (.paren (.binary .bitOr (.lit 4 .u32 .U .dec none) (.lit 8 .u32 .U .dec none))) fs) ctx mods) env blks m os k) Φ := by
  intro n env blks m os k fs ctx mods Φ hk
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- bitOr
  refine WP.of_det rfl ?_ -- lit 4U
  refine WP.of_det rfl ?_ -- binLhsF
  refine WP.of_det rfl ?_ -- lit 8U
  have hor12 : applyBinary strict linked.tags m .bitOr (ofIntCast .u32 4) (.int .u32) (ofIntCast .u32 8) (.int .u32) =
      some (.int .u32 12#32, .int .u32) := rfl
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hor12, Option.map]) hk

private theorem check_deferred_fc_mask : ∀ n env blks m os k fs ctx mods Φ,
    WP linked strict ng2ExtNoAlloc n (.running (.expr (.ret (.rval (.int .u32 4#32) (.int .u32)) fs) ctx mods) env blks m os k) Φ →
    WP linked strict ng2ExtNoAlloc n (.running (.expr (.eval .rval
      (.lit 4 .u32 .U .dec none) fs) ctx mods) env blks m os k) Φ := by
  intro n env blks m os k fs ctx mods Φ hk
  have h4 : ofIntCast .u32 4 = .int .u32 4#32 := rfl
  refine WP.of_exprPure (by
    change some (ExprState.ret (ExprRes.rval (ofIntCast .u32 4) (.int .u32)) fs, m, mods) = _
    rw [h4]) hk

theorem stream_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ streamTUContracts)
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
  simp only [streamTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp2_stream_free
    dsimp only [nghttp2_stream_free_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    have ht1 : ValHasCTy (.ptr streamTy) stream := hty _ _ (List.Mem.head _)
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := stream_free_call_ok m kept os stream ht1
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, rfl, hp, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, rfl, hp, hfr, hgl⟩
  · -- 2. nghttp2_stream_shutdown
    dsimp only [nghttp2_stream_shutdown_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | ⟨flagV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨flag, rfl⟩ : ∃ bv, flagV = .int .u8 bv := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨hsc, hfi⟩ := hpre
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := stream_shutdown_call_ok m kept os stream flag hsc hfi
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, rfl, hp, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, rfl, hp, hfr, hgl⟩
  · -- 3. nghttp2_stream_check_deferred_item
    dsimp only [nghttp2_stream_check_deferred_item_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    obtain ⟨hfI, hfF⟩ := hpre
    have hok := stream_check_deferred_call_ok "nghttp2_stream_check_deferred_item"
      streamTU_fn_nghttp2_stream_check_deferred_item
      (.paren (.binary .bitOr (.lit 4 .u32 .U .dec none) (.lit 8 .u32 .U .dec none))) 12#32
      (by decide) rfl rfl rfl rfl rfl rfl rfl check_deferred_item_mask m kept os stream hfI hfF
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, hrv, hfr, hgl⟩ := hpost rv m' os' hr
    refine ⟨hv, htr, ?_, hfr, hgl⟩
    rcases hrv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · -- 4. nghttp2_stream_check_deferred_by_flow_control
    dsimp only [nghttp2_stream_check_deferred_by_flow_control_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    obtain ⟨hfI, hfF⟩ := hpre
    have hok := stream_check_deferred_call_ok "nghttp2_stream_check_deferred_by_flow_control"
      streamTU_fn_nghttp2_stream_check_deferred_by_flow_control
      (.lit 4 .u32 .U .dec none) 4#32
      (by decide) rfl rfl rfl rfl rfl rfl rfl check_deferred_fc_mask m kept os stream hfI hfF
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, hrv, hfr, hgl⟩ := hpost rv m' os' hr
    refine ⟨hv, htr, ?_, hfr, hgl⟩
    rcases hrv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · -- 5. nghttp2_stream_update_remote_initial_window_size
    dsimp only [nghttp2_stream_update_remote_initial_window_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | ⟨newV, _ | ⟨oldV, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨newIws, rfl⟩ : ∃ bv, newV = .int .i32 bv := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨oldIws, rfl⟩ : ∃ bv, oldV = .int .i32 bv := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨hsc, hfi⟩ := hpre
    have hok := stream_update_iws_call_ok "nghttp2_stream_update_remote_initial_window_size"
      "remote_window_size" 84 streamTU_fn_nghttp2_stream_update_remote_initial_window_size
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl stream_field_remote_ws rfl
      m kept os stream newIws oldIws hsc hfi
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, ⟨hrv, hfi'⟩, hfr, hgl⟩ := hpost rv m' os' hr
    rcases hrv with rfl | rfl
    · exact ⟨hv, htr, ⟨Or.inl rfl, hfi'⟩, hfr, hgl⟩
    · exact ⟨hv, htr, ⟨Or.inr rfl, hfi'⟩, hfr, hgl⟩
  · -- 6. nghttp2_stream_update_local_initial_window_size
    dsimp only [nghttp2_stream_update_local_initial_window_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | ⟨newV, _ | ⟨oldV, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨newIws, rfl⟩ : ∃ bv, newV = .int .i32 bv := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨oldIws, rfl⟩ : ∃ bv, oldV = .int .i32 bv := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨hsc, hfi⟩ := hpre
    have hok := stream_update_iws_call_ok "nghttp2_stream_update_local_initial_window_size"
      "local_window_size" 100 streamTU_fn_nghttp2_stream_update_local_initial_window_size
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl stream_field_local_ws rfl
      m kept os stream newIws oldIws hsc hfi
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, ⟨hrv, hfi'⟩, hfr, hgl⟩ := hpost rv m' os' hr
    rcases hrv with rfl | rfl
    · exact ⟨hv, htr, ⟨Or.inl rfl, hfi'⟩, hfr, hgl⟩
    · exact ⟨hv, htr, ⟨Or.inr rfl, hfi'⟩, hfr, hgl⟩
  · -- 7. nghttp2_stream_promise_fulfilled
    dsimp only [nghttp2_stream_promise_fulfilled_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    obtain ⟨hsc, hfi⟩ := hpre
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := stream_promise_call_ok m kept os stream hsc hfi
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, rfl, hp, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, rfl, hp, hfr, hgl⟩
  · -- 8. nghttp2_stream_get_parent
    dsimp only [nghttp2_stream_get_parent_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    exact stream_ret_null_call_ok "nghttp2_stream_get_parent"
      streamTU_fn_nghttp2_stream_get_parent (by decide) rfl rfl rfl rfl rfl rfl
      m kept os stream (hty _ _ (List.Mem.head _))
  · -- 9. nghttp2_stream_get_next_sibling
    dsimp only [nghttp2_stream_get_next_sibling_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    exact stream_ret_null_call_ok "nghttp2_stream_get_next_sibling"
      streamTU_fn_nghttp2_stream_get_next_sibling (by decide) rfl rfl rfl rfl rfl rfl
      m kept os stream (hty _ _ (List.Mem.head _))
  · -- 10. nghttp2_stream_get_previous_sibling
    dsimp only [nghttp2_stream_get_previous_sibling_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    exact stream_ret_null_call_ok "nghttp2_stream_get_previous_sibling"
      streamTU_fn_nghttp2_stream_get_previous_sibling (by decide) rfl rfl rfl rfl rfl rfl
      m kept os stream (hty _ _ (List.Mem.head _))
  · -- 11. nghttp2_stream_get_first_child
    dsimp only [nghttp2_stream_get_first_child_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    exact stream_ret_null_call_ok "nghttp2_stream_get_first_child"
      streamTU_fn_nghttp2_stream_get_first_child (by decide) rfl rfl rfl rfl rfl rfl
      m kept os stream (hty _ _ (List.Mem.head _))
  · -- 12. nghttp2_stream_get_weight
    dsimp only [nghttp2_stream_get_weight_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    have hok := stream_ret_const_call_ok "nghttp2_stream_get_weight"
      streamTU_fn_nghttp2_stream_get_weight 16 (by decide) rfl rfl rfl rfl rfl rfl
      m kept os stream (hty _ _ (List.Mem.head _))
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, rfl, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, htr, rfl, hfr, hgl⟩
  · -- 13. nghttp2_stream_get_sum_dependency_weight
    dsimp only [nghttp2_stream_get_sum_dependency_weight_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    have hok := stream_ret_const_call_ok "nghttp2_stream_get_sum_dependency_weight"
      streamTU_fn_nghttp2_stream_get_sum_dependency_weight 0 (by decide) rfl rfl rfl rfl rfl rfl
      m kept os stream (hty _ _ (List.Mem.head _))
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, rfl, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, htr, rfl, hfr, hgl⟩
  · -- 14. nghttp2_stream_get_stream_id
    dsimp only [nghttp2_stream_get_stream_id_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨stream, _ | _⟩ <;> try cases hlen
    have hok := stream_get_id_call_ok m kept os stream hpre
    obtain ⟨s, hcs, hsafe, hterm, hpost⟩ := hok
    refine ⟨s, hcs, hsafe, hterm, fun rv m' os' hr => ?_⟩
    obtain ⟨hv, htr, ⟨sid, rfl, hfe⟩, hfr, hgl⟩ := hpost rv m' os' hr
    exact ⟨hv, htr, hfe, hfr, hgl⟩

end Nghttp2.Proof.Stream
