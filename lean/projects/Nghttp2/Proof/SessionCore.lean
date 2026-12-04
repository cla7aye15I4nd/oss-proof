import Nghttp2.Proof.HttpCore

/-!
# Verified Safety & Termination Proofs for Core `lib/nghttp2_session.c` APIs
(`Nghttp2.Proof.SessionCore`)

Proves 8 exported public `nghttp2.h` APIs in `lib/nghttp2_session.c` on the real linked
program (`Nghttp2.Proof.linked`) using `SepLogic.PCM.ContractBridge`:
1. `nghttp2_session_get_effective_local_window_size`
2. `nghttp2_session_get_remote_window_size`
3. `nghttp2_session_get_next_stream_id`
4. `nghttp2_session_get_last_proc_stream_id`
5. `nghttp2_session_check_server_session`
6. `nghttp2_session_get_effective_recv_data_length`
7. `nghttp2_session_get_outbound_queue_size`
8. `nghttp2_session_is_my_stream_id`
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.SessionCore

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ContractBridge
open SepLogic.PCM.LoopFreeTerm Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.Simple
open Nghttp2.Proof.HelperCore Nghttp2.Proof.HttpCore Nghttp2.Lib.Session

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev u32Td : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)
private abbrev sessionTy : CTy := .typedef "nghttp2_session" (.structTy "nghttp2_session")
private abbrev outboundItemTy : CTy := .typedef "nghttp2_outbound_item" (.structTy "nghttp2_outbound_item")
private abbrev obqTy : CTy := .typedef "nghttp2_outbound_queue" (.anonStruct [
  ("head", .ptr outboundItemTy), ("tail", .ptr outboundItemTy), ("n", sizeTd)
])

/-! ## 0. Fast `struct nghttp2_session` Layout & Batched Linkage Facts -/

private def findTagIn (tu : TU) (nm : String) : List (String × CTy) :=
  match tu.items.find? (fun | .tagDecl false (some t) _ _ _ => t == nm | _ => false) with
  | some (.tagDecl false (some _) _ fs _) => fs
  | _ => []

private abbrev mapFlds : List (String × CTy) := findTagIn Nghttp2.Lib.Map.mapTU "nghttp2_map"
private abbrev ratelimFlds : List (String × CTy) := findTagIn Nghttp2.Lib.Ratelim.ratelimTU "nghttp2_ratelim"
private abbrev callbacksFlds : List (String × CTy) := findTagIn Nghttp2.Lib.Callbacks.callbacksTU "nghttp2_session_callbacks"
private abbrev hdDeflaterFlds : List (String × CTy) := findTagIn sessionTU "nghttp2_hd_deflater"
private abbrev hdInflaterFlds : List (String × CTy) := findTagIn sessionTU "nghttp2_hd_inflater"
private abbrev sessionFlds : List (String × CTy) := findTagIn Nghttp2.Lib.Stream.streamTU "nghttp2_session"

private abbrev sessionSmallEnv : TypeEnv := [
  ("nghttp2_map", .structDef mapFlds 1),
  ("nghttp2_ratelim", .structDef ratelimFlds 1),
  ("nghttp2_session_callbacks", .structDef callbacksFlds 1),
  ("nghttp2_hd_deflater", .structDef hdDeflaterFlds 1),
  ("nghttp2_hd_inflater", .structDef hdInflaterFlds 1),
  ("nghttp2_session", .structDef sessionFlds 1)
]

private theorem tags_lookup_map : linked.tags.lookup "nghttp2_map" = some (.structDef mapFlds 1) := rfl
private theorem tags_lookup_ratelim : linked.tags.lookup "nghttp2_ratelim" = some (.structDef ratelimFlds 1) := rfl
private theorem tags_lookup_callbacks : linked.tags.lookup "nghttp2_session_callbacks" = some (.structDef callbacksFlds 1) := rfl
private theorem tags_lookup_hd_deflater : linked.tags.lookup "nghttp2_hd_deflater" = some (.structDef hdDeflaterFlds 1) := rfl
private theorem tags_lookup_hd_inflater : linked.tags.lookup "nghttp2_hd_inflater" = some (.structDef hdInflaterFlds 1) := rfl
private theorem tags_lookup_session : linked.tags.lookup "nghttp2_session" = some (.structDef sessionFlds 1) := rfl

private theorem sessionSmallEnv_sub : ∀ tag defn,
    sessionSmallEnv.lookup tag = some defn → linked.tags.lookup tag = some defn := by
  intro tag defn h
  unfold sessionSmallEnv at h; simp only [List.lookup] at h
  split at h
  · rename_i heq; have ht : tag = "nghttp2_map" := beq_iff_eq.mp heq
    subst ht; injection h with hd; subst hd; exact tags_lookup_map
  · split at h
    · rename_i heq; have ht : tag = "nghttp2_ratelim" := beq_iff_eq.mp heq
      subst ht; injection h with hd; subst hd; exact tags_lookup_ratelim
    · split at h
      · rename_i heq; have ht : tag = "nghttp2_session_callbacks" := beq_iff_eq.mp heq
        subst ht; injection h with hd; subst hd; exact tags_lookup_callbacks
      · split at h
        · rename_i heq; have ht : tag = "nghttp2_hd_deflater" := beq_iff_eq.mp heq
          subst ht; injection h with hd; subst hd; exact tags_lookup_hd_deflater
        · split at h
          · rename_i heq; have ht : tag = "nghttp2_hd_inflater" := beq_iff_eq.mp heq
            subst ht; injection h with hd; subst hd; exact tags_lookup_hd_inflater
          · split at h
            · rename_i heq; have ht : tag = "nghttp2_session" := beq_iff_eq.mp heq
              subst ht; injection h with hd; subst hd; exact tags_lookup_session
            · cases h

private theorem sessionFlds_closed : LayoutFast.fieldsClosedIn sessionSmallEnv 2 sessionFlds = true := by
  decide

private def fastStructBitEnd (small : TypeEnv) (d bo : Nat) : List (String × CTy) → Nat
  | [] => bo
  | (_, fty) :: rest =>
    let p := LayoutFast.fastLayout small d fty
    let fsz := p.1
    let fa := max 1 p.2
    let start := memberBit bo (if fty.bitWidth?.isSome then fa else fsz) fa fty.bitWidth?
    fastStructBitEnd small d (start + fty.bitWidth?.getD (8 * fsz)) rest

private theorem fastFindStructField_append (small : TypeEnv) (d : Nat) (target : String) :
    ∀ (pfx sfx : List (String × CTy)) (bo : Nat),
      pfx.all (fun p => p.1 != target) = true →
      LayoutFast.fastFindStructField small d bo target (pfx ++ sfx) =
        LayoutFast.fastFindStructField small d (fastStructBitEnd small d bo pfx) target sfx
  | [], _, _, _ => rfl
  | (fname, fty) :: rest, sfx, bo, hnot => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnot
    have hbeq : (fname == target) = false := beq_false_of_ne hnot.1
    simp only [List.cons_append, LayoutFast.fastFindStructField, fastStructBitEnd, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact fastFindStructField_append small d target rest sfx _ hnot.2

private abbrev sessionPfx : List (String × CTy) := sessionFlds.take 11
private abbrev sessionSfx : List (String × CTy) := sessionFlds.drop 11

private theorem sessionPfx_bitEnd : fastStructBitEnd sessionSmallEnv 2 0 sessionPfx = 19392 := by
  decide

private theorem session_field_fast {fld : String} {r : Option (Nat × CTy)}
    (hr : LayoutFast.fastFindStructField sessionSmallEnv 2 0 fld sessionFlds = r) :
    fieldLayout? linked.tags (.structTy "nghttp2_session") fld = r := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small sessionSmallEnv_sub (d := 2) rfl
    (by rw [baseProg_tags_len]; omega) sessionFlds_closed, hr]

private theorem session_field_sfx {fld : String} {r : Option (Nat × CTy)}
    (hnot : sessionPfx.all (fun p => p.1 != fld) = true)
    (hr : LayoutFast.fastFindStructField sessionSmallEnv 2 19392 fld sessionSfx = r) :
    fieldLayout? linked.tags (.structTy "nghttp2_session") fld = r := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small sessionSmallEnv_sub (d := 2) rfl
    (by rw [baseProg_tags_len]; omega) sessionFlds_closed]
  rw [show sessionFlds = sessionPfx ++ sessionSfx from (List.take_append_drop 11 sessionFlds).symm]
  rw [fastFindStructField_append _ _ _ _ _ _ hnot, sessionPfx_bitEnd, hr]

theorem session_field_ob_urgent :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "ob_urgent" = some (56, obqTy) :=
  session_field_fast rfl

theorem session_field_ob_reg :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "ob_reg" = some (80, obqTy) :=
  session_field_fast rfl

theorem session_field_ob_syn :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "ob_syn" = some (104, obqTy) :=
  session_field_fast rfl

theorem obq_field_n : fieldLayout? linked.tags obqTy "n" = some (16, sizeTd) := by
  simp only [fieldLayout?, CTy.unqual, findStructField, sizeofTy, sizeofAux, alignofTy,
    alignofAux, memberBit, CTy.bitWidth?, alignUp]; rfl

theorem session_field_next_stream_id :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "next_stream_id" = some (2624, u32Td) :=
  session_field_sfx (by decide) rfl

theorem session_field_last_proc_stream_id :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "last_proc_stream_id" = some (2636, i32Td) :=
  session_field_sfx (by decide) rfl

theorem session_field_remote_window_size :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "remote_window_size" = some (2652, i32Td) :=
  session_field_sfx (by decide) rfl

theorem session_field_recv_window_size :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "recv_window_size" = some (2656, i32Td) :=
  session_field_sfx (by decide) rfl

theorem session_field_local_window_size :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "local_window_size" = some (2668, i32Td) :=
  session_field_sfx (by decide) rfl

theorem session_field_server :
    fieldLayout? linked.tags (.structTy "nghttp2_session") "server" = some (2759, u8Td) :=
  session_field_sfx (by decide) rfl

private abbrev sessionCoreBatch : List String := [
  "nghttp2_session_get_effective_local_window_size",
  "nghttp2_session_get_remote_window_size",
  "nghttp2_session_get_next_stream_id",
  "nghttp2_session_get_last_proc_stream_id",
  "nghttp2_session_check_server_session",
  "nghttp2_session_get_effective_recv_data_length",
  "nghttp2_session_get_outbound_queue_size",
  "nghttp2_session_is_my_stream_id"
]

private theorem prefixBeforeSession_fns_none_core :
    prefixBeforeSession.all (fun tu => ((tuFnDefs tu).map Prod.fst).all (fun s => sessionCoreBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.functionKeys_eq 0 18
    (fun keys => keys.all (fun s => sessionCoreBatch.all (· != s))) (by decide)

private theorem prefixBeforeSession_protos_none_core :
    prefixBeforeSession.all (fun tu => ((tuProtos tu).map Prod.fst).all (fun s => sessionCoreBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.prototypeKeys_eq 0 18
    (fun keys => keys.all (fun s => sessionCoreBatch.all (· != s))) (by decide)

private theorem linked_fns_sess {k : String} {fn : FnDef}
    (hmem : sessionCoreBatch.any (· == k) = true) (hsome : (tuFnDefs (Linkage.unit 18 sessionTU)).lookup k = some fn) :
    linked.fns k = some fn :=
  linked_fns_of_split rfl (tus_none_of_batch prefixBeforeSession_fns_none_core hmem) hsome

private theorem linked_protos_sess {k : String} {sig : FnSig}
    (hmem : sessionCoreBatch.any (· == k) = true) (hsome : (tuProtos (Linkage.unit 18 sessionTU)).lookup k = some sig) :
    linked.fnProtos k = some sig :=
  linked_protos_of_split rfl (tus_none_of_batch prefixBeforeSession_protos_none_core hmem) hsome

private theorem linked_fns_get_eff_lws : linked.fns "nghttp2_session_get_effective_local_window_size" =
    some sessionTU_fn_nghttp2_session_get_effective_local_window_size := linked_fns_sess (by decide) rfl
private theorem linked_proto_get_eff_lws : linked.fnProtos "nghttp2_session_get_effective_local_window_size" =
    some (i32Td, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_get_rws : linked.fns "nghttp2_session_get_remote_window_size" =
    some sessionTU_fn_nghttp2_session_get_remote_window_size := linked_fns_sess (by decide) rfl
private theorem linked_proto_get_rws : linked.fnProtos "nghttp2_session_get_remote_window_size" =
    some (i32Td, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_get_next_sid : linked.fns "nghttp2_session_get_next_stream_id" =
    some sessionTU_fn_nghttp2_session_get_next_stream_id := linked_fns_sess (by decide) rfl
private theorem linked_proto_get_next_sid : linked.fnProtos "nghttp2_session_get_next_stream_id" =
    some (u32Td, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_get_last_proc_sid : linked.fns "nghttp2_session_get_last_proc_stream_id" =
    some sessionTU_fn_nghttp2_session_get_last_proc_stream_id := linked_fns_sess (by decide) rfl
private theorem linked_proto_get_last_proc_sid : linked.fnProtos "nghttp2_session_get_last_proc_stream_id" =
    some (i32Td, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_check_server : linked.fns "nghttp2_session_check_server_session" =
    some sessionTU_fn_nghttp2_session_check_server_session := linked_fns_sess (by decide) rfl
private theorem linked_proto_check_server : linked.fnProtos "nghttp2_session_check_server_session" =
    some (.int .i32, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_get_eff_rdl : linked.fns "nghttp2_session_get_effective_recv_data_length" =
    some sessionTU_fn_nghttp2_session_get_effective_recv_data_length := linked_fns_sess (by decide) rfl
private theorem linked_proto_get_eff_rdl : linked.fnProtos "nghttp2_session_get_effective_recv_data_length" =
    some (i32Td, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_get_obq_size : linked.fns "nghttp2_session_get_outbound_queue_size" =
    some sessionTU_fn_nghttp2_session_get_outbound_queue_size := linked_fns_sess (by decide) rfl
private theorem linked_proto_get_obq_size : linked.fnProtos "nghttp2_session_get_outbound_queue_size" =
    some (sizeTd, [.ptr sessionTy], false) := linked_protos_sess (by decide) rfl

private theorem linked_fns_is_my_sid : linked.fns "nghttp2_session_is_my_stream_id" =
    some sessionTU_fn_nghttp2_session_is_my_stream_id := linked_fns_sess (by decide) rfl
private theorem linked_proto_is_my_sid : linked.fnProtos "nghttp2_session_is_my_stream_id" =
    some (.int .i32, [.ptr sessionTy, i32Td], false) := linked_protos_sess (by decide) rfl

/-! ## 1–4. Simple 1-Field Session Getters (`i32` / `u32`) -/

private def sessFieldGetterSpec (tags : TypeEnv) (foff : Nat) (fty : CTy) (k : IntKind) : PCMFnSpec where
  paramTys := [.ptr sessionTy]
  retTy := fty
  ghost := BlockId × Nat × BitVec k.bits
  pre := fun g args =>
    let (sb, so, v) := g
    ⌜args = [.ptr sb (Int64.ofInt (so : Int))] ∧ so + foff + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags sb (so + foff) q16 fty (.int k v)
  post := fun g _ rv =>
    let (sb, so, v) := g
    ⌜rv = .int k v⌝ ∗
    PointsTo tags sb (so + foff) q16 fty (.int k v)

private theorem get_eff_lws_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_get_effective_local_window_size"
      sessionTU_fn_nghttp2_session_get_effective_local_window_size
      (sessFieldGetterSpec linked.tags 2668 i32Td .i32) := by
  pcm_enter; rcases _g with ⟨sb, so, v⟩
  dsimp only [sessFieldGetterSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl := session_field_local_window_size; pcm_steps

private theorem get_rws_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_get_remote_window_size"
      sessionTU_fn_nghttp2_session_get_remote_window_size
      (sessFieldGetterSpec linked.tags 2652 i32Td .i32) := by
  pcm_enter; rcases _g with ⟨sb, so, v⟩
  dsimp only [sessFieldGetterSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl := session_field_remote_window_size; pcm_steps

private theorem get_next_sid_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_get_next_stream_id"
      sessionTU_fn_nghttp2_session_get_next_stream_id
      (sessFieldGetterSpec linked.tags 2624 u32Td .u32) := by
  pcm_enter; rcases _g with ⟨sb, so, v⟩
  dsimp only [sessFieldGetterSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl := session_field_next_stream_id; pcm_steps

private theorem get_last_proc_sid_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_get_last_proc_stream_id"
      sessionTU_fn_nghttp2_session_get_last_proc_stream_id
      (sessFieldGetterSpec linked.tags 2636 i32Td .i32) := by
  pcm_enter; rcases _g with ⟨sb, so, v⟩
  dsimp only [sessFieldGetterSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl := session_field_last_proc_stream_id; pcm_steps

private theorem sess_getter32_call {m0 m : Mem} {os : OSState} {p : Val}
    {fnName fld : String} {foff : Nat} {fty : CTy} {k : IntKind} {fn : FnDef}
    (hfn : linked.fns fnName = some fn)
    (hproto : linked.fnProtos fnName = some (fty, [.ptr sessionTy], false))
    (hfl : fieldLayout? linked.tags (.structTy "nghttp2_session") fld = some (foff, fty))
    (hfoffLt : foff < 2 ^ 30)
    (hval : isValueTy fty = true)
    (hsk : scalarKind? fty = some (.int k))
    (hsz4 : sizeofTy linked.tags fty = 4)
    (hnv : fty.isVoid = false)
    (hbodyOk : stmtOk (fun _ => false) fn.body = true)
    (hValid : ∀ n, PCMFnValid linked strict emptyExt n fnName (sessFieldGetterSpec linked.tags foff fty k))
    (hcastSelf : ∀ (m' : Mem) (v : BitVec k.bits), castVal m' fty (.int k v) = some (.int k v))
    (hvtK : ∀ v : BitVec k.bits, ValHasCTy fty (.int k v))
    (kept : GlobalsKept 0 m0 m)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0)
    (hfi : FieldInit linked.tags m p "nghttp2_session" fld) :
    ∃ s, callState linked versionEnv m os fnName [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy fty rv ∧
        (∃ v : BitVec k.bits, rv = .int k v ∧ FieldEq linked.tags m' p "nghttp2_session" fld (.int k v)) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
  obtain ⟨sb, soff, sblk, rfl, hsb, h0, hle⟩ := readable0_bounds hr0
  have hcast := int64_ofInt_toNat_self h0
  obtain ⟨val, h1, hhi1, hrd, hPT1, hLB1⟩ := readField_liveBounded hfl hfoffLt hval hsk hsb h0 hle hfi
  obtain ⟨v, rfl⟩ := readVal_int_shape hsk hrd
  rw [hsz4] at hhi1
  have hlimF : soff.toInt.toNat + foff + 4 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi1 sblk.sizeLt
  have hSt0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT1 hLB1
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr sessionTy]) (by decide) rfl hty
  rw [← hcast] at hco ⊢
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
      (fn := fn) (S := sessFieldGetterSpec linked.tags foff fty k)
      (args := [.ptr sb (Int64.ofInt (soff.toInt.toNat : Int))])
      (g := (sb, soff.toInt.toNat, v)) (allowed := writes []) (fun _ => false)
      hfn hproto hco hnv emptyExt_oob (emptyExt_newBlocksOk _)
      hbodyOk (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      hValid (hSt0.intro_pure_left ⟨rfl, hlimF⟩) trivial
      (Post := fun rv m' _ => ValHasCTy fty rv ∧
        ∃ v' : BitVec k.bits, rv = .int k v' ∧
          FieldEq linked.tags m' (.ptr sb (Int64.ofInt (soff.toInt.toNat : Int))) "nghttp2_session" fld (.int k v'))
      (fun rv m' _ hSt' _ => by
        obtain ⟨rfl, hQ⟩ := hSt'.elim_pure_left
        have hfe := Nghttp2.Proof.PCM.readField_of_pointsTo hfl h0 (hQ.conseq (psep_emp_right _).mpr)
        rw [← hcast] at hfe
        exact ⟨hcastSelf m' v, hvtK v, v, rfl, hfe⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hpost⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hpost, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩

theorem session_get_effective_local_window_size_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0) (hfi : FieldInit linked.tags m p "nghttp2_session" "local_window_size") :
    ∃ s, callState linked versionEnv m os "nghttp2_session_get_effective_local_window_size" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy i32Td rv ∧
        (∃ v : BitVec 32, rv = .int .i32 v ∧ FieldEq linked.tags m' p "nghttp2_session" "local_window_size" (.int .i32 v)) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' :=
  sess_getter32_call linked_fns_get_eff_lws linked_proto_get_eff_lws session_field_local_window_size
    (by decide) (by decide) rfl (by simp [sizeofTy, i32Td, IntKind.bytes, IntKind.bits]) rfl (by decide)
    (fun n => PCMBodyValid.to_fnValid linked_fns_get_eff_lws ⟨rfl, rfl, rfl⟩ (fun i => get_eff_lws_body (n := i)) n)
    (fun _ _ => by pcm_cast) (fun v => ⟨v, rfl⟩) kept hty hr0 hfi

theorem session_get_remote_window_size_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0) (hfi : FieldInit linked.tags m p "nghttp2_session" "remote_window_size") :
    ∃ s, callState linked versionEnv m os "nghttp2_session_get_remote_window_size" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy i32Td rv ∧
        (∃ v : BitVec 32, rv = .int .i32 v ∧ FieldEq linked.tags m' p "nghttp2_session" "remote_window_size" (.int .i32 v)) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' :=
  sess_getter32_call linked_fns_get_rws linked_proto_get_rws session_field_remote_window_size
    (by decide) (by decide) rfl (by simp [sizeofTy, i32Td, IntKind.bytes, IntKind.bits]) rfl (by decide)
    (fun n => PCMBodyValid.to_fnValid linked_fns_get_rws ⟨rfl, rfl, rfl⟩ (fun i => get_rws_body (n := i)) n)
    (fun _ _ => by pcm_cast) (fun v => ⟨v, rfl⟩) kept hty hr0 hfi

theorem session_get_next_stream_id_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0) (hfi : FieldInit linked.tags m p "nghttp2_session" "next_stream_id") :
    ∃ s, callState linked versionEnv m os "nghttp2_session_get_next_stream_id" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy u32Td rv ∧
        (∃ v : BitVec 32, rv = .int .u32 v ∧ FieldEq linked.tags m' p "nghttp2_session" "next_stream_id" (.int .u32 v)) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' :=
  sess_getter32_call linked_fns_get_next_sid linked_proto_get_next_sid session_field_next_stream_id
    (by decide) (by decide) rfl (by simp [sizeofTy, u32Td, IntKind.bytes, IntKind.bits]) rfl (by decide)
    (fun n => PCMBodyValid.to_fnValid linked_fns_get_next_sid ⟨rfl, rfl, rfl⟩ (fun i => get_next_sid_body (n := i)) n)
    (fun _ _ => by pcm_cast) (fun v => ⟨v, rfl⟩) kept hty hr0 hfi

theorem session_get_last_proc_stream_id_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0) (hfi : FieldInit linked.tags m p "nghttp2_session" "last_proc_stream_id") :
    ∃ s, callState linked versionEnv m os "nghttp2_session_get_last_proc_stream_id" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy i32Td rv ∧
        (∃ v : BitVec 32, rv = .int .i32 v ∧ FieldEq linked.tags m' p "nghttp2_session" "last_proc_stream_id" (.int .i32 v)) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' :=
  sess_getter32_call linked_fns_get_last_proc_sid linked_proto_get_last_proc_sid session_field_last_proc_stream_id
    (by decide) (by decide) rfl (by simp [sizeofTy, i32Td, IntKind.bytes, IntKind.bits]) rfl (by decide)
    (fun n => PCMBodyValid.to_fnValid linked_fns_get_last_proc_sid ⟨rfl, rfl, rfl⟩ (fun i => get_last_proc_sid_body (n := i)) n)
    (fun _ _ => by pcm_cast) (fun v => ⟨v, rfl⟩) kept hty hr0 hfi

/-! ## 5. `nghttp2_session_check_server_session` -/

private def checkServerSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr sessionTy]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    let (sb, so, srv) := g
    ⌜args = [.ptr sb (Int64.ofInt (so : Int))] ∧ so + 2760 < ptrDiffLimit⌝ ∗
    PointsTo tags sb (so + 2759) q16 u8Td (.int .u8 srv)
  post := fun g _ rv =>
    let (sb, so, srv) := g
    ⌜rv = .int .i32 (BitVec.ofInt 32 (srv.toNat : Int))⌝ ∗
    PointsTo tags sb (so + 2759) q16 u8Td (.int .u8 srv)

private theorem check_server_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_check_server_session"
      sessionTU_fn_nghttp2_session_check_server_session (checkServerSpec linked.tags) := by
  pcm_enter; rcases _g with ⟨sb, so, srv⟩
  dsimp only [checkServerSpec] at _hSt hk
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl := session_field_server; pcm_steps

theorem session_check_server_session_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0) (hfi : FieldInit linked.tags m p "nghttp2_session" "server") :
    ∃ s, callState linked versionEnv m os "nghttp2_session_check_server_session" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧ (∃ v : BitVec 32, rv = .int .i32 v ∧ 0 ≤ v.toInt ∧ v.toInt ≤ 255) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
  obtain ⟨sb, soff, sblk, rfl, hsb, h0, hle⟩ := readable0_bounds hr0
  have hcast := int64_ofInt_toNat_self h0
  obtain ⟨val, h1, hhi1, hrd, hPT1, hLB1⟩ :=
    readField_liveBounded session_field_server (by decide) (by decide)
      (rfl : scalarKind? u8Td = some (.int .u8)) hsb h0 hle hfi
  obtain ⟨srv, rfl⟩ := readVal_int_shape (rfl : scalarKind? u8Td = some (.int .u8)) hrd
  have hsz1 : sizeofTy linked.tags u8Td = 1 := by simp [sizeofTy, u8Td, IntKind.bytes, IntKind.bits]
  rw [hsz1] at hhi1
  have hlimF : soff.toInt.toNat + 2760 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi1 sblk.sizeLt
  have hSt0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT1 hLB1
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr sessionTy]) (by decide) rfl hty
  rw [← hcast] at hco ⊢
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
      (fn := sessionTU_fn_nghttp2_session_check_server_session) (S := checkServerSpec linked.tags)
      (args := [.ptr sb (Int64.ofInt (soff.toInt.toNat : Int))])
      (g := (sb, soff.toInt.toNat, srv)) (allowed := writes []) (fun _ => false)
      linked_fns_check_server linked_proto_check_server hco rfl emptyExt_oob (emptyExt_newBlocksOk _)
      (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun n => PCMBodyValid.to_fnValid linked_fns_check_server ⟨rfl, rfl, rfl⟩ (fun i => check_server_body (n := i)) n)
      (hSt0.intro_pure_left ⟨rfl, hlimF⟩) trivial
      (Post := fun rv _ _ => ValHasCTy (.int .i32) rv ∧ ∃ v : BitVec 32, rv = .int .i32 v ∧ 0 ≤ v.toInt ∧ v.toInt ≤ 255)
      (fun rv _ _ hSt' _ => by
        obtain ⟨rfl, _⟩ := hSt'.elim_pure_left
        have hlt : srv.toNat < 256 := srv.isLt
        have hti : (BitVec.ofInt 32 (srv.toNat : Int)).toInt = (srv.toNat : Int) := by
          rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        exact ⟨by pcm_cast, ⟨_, rfl⟩, BitVec.ofInt 32 (srv.toNat : Int), rfl,
          by rw [hti]; omega, by rw [hti]; omega⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hpost⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hpost, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩

/-! ## 6. `nghttp2_session_get_effective_recv_data_length` -/

@[irreducible] private def effRecvDataLenPost (tags : TypeEnv)
    (g : BlockId × Nat × BitVec 32) (rv : Val) : PProp :=
  let (sb, so, rws) := g
  ⌜∃ v : BitVec 32, rv = .int .i32 v ∧ 0 ≤ v.toInt⌝ ∗
  PointsTo tags sb (so + 2656) q16 i32Td (.int .i32 rws)

private def effRecvDataLenSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr sessionTy]
  retTy := i32Td
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    let (sb, so, rws) := g
    ⌜args = [.ptr sb (Int64.ofInt (so : Int))] ∧ so + 2660 < ptrDiffLimit⌝ ∗
    PointsTo tags sb (so + 2656) q16 i32Td (.int .i32 rws)
  post := fun g _ rv => effRecvDataLenPost tags g rv

private theorem eff_recv_data_len_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_get_effective_recv_data_length"
      sessionTU_fn_nghttp2_session_get_effective_recv_data_length (effRecvDataLenSpec linked.tags) := by
  pcm_enter; rcases _g with ⟨sb, so, rws⟩
  dsimp only [effRecvDataLenSpec] at _hSt
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl := session_field_recv_window_size
  pcm_steps
  all_goals (
    unfold effRecvDataLenPost
    refine psep_pure_intro_left ?_ (Entails.refl _)
    first
    | exact ⟨0#32, rfl, by decide⟩
    | exact ⟨rws, rfl, Classical.byContradiction fun h => by
        have hlt : rws.toInt < 0 := by omega
        have hbmod : (BitVec.ofInt 32 rws.toInt).toInt = rws.toInt := by
          rw [BitVec.toInt_ofInt]
          exact Int.bmod_eq_of_le (by have := rws.le_toInt; omega) (by have := rws.toInt_lt; omega)
        change (if cmpOrd BinOp.lt (BitVec.ofInt 32 rws.toInt).toInt (BitVec.ofInt 32 0).toInt = true then 1#32 else 0#32) = 0#32 at _hcond
        rw [hbmod, show (BitVec.ofInt 32 0).toInt = 0 from rfl] at _hcond
        simp only [cmpOrd, hlt, decide_true, ↓reduceIte] at _hcond
        exact absurd _hcond (by decide)⟩)

theorem session_get_effective_recv_data_length_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0) (hfi : FieldInit linked.tags m p "nghttp2_session" "recv_window_size") :
    ∃ s, callState linked versionEnv m os "nghttp2_session_get_effective_recv_data_length" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy i32Td rv ∧ (∃ v : BitVec 32, rv = .int .i32 v ∧ 0 ≤ v.toInt) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
  obtain ⟨sb, soff, sblk, rfl, hsb, h0, hle⟩ := readable0_bounds hr0
  have hcast := int64_ofInt_toNat_self h0
  obtain ⟨val, h1, hhi1, hrd, hPT1, hLB1⟩ :=
    readField_liveBounded session_field_recv_window_size (by decide) (by decide)
      (rfl : scalarKind? i32Td = some (.int .i32)) hsb h0 hle hfi
  obtain ⟨rws, rfl⟩ := readVal_int_shape (rfl : scalarKind? i32Td = some (.int .i32)) hrd
  have hsz4 : sizeofTy linked.tags i32Td = 4 := by simp [sizeofTy, i32Td, IntKind.bytes, IntKind.bits]
  rw [hsz4] at hhi1
  have hlimF : soff.toInt.toNat + 2660 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi1 sblk.sizeLt
  have hSt0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT1 hLB1
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr sessionTy]) (by decide) rfl hty
  rw [← hcast] at hco ⊢
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
      (fn := sessionTU_fn_nghttp2_session_get_effective_recv_data_length) (S := effRecvDataLenSpec linked.tags)
      (args := [.ptr sb (Int64.ofInt (soff.toInt.toNat : Int))])
      (g := (sb, soff.toInt.toNat, rws)) (allowed := writes []) (fun _ => false)
      linked_fns_get_eff_rdl linked_proto_get_eff_rdl hco rfl emptyExt_oob (emptyExt_newBlocksOk _)
      (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun n => PCMBodyValid.to_fnValid linked_fns_get_eff_rdl ⟨rfl, rfl, rfl⟩ (fun i => eff_recv_data_len_body (n := i)) n)
      (hSt0.intro_pure_left ⟨rfl, hlimF⟩) trivial
      (Post := fun rv _ _ => ValHasCTy i32Td rv ∧ ∃ v : BitVec 32, rv = .int .i32 v ∧ 0 ≤ v.toInt)
      (fun rv _ _ hSt' _ => by
        dsimp only [effRecvDataLenSpec] at hSt'
        unfold effRecvDataLenPost at hSt'
        obtain ⟨⟨v, rfl, hge⟩, _⟩ := hSt'.elim_pure_left
        exact ⟨by pcm_cast, ⟨v, rfl⟩, v, rfl, hge⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hpost⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hpost, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩

/-! ## 7. `nghttp2_session_get_outbound_queue_size` -/

@[irreducible] private def obqSizePost (tags : TypeEnv)
    (g : BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64) (rv : Val) : PProp :=
  let (sb, so, n1, n2, n3) := g
  ⌜∃ v : BitVec 64, rv = .int .u64 v⌝ ∗
  PointsTo tags sb (so + 56 + 16) q16 sizeTd (.int .u64 n1) ∗
  PointsTo tags sb (so + 80 + 16) q16 sizeTd (.int .u64 n2) ∗
  PointsTo tags sb (so + 104 + 16) q16 sizeTd (.int .u64 n3)

private def obqSizeSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr sessionTy]
  retTy := sizeTd
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (sb, so, n1, n2, n3) := g
    ⌜args = [.ptr sb (Int64.ofInt (so : Int))] ∧ so + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags sb (so + 56 + 16) q16 sizeTd (.int .u64 n1) ∗
    PointsTo tags sb (so + 80 + 16) q16 sizeTd (.int .u64 n2) ∗
    PointsTo tags sb (so + 104 + 16) q16 sizeTd (.int .u64 n3)
  post := fun g _ rv => obqSizePost tags g rv

private theorem obq_size_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_get_outbound_queue_size"
      sessionTU_fn_nghttp2_session_get_outbound_queue_size (obqSizeSpec linked.tags) := by
  pcm_enter; rcases _g with ⟨sb, so, n1, n2, n3⟩
  dsimp only [obqSizeSpec] at _hSt
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hfl1 := session_field_ob_urgent
  have hfl2 := session_field_ob_reg
  have hfl3 := session_field_ob_syn
  have hflN := obq_field_n
  pcm_steps
  unfold obqSizePost
  exact psep_pure_intro_left ⟨_, rfl⟩ (Entails.refl _)

theorem session_get_outbound_queue_size_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0)
    (h1 : ∃ b off, p = .ptr b off ∧ (readVal linked.tags m b (Int64.ofInt (off.toInt + 72)) sizeTd).isSome)
    (h2 : ∃ b off, p = .ptr b off ∧ (readVal linked.tags m b (Int64.ofInt (off.toInt + 96)) sizeTd).isSome)
    (h3 : ∃ b off, p = .ptr b off ∧ (readVal linked.tags m b (Int64.ofInt (off.toInt + 120)) sizeTd).isSome) :
    ∃ s, callState linked versionEnv m os "nghttp2_session_get_outbound_queue_size" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy sizeTd rv ∧ FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
  obtain ⟨sb, soff, sblk, rfl, hsb, h0, hle⟩ := readable0_bounds hr0
  have hcast := int64_ofInt_toNat_self h0
  obtain ⟨_, _, heq1, hs1⟩ := h1; injection heq1 with hb1 ho1; subst hb1 ho1
  obtain ⟨_, _, heq2, hs2⟩ := h2; injection heq2 with hb2 ho2; subst hb2 ho2
  obtain ⟨_, _, heq3, hs3⟩ := h3; injection heq3 with hb3 ho3; subst hb3 ho3
  obtain ⟨v1, hr1⟩ := Option.isSome_iff_exists.mp hs1
  obtain ⟨v2, hr2⟩ := Option.isSome_iff_exists.mp hs2
  obtain ⟨v3, hr3⟩ := Option.isSome_iff_exists.mp hs3
  let so := soff.toInt.toNat
  have hsoLe : so ≤ sblk.size := hle
  rw [show Int64.ofInt (soff.toInt + 72) = Int64.ofInt ((so + 56 + 16 : Nat) : Int) by congr 1; omega] at hr1
  rw [show Int64.ofInt (soff.toInt + 96) = Int64.ofInt ((so + 80 + 16 : Nat) : Int) by congr 1; omega] at hr2
  rw [show Int64.ofInt (soff.toInt + 120) = Int64.ofInt ((so + 104 + 16 : Nat) : Int) by congr 1; omega] at hr3
  obtain ⟨n1, rfl⟩ := readVal_int_shape (rfl : scalarKind? sizeTd = some (.int .u64)) hr1
  obtain ⟨n2, rfl⟩ := readVal_int_shape (rfl : scalarKind? sizeTd = some (.int .u64)) hr2
  obtain ⟨n3, rfl⟩ := readVal_int_shape (rfl : scalarKind? sizeTd = some (.int .u64)) hr3
  obtain ⟨blk3, bs3, hb3', hlo3, hhi3, _, _, henc3⟩ :=
    Nghttp2.Proof.PCM.readVal_to_raw (rfl : scalarKind? sizeTd = some (.int .u64)) hr3
  rw [hsb, Option.some.injEq] at hb3'; subst hb3'
  have hsz3 : bs3.length = 8 := by
    have := (encodeTyped?_length linked.tags henc3).1
    simpa [sizeofTy, sizeTd, IntKind.bytes, IntKind.bits] using this
  have hblkLt := sblk.sizeLt
  have hSum63 : ((so + 104 + 16 : Nat) : Int) < 2 ^ 63 := by
    have := nat_add_lt_2p63_of_nonneg (a := so) (b := 120) (Nat.lt_of_le_of_lt hsoLe hblkLt) (by decide) (by simpa [Nat.add_assoc] using hlo3)
    simpa [Nat.add_assoc] using this
  have hToInt3 : (Int64.ofInt ((so + 104 + 16 : Nat) : Int)).toInt = ((so + 104 + 16 : Nat) : Int) :=
    C99.Proof.int64_ofInt_toInt (by omega) hSum63
  rw [hToInt3, Int.toNat_natCast, hsz3] at hhi3
  have hlim128 : so + 128 < ptrDiffLimit := by omega
  obtain ⟨hp1, hPT1, hLB1⟩ := pointsTo_liveBounded (ty := sizeTd) (by decide) (by omega) hr1
  obtain ⟨hp2, hPT2, hLB2⟩ := pointsTo_liveBounded (ty := sizeTd) (by decide) (by omega) hr2
  obtain ⟨hp3, hPT3, hLB3⟩ := pointsTo_liveBounded (ty := sizeTd) (by decide) (by omega) hr3
  obtain ⟨hp23, hPT23, hLB23⟩ := liveBounded_sep (by decide) (by decide) ⟨hp2, hPT2, hLB2⟩ ⟨hp3, hPT3, hLB3⟩
  obtain ⟨hp123, hPT123, hLB123⟩ := liveBounded_sep (by decide) (by decide) ⟨hp1, hPT1, hLB1⟩ ⟨hp23, hPT23, hLB23⟩
  have hSt0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT123 hLB123
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr sessionTy]) (by decide) rfl hty
  have hcastSo : Int64.ofInt (so : Int) = soff := hcast
  rw [← hcastSo] at hco ⊢
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
      (fn := sessionTU_fn_nghttp2_session_get_outbound_queue_size) (S := obqSizeSpec linked.tags)
      (args := [.ptr sb (Int64.ofInt (so : Int))])
      (g := (sb, so, n1, n2, n3)) (allowed := writes []) (fun _ => false)
      linked_fns_get_obq_size linked_proto_get_obq_size hco rfl emptyExt_oob (emptyExt_newBlocksOk _)
      (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun n => PCMBodyValid.to_fnValid linked_fns_get_obq_size ⟨rfl, rfl, rfl⟩ (fun i => obq_size_body (n := i)) n)
      (hSt0.intro_pure_left ⟨rfl, hlim128⟩) trivial
      (Post := fun rv _ _ => ValHasCTy sizeTd rv)
      (fun rv _ _ hSt' _ => by
        dsimp only [obqSizeSpec] at hSt'
        unfold obqSizePost at hSt'
        obtain ⟨⟨v, rfl⟩, _⟩ := hSt'.elim_pure_left
        exact ⟨by pcm_cast, ⟨v, rfl⟩⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, hvt, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩

/-! ## 8. `nghttp2_session_is_my_stream_id` -/

private def isMySidZeroSpec : PCMFnSpec where
  paramTys := [.ptr sessionTy, i32Td]
  retTy := .int .i32
  ghost := Val
  pre := fun g args => ⌜args = [g, .int .i32 0#32]⌝ ∗ pemp
  post := fun _ _ rv => ⌜rv = .int .i32 0#32⌝

private theorem is_my_sid_zero_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_is_my_stream_id"
      sessionTU_fn_nghttp2_session_is_my_stream_id isMySidZeroSpec := by
  pcm_enter
  dsimp only [isMySidZeroSpec] at _hSt hk
  obtain ⟨hargs, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 hrest; injection hrest with ha1 _; injection ha1 with _ ha1; subst ha0 ha1
  pcm_steps

@[irreducible] private def isMySidPost (tags : TypeEnv)
    (g : BlockId × Nat × BitVec 32 × BitVec 8) (rv : Val) : PProp :=
  let (sb, so, _, srv) := g
  ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝ ∗
  PointsTo tags sb (so + 2759) q16 u8Td (.int .u8 srv)

private def isMySidSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr sessionTy, i32Td]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    let (sb, so, sid, srv) := g
    ⌜args = [.ptr sb (Int64.ofInt (so : Int)), .int .i32 sid] ∧ so + 2760 < ptrDiffLimit⌝ ∗
    PointsTo tags sb (so + 2759) q16 u8Td (.int .u8 srv)
  post := fun g _ rv => isMySidPost tags g rv

private theorem is_my_sid_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_session_is_my_stream_id"
      sessionTU_fn_nghttp2_session_is_my_stream_id (isMySidSpec linked.tags) := by
  pcm_enter; rcases _g with ⟨sb, so, sid, srv⟩
  dsimp only [isMySidSpec] at _hSt
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right; clear _hSt; have _hSt := hSt0
  injection hargs with ha0 hrest; injection hrest with ha1 _; injection ha1 with _ ha1; subst ha0 ha1
  have hfl := session_field_server
  pcm_steps
  all_goals (
    unfold isMySidPost
    refine psep_pure_intro_left ?_ (Entails.refl _)
    first
    | (left; rfl)
    | (right; rfl)
    | (generalize cmpOrd _ _ _ = _b; cases _b <;> first | (left; rfl) | (right; rfl)))

theorem session_is_my_stream_id_call {m0 m : Mem} {os : OSState} {p : Val} {sid : BitVec 32}
    (kept : GlobalsKept 0 m0 m)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr sessionTy, i32Td].zip [p, .int .i32 sid] → ValHasCTy ty a)
    (hpre : sid = 0#32 ∨ (Readable m p 0 ∧ FieldInit linked.tags m p "nghttp2_session" "server")) :
    ∃ s, callState linked versionEnv m os "nghttp2_session_is_my_stream_id" [p, .int .i32 sid] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr sessionTy, i32Td]) (by decide) rfl hty
  rcases hpre with rfl | ⟨hr0, hfi⟩
  · obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
      bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
        (fn := sessionTU_fn_nghttp2_session_is_my_stream_id) (S := isMySidZeroSpec)
        (args := [p, .int .i32 0#32]) (g := p) (allowed := writes []) (fun _ => false)
        linked_fns_is_my_sid linked_proto_is_my_sid hco rfl emptyExt_oob (emptyExt_newBlocksOk _)
        (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun n => PCMBodyValid.to_fnValid linked_fns_is_my_sid ⟨rfl, rfl, rfl⟩ (fun i => is_my_sid_zero_body (n := i)) n)
        ((of_frameHalf_emp m (writes [])).intro_pure_left rfl) trivial
        (Post := fun rv _ _ => ValHasCTy (.int .i32) rv ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32))
        (fun rv _ _ hSt' _ => by
          obtain ⟨rfl, _⟩ := hSt'.elim_pure_only
          exact ⟨by pcm_cast, ⟨_, rfl⟩, Or.inl rfl⟩)
    exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
      let ⟨_, ⟨hvt, hpost⟩, hfr⟩ := hres rv m' os' hstar
      ⟨hvt, hpost, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩
  · obtain ⟨sb, soff, sblk, rfl, hsb, h0, hle⟩ := readable0_bounds hr0
    have hcast := int64_ofInt_toNat_self h0
    obtain ⟨val, h1, hhi1, hrd, hPT1, hLB1⟩ :=
      readField_liveBounded session_field_server (by decide) (by decide)
        (rfl : scalarKind? u8Td = some (.int .u8)) hsb h0 hle hfi
    obtain ⟨srv, rfl⟩ := readVal_int_shape (rfl : scalarKind? u8Td = some (.int .u8)) hrd
    have hsz1 : sizeofTy linked.tags u8Td = 1 := by simp [sizeofTy, u8Td, IntKind.bytes, IntKind.bits]
    rw [hsz1] at hhi1
    have hlimF : soff.toInt.toNat + 2760 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi1 sblk.sizeLt
    have hSt0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT1 hLB1
    rw [← hcast] at hco ⊢
    obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
      bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
        (fn := sessionTU_fn_nghttp2_session_is_my_stream_id) (S := isMySidSpec linked.tags)
        (args := [.ptr sb (Int64.ofInt (soff.toInt.toNat : Int)), .int .i32 sid])
        (g := (sb, soff.toInt.toNat, sid, srv)) (allowed := writes []) (fun _ => false)
        linked_fns_is_my_sid linked_proto_is_my_sid hco rfl emptyExt_oob (emptyExt_newBlocksOk _)
        (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun n => PCMBodyValid.to_fnValid linked_fns_is_my_sid ⟨rfl, rfl, rfl⟩ (fun i => is_my_sid_body (n := i)) n)
        (hSt0.intro_pure_left ⟨rfl, hlimF⟩) trivial
        (Post := fun rv _ _ => ValHasCTy (.int .i32) rv ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32))
        (fun rv _ _ hSt' _ => by
          dsimp only [isMySidSpec] at hSt'
          unfold isMySidPost at hSt'
          obtain ⟨hrv, _⟩ := hSt'.elim_pure_left
          rcases hrv with rfl | rfl
          · exact ⟨by pcm_cast, ⟨_, rfl⟩, Or.inl rfl⟩
          · exact ⟨by pcm_cast, ⟨_, rfl⟩, Or.inr rfl⟩)
    exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
      let ⟨_, ⟨hvt, hpost⟩, hfr⟩ := hres rv m' os' hstar
      ⟨hvt, hpost, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩

theorem session_calls_new {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit)
    (hc : c ∈ [nghttp2_session_is_my_stream_id_contract,
      nghttp2_session_get_outbound_queue_size_contract,
      nghttp2_session_get_effective_recv_data_length_contract,
      nghttp2_session_get_effective_local_window_size_contract,
      nghttp2_session_get_remote_window_size_contract,
      nghttp2_session_get_next_stream_id_contract,
      nghttp2_session_get_last_proc_stream_id_contract,
      nghttp2_session_check_server_session_contract])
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
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. nghttp2_session_is_my_stream_id
    dsimp only [nghttp2_session_is_my_stream_id_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | ⟨sidV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨sid, rfl⟩ : ∃ v, sidV = .int .i32 v := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    have hpre' : sid = 0#32 ∨ (Readable m p 0 ∧ FieldInit linked.tags m p "nghttp2_session" "server") := by
      rcases hpre with h0 | h1
      · exact Or.inl (congrArg Int32.toBitVec h0)
      · exact Or.inr h1
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_is_my_stream_id_call kept hty hpre'
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hpost, hfr, hgk⟩ := hres rv m' os' hstar
    rcases hpost with rfl | rfl
    · exact ⟨fun h => absurd h (by decide), hvt, Or.inl rfl, hfr, hgk⟩
    · exact ⟨fun h => absurd h (by decide), hvt, Or.inr rfl, hfr, hgk⟩
  · -- 2. nghttp2_session_get_outbound_queue_size
    dsimp only [nghttp2_session_get_outbound_queue_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, h1, h2, h3⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_get_outbound_queue_size_call kept hty hr0 h1 h2 h3
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hfr, hgk⟩ := hres rv m' os' hstar
    obtain ⟨v, rfl⟩ : ∃ v, rv = .int .u64 v := by simpa [ValHasCTy, CTy.unqual] using hvt
    exact ⟨fun h => absurd h (by decide), hvt, trivial, hfr, hgk⟩
  · -- 3. nghttp2_session_get_effective_recv_data_length
    dsimp only [nghttp2_session_get_effective_recv_data_length_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, hfi⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_get_effective_recv_data_length_call kept hty hr0 hfi
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, ⟨v, rfl, hge⟩, hfr, hgk⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hge, hfr, hgk⟩
  · -- 4. nghttp2_session_get_effective_local_window_size
    dsimp only [nghttp2_session_get_effective_local_window_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, hfi⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_get_effective_local_window_size_call kept hty hr0 hfi
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, ⟨v, rfl, hfe⟩, hfr, hgk⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hfe, hfr, hgk⟩
  · -- 5. nghttp2_session_get_remote_window_size
    dsimp only [nghttp2_session_get_remote_window_size_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, hfi⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_get_remote_window_size_call kept hty hr0 hfi
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, ⟨v, rfl, hfe⟩, hfr, hgk⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hfe, hfr, hgk⟩
  · -- 6. nghttp2_session_get_next_stream_id
    dsimp only [nghttp2_session_get_next_stream_id_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, hfi⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_get_next_stream_id_call kept hty hr0 hfi
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, ⟨v, rfl, hfe⟩, hfr, hgk⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hfe, hfr, hgk⟩
  · -- 7. nghttp2_session_get_last_proc_stream_id
    dsimp only [nghttp2_session_get_last_proc_stream_id_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, hfi⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_get_last_proc_stream_id_call kept hty hr0 hfi
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, ⟨v, rfl, hfe⟩, hfr, hgk⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hfe, hfr, hgk⟩
  · -- 8. nghttp2_session_check_server_session
    dsimp only [nghttp2_session_check_server_session_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨hr0, hfi⟩ := hpre
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := session_check_server_session_call kept hty hr0 hfi
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, ⟨v, rfl, hlo, hhi⟩, hfr, hgk⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, ⟨hlo, hhi⟩, hfr, hgk⟩

end Nghttp2.Proof.SessionCore
