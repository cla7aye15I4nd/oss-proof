import Ngtcp2.Proof.ConnSet

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM Ngtcp2.Spec
open Ngtcp2 Ngtcp2.Proof.PCM Ngtcp2.Proof.Leaf Ngtcp2.Proof.LoopFreeTerm

/-! # `ngtcp2_conn.c` Multi-Field & Call-DAG Getter Proofs (14 public APIs + 3 internal callees)

1. `ngtcp2_is_bidi_stream` → `bidi_stream`
2. `ngtcp2_conn_is_local_stream` → `ngtcp2_conn_is_local_stream2` → `conn_local_stream`
3. `ngtcp2_conn_get_handshake_completed` → `ngtcp2_conn_get_handshake_completed2` → `conn_is_tls_handshake_completed`
4. `ngtcp2_conn_get_max_data_left` → `ngtcp2_conn_get_max_data_left2`
5. `ngtcp2_conn_get_max_data_left_write_thresh`
6. `ngtcp2_conn_get_cwnd_left` → `ngtcp2_conn_get_cwnd_left2`
7. `ngtcp2_conn_get_streams_bidi_left` → `ngtcp2_conn_get_streams_bidi_left2` → `ngtcp2_ord_stream_id`
8. `ngtcp2_conn_get_streams_uni_left` → `ngtcp2_conn_get_streams_uni_left2` → `ngtcp2_ord_stream_id`
-/

/-! ## 1. Shared Helpers -/

private abbrev u64T := CTy.typedef "uint64_t" (CTy.typedef "__uint64_t" (.int .u64))
private abbrev i64T := CTy.typedef "int64_t" (CTy.typedef "__int64_t" (.int .i64))
private abbrev u8T := CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))
private abbrev connPtrT := CTy.ptr (CTy.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))
private abbrev constConnPtrT := CTy.ptr (CTy.const_ (CTy.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))

private theorem WP.logAndEnd_ptr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {p : Val} {ty : CTy} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hcan : Canon .ptr p)
    (hnull : p = .null → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) fs) ctx mods) env blks m os k) Φ)
    (hptr : ∀ b off, p = .ptr b off → WP prog cfg ext n
      (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.rval p ty) (.logAndEndF :: fs)) ctx mods) env blks m os k) Φ := by
  cases p with
  | null => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hnull rfl)
  | ptr b off => exact WP.of_exprPure (by unfold stepExprPure isTruthy; rfl) (hptr b off rfl)
  | _ => simp [Canon] at hcan

private theorem ofIntExact_u64 (x : Int) :
    ofIntExact .u64 x = some (.int .u64 (BitVec.ofInt 64 x)) := by
  simp [ofIntExact, IntKind.signed, IntKind.bits]

private theorem calleeTerminates_dag1 {prog : Prog} {fn : FnDef} {f2 : String}
    (hf : prog.fns fn.name = some fn)
    (hlf : stmtOk (· == f2) fn.body = true)
    (hpar : ∀ p ∈ fn.params, (p.name == f2) = false)
    (hstat : prog.fnStatics fn.name = [])
    (hgenv : prog.globalEnv.lookup f2 = none)
    (henum : enumConst? prog.tags f2 = none)
    (hTerm2 : CalleeTerminates prog strict Libc.ExtStep f2) :
    CalleeTerminates prog strict Libc.ExtStep fn.name :=
  calleeTerminates_internal (· == f2) hf hlf hpar
    (fun g hg => by rw [beq_iff_eq.mp hg, hstat, List.nil_append]; exact hgenv)
    (fun g hg => by rw [beq_iff_eq.mp hg]; exact henum)
    (fun g hg => by rw [beq_iff_eq.mp hg]; exact @hTerm2)

private theorem structPath_tx_bidi_next :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", "bidi", "next_stream_id"] =
      some (o, anonFieldTy (anonFieldTy (connFieldTy "tx") "bidi") "next_stream_id") :=
  sp_tx_sub (sub := "bidi") (fld := "next_stream_id") rfl rfl rfl rfl rfl rfl

private theorem structPath_tx_bidi_max :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", "bidi", "max_streams"] =
      some (o, anonFieldTy (anonFieldTy (connFieldTy "tx") "bidi") "max_streams") :=
  sp_tx_sub (sub := "bidi") (fld := "max_streams") rfl rfl rfl rfl rfl rfl

private theorem structPath_tx_uni_next :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", "uni", "next_stream_id"] =
      some (o, anonFieldTy (anonFieldTy (connFieldTy "tx") "uni") "next_stream_id") :=
  sp_tx_sub (sub := "uni") (fld := "next_stream_id") rfl rfl rfl rfl rfl rfl

private theorem structPath_tx_uni_max :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", "uni", "max_streams"] =
      some (o, anonFieldTy (anonFieldTy (connFieldTy "tx") "uni") "max_streams") :=
  sp_tx_sub (sub := "uni") (fld := "max_streams") rfl rfl rfl rfl rfl rfl

/-! ## 2. Internal Callees (`ngtcp2_ord_stream_id`, `bidi_stream`, `conn_local_stream`, `conn_is_tls_handshake_completed`) -/

private def ordStreamSpec : PCMFnSpec where
  paramTys := Conv.sourceTU_fn_ngtcp2_ord_stream_id.params.map (·.ty)
  retTy := Conv.sourceTU_fn_ngtcp2_ord_stream_id.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Conv.sourceTU_fn_ngtcp2_ord_stream_id.retTy rv⌝

private theorem ordStream_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ngtcp2_ord_stream_id" Conv.sourceTU_fn_ngtcp2_ord_stream_id ordStreamSpec := by
  pcm_auto_leaf

private def bidiStreamSpec : PCMFnSpec where
  paramTys := Conn.sourceTU_fn_bidi_stream.params.map (·.ty)
  retTy := Conn.sourceTU_fn_bidi_stream.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon Conn.sourceTU_fn_bidi_stream.retTy rv⌝

private theorem bidiStream_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bidi_stream" Conn.sourceTU_fn_bidi_stream bidiStreamSpec := by
  pcm_auto_leaf

private theorem isBidiStream_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hgenv : (prog.fnStatics "ngtcp2_is_bidi_stream" ++ prog.globalEnv).lookup "bidi_stream" = none)
    (henum : enumConst? prog.tags "bidi_stream" = none)
    (hproto : prog.fnProtos "bidi_stream" = some (bidiStreamSpec.retTy, bidiStreamSpec.paramTys, false))
    (hValid : PCMFnValid prog cfg ext n "bidi_stream" bidiStreamSpec) :
    PCMBodyValid prog cfg ext n "ngtcp2_is_bidi_stream" Conn.sourceTU_fn_ngtcp2_is_bidi_stream
      (forward1Spec Conn.sourceTU_fn_ngtcp2_is_bidi_stream bidiStreamSpec) := by
  intro args argVals _ F m os env blks fs ctx k Φ hco hsPre _ hk
  have ⟨bv, hargsEq⟩ : ∃ bv : BitVec 64, args = [.int .i64 bv] := by
    unfold forward1Spec coerceCallArgs at hco
    cases argVals with
    | nil => simp [Conn.sourceTU_fn_ngtcp2_is_bidi_stream, guard, Alternative.failure, Option.bind] at hco
    | cons av rest =>
      cases rest with
      | cons _ _ => simp [Conn.sourceTU_fn_ngtcp2_is_bidi_stream, guard, Alternative.failure, Option.bind] at hco
      | nil =>
        simp only [Conn.sourceTU_fn_ngtcp2_is_bidi_stream, List.map_singleton, List.length_singleton,
          Bool.false_eq_true, ↓reduceIte, guard, pure, Pure.pure, bind, Option.bind,
          beq_self_eq_true, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil] at hco
        cases hc : castVal m i64T av.1 with
        | none => rw [hc] at hco; cases hco
        | some cv =>
          rw [hc] at hco; simp only [Option.some.injEq] at hco
          have hcan := castVal_canon (sk := .int .i64) rfl hc
          cases cv with
          | «int» k' v => simp only [Canon] at hcan; subst hcan; exact ⟨v, hco.symm⟩
          | _ => simp [Canon] at hcan
  subst hargsEq
  have henc : ∃ bs, encodeTyped? i64T.stripConst (.int .i64 bv) = some bs :=
    encodeTyped?_of_canon (sk := .int .i64) rfl rfl
  obtain ⟨bs, henc⟩ := henc
  have hszEq : sizeofTy prog.tags i64T = 8 := sizeofTy_scalar prog.tags (ty := i64T) (sk := .int .i64) rfl
  have halEq : alignofTy prog.tags i64T = 8 := alignofTy_scalar prog.tags (ty := i64T) (sk := .int .i64) rfl
  have hszLt : max 1 (sizeofTy prog.tags i64T) < ptrDiffLimit := by rw [hszEq]; decide
  have halPos : 0 < max 1 (alignofTy prog.tags i64T) := by rw [halEq]; decide
  have halPos' : 0 < alignofTy prog.tags i64T := by rw [halEq]; decide
  have hbaZ : (0 : UInt64).toNat % max 1 (alignofTy prog.tags i64T) = 0 := by rw [halEq]; decide
  refine ⟨?_, ?_⟩
  · have hsU0 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := i64T) (base := 0) hsPre hszLt halPos hbaZ halPos'
    cases ha0 : m.alloc (max 1 (sizeofTy prog.tags i64T)) (max 1 (alignofTy prog.tags i64T))
        .rw .stack 0 (fun _ => .undef) hszLt halPos hbaZ with
    | mk bid0 mA0 =>
      simp only [ha0] at hsU0
      obtain ⟨mW0, hwr0, _⟩ := PCMSt.write_stackSlotUninit hsU0 (stripConst_unqual i64T) (isConst_stripConst i64T) henc
      refine ⟨("stream_id", bid0, i64T) :: (prog.fnStatics "ngtcp2_is_bidi_stream" ++ prog.globalEnv), [bid0], mW0, ?_⟩
      simp only [Conn.sourceTU_fn_ngtcp2_is_bidi_stream, List.length_singleton, List.take_succ_cons, List.take_zero,
        List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt, halPos, hbaZ, ↓reduceDIte, ha0, hwr0, Option.bind]
  · intro base callEnv callBlks m1 hpush
    simp only [Conn.sourceTU_fn_ngtcp2_is_bidi_stream, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt, halPos, ↓reduceDIte] at hpush
    split at hpush
    · rename_i hba
      cases ha : m.alloc (max 1 (sizeofTy prog.tags i64T)) (max 1 (alignofTy prog.tags i64T))
          .rw .stack (base 0) (fun _ => .undef) hszLt halPos hba with
      | mk bid mA =>
        simp only [ha, Option.bind] at hpush
        cases hw : Sem.writeVal mA bid 0 i64T.stripConst (.int .i64 bv) with
        | none => simp [hw] at hpush
        | some mW =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at hpush
          obtain ⟨rfl, rfl, rfl⟩ := hpush
          have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := i64T) hsPre hszLt halPos hba halPos'
          simp only [ha] at hsU
          obtain ⟨mW', hwr', hsW⟩ := PCMSt.write_stackSlotUninit hsU (stripConst_unqual i64T) (isConst_stripConst i64T) henc
          have hmEq : mW = mW' := by rw [hw] at hwr'; exact Option.some.inj hwr'
          subst hmEq
          refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
          have hlkF : (("stream_id", bid, i64T) :: (prog.fnStatics "ngtcp2_is_bidi_stream" ++ prog.globalEnv)).lookup "bidi_stream" = none := by
            simp only [List.lookup, show ("bidi_stream" == "stream_id") = false from rfl]; exact hgenv
          refine WP.var_fnPtr hlkF henum hproto ?_
          refine WP.of_det rfl ?_
          have hread : Sem.readVal prog.tags mW bid 0 i64T = some (.int .i64 bv) := PCMSt.read_stackSlot rfl hsW
          refine WP.of_exprPure (m' := mW) (mods' := [])
            (es' := .ret (.rval (.int .i64 bv) i64T.decay)
              [.callArgF "bidi_stream" (.fnPtr bidiStreamSpec.retTy bidiStreamSpec.paramTys false) [] []]) ?_ ?_
          · unfold stepExprPure
            have hlkP : (("stream_id", bid, i64T) :: (prog.fnStatics "ngtcp2_is_bidi_stream" ++ prog.globalEnv)).lookup "stream_id" =
                some (bid, i64T) := by simp [List.lookup]
            have hnomod : ModSet.conflicts [] bid 0 (sizeofTy prog.tags i64T) = false := rfl
            simp only [hlkP, readPlace_scalar (sk := .int .i64) rfl hnomod hread, Option.map]
          · have hco2 : coerceCallArgs mW bidiStreamSpec.paramTys false [(.int .i64 bv, i64T.decay)] = some [.int .i64 bv] := by
              unfold coerceCallArgs bidiStreamSpec
              simp [Conn.sourceTU_fn_bidi_stream, guard, List.mapM, List.mapM.loop,
                castVal_self_of_canon (ty := i64T) (sk := .int .i64) (v := .int .i64 bv) rfl rfl]
            refine WP.call (S := bidiStreamSpec) () rfl hValid rfl hco2 (hsW.conseq (psep_comm _ _).mp) trivial ?_
            intro rv m' os' hsPost hpostOS
            have hrc : PCMRetCanon (.int .i32) rv := (hsPost.drop_right).elim_pure_only.1
            have hcv := castVal_self_of_retCanon (m := m') (Or.inl rfl) hrc
            have hsFree := PCMSt.free_stackSlot (hsPost.conseq (psep_comm _ _).mp)
            refine WP.return_val_pcm (v := rv) (cv := rv) rfl rfl hcv rfl hsFree (fun hP => ?_)
            exact hk rv _ os' hP hpostOS
    · cases hpush

/-! ### `conn_local_stream` & 2-Arg `(ptr, int64_t)` Forwarder -/

private def connLocalSpec (tags : TypeEnv) (foS : Nat) : PCMFnSpec where
  paramTys := Conn.sourceTU_fn_conn_local_stream.params.map (·.ty)
  retTy := Conn.sourceTU_fn_conn_local_stream.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    let (b, o, a2, vS) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), a2] ∧ o + foS < ptrDiffLimit ∧ Canon (.int .i64) a2⌝ ∗
    PointsTo tags b (o + foS) q8 (connFieldTy "server") vS
  post := fun g _ rv =>
    let (b, o, _, vS) := g
    ⌜PCMRetCanon (.int .i32) rv⌝ ∗ PointsTo tags b (o + foS) q8 (connFieldTy "server") vS

private theorem connLocal_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foS : Nat}
    (hspS : structPath? prog.tags (.structTy "ngtcp2_conn") ["server"] = some (foS, connFieldTy "server")) :
    PCMBodyValid prog cfg ext n "conn_local_stream" Conn.sourceTU_fn_conn_local_stream
      (connLocalSpec prog.tags foS) := by
  let fn := Conn.sourceTU_fn_conn_local_stream
  refine with_ptr_scalar_params
    (P := fun g b o _ => ⌜g.1 = b ∧ g.2.1 = o ∧ o + foS < ptrDiffLimit⌝ ∗
      PointsTo prog.tags b (o + foS) q8 (connFieldTy "server") g.2.2.2)
    (p1Name := "conn") (p2Name := "stream_id") (p1Ty := constConnPtrT) (p2Ty := i64T) (sk2 := .int .i64)
    rfl rfl rfl
    (fun g args m F hs => by
      rcases g with ⟨b, o, a2, vS⟩
      obtain ⟨⟨rfl, hlim, hcan2⟩, hsP⟩ := hs.elim_pure_left
      exact ⟨b, o, a2, rfl, by omega, hcan2, hsP.conseq (psep_pure_intro_left ⟨rfl, rfl, hlim⟩ (Entails.refl _))⟩)
    ?_
  intro g b bid1 bid2 o a2 F m1 os env blks fs ctx k Φ _ hcan2 hsW _ hk
  rcases g with ⟨b', o', _, vS⟩
  have ⟨⟨hbEq, hoEq, hlimS⟩, hsW'⟩ := (hsW.conseq (by pcm_cancel :
    StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜b' = b ∧ o' = o ∧ o + foS < ptrDiffLimit⌝ ∗ PointsTo prog.tags b (o + foS) q8 (connFieldTy "server") vS) ⊢
    ⌜b' = b ∧ o' = o ∧ o + foS < ptrDiffLimit⌝ ∗
      (StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsTo prog.tags b (o + foS) q8 (connFieldTy "server") vS))).elim_pure_left
  subst b'; subst o'
  cases a2 with
  | «int» k2 bv2 =>
    simp only [Canon] at hcan2; subst hcan2
    let callEnv := ("stream_id", bid2, i64T) :: ("conn", bid1, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
    have hlk1 : callEnv.lookup "conn" = some (bid1, constConnPtrT) := by simp [callEnv, List.lookup]
    have hlk2 : callEnv.lookup "stream_id" = some (bid2, i64T) := by simp [callEnv, List.lookup]
    change WP prog cfg ext n (.running (.stmt (.block [.returnStmt (some (.binary .eq
      (.cast u8T (.paren (.binary .bitAnd (.var "stream_id") (.lit 1 .i32 .none .dec none))))
      (memberChain (.arrow (.var "conn") "server") [])))]))
      callEnv [bid2, bid1] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))))
    have hread2 : Sem.readVal prog.tags m1 bid2 0 i64T = some (.int .i64 bv2) := PCMSt.read_stackSlot rfl hsW'
    refine WP.of_exprPure (m' := m1) (mods' := [])
      (es' := .ret (.rval (.int .i64 bv2) i64T.decay)
        [.binLhsF .bitAnd (.lit 1 .i32 .none .dec none), .castF u8T,
         .binLhsF .eq (memberChain (.arrow (.var "conn") "server") [])]) ?_ ?_
    · unfold stepExprPure
      have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags i64T) = false := rfl
      simp only [hlk2, readPlace_scalar (sk := .int .i64) rfl hnomod hread2, Option.map]
    · refine WP.of_det rfl ?_
      refine WP.of_exprPure (m' := m1) (mods' := [])
        (es' := .ret (.rval (ofIntCast .i32 1) (.int .i32))
          [.binRhsF .bitAnd (.int .i64 bv2) i64T.decay, .castF u8T,
           .binLhsF .eq (memberChain (.arrow (.var "conn") "server") [])]) rfl ?_
      let bvAnd : BitVec 64 := BitVec.ofInt 64 bv2.toInt &&& BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt
      refine WP.of_exprPure (m' := m1) (mods' := [])
        (es' := .ret (.rval (.int .i64 bvAnd) (.int .i64))
          [.castF u8T, .binLhsF .eq (memberChain (.arrow (.var "conn") "server") [])]) rfl ?_
      let bvU8 : BitVec 8 := BitVec.ofInt 8 bvAnd.toInt
      refine WP.cast_pcm (cv := .int .u8 bvU8) rfl ?_
      refine WP.of_det rfl ?_
      refine WP.eval_arrowPath_rval hlk1 ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .i32) rfl
        (hsW'.conseq (by pcm_cancel :
          StackSlot prog.tags bid2 i64T (.int .i64 bv2) ∗
            StackSlot prog.tags bid1 constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
            PointsTo prog.tags b (o + foS) q8 (connFieldTy "server") vS ⊢
          StackSlot prog.tags bid1 constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
            PointsTo prog.tags b (o + foS) q8 (connFieldTy "server") vS ∗
            StackSlot prog.tags bid2 i64T (.int .i64 bv2)))
        hlimS hspS ?_
      intro hcanS
      cases vS with
      | «int» kS bvS =>
        simp only [Canon] at hcanS; subst hcanS
        let res : BitVec 32 :=
          if cmpOrd .eq (BitVec.ofInt 32 (bvU8.toNat : Int)).toInt (BitVec.ofInt 32 bvS.toInt).toInt then 1 else 0
        refine WP.of_exprPure (m' := m1) (mods' := [])
          (es' := .ret (.rval (.int .i32 res) (.int .i32)) []) rfl ?_
        have hsFree := PCMSt.free_stackSlot2 hsW'
        have hcv := castVal_self_of_canon (m := m1) (ty := .int .i32) (sk := .int .i32) (v := .int .i32 res) rfl rfl
        refine WP.return_val_pcm (v := .int .i32 res) (cv := .int .i32 res) rfl rfl hcv rfl hsFree (fun hP => ?_)
        exact hk (.int .i32 res) _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
      | _ => simp [Canon] at hcanS
  | _ => simp [Canon] at hcan2

private def forwardPtrI64Spec (fn : FnDef) (S2 : PCMFnSpec) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := S2.ghost
  pre := S2.pre
  post := S2.post
  preOS := S2.preOS
  postOS := S2.postOS

private theorem forwardPtrI64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {f2 : String} {S2 : PCMFnSpec} {p1Ty p2Ty : CTy}
    (hparams : fn.params = [⟨"conn", p1Ty⟩, ⟨"stream_id", i64T⟩])
    (hbody : fn.body = .block [.returnStmt (some (.call (.var f2) [.var "conn", .var "stream_id"]))])
    (hp1Ptr : p1Ty.isPtr = true)
    (hS2par : S2.paramTys = [p2Ty, i64T]) (hp2Ptr : p2Ty.isPtr = true) (hS2var : S2.variadic = false)
    (hretI32 : fn.retTy = .int .i32)
    (hpostCan : ∀ g args rv h, S2.post g args rv h → PCMRetCanon (.int .i32) rv)
    (hne1 : f2 ≠ "conn") (hne2 : f2 ≠ "stream_id")
    (hgenv : (prog.fnStatics fn.name ++ prog.globalEnv).lookup f2 = none)
    (henum : enumConst? prog.tags f2 = none)
    (hproto2 : prog.fnProtos f2 = some (S2.retTy, S2.paramTys, false))
    (hValid2 : PCMFnValid prog cfg ext n f2 S2)
    (hpreExtract : ∀ g args m F, PCMSt m (S2.pre g args) F →
      ∃ (b : BlockId) (o : Nat) (a2 : Val), args = [.ptr b (Int64.ofInt (o : Int)), a2] ∧ o < ptrDiffLimit ∧
        Canon (.int .i64) a2 ∧ PCMSt m (S2.pre g [.ptr b (Int64.ofInt (o : Int)), a2]) F) :
    PCMBodyValid prog cfg ext n fn.name fn (forwardPtrI64Spec fn S2) := by
  have hsk1 : scalarKind? p1Ty = some .ptr := by
    rw [← scalarKind?_unqual]; unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr ⊢; rfl
  have hsk2p : scalarKind? p2Ty = some .ptr := by
    rw [← scalarKind?_unqual]; unfold CTy.isPtr at hp2Ptr; cases hu : p2Ty.unqual <;> simp [hu] at hp2Ptr ⊢; rfl
  refine with_ptr_scalar_params
    (P := fun g b o a2 => S2.pre g [.ptr b (Int64.ofInt (o : Int)), a2])
    hparams hp1Ptr (sk2 := .int .i64) rfl hpreExtract ?_
  intro g b bid1 bid2 o a2 F m1 os env blks fs ctx k Φ _ hcan2 hsW hpreOS hk
  let callEnv := ("stream_id", bid2, i64T) :: ("conn", bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlkF2 : (("stream_id", bid2, i64T) :: ("conn", bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup f2 = none := by
    simp only [List.lookup, beq_eq_false_iff_ne.mpr hne2, beq_eq_false_iff_ne.mpr hne1]; exact hgenv
  have hlk1 : (("stream_id", bid2, i64T) :: ("conn", bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" = some (bid1, p1Ty) := by
    simp [List.lookup]
  have hlk2 : (("stream_id", bid2, i64T) :: ("conn", bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "stream_id" = some (bid2, i64T) := by
    simp [List.lookup]
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  refine WP.var_fnPtr hlkF2 henum hproto2 ?_
  refine WP.of_det rfl ?_
  have hread1 : Sem.readVal prog.tags m1 bid1 0 p1Ty = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot rfl (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
        S2.pre g [.ptr b (Int64.ofInt (o : Int)), a2] ⊢
      StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
        (StackSlot prog.tags bid2 i64T a2 ∗ S2.pre g [.ptr b (Int64.ofInt (o : Int)), a2])))
  refine WP.of_exprPure (m' := m1) (mods' := [])
    (es' := .ret (.rval (.ptr b (Int64.ofInt (o : Int))) p1Ty.decay)
      [.callArgF f2 (.fnPtr S2.retTy S2.paramTys false) [] [.var "stream_id"]]) ?_ ?_
  · unfold stepExprPure
    have hnomod : ModSet.conflicts [] bid1 0 (sizeofTy prog.tags p1Ty) = false := rfl
    simp only [hlk1, readPlace_scalar hsk1 hnomod hread1, Option.map]
  · refine WP.of_det rfl ?_
    have hread2 : Sem.readVal prog.tags m1 bid2 0 i64T = some a2 := PCMSt.read_stackSlot rfl hsW
    refine WP.of_exprPure (m' := m1) (mods' := [])
      (es' := .ret (.rval a2 i64T.decay)
        [.callArgF f2 (.fnPtr S2.retTy S2.paramTys false) [(.ptr b (Int64.ofInt (o : Int)), p1Ty.decay)] []]) ?_ ?_
    · unfold stepExprPure
      have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags i64T) = false := rfl
      simp only [hlk2, readPlace_scalar (sk := .int .i64) rfl hnomod hread2, Option.map]; rfl
    · have hco2 : coerceCallArgs m1 S2.paramTys S2.variadic
          [(.ptr b (Int64.ofInt (o : Int)), p1Ty.decay), (a2, i64T.decay)] =
          some [.ptr b (Int64.ofInt (o : Int)), a2] := by
        rw [hS2var, hS2par]
        unfold coerceCallArgs
        have hc1 := castVal_self_of_canon (m := m1) hsk2p (v := .ptr b (Int64.ofInt (o : Int))) trivial
        have hc2 := castVal_self_of_canon (m := m1) (ty := i64T) (sk := .int .i64) (v := a2) rfl hcan2
        simp [guard, List.mapM, List.mapM.loop, hc1, hc2]
      have hsig2 : (CTy.fnPtr S2.retTy S2.paramTys false).unqual = .fnPtr S2.retTy S2.paramTys S2.variadic := by
        simp [CTy.unqual, hS2var]
      have hd2 : stepDet prog cfg (.running (.expr (.ret (.rval a2 i64T.decay)
          [.callArgF f2 (.fnPtr S2.retTy S2.paramTys false) [(.ptr b (Int64.ofInt (o : Int)), p1Ty.decay)] []])
          .returnVal []) callEnv [] m1 os
          (.blockEnd callEnv [bid2, bid1]
            (.callFrame env blks fn.retTy (.block [.returnStmt (some (.call (.var f2) [.var "conn", .var "stream_id"]))]) fs ctx k))) =
          some (.callFn f2 (.fnPtr S2.retTy S2.paramTys false)
            [(.ptr b (Int64.ofInt (o : Int)), p1Ty.decay), (a2, i64T.decay)] [] .returnVal callEnv [] m1 os
            (.blockEnd callEnv [bid2, bid1]
              (.callFrame env blks fn.retTy (.block [.returnStmt (some (.call (.var f2) [.var "conn", .var "stream_id"]))]) fs ctx k))) := by
        cases a2 <;> rfl
      refine WP.call (S := S2) g hd2 hValid2 hsig2 hco2
        (hsW.conseq (by pcm_cancel :
          StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
            S2.pre g [.ptr b (Int64.ofInt (o : Int)), a2] ⊢
          S2.pre g [.ptr b (Int64.ofInt (o : Int)), a2] ∗
            (StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))))))
        hpreOS ?_
      intro rv m' os' hsPost hpostOS
      have hrc : PCMRetCanon (.int .i32) rv := by
        obtain ⟨h, hP, _, _⟩ := hsPost.drop_right
        exact hpostCan g [.ptr b (Int64.ofInt (o : Int)), a2] rv h hP
      have hcv := castVal_self_of_retCanon (m := m') (ty := fn.retTy) (Or.inl (by rw [hretI32]; rfl)) (by rw [hretI32]; exact hrc)
      have hsFree := PCMSt.free_stackSlot2 (hsPost.conseq (by pcm_cancel :
        S2.post g [.ptr b (Int64.ofInt (o : Int)), a2] rv ∗
          (StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int)))) ⊢
        StackSlot prog.tags bid2 i64T a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
          S2.post g [.ptr b (Int64.ofInt (o : Int)), a2] rv))
      refine WP.return_val_pcm (v := rv) (cv := rv) rfl (by rw [hretI32]; rfl) hcv rfl hsFree (fun hP => ?_)
      exact hk rv _ os' hP hpostOS

/-! ### `conn_is_tls_handshake_completed` & `ngtcp2_conn_get_handshake_completed2` -/

private abbrev rxCkmTy := anonFieldTy (anonFieldTy (pktnsFieldTy "crypto") "rx") "ckm"
private abbrev txCkmTy := anonFieldTy (anonFieldTy (pktnsFieldTy "crypto") "tx") "ckm"

private def connTlsHsSpec (tags : TypeEnv) (fn : FnDef) (foF foRx foTx : Nat) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val × Val × Val
  pre := fun g args =>
    let (b, o, vF, vRx, vTx) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧
      o + foF < ptrDiffLimit ∧ o + foRx < ptrDiffLimit ∧ o + foTx < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + foF) q8 (connFieldTy "flags") vF ∗
    PointsTo tags b (o + foRx) q8 rxCkmTy vRx ∗
    PointsTo tags b (o + foTx) q8 txCkmTy vTx
  post := fun g _ rv =>
    let (b, o, vF, vRx, vTx) := g
    ⌜PCMRetCanon (.int .i32) rv⌝ ∗
    PointsTo tags b (o + foF) q8 (connFieldTy "flags") vF ∗
    PointsTo tags b (o + foRx) q8 rxCkmTy vRx ∗
    PointsTo tags b (o + foTx) q8 txCkmTy vTx

private theorem connTlsHs_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foF foRx foTx : Nat}
    (hspF : structPath? prog.tags (.structTy "ngtcp2_conn") ["flags"] = some (foF, connFieldTy "flags"))
    (hspRx : structPath? prog.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "rx", "ckm"] = some (foRx, rxCkmTy))
    (hspTx : structPath? prog.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "tx", "ckm"] = some (foTx, txCkmTy)) :
    PCMBodyValid prog cfg ext n "conn_is_tls_handshake_completed"
      Conn.sourceTU_fn_conn_is_tls_handshake_completed
      (connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, vF, vRx, vTx⟩
  obtain ⟨⟨rfl, hlimF, hlimRx, hlimTx⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_conn_is_tls_handshake_completed
  refine with_ptr1_param (pName := "conn") (pTy := constConnPtrT) rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  let P3 : PProp :=
    PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
    PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
    PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx
  have hsW' : PCMSt m1 (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
          o + foF < ptrDiffLimit ∧ o + foRx < ptrDiffLimit ∧ o + foTx < ptrDiffLimit⌝ ∗ P3) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
        o + foF < ptrDiffLimit ∧ o + foRx < ptrDiffLimit ∧ o + foTx < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3))).elim_pure_left.2
  let callEnv := ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlk : callEnv.lookup "conn" = some (bid, constConnPtrT) := by simp [callEnv, List.lookup]
  have hRetI32 : ∀ (bv : BitVec 32) (mods : ModSet),
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i32 bv) (.int .i32)) []) .returnVal mods)
          callEnv [] m1 os (.blockEnd callEnv [bid] (.callFrame env blks fn.retTy fn.body fs ctx k))) Φ := by
    intro bv mods
    have hsFree := PCMSt.free_stackSlot hsW'
    have hcv := castVal_self_of_canon (m := m1) (ty := .int .i32) (sk := .int .i32) (v := .int .i32 bv) rfl rfl
    refine WP.return_val_pcm (v := .int .i32 bv) (cv := .int .i32 bv) rfl rfl hcv rfl hsFree (fun hP => ?_)
    exact hk (.int .i32 bv) _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
  have hOuter : ∀ (bvL : BitVec 32) (mods : ModSet),
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i32 bvL) (.int .i32))
          [.logAndF (memberChain (.arrow (.var "conn") "pktns") ["crypto", "tx", "ckm"])]) .returnVal mods)
          callEnv [] m1 os (.blockEnd callEnv [bid] (.callFrame env blks fn.retTy fn.body fs ctx k))) Φ := by
    intro bvL mods
    refine WP.logAnd_int (fun _ => hRetI32 0 mods) (fun _ => ?_)
    refine WP.eval_arrowPath_rval hlk ⟨_, rfl, rfl⟩ rfl rfl (sk := .ptr) rfl
      (hsW'.conseq (by dsimp only [P3]; pcm_cancel :
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3 ⊢
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx ∗
          (PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
           PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx)))
      hlimTx hspTx ?_
    intro hcanTx
    exact WP.logAndEnd_ptr hcanTx (fun _ => hRetI32 0 []) (fun _ _ _ => hRetI32 1 [])
  change WP prog cfg ext n (.running (.stmt (.block [.returnStmt (some (.logAnd
    (.logAnd
      (.paren (.binary .bitAnd (memberChain (.arrow (.var "conn") "flags") []) (.lit 1 .u32 .U .dec none)))
      (memberChain (.arrow (.var "conn") "pktns") ["crypto", "rx", "ckm"]))
    (memberChain (.arrow (.var "conn") "pktns") ["crypto", "tx", "ckm"])))]))
    callEnv [bid] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))))
  refine WP.eval_arrowPath_rval hlk ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u32) rfl
    (hsW'.conseq (by dsimp only [P3]; pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3 ⊢
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
        (PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
         PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx)))
    hlimF hspF ?_
  intro hcanF
  cases vF with
  | «int» kF bvF =>
    simp only [Canon] at hcanF; subst hcanF
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (m' := m1) (mods' := [])
      (es' := .ret (.rval (ofIntCast .u32 1) (.int .u32))
        [.binRhsF .bitAnd (.int .u32 bvF) (connFieldTy "flags").decay,
         .logAndF (memberChain (.arrow (.var "conn") "pktns") ["crypto", "rx", "ckm"]),
         .logAndF (memberChain (.arrow (.var "conn") "pktns") ["crypto", "tx", "ckm"])]) rfl ?_
    let bvAnd : BitVec 32 := BitVec.ofInt 32 (bvF.toNat : Int) &&& BitVec.ofInt 32 ((BitVec.ofInt 32 1).toNat : Int)
    refine WP.of_exprPure (m' := m1) (mods' := [])
      (es' := .ret (.rval (.int .u32 bvAnd) (.int .u32))
        [.logAndF (memberChain (.arrow (.var "conn") "pktns") ["crypto", "rx", "ckm"]),
         .logAndF (memberChain (.arrow (.var "conn") "pktns") ["crypto", "tx", "ckm"])]) rfl ?_
    refine WP.logAnd_int (fun _ => hOuter 0 []) (fun _ => ?_)
    refine WP.eval_arrowPath_rval hlk ⟨_, rfl, rfl⟩ rfl rfl (sk := .ptr) rfl
      (hsW'.conseq (by dsimp only [P3]; pcm_cancel :
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3 ⊢
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
          (PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") (.int .u32 bvF) ∗
           PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx)))
      hlimRx hspRx ?_
    intro hcanRx
    exact WP.logAndEnd_ptr hcanRx (fun _ => hOuter 0 []) (fun _ _ _ => hOuter 1 [])
  | _ => simp [Canon] at hcanF

private theorem getHsCompleted2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foF foRx foTx : Nat}
    (hspF : structPath? prog.tags (.structTy "ngtcp2_conn") ["flags"] = some (foF, connFieldTy "flags"))
    (hgenv : (prog.fnStatics "ngtcp2_conn_get_handshake_completed2" ++ prog.globalEnv).lookup "conn_is_tls_handshake_completed" = none)
    (henum : enumConst? prog.tags "conn_is_tls_handshake_completed" = none)
    (hproto : prog.fnProtos "conn_is_tls_handshake_completed" =
      some ((connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx).retTy,
            (connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx).paramTys, false))
    (hValid : PCMFnValid prog cfg ext n "conn_is_tls_handshake_completed"
      (connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx)) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_get_handshake_completed2"
      Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2
      (connTlsHsSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2 foF foRx foTx) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, vF, vRx, vTx⟩
  obtain ⟨⟨rfl, hlimF, hlimRx, hlimTx⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2
  let S2 := connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx
  refine with_ptr1_param (pName := "conn") (pTy := constConnPtrT) rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  let callEnv := ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlkF : callEnv.lookup "conn_is_tls_handshake_completed" = none := by
    simp only [callEnv, List.lookup, show ("conn_is_tls_handshake_completed" == "conn") = false from rfl]; exact hgenv
  have hlkC : callEnv.lookup "conn" = some (bid, constConnPtrT) := by simp [callEnv, List.lookup]
  change WP prog cfg ext n (.running (.stmt (.block [.returnStmt (some (.logAnd
    (.call (.var "conn_is_tls_handshake_completed") [.var "conn"])
    (.paren (.binary .bitAnd (memberChain (.arrow (.var "conn") "flags") []) (.lit 256 .u32 .U .dec none)))))]))
    callEnv [bid] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))
  refine WP.var_fnPtr hlkF henum hproto ?_
  refine WP.of_det rfl ?_
  have hreadC : Sem.readVal prog.tags m1 bid 0 constConnPtrT = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot rfl hsW
  refine WP.of_exprPure (m' := m1) (mods' := [])
    (es' := .ret (.rval (.ptr b (Int64.ofInt (o : Int))) constConnPtrT.decay)
      [.callArgF "conn_is_tls_handshake_completed" (.fnPtr S2.retTy S2.paramTys false) [] [],
       .logAndF (.paren (.binary .bitAnd (memberChain (.arrow (.var "conn") "flags") []) (.lit 256 .u32 .U .dec none)))]) ?_ ?_
  · unfold stepExprPure
    have hnomod : ModSet.conflicts [] bid 0 (sizeofTy prog.tags constConnPtrT) = false := rfl
    simp only [hlkC, readPlace_scalar (sk := .ptr) rfl hnomod hreadC, Option.map]; rfl
  · have hco2 : coerceCallArgs m1 S2.paramTys false [(.ptr b (Int64.ofInt (o : Int)), constConnPtrT.decay)] =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      unfold coerceCallArgs S2 connTlsHsSpec
      simp [Conn.sourceTU_fn_conn_is_tls_handshake_completed, guard, List.mapM, List.mapM.loop,
        castVal_self_of_canon (ty := constConnPtrT) (sk := .ptr) (v := .ptr b (Int64.ofInt (o : Int))) rfl trivial]
    refine WP.call (S := S2) (b, o, vF, vRx, vTx) rfl hValid rfl hco2 (hsW.conseq (psep_comm _ _).mp) trivial ?_
    intro rv m2 os2 hsPost _
    have ⟨hrc, hsP3⟩ := (hsPost.conseq (by pcm_cancel :
      (⌜PCMRetCanon (.int .i32) rv⌝ ∗
       PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
       PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
       PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx) ∗
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ⊢
      ⌜PCMRetCanon (.int .i32) rv⌝ ∗
        (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
         PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
         PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx))).elim_pure_left
    have hRetI32 : ∀ (bv : BitVec 32) (mods : ModSet),
        WP prog cfg ext n
          (.running (.expr (.ret (.rval (.int .i32 bv) (.int .i32)) []) .returnVal mods)
            callEnv [] m2 os2 (.blockEnd callEnv [bid] (.callFrame env blks fn.retTy fn.body fs ctx k))) Φ := by
      intro bv mods
      have hsFree := PCMSt.free_stackSlot hsP3
      have hcv := castVal_self_of_canon (m := m2) (ty := .int .i32) (sk := .int .i32) (v := .int .i32 bv) rfl rfl
      refine WP.return_val_pcm (v := .int .i32 bv) (cv := .int .i32 bv) rfl rfl hcv rfl hsFree (fun hP => ?_)
      exact hk (.int .i32 bv) _ os2 (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
    obtain ⟨bvC, rfl⟩ := valHasCTy_of_retCanon (ty := .int .i32) (Or.inr rfl) hrc
    refine WP.logAnd_int (fun _ => hRetI32 0 []) (fun _ => ?_)
    refine WP.of_det rfl (WP.of_det rfl ?_)
    refine WP.eval_arrowPath_rval hlkC ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u32) rfl
      (hsP3.conseq (by pcm_cancel :
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
          PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
          PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx ⊢
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foF) q8 (connFieldTy "flags") vF ∗
          (PointsTo prog.tags b (o + foRx) q8 rxCkmTy vRx ∗
           PointsTo prog.tags b (o + foTx) q8 txCkmTy vTx)))
      hlimF hspF ?_
    intro hcanF
    cases vF with
    | «int» kF bvF =>
      simp only [Canon] at hcanF; subst hcanF
      refine WP.of_det rfl ?_
      refine WP.of_exprPure (m' := m2) (mods' := [])
        (es' := .ret (.rval (ofIntCast .u32 256) (.int .u32))
          [.binRhsF .bitAnd (.int .u32 bvF) (connFieldTy "flags").decay, .logAndEndF]) rfl ?_
      let bvAnd : BitVec 32 := BitVec.ofInt 32 (bvF.toNat : Int) &&& BitVec.ofInt 32 ((BitVec.ofInt 32 256).toNat : Int)
      refine WP.of_exprPure (m' := m2) (mods' := [])
        (es' := .ret (.rval (.int .u32 bvAnd) (.int .u32)) [.logAndEndF]) rfl ?_
      exact WP.logAndEnd_int (fun _ => hRetI32 1 []) (fun _ => hRetI32 0 [])
    | _ => simp [Canon] at hcanF

/-! ## 3. Multi-Field Pure Getters (`max_data_left2`, `max_data_left_write_thresh`, `cwnd_left2`) -/

private def conn2FieldSpec (tags : TypeEnv) (fn : FnDef) (fo1 fo2 : Nat) (ty1 ty2 : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    let (b, o, v1, v2) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + fo1 < ptrDiffLimit ∧ o + fo2 < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + fo1) q8 ty1 v1 ∗ PointsTo tags b (o + fo2) q8 ty2 v2
  post := fun g _ rv =>
    let (b, o, v1, v2) := g
    ⌜PCMRetCanon fn.retTy rv⌝ ∗
    PointsTo tags b (o + fo1) q8 ty1 v1 ∗ PointsTo tags b (o + fo2) q8 ty2 v2

private def conn3FieldSpec (tags : TypeEnv) (fn : FnDef) (fo1 fo2 fo3 : Nat) (ty1 ty2 ty3 : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val × Val × Val
  pre := fun g args =>
    let (b, o, v1, v2, v3) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧
      o + fo1 < ptrDiffLimit ∧ o + fo2 < ptrDiffLimit ∧ o + fo3 < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + fo1) q8 ty1 v1 ∗ PointsTo tags b (o + fo2) q8 ty2 v2 ∗ PointsTo tags b (o + fo3) q8 ty3 v3
  post := fun g _ rv =>
    let (b, o, v1, v2, v3) := g
    ⌜PCMRetCanon fn.retTy rv⌝ ∗
    PointsTo tags b (o + fo1) q8 ty1 v1 ∗ PointsTo tags b (o + fo2) q8 ty2 v2 ∗ PointsTo tags b (o + fo3) q8 ty3 v3

private theorem maxDataLeft2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foMax foOff : Nat}
    (hspMax : structPath? prog.tags (.structTy "ngtcp2_conn") ["tx", "max_offset"] =
      some (foMax, anonFieldTy (connFieldTy "tx") "max_offset"))
    (hspOff : structPath? prog.tags (.structTy "ngtcp2_conn") ["tx", "offset"] =
      some (foOff, anonFieldTy (connFieldTy "tx") "offset")) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_get_max_data_left2"
      Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2
      (conn2FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2 foMax foOff
        (anonFieldTy (connFieldTy "tx") "max_offset") (anonFieldTy (connFieldTy "tx") "offset")) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v1, v2⟩
  obtain ⟨⟨rfl, hlim1, hlim2⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2
  let ty1 := anonFieldTy (connFieldTy "tx") "max_offset"
  let ty2 := anonFieldTy (connFieldTy "tx") "offset"
  refine with_ptr1_param (pName := "conn") (pTy := constConnPtrT) rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  have hsW' : PCMSt m1 (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsTo prog.tags b (o + foMax) q8 ty1 v1 ∗ PointsTo prog.tags b (o + foOff) q8 ty2 v2) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
          o + foMax < ptrDiffLimit ∧ o + foOff < ptrDiffLimit⌝ ∗
         PointsTo prog.tags b (o + foMax) q8 ty1 v1 ∗ PointsTo prog.tags b (o + foOff) q8 ty2 v2) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
        o + foMax < ptrDiffLimit ∧ o + foOff < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsTo prog.tags b (o + foMax) q8 ty1 v1 ∗ PointsTo prog.tags b (o + foOff) q8 ty2 v2))).elim_pure_left.2
  let callEnv := ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlk : callEnv.lookup "conn" = some (bid, constConnPtrT) := by simp [callEnv, List.lookup]
  change WP prog cfg ext n (.running (.stmt (.block [.returnStmt (some (.binary .sub
    (memberChain (.arrow (.var "conn") "tx") ["max_offset"])
    (memberChain (.arrow (.var "conn") "tx") ["offset"])))]))
    callEnv [bid] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  refine WP.eval_arrowPath_rval hlk ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl hsW' hlim1 hspMax ?_
  intro hcan1
  cases v1 with
  | «int» k1 bv1 =>
    simp only [Canon] at hcan1; subst hcan1
    refine WP.of_det rfl ?_
    refine WP.eval_arrowPath_rval hlk ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl
      (hsW'.conseq (by pcm_cancel :
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foMax) q8 ty1 (.int .u64 bv1) ∗ PointsTo prog.tags b (o + foOff) q8 ty2 v2 ⊢
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foOff) q8 ty2 v2 ∗ PointsTo prog.tags b (o + foMax) q8 ty1 (.int .u64 bv1)))
      hlim2 hspOff ?_
    intro hcan2
    cases v2 with
    | «int» k2 bv2 =>
      simp only [Canon] at hcan2; subst hcan2
      let diff : BitVec 64 := BitVec.ofInt 64
        (((BitVec.ofInt 64 (bv1.toNat : Int)).toNat : Int) - ((BitVec.ofInt 64 (bv2.toNat : Int)).toNat : Int))
      refine WP.of_exprPure (m' := m1) (mods' := [])
        (es' := .ret (.rval (.int .u64 diff) (.int .u64)) []) rfl ?_
      · have hsFree := PCMSt.free_stackSlot hsW'
        have hcv := castVal_self_of_canon (m := m1) (ty := u64T) (sk := .int .u64) (v := .int .u64 diff) rfl rfl
        refine WP.return_val_pcm (v := .int .u64 diff) (cv := .int .u64 diff) rfl rfl hcv rfl hsFree (fun hP => ?_)
        exact hk (.int .u64 diff) _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
    | _ => simp [Canon] at hcan2
  | _ => simp [Canon] at hcan1

private theorem maxDataWriteThresh_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foMax foOff foTh : Nat}
    (hspMax : structPath? prog.tags (.structTy "ngtcp2_conn") ["tx", "max_offset"] =
      some (foMax, anonFieldTy (connFieldTy "tx") "max_offset"))
    (hspOff : structPath? prog.tags (.structTy "ngtcp2_conn") ["tx", "offset"] =
      some (foOff, anonFieldTy (connFieldTy "tx") "offset"))
    (hspTh : structPath? prog.tags (.structTy "ngtcp2_conn") ["local", "settings", "write_stream_data_thresh"] =
      some (foTh, settingsFieldTy "write_stream_data_thresh")) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_get_max_data_left_write_thresh"
      Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left_write_thresh
      (conn3FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left_write_thresh foMax foOff foTh
        (anonFieldTy (connFieldTy "tx") "max_offset")
        (anonFieldTy (connFieldTy "tx") "offset")
        (settingsFieldTy "write_stream_data_thresh")) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v1, v2, v3⟩
  obtain ⟨⟨rfl, hlim1, hlim2, hlim3⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left_write_thresh
  let ty1 := anonFieldTy (connFieldTy "tx") "max_offset"
  let ty2 := anonFieldTy (connFieldTy "tx") "offset"
  let ty3 := settingsFieldTy "write_stream_data_thresh"
  refine with_ptr1_param (pName := "conn") (pTy := constConnPtrT) rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  let P3 : PProp :=
    PointsTo prog.tags b (o + foMax) q8 ty1 v1 ∗
    PointsTo prog.tags b (o + foOff) q8 ty2 v2 ∗
    PointsTo prog.tags b (o + foTh) q8 ty3 v3
  have hsW' : PCMSt m1 (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
          o + foMax < ptrDiffLimit ∧ o + foOff < ptrDiffLimit ∧ o + foTh < ptrDiffLimit⌝ ∗ P3) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
        o + foMax < ptrDiffLimit ∧ o + foOff < ptrDiffLimit ∧ o + foTh < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3))).elim_pure_left.2
  let callEnv := ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlkC : callEnv.lookup "conn" = some (bid, constConnPtrT) := by simp [callEnv, List.lookup]
  let dN : VarDecl := VarDecl.mk "n" u64T false (some (.expr (.binary .sub
    (memberChain (.arrow (.var "conn") "tx") ["max_offset"])
    (memberChain (.arrow (.var "conn") "tx") ["offset"]))))
  change WP prog cfg ext n (.running (.stmt (.block
    [.decl dN,
     .ifStmt (.binary .le (.var "n") (memberChain (.arrow (.var "conn") "local") ["settings", "write_stream_data_thresh"]))
       (.block [.returnStmt (some (.lit 0 .i32 .none .dec none))]) none,
     .returnStmt (some (.var "n"))]))
    callEnv [bid] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))
  refine WP.eval_arrowPath_rval hlkC ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl
    (hsW'.conseq (by dsimp only [P3]; pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3 ⊢
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsTo prog.tags b (o + foMax) q8 ty1 v1 ∗
        (PointsTo prog.tags b (o + foOff) q8 ty2 v2 ∗ PointsTo prog.tags b (o + foTh) q8 ty3 v3)))
    hlim1 hspMax ?_
  intro hcan1
  cases v1 with
  | «int» k1 bv1 =>
    simp only [Canon] at hcan1; subst hcan1
    refine WP.of_det rfl ?_
    refine WP.eval_arrowPath_rval hlkC ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl
      (hsW'.conseq (by dsimp only [P3]; pcm_cancel :
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3 ⊢
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foOff) q8 ty2 v2 ∗
          (PointsTo prog.tags b (o + foMax) q8 ty1 (.int .u64 bv1) ∗ PointsTo prog.tags b (o + foTh) q8 ty3 v3)))
      hlim2 hspOff ?_
    intro hcan2
    cases v2 with
    | «int» k2 bv2 =>
      simp only [Canon] at hcan2; subst hcan2
      let diff : BitVec 64 := BitVec.ofInt 64
        (((BitVec.ofInt 64 (bv1.toNat : Int)).toNat : Int) - ((BitVec.ofInt 64 (bv2.toNat : Int)).toNat : Int))
      refine WP.of_exprPure (m' := m1) (mods' := [])
        (es' := .ret (.rval (.int .u64 diff) (.int .u64)) []) rfl ?_
      refine WP.localDecl_init_pcm (sk := .int .u64) rfl
        (castVal_self_of_canon (ty := u64T.stripConst) (sk := .int .u64) (v := .int .u64 diff) rfl rfl) hsW' ?_
      intro bidN m2 hs2
      refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))
      have hlkN : ((dN.name, bidN, dN.ty) :: callEnv).lookup "n" = some (bidN, u64T) := by simp [dN, List.lookup]
      have hlkC2 : ((dN.name, bidN, dN.ty) :: callEnv).lookup "conn" = some (bid, constConnPtrT) := by simp [dN, callEnv, List.lookup]
      have hreadN : Sem.readVal prog.tags m2 bidN 0 u64T = some (.int .u64 diff) := PCMSt.read_stackSlot rfl hs2
      refine WP.of_exprPure (m' := m2) (mods' := [])
        (es' := .ret (.rval (.int .u64 diff) u64T.decay)
          [.binLhsF .le (memberChain (.arrow (.var "conn") "local") ["settings", "write_stream_data_thresh"])]) ?_ ?_
      · unfold stepExprPure
        have hnomod : ModSet.conflicts [] bidN 0 (sizeofTy prog.tags u64T) = false := rfl
        simp only [hlkN, readPlace_scalar (sk := .int .u64) rfl hnomod hreadN, Option.map]
      · refine WP.of_det rfl ?_
        refine WP.eval_arrowPath_rval hlkC2 ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl
          (hs2.conseq (by dsimp only [P3, dN]; pcm_cancel :
            StackSlot prog.tags bidN dN.ty (.int .u64 diff) ∗
              (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗ P3) ⊢
            StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
              PointsTo prog.tags b (o + foTh) q8 ty3 v3 ∗
              (StackSlot prog.tags bidN u64T (.int .u64 diff) ∗
               PointsTo prog.tags b (o + foMax) q8 ty1 (.int .u64 bv1) ∗
               PointsTo prog.tags b (o + foOff) q8 ty2 (.int .u64 bv2))))
          hlim3 hspTh ?_
        intro hcan3
        cases v3 with
        | «int» k3 bv3 =>
          simp only [Canon] at hcan3; subst hcan3
          let cmp : BitVec 32 :=
            if cmpOrd .le ((BitVec.ofInt 64 (diff.toNat : Int)).toNat : Int)
                          ((BitVec.ofInt 64 (bv3.toNat : Int)).toNat : Int) then 1 else 0
          refine WP.of_exprPure (m' := m2) (mods' := [])
            (es' := .ret (.rval (.int .i32 cmp) (.int .i32)) []) rfl ?_
          refine WP.branch_int (fun _ => ?_) (fun _ => ?_)
          · refine WP.of_det rfl (WP.of_det rfl ?_)
            refine WP.of_exprPure (m' := m2) (mods' := [])
              (es' := .ret (.rval (ofIntCast .i32 0) (.int .i32)) []) rfl ?_
            have hsFree := PCMSt.free_stackSlot2 hs2
            refine WP.return_val_pcm (v := ofIntCast .i32 0) (cv := .int .u64 (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt))
              rfl rfl rfl rfl hsFree (fun hP => ?_)
            exact hk _ _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
          · refine WP.of_det rfl (WP.of_det rfl ?_)
            refine WP.of_exprPure (m' := m2) (mods' := [])
              (es' := .ret (.rval (.int .u64 diff) u64T.decay) []) ?_ ?_
            · unfold stepExprPure
              have hnomod : ModSet.conflicts [] bidN 0 (sizeofTy prog.tags u64T) = false := rfl
              simp only [hlkN, readPlace_scalar (sk := .int .u64) rfl hnomod hreadN, Option.map]
            · have hsFree := PCMSt.free_stackSlot2 hs2
              have hcv := castVal_self_of_canon (m := m2) (ty := u64T) (sk := .int .u64) (v := .int .u64 diff) rfl rfl
              refine WP.return_val_pcm (v := .int .u64 diff) (cv := .int .u64 diff) rfl rfl hcv rfl hsFree (fun hP => ?_)
              exact hk _ _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
        | _ => simp [Canon] at hcan3
    | _ => simp [Canon] at hcan2
  | _ => simp [Canon] at hcan1

private theorem cwndLeft2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foBif foCwnd : Nat}
    (hspBif : structPath? prog.tags (.structTy "ngtcp2_conn") ["cstat", "bytes_in_flight"] =
      some (foBif, cstatFieldTy "bytes_in_flight"))
    (hspCwnd : structPath? prog.tags (.structTy "ngtcp2_conn") ["cstat", "cwnd"] =
      some (foCwnd, cstatFieldTy "cwnd")) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_get_cwnd_left2"
      Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2
      (conn2FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2 foBif foCwnd
        (cstatFieldTy "bytes_in_flight") (cstatFieldTy "cwnd")) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v1, v2⟩
  obtain ⟨⟨rfl, hlim1, hlim2⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2
  let ty1 := cstatFieldTy "bytes_in_flight"
  let ty2 := cstatFieldTy "cwnd"
  refine with_ptr1_param (pName := "conn") (pTy := constConnPtrT) rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  have hsW' : PCMSt m1 (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsTo prog.tags b (o + foBif) q8 ty1 v1 ∗ PointsTo prog.tags b (o + foCwnd) q8 ty2 v2) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
          o + foBif < ptrDiffLimit ∧ o + foCwnd < ptrDiffLimit⌝ ∗
         PointsTo prog.tags b (o + foBif) q8 ty1 v1 ∗ PointsTo prog.tags b (o + foCwnd) q8 ty2 v2) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
        o + foBif < ptrDiffLimit ∧ o + foCwnd < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsTo prog.tags b (o + foBif) q8 ty1 v1 ∗ PointsTo prog.tags b (o + foCwnd) q8 ty2 v2))).elim_pure_left.2
  let callEnv := ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlkC : callEnv.lookup "conn" = some (bid, constConnPtrT) := by simp [callEnv, List.lookup]
  let d1 : VarDecl := VarDecl.mk "bytes_in_flight" u64T false
    (some (.expr (memberChain (.arrow (.var "conn") "cstat") ["bytes_in_flight"])))
  let d2 : VarDecl := VarDecl.mk "cwnd" u64T false
    (some (.expr (memberChain (.arrow (.var "conn") "cstat") ["cwnd"])))
  change WP prog cfg ext n (.running (.stmt (.block
    [.decl d1, .decl d2,
     .ifStmt (.binary .gt (.var "cwnd") (.var "bytes_in_flight"))
       (.block [.returnStmt (some (.binary .sub (.var "cwnd") (.var "bytes_in_flight")))]) none,
     .returnStmt (some (.lit 0 .i32 .none .dec none))]))
    callEnv [bid] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  refine WP.eval_arrowPath_rval hlkC ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl hsW' hlim1 hspBif ?_
  intro hcan1
  cases v1 with
  | «int» k1 bv1 =>
    simp only [Canon] at hcan1; subst hcan1
    refine WP.localDecl_init_pcm (sk := .int .u64) rfl
      (castVal_self_of_canon (ty := u64T.stripConst) (sk := .int .u64) (v := .int .u64 bv1) rfl rfl) hsW' ?_
    intro bid1 m2 hs2
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))
    have hlkC2 : ((d1.name, bid1, d1.ty) :: callEnv).lookup "conn" = some (bid, constConnPtrT) := by simp [d1, callEnv, List.lookup]
    refine WP.eval_arrowPath_rval hlkC2 ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .u64) rfl
      (hs2.conseq (by dsimp only [d1]; pcm_cancel :
        StackSlot prog.tags bid1 d1.ty (.int .u64 bv1) ∗
          (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
           PointsTo prog.tags b (o + foBif) q8 ty1 (.int .u64 bv1) ∗ PointsTo prog.tags b (o + foCwnd) q8 ty2 v2) ⊢
        StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foCwnd) q8 ty2 v2 ∗
          (StackSlot prog.tags bid1 u64T (.int .u64 bv1) ∗ PointsTo prog.tags b (o + foBif) q8 ty1 (.int .u64 bv1))))
      hlim2 hspCwnd ?_
    intro hcan2
    cases v2 with
    | «int» k2 bv2 =>
      simp only [Canon] at hcan2; subst hcan2
      refine WP.localDecl_init_pcm (sk := .int .u64) rfl
        (castVal_self_of_canon (ty := u64T.stripConst) (sk := .int .u64) (v := .int .u64 bv2) rfl rfl) hs2 ?_
      intro bid2 m3 hs3
      refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))
      have hlkCw : ((d2.name, bid2, d2.ty) :: (d1.name, bid1, d1.ty) :: callEnv).lookup "cwnd" = some (bid2, u64T) := by
        simp [d2, List.lookup]
      have hlkBif : ((d2.name, bid2, d2.ty) :: (d1.name, bid1, d1.ty) :: callEnv).lookup "bytes_in_flight" = some (bid1, u64T) := by
        simp [d2, d1, List.lookup]
      have hreadCw : Sem.readVal prog.tags m3 bid2 0 u64T = some (.int .u64 bv2) := PCMSt.read_stackSlot rfl hs3
      have hreadBif : Sem.readVal prog.tags m3 bid1 0 u64T = some (.int .u64 bv1) :=
        PCMSt.read_stackSlot rfl (hs3.conseq (by dsimp only [d1, d2]; pcm_cancel :
          StackSlot prog.tags bid2 d2.ty (.int .u64 bv2) ∗
            (StackSlot prog.tags bid1 d1.ty (.int .u64 bv1) ∗
             (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
              PointsTo prog.tags b (o + foBif) q8 ty1 (.int .u64 bv1) ∗
              PointsTo prog.tags b (o + foCwnd) q8 ty2 (.int .u64 bv2))) ⊢
          StackSlot prog.tags bid1 u64T (.int .u64 bv1) ∗
            (StackSlot prog.tags bid2 u64T (.int .u64 bv2) ∗
             StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
             PointsTo prog.tags b (o + foBif) q8 ty1 (.int .u64 bv1) ∗
             PointsTo prog.tags b (o + foCwnd) q8 ty2 (.int .u64 bv2))))
      refine WP.of_exprPure (m' := m3) (mods' := [])
        (es' := .ret (.rval (.int .u64 bv2) u64T.decay) [.binLhsF .gt (.var "bytes_in_flight")]) ?_ ?_
      · unfold stepExprPure
        have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags u64T) = false := rfl
        simp only [hlkCw, readPlace_scalar (sk := .int .u64) rfl hnomod hreadCw, Option.map]
      · refine WP.of_det rfl ?_
        refine WP.of_exprPure (m' := m3) (mods' := [])
          (es' := .ret (.rval (.int .u64 bv1) u64T.decay) [.binRhsF .gt (.int .u64 bv2) u64T.decay]) ?_ ?_
        · unfold stepExprPure
          have hnomod : ModSet.conflicts [] bid1 0 (sizeofTy prog.tags u64T) = false := rfl
          simp only [hlkBif, readPlace_scalar (sk := .int .u64) rfl hnomod hreadBif, Option.map]
        · let cmp : BitVec 32 :=
            if cmpOrd .gt ((BitVec.ofInt 64 (bv2.toNat : Int)).toNat : Int)
                          ((BitVec.ofInt 64 (bv1.toNat : Int)).toNat : Int) then 1 else 0
          refine WP.of_exprPure (m' := m3) (mods' := [])
            (es' := .ret (.rval (.int .i32 cmp) (.int .i32)) []) rfl ?_
          refine WP.branch_int (fun _ => ?_) (fun _ => ?_)
          · refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
            refine WP.of_exprPure (m' := m3) (mods' := [])
              (es' := .ret (.rval (.int .u64 bv2) u64T.decay) [.binLhsF .sub (.var "bytes_in_flight")]) ?_ ?_
            · unfold stepExprPure
              have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags u64T) = false := rfl
              simp only [hlkCw, readPlace_scalar (sk := .int .u64) rfl hnomod hreadCw, Option.map]
            · refine WP.of_det rfl ?_
              refine WP.of_exprPure (m' := m3) (mods' := [])
                (es' := .ret (.rval (.int .u64 bv1) u64T.decay) [.binRhsF .sub (.int .u64 bv2) u64T.decay]) ?_ ?_
              · unfold stepExprPure
                have hnomod : ModSet.conflicts [] bid1 0 (sizeofTy prog.tags u64T) = false := rfl
                simp only [hlkBif, readPlace_scalar (sk := .int .u64) rfl hnomod hreadBif, Option.map]
              · let diff : BitVec 64 := BitVec.ofInt 64
                  (((BitVec.ofInt 64 (bv2.toNat : Int)).toNat : Int) - ((BitVec.ofInt 64 (bv1.toNat : Int)).toNat : Int))
                refine WP.of_exprPure (m' := m3) (mods' := [])
                  (es' := .ret (.rval (.int .u64 diff) (.int .u64)) []) rfl ?_
                have hsFree := PCMSt.free_stackSlot3 hs3
                have hcv := castVal_self_of_canon (m := m3) (ty := u64T) (sk := .int .u64) (v := .int .u64 diff) rfl rfl
                refine WP.return_val_pcm (v := .int .u64 diff) (cv := .int .u64 diff) rfl rfl hcv rfl hsFree (fun hP => ?_)
                exact hk _ _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
          · refine WP.of_det rfl (WP.of_det rfl ?_)
            refine WP.of_exprPure (m' := m3) (mods' := [])
              (es' := .ret (.rval (ofIntCast .i32 0) (.int .i32)) []) rfl ?_
            have hsFree := PCMSt.free_stackSlot3 hs3
            refine WP.return_val_pcm (v := ofIntCast .i32 0) (cv := .int .u64 (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt))
              rfl rfl rfl rfl hsFree (fun hP => ?_)
            exact hk _ _ os (hP.conseq (psep_pure_intro_left (RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
    | _ => simp [Canon] at hcan2
  | _ => simp [Canon] at hcan1

/-! ## 4. Generic `get_streams_{bidi,uni}_left2` Template (calls `ngtcp2_ord_stream_id`) -/

private theorem decay_unqual_u64 : ∀ {t : CTy}, t.unqual = .int .u64 → t.decay.unqual = .int .u64
  | .const_ t, h => decay_unqual_u64 (t := t) h
  | .typedef _ t, h => decay_unqual_u64 (t := t) h
  | .int .u64, _ => rfl
  | .void, h | .int .i8, h | .int .u8, h | .int .i16, h | .int .u16, h | .int .i32, h
  | .int .u32, h | .int .i64, h | .ptr _, h | .array _ _, h | .structTy _, h
  | .unionTy _, h | .anonStruct _, h | .anonUnion _, h | .enumTy _ _, h
  | .fnPtr _ _ _, h | .vaList, h | .bitField _ _ _, h | .bool, h | .flt _, h
  | .aligned _ _, h | .atomic _, h | .int128 _, h | .vector _ _, h => by cases h

private theorem connStreamsLeft_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {sub : String} {foNext foMax : Nat} {tyNext tyMax : CTy}
    (hparams : fn.params = [⟨"conn", constConnPtrT⟩])
    (hret : fn.retTy = u64T)
    (hskNext : scalarKind? tyNext = some (.int .i64))
    (hskMax : scalarKind? tyMax = some (.int .u64))
    (hbody : fn.body = .block
      [.decl (VarDecl.mk "n" u64T false (some (.expr (.call (.var "ngtcp2_ord_stream_id")
           [memberChain (.arrow (.var "conn") "tx") [sub, "next_stream_id"]])))),
       .returnStmt (some (.cond
         (.binary .gt (.var "n") (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]))
         (.lit 0 .i32 .none .dec none)
         (.binary .add (.binary .sub (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]) (.var "n"))
           (.lit 1 .i32 .none .dec none))))])
    (hspNext : structPath? prog.tags (.structTy "ngtcp2_conn") ["tx", sub, "next_stream_id"] = some (foNext, tyNext))
    (hspMax : structPath? prog.tags (.structTy "ngtcp2_conn") ["tx", sub, "max_streams"] = some (foMax, tyMax))
    (hgenv : (prog.fnStatics fn.name ++ prog.globalEnv).lookup "ngtcp2_ord_stream_id" = none)
    (henum : enumConst? prog.tags "ngtcp2_ord_stream_id" = none)
    (hproto : prog.fnProtos "ngtcp2_ord_stream_id" = some (ordStreamSpec.retTy, ordStreamSpec.paramTys, false))
    (hValid : PCMFnValid prog cfg ext n "ngtcp2_ord_stream_id" ordStreamSpec) :
    PCMBodyValid prog cfg ext n fn.name fn
      (conn2FieldSpec prog.tags fn foNext foMax tyNext tyMax) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v1, v2⟩
  obtain ⟨⟨rfl, hlim1, hlim2⟩, _⟩ := hsPre.elim_pure_left
  refine with_ptr1_param (pName := "conn") (pTy := constConnPtrT) hparams rfl rfl hsPre (fun bid m1 hsW => ?_)
  have hsW' : PCMSt m1 (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsTo prog.tags b (o + foNext) q8 tyNext v1 ∗ PointsTo prog.tags b (o + foMax) q8 tyMax v2) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
          o + foNext < ptrDiffLimit ∧ o + foMax < ptrDiffLimit⌝ ∗
         PointsTo prog.tags b (o + foNext) q8 tyNext v1 ∗ PointsTo prog.tags b (o + foMax) q8 tyMax v2) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
        o + foNext < ptrDiffLimit ∧ o + foMax < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsTo prog.tags b (o + foNext) q8 tyNext v1 ∗ PointsTo prog.tags b (o + foMax) q8 tyMax v2))).elim_pure_left.2
  let callEnv := ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)
  have hlkF : callEnv.lookup "ngtcp2_ord_stream_id" = none := by
    simp only [callEnv, List.lookup, show ("ngtcp2_ord_stream_id" == "conn") = false from rfl]; exact hgenv
  have hlkC : callEnv.lookup "conn" = some (bid, constConnPtrT) := by simp [callEnv, List.lookup]
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_)))
  refine WP.var_fnPtr hlkF henum hproto ?_
  refine WP.of_det rfl ?_
  refine WP.eval_arrowPath_rval hlkC ⟨_, rfl, rfl⟩ rfl rfl hskNext hsW' hlim1 hspNext ?_
  intro hcan1
  cases v1 with
  | «int» k1 bv1 =>
    simp only [Canon] at hcan1; subst hcan1
    have hco2 : coerceCallArgs m1 ordStreamSpec.paramTys false [(.int .i64 bv1, tyNext.decay)] = some [.int .i64 bv1] := by
      unfold coerceCallArgs ordStreamSpec
      simp [Conv.sourceTU_fn_ngtcp2_ord_stream_id, guard, List.mapM, List.mapM.loop,
        castVal_self_of_canon (ty := i64T) (sk := .int .i64) (v := .int .i64 bv1) rfl rfl]
    refine WP.call (S := ordStreamSpec) () rfl hValid rfl hco2 (hsW'.conseq (psep_emp_left _).mpr) trivial ?_
    intro rv m2 os2 hsPost _
    have ⟨hrc, hs2⟩ := hsPost.elim_pure_left
    obtain ⟨bvN, rfl⟩ := valHasCTy_of_retCanon (ty := u64T) (Or.inr rfl) hrc
    refine WP.localDecl_init_pcm (sk := .int .u64) rfl
      (castVal_self_of_canon (ty := u64T.stripConst) (sk := .int .u64) (v := .int .u64 bvN) rfl rfl) hs2 ?_
    intro bidN m3 hs3
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))))
    have hlkN : (("n", bidN, u64T) :: ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "n" =
        some (bidN, u64T) := by simp [List.lookup]
    have hlkC2 : (("n", bidN, u64T) :: ("conn", bid, constConnPtrT) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" =
        some (bid, constConnPtrT) := by simp [List.lookup]
    have hreadN : Sem.readVal prog.tags m3 bidN 0 u64T = some (.int .u64 bvN) := PCMSt.read_stackSlot rfl hs3
    refine WP.of_exprPure (m' := m3) (mods' := [])
      (es' := .ret (.rval (.int .u64 bvN) u64T.decay)
        [.binLhsF .gt (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]),
         .condF (.lit 0 .i32 .none .dec none)
           (.binary .add (.binary .sub (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]) (.var "n"))
             (.lit 1 .i32 .none .dec none))]) ?_ ?_
    · unfold stepExprPure
      have hnomod : ModSet.conflicts [] bidN 0 (sizeofTy prog.tags u64T) = false := rfl
      simp only [hlkN, readPlace_scalar (sk := .int .u64) rfl hnomod hreadN, Option.map]
    · refine WP.of_det rfl ?_
      refine WP.eval_arrowPath_rval hlkC2 ⟨_, rfl, rfl⟩ rfl rfl hskMax
        (hs3.conseq (by pcm_cancel :
          StackSlot prog.tags bidN u64T (.int .u64 bvN) ∗
            (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
             PointsTo prog.tags b (o + foNext) q8 tyNext (.int .i64 bv1) ∗
             PointsTo prog.tags b (o + foMax) q8 tyMax v2) ⊢
          StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
            PointsTo prog.tags b (o + foMax) q8 tyMax v2 ∗
            (StackSlot prog.tags bidN u64T (.int .u64 bvN) ∗
             PointsTo prog.tags b (o + foNext) q8 tyNext (.int .i64 bv1))))
        hlim2 hspMax ?_
      intro hcan2
      cases v2 with
      | «int» k2 bv2 =>
        simp only [Canon] at hcan2; subst hcan2
        have huMax : tyMax.decay.unqual = .int .u64 := by
          have h1 : scalarKind? tyMax = some (.int .u64) := hskMax
          unfold scalarKind? at h1
          cases hu : tyMax.unqual with
          | «int» k =>
            rw [hu] at h1; simp only [Option.some.injEq, ScalarKind.int.injEq] at h1
            subst h1; exact decay_unqual_u64 hu
          | enumTy _ isU =>
            rw [hu] at h1; cases isU <;> simp at h1
          | _ => rw [hu] at h1; cases h1
        have hnpMax : tyMax.decay.isPtr = false := by unfold CTy.isPtr; rw [huMax]
        let cmp : BitVec 32 :=
          if cmpOrd .gt ((BitVec.ofInt 64 (bvN.toNat : Int)).toNat : Int)
                        ((BitVec.ofInt 64 (bv2.toNat : Int)).toNat : Int) then 1 else 0
        have hbinGt : applyBinary cfg prog.tags m3 .gt (.int .u64 bvN) u64T.decay (.int .u64 bv2) tyMax.decay =
            some (.int .i32 cmp, .int .i32) := by
          unfold applyBinary; simp only [hnpMax, huMax]; rfl
        refine WP.of_exprPure (m' := m3) (mods' := [])
          (es' := .ret (.rval (.int .i32 cmp) (.int .i32))
            [.condF (.lit 0 .i32 .none .dec none)
              (.binary .add (.binary .sub (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]) (.var "n"))
                (.lit 1 .i32 .none .dec none))]) (by unfold stepExprPure; simp [hbinGt]) ?_
        refine WP.cond_int (fun _ => ?_) (fun _ => ?_)
        · refine WP.of_exprPure (m' := m3) (mods' := [])
            (es' := .ret (.rval (ofIntCast .i32 0) (.int .i32)) []) rfl ?_
          have hsFree := PCMSt.free_stackSlot2 hs3
          refine WP.return_val_pcm (v := ofIntCast .i32 0) (cv := .int .u64 (BitVec.ofInt 64 (BitVec.ofInt 32 0).toInt))
            rfl (by rw [hret]; rfl) (by rw [hret]; rfl) rfl hsFree (fun hP => ?_)
          exact hk _ _ os2 (hP.conseq (psep_pure_intro_left (by rw [hret]; exact RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
        · refine WP.of_det rfl (WP.of_det rfl ?_)
          refine WP.eval_arrowPath_rval hlkC2 ⟨_, rfl, rfl⟩ rfl rfl hskMax
            (hs3.conseq (by pcm_cancel :
              StackSlot prog.tags bidN u64T (.int .u64 bvN) ∗
                (StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
                 PointsTo prog.tags b (o + foNext) q8 tyNext (.int .i64 bv1) ∗
                 PointsTo prog.tags b (o + foMax) q8 tyMax (.int .u64 bv2)) ⊢
              StackSlot prog.tags bid constConnPtrT (.ptr b (Int64.ofInt (o : Int))) ∗
                PointsTo prog.tags b (o + foMax) q8 tyMax (.int .u64 bv2) ∗
                (StackSlot prog.tags bidN u64T (.int .u64 bvN) ∗
                 PointsTo prog.tags b (o + foNext) q8 tyNext (.int .i64 bv1))))
            hlim2 hspMax ?_
          intro _
          refine WP.of_det rfl ?_
          refine WP.of_exprPure (m' := m3) (mods' := [])
            (es' := .ret (.rval (.int .u64 bvN) u64T.decay)
              [.binRhsF .sub (.int .u64 bv2) tyMax.decay, .binLhsF .add (.lit 1 .i32 .none .dec none)]) ?_ ?_
          · unfold stepExprPure
            have hnomod : ModSet.conflicts [] bidN 0 (sizeofTy prog.tags u64T) = false := rfl
            simp only [hlkN, readPlace_scalar (sk := .int .u64) rfl hnomod hreadN, Option.map]
          · let diff : BitVec 64 := BitVec.ofInt 64
              (((BitVec.ofInt 64 (bv2.toNat : Int)).toNat : Int) - ((BitVec.ofInt 64 (bvN.toNat : Int)).toNat : Int))
            have hbinSub : applyBinary cfg prog.tags m3 .sub (.int .u64 bv2) tyMax.decay (.int .u64 bvN) u64T.decay =
                some (.int .u64 diff, .int .u64) := by
              unfold applyBinary; simp only [hnpMax, huMax]; rfl
            refine WP.of_exprPure (m' := m3) (mods' := [])
              (es' := .ret (.rval (.int .u64 diff) (.int .u64)) [.binLhsF .add (.lit 1 .i32 .none .dec none)])
              (by unfold stepExprPure; simp [hbinSub]) ?_
            refine WP.of_det rfl ?_
            refine WP.of_exprPure (m' := m3) (mods' := [])
              (es' := .ret (.rval (ofIntCast .i32 1) (.int .i32)) [.binRhsF .add (.int .u64 diff) (.int .u64)]) rfl ?_
            let ans : BitVec 64 := BitVec.ofInt 64
              (((BitVec.ofInt 64 (diff.toNat : Int)).toNat : Int) + ((BitVec.ofInt 64 (BitVec.ofInt 32 1).toInt).toNat : Int))
            refine WP.of_exprPure (m' := m3) (mods' := [])
              (es' := .ret (.rval (.int .u64 ans) (.int .u64)) []) rfl ?_
            · have hsFree := PCMSt.free_stackSlot2 hs3
              have hcv := castVal_self_of_canon (m := m3) (ty := fn.retTy) (sk := .int .u64) (v := .int .u64 ans)
                (by rw [hret]; rfl) rfl
              refine WP.return_val_pcm (v := .int .u64 ans) (cv := .int .u64 ans) rfl (by rw [hret]; rfl) hcv rfl hsFree (fun hP => ?_)
              exact hk _ _ os2 (hP.conseq (psep_pure_intro_left (by rw [hret]; exact RetCanon.of_canon rfl rfl rfl) (Entails.refl _))) trivial
      | _ => simp [Canon] at hcan2
  | _ => simp [Canon] at hcan1

/-! ## 5. Master Dispatcher for All 14 `ngtcp2_conn.c` Multi-Field & Call-DAG Getters -/

theorem connDag_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit)
    (hc : c ∈ [
      Conn.ngtcp2_conn_get_handshake_completed_contract,
      Conn.ngtcp2_conn_get_handshake_completed2_contract,
      Conn.ngtcp2_conn_get_max_data_left_contract,
      Conn.ngtcp2_conn_get_max_data_left2_contract,
      Conn.ngtcp2_conn_get_max_data_left_write_thresh_contract,
      Conn.ngtcp2_conn_get_streams_bidi_left_contract,
      Conn.ngtcp2_conn_get_streams_bidi_left2_contract,
      Conn.ngtcp2_conn_get_streams_uni_left_contract,
      Conn.ngtcp2_conn_get_streams_uni_left2_contract,
      Conn.ngtcp2_conn_get_cwnd_left_contract,
      Conn.ngtcp2_conn_get_cwnd_left2_contract,
      Conn.ngtcp2_conn_is_local_stream_contract,
      Conn.ngtcp2_conn_is_local_stream2_contract,
      Conn.ngtcp2_is_bidi_stream_contract])
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨htags, hfns, hprotos, _, _, hstat⟩ := init_prog_fields hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have hfOrd : prog.fns "ngtcp2_ord_stream_id" = some Conv.sourceTU_fn_ngtcp2_ord_stream_id := by
    rw [hfns]; exact lookup_fns_of_prefix
      (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU])
      (tu := Conv.sourceTU) rfl
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> rfl) rfl
  have hpOrd : prog.fnProtos "ngtcp2_ord_stream_id" = some (ordStreamSpec.retTy, ordStreamSpec.paramTys, false) := by
    rw [hprotos]; exact lookup_protos_of_prefix
      (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU])
      (tu := Conv.sourceTU) rfl
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl <;> rfl) rfl
  have hValidOrd : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_ord_stream_id" ordStreamSpec :=
    fnValid_of_body hfOrd ⟨rfl, rfl, rfl⟩ (fun _ => ordStream_body)
  have hTermOrd : CalleeTerminates prog strict Libc.ExtStep "ngtcp2_ord_stream_id" :=
    calleeTerminates_connLeaf (fn := Conv.sourceTU_fn_ngtcp2_ord_stream_id) hfOrd (by decide)
  have extract2 : ∀ {p : Val} {p1 p2 : List String} {fo1 fo2 : Nat} {ty1 ty2 : CTy}
      (hv : StructValid prog.tags m p "ngtcp2_conn")
      (hsp1 : structPath? baseProg.tags (.structTy "ngtcp2_conn") p1 = some (fo1, ty1))
      (hsp2 : structPath? baseProg.tags (.structTy "ngtcp2_conn") p2 = some (fo2, ty2))
      (hs1 : (ty1.isIntLike || ty1.isPtr) = true) (hs2 : (ty2.isIntLike || ty2.isPtr) = true),
      ∃ (b : BlockId) (o : Nat) (v1 v2 : Val), p = .ptr b (Int64.ofInt (o : Int)) ∧ o + fo1 < ptrDiffLimit ∧ o + fo2 < ptrDiffLimit ∧
        PCMSt m ((PointsTo prog.tags b (o + fo1) q8 ty1 v1 ∗ PointsTo prog.tags b (o + fo2) q8 ty2 v2) ∗ pemp)
          (frameHalfPCM m (writes [])) := by
    intro p p1 p2 fo1 fo2 ty1 ty2 hv hsp1 hsp2 hs1 hs2
    obtain ⟨b, o, _, v1, h1, rfl, _, hlim1, _, hPT1, hLB1⟩ := structValid_field_pointsTo hv (htags ▸ hsp1) hs1
    obtain ⟨b', o', _, v2, h2, heq, _, hlim2, _, hPT2, hLB2⟩ := structValid_field_pointsTo hv (htags ▸ hsp2) hs2
    injection heq with hbEq hoEq; subst hbEq
    have hoEq' : o' = o := (nat_eq_of_int64_ofNat (by omega) (by omega) hoEq).symm
    subst o'
    obtain ⟨h12, hPT12, hLB12⟩ := liveBounded_sep (by decide) (by decide) ⟨h1, hPT1, hLB1⟩ ⟨h2, hPT2, hLB2⟩
    exact ⟨b, o, v1, v2, rfl, hlim1, hlim2,
      (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT12 hLB12).conseq (psep_emp_right _).mpr⟩
  have extract3 : ∀ {p : Val} {p1 p2 p3 : List String} {fo1 fo2 fo3 : Nat} {ty1 ty2 ty3 : CTy}
      (hv : StructValid prog.tags m p "ngtcp2_conn")
      (hsp1 : structPath? baseProg.tags (.structTy "ngtcp2_conn") p1 = some (fo1, ty1))
      (hsp2 : structPath? baseProg.tags (.structTy "ngtcp2_conn") p2 = some (fo2, ty2))
      (hsp3 : structPath? baseProg.tags (.structTy "ngtcp2_conn") p3 = some (fo3, ty3))
      (hs1 : (ty1.isIntLike || ty1.isPtr) = true) (hs2 : (ty2.isIntLike || ty2.isPtr) = true)
      (hs3 : (ty3.isIntLike || ty3.isPtr) = true),
      ∃ (b : BlockId) (o : Nat) (v1 v2 v3 : Val), p = .ptr b (Int64.ofInt (o : Int)) ∧
        o + fo1 < ptrDiffLimit ∧ o + fo2 < ptrDiffLimit ∧ o + fo3 < ptrDiffLimit ∧
        PCMSt m ((PointsTo prog.tags b (o + fo1) q8 ty1 v1 ∗ PointsTo prog.tags b (o + fo2) q8 ty2 v2 ∗
                  PointsTo prog.tags b (o + fo3) q8 ty3 v3) ∗ pemp)
          (frameHalfPCM m (writes [])) := by
    intro p p1 p2 p3 fo1 fo2 fo3 ty1 ty2 ty3 hv hsp1 hsp2 hsp3 hs1 hs2 hs3
    obtain ⟨b, o, _, v1, h1, rfl, _, hlim1, _, hPT1, hLB1⟩ := structValid_field_pointsTo hv (htags ▸ hsp1) hs1
    obtain ⟨b2, o2, _, v2, h2, heq2, _, hlim2, _, hPT2, hLB2⟩ := structValid_field_pointsTo hv (htags ▸ hsp2) hs2
    obtain ⟨b3, o3, _, v3, h3, heq3, _, hlim3, _, hPT3, hLB3⟩ := structValid_field_pointsTo hv (htags ▸ hsp3) hs3
    injection heq2 with hb2 ho2; subst hb2
    injection heq3 with hb3 ho3; subst hb3
    have ho2' : o2 = o := (nat_eq_of_int64_ofNat (by omega) (by omega) ho2).symm
    have ho3' : o3 = o := (nat_eq_of_int64_ofNat (by omega) (by omega) ho3).symm
    subst o2; subst o3
    obtain ⟨h23, hPT23, hLB23⟩ := liveBounded_sep (by decide) (by decide) ⟨h2, hPT2, hLB2⟩ ⟨h3, hPT3, hLB3⟩
    obtain ⟨h123, hPT123, hLB123⟩ := liveBounded_sep (by decide) (by decide) ⟨h1, hPT1, hLB1⟩ ⟨h23, hPT23, hLB23⟩
    exact ⟨b, o, v1, v2, v3, rfl, hlim1, hlim2, hlim3,
      (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT123 hLB123).conseq (psep_emp_right _).mpr⟩
  have mkHs2 : ∃ foF foRx foTx,
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["flags"] = some (foF, connFieldTy "flags") ∧
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "rx", "ckm"] = some (foRx, rxCkmTy) ∧
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "tx", "ckm"] = some (foTx, txCkmTy) := by
    obtain ⟨foF, hF⟩ := sp_flags; obtain ⟨foRx, hRx⟩ := sp_pktns_crypto_rx_ckm; obtain ⟨foTx, hTx⟩ := sp_pktns_crypto_tx_ckm
    exact ⟨foF, foRx, foTx, hF, hRx, hTx⟩
  have runStreams2 : ∀ {fn : FnDef} {sub : String} {foNext foMax : Nat} {tyNext tyMax : CTy},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy = u64T →
      fn.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false) →
      fn.params = [⟨"conn", constConnPtrT⟩] →
      scalarKind? tyNext = some (.int .i64) → scalarKind? tyMax = some (.int .u64) →
      (tyNext.isIntLike || tyNext.isPtr) = true → (tyMax.isIntLike || tyMax.isPtr) = true →
      fn.body = .block
        [.decl (VarDecl.mk "n" u64T false (some (.expr (.call (.var "ngtcp2_ord_stream_id")
             [memberChain (.arrow (.var "conn") "tx") [sub, "next_stream_id"]])))),
         .returnStmt (some (.cond
           (.binary .gt (.var "n") (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]))
           (.lit 0 .i32 .none .dec none)
           (.binary .add (.binary .sub (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]) (.var "n"))
             (.lit 1 .i32 .none .dec none))))] →
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", sub, "next_stream_id"] = some (foNext, tyNext) →
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", sub, "max_streams"] = some (foMax, tyMax) →
      (∃ p, args = [p] ∧ StructValid prog.tags m p "ngtcp2_conn") →
      (∀ p rv m', PCMRetCanon fn.retTy rv → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) →
      SafetyOblig prog env m0 os0 c m os args := by
    intro fn sub foNext foMax tyNext tyMax hnm hnvC hrt hru hvar hf hp hpar hskN hskM hsN hsM hbd hspN hspM hpre' hpst
    obtain ⟨p, rfl, hv⟩ := hpre'
    obtain ⟨b, o, v1, v2, rfl, hlim1, hlim2, hs2⟩ := extract2 hv hspN hspM hsN hsM
    let S := conn2FieldSpec prog.tags fn foNext foMax tyNext tyMax
    have hco : coerceCallArgs m S.paramTys false ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      simpa [S, conn2FieldSpec, hpar] using coerceCallArgs_ptr1 (t := constConnPtrT) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hlf : stmtOk (· == "ngtcp2_ord_stream_id") fn.body = true := by
      rw [hbd]; simp only [stmtOk, stmtsOk, declOk, exprOk, exprsOk, memberChain, beq_self_eq_true, Bool.and_true]; rfl
    have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name S :=
      fnValid_of_body hf ⟨rfl, hvar.symm, rfl⟩ (fun n => connStreamsLeft_body hpar hru hskN hskM hbd
        (htags ▸ hspN) (htags ▸ hspM)
        (by rw [hstat fn.name, List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpOrd (hValidOrd n))
    have hsInit : PCMSt m (S.pre (b, o, v1, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs2.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2⟩ (Entails.refl _)))
    refine run_dag_nonvoid_empty (· == "ngtcp2_ord_stream_id") kept hnm hnvC hrt (by rw [hru]; rfl) (Or.inl (by rw [hru]; rfl))
      hf hp rfl rfl hco hlf (by rw [hpar]; intro q hq; simp at hq; subst hq; rfl) (hstat fn.name)
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact init_globalEnv_lookup_none hi (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg, htags]; exact enumConst?_baseProg_none (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact @hTermOrd)
      hValid hsInit trivial ?_
    intro rv m' _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => hpst _ rv m' hrc⟩
  have runStreamsFwd : ∀ {fn fn2 : FnDef} {sub : String} {foNext foMax : Nat} {tyNext tyMax : CTy},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy = u64T →
      fn2.retTy = u64T → fn.variadic = false → fn2.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, [connPtrT], false) →
      fn.params = [⟨"conn", connPtrT⟩] →
      fn.body = .block [.returnStmt (some (.call (.var fn2.name) [.var "conn"]))] →
      fn2.name ≠ "conn" →
      (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
        "server_default_available_versions"] : List String).all (· != fn2.name) = true →
      allEnumNames.all (· != fn2.name) = true →
      prog.fns fn2.name = some fn2 →
      prog.fnProtos fn2.name = some (fn2.retTy, [constConnPtrT], false) →
      fn2.params = [⟨"conn", constConnPtrT⟩] →
      scalarKind? tyNext = some (.int .i64) → scalarKind? tyMax = some (.int .u64) →
      (tyNext.isIntLike || tyNext.isPtr) = true → (tyMax.isIntLike || tyMax.isPtr) = true →
      fn2.body = .block
        [.decl (VarDecl.mk "n" u64T false (some (.expr (.call (.var "ngtcp2_ord_stream_id")
             [memberChain (.arrow (.var "conn") "tx") [sub, "next_stream_id"]])))),
         .returnStmt (some (.cond
           (.binary .gt (.var "n") (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]))
           (.lit 0 .i32 .none .dec none)
           (.binary .add (.binary .sub (memberChain (.arrow (.var "conn") "tx") [sub, "max_streams"]) (.var "n"))
             (.lit 1 .i32 .none .dec none))))] →
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", sub, "next_stream_id"] = some (foNext, tyNext) →
      structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", sub, "max_streams"] = some (foMax, tyMax) →
      (∃ p, args = [p] ∧ StructValid prog.tags m p "ngtcp2_conn") →
      (∀ p rv m', PCMRetCanon fn.retTy rv → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) →
      SafetyOblig prog env m0 os0 c m os args := by
    intro fn fn2 sub foNext foMax tyNext tyMax hnm hnvC hrt hru hru2 hvar1 hvar2 hf1 hp1 hpar1 hbd1 hne1 hng1 hne1e
      hf2 hp2 hpar2 hskN hskM hsN hsM hbd2 hspN hspM hpre' hpst
    obtain ⟨p, rfl, hv⟩ := hpre'
    obtain ⟨b, o, v1, v2, rfl, hlim1, hlim2, hs2⟩ := extract2 hv hspN hspM hsN hsM
    let S2 := conn2FieldSpec prog.tags fn2 foNext foMax tyNext tyMax
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n fn2.name S2 :=
      fnValid_of_body hf2 ⟨rfl, hvar2.symm, rfl⟩ (fun n => connStreamsLeft_body hpar2 hru2 hskN hskM hbd2
        (htags ▸ hspN) (htags ▸ hspM)
        (by rw [hstat fn2.name, List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpOrd (hValidOrd n))
    have hlf2 : stmtOk (· == "ngtcp2_ord_stream_id") fn2.body = true := by
      rw [hbd2]; simp only [stmtOk, stmtsOk, declOk, exprOk, exprsOk, memberChain, beq_self_eq_true, Bool.and_true]; rfl
    have hTerm2 : CalleeTerminates prog strict Libc.ExtStep fn2.name :=
      calleeTerminates_dag1 hf2 hlf2 (by rw [hpar2]; intro q hq; simp at hq; subst hq; rfl)
        (hstat fn2.name) (init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hTermOrd
    have hsInit : PCMSt m (S2.pre (b, o, v1, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs2.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2⟩ (Entails.refl _)))
    refine run_connFwd1 (S2 := S2) (p2Ty := constConnPtrT) (g := (b, o, v1, v2)) (R := pemp)
      hi kept hnm hnvC hrt (by rw [hru]; rfl) (Or.inl (by rw [hru]; rfl)) hvar1 hf1 hp1 hpar1 rfl hbd1
      hne1 hng1 hne1e (by simpa [S2, conn2FieldSpec, hpar2] using hp2) rfl
      (by simp [S2, conn2FieldSpec, hpar2]) rfl
      (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact (by rw [hru, ← hru2]; exact hrc))
      hValid2 hTerm2 ⟨b, _, rfl⟩ hsInit trivial ?_
    intro rv m' _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨by rw [hru, ← hru2]; exact hrc, fun _ => hpst _ rv m' (by rw [hru, ← hru2]; exact hrc)⟩
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. `ngtcp2_conn_get_handshake_completed`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foF, foRx, foTx, hspF, hspRx, hspTx⟩ := mkHs2
    obtain ⟨b, o, vF, vRx, vTx, rfl, hlimF, hlimRx, hlimTx, hs3⟩ := extract3 hpre hspF hspRx hspTx rfl rfl rfl
    let SInner := connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx
    let S2 := connTlsHsSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2 foF foRx foTx
    have hfIn : prog.fns "conn_is_tls_handshake_completed" = some Conn.sourceTU_fn_conn_is_tls_handshake_completed := hfns ▸ lookup_conn_fn (by decide) rfl
    have hpIn : prog.fnProtos "conn_is_tls_handshake_completed" = some (SInner.retTy, SInner.paramTys, false) :=
      hprotos ▸ lookup_conn_proto (by decide) rfl
    have hValidIn := fnValid_of_body (cfg := strict) (ext := noExt) hfIn ⟨rfl, rfl, rfl⟩ (fun _ => connTlsHs_body (htags ▸ hspF) (htags ▸ hspRx) (htags ▸ hspTx))
    have hTermIn : CalleeTerminates prog strict Libc.ExtStep "conn_is_tls_handshake_completed" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_conn_is_tls_handshake_completed) hfIn (by decide)
    have hf2 : prog.fns "ngtcp2_conn_get_handshake_completed2" = some Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2 := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_conn_get_handshake_completed2" S2 :=
      fnValid_of_body hf2 ⟨rfl, rfl, rfl⟩ (fun n => getHsCompleted2_body (htags ▸ hspF)
        (by rw [hstat "ngtcp2_conn_get_handshake_completed2", List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpIn (hValidIn n))
    have hTerm2 : CalleeTerminates prog strict Libc.ExtStep "ngtcp2_conn_get_handshake_completed2" :=
      calleeTerminates_dag1 (fn := Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2) hf2 (by decide)
        (by intro q hq; simp [Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2] at hq; subst hq; rfl)
        (hstat "ngtcp2_conn_get_handshake_completed2") (init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hTermIn
    have hsInit : PCMSt m (S2.pre (b, o, vF, vRx, vTx) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs3.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlimF, hlimRx, hlimTx⟩ (Entails.refl _)))
    refine run_connFwd1 (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2)
      (S2 := S2) (p2Ty := constConnPtrT) (g := (b, o, vF, vRx, vTx)) (R := pemp)
      hi kept rfl (by decide) rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact hrc)
      hValid2 hTerm2 ⟨b, _, rfl⟩ hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 2. `ngtcp2_conn_get_handshake_completed2`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foF, foRx, foTx, hspF, hspRx, hspTx⟩ := mkHs2
    obtain ⟨b, o, vF, vRx, vTx, rfl, hlimF, hlimRx, hlimTx, hs3⟩ := extract3 hpre hspF hspRx hspTx rfl rfl rfl
    let SInner := connTlsHsSpec prog.tags Conn.sourceTU_fn_conn_is_tls_handshake_completed foF foRx foTx
    let S2 := connTlsHsSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2 foF foRx foTx
    have hfIn : prog.fns "conn_is_tls_handshake_completed" = some Conn.sourceTU_fn_conn_is_tls_handshake_completed := hfns ▸ lookup_conn_fn (by decide) rfl
    have hpIn : prog.fnProtos "conn_is_tls_handshake_completed" = some (SInner.retTy, SInner.paramTys, false) :=
      hprotos ▸ lookup_conn_proto (by decide) rfl
    have hValidIn := fnValid_of_body (cfg := strict) (ext := noExt) hfIn ⟨rfl, rfl, rfl⟩ (fun _ => connTlsHs_body (htags ▸ hspF) (htags ▸ hspRx) (htags ▸ hspTx))
    have hTermIn : CalleeTerminates prog strict Libc.ExtStep "conn_is_tls_handshake_completed" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_conn_is_tls_handshake_completed) hfIn (by decide)
    have hf2 : prog.fns "ngtcp2_conn_get_handshake_completed2" = some Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2 := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_conn_get_handshake_completed2" S2 :=
      fnValid_of_body hf2 ⟨rfl, rfl, rfl⟩ (fun n => getHsCompleted2_body (htags ▸ hspF)
        (by rw [hstat "ngtcp2_conn_get_handshake_completed2", List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpIn (hValidIn n))
    have hco : coerceCallArgs m S2.paramTys false ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      change coerceCallArgs m [constConnPtrT] false [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))]
      exact coerceCallArgs_ptr1 (t := constConnPtrT) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hsInit : PCMSt m (S2.pre (b, o, vF, vRx, vTx) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs3.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlimF, hlimRx, hlimTx⟩ (Entails.refl _)))
    refine run_dag_nonvoid_empty (· == "conn_is_tls_handshake_completed") kept rfl (by decide) rfl rfl (Or.inl rfl)
      hf2 (hprotos ▸ lookup_conn_proto (by decide) rfl) rfl rfl hco (by decide)
      (by intro q hq; simp [Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2] at hq; subst hq; rfl)
      (hstat "ngtcp2_conn_get_handshake_completed2")
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact init_globalEnv_lookup_none hi (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg, htags]; exact enumConst?_baseProg_none (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact @hTermIn)
      hValid2 hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 3. `ngtcp2_conn_get_max_data_left`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foMax, hspMax⟩ := sp_tx_max_offset; obtain ⟨foOff, hspOff⟩ := sp_tx_offset
    obtain ⟨b, o, v1, v2, rfl, hlim1, hlim2, hs2⟩ := extract2 hpre hspMax hspOff rfl rfl
    let S2 := conn2FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2 foMax foOff
      (anonFieldTy (connFieldTy "tx") "max_offset") (anonFieldTy (connFieldTy "tx") "offset")
    have hf2 : prog.fns "ngtcp2_conn_get_max_data_left2" = some Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2 := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid2 := fnValid_of_body (cfg := strict) (ext := noExt) hf2 ⟨rfl, rfl, rfl⟩ (fun _ => maxDataLeft2_body (htags ▸ hspMax) (htags ▸ hspOff))
    have hTerm2 : CalleeTerminates prog strict Libc.ExtStep "ngtcp2_conn_get_max_data_left2" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2) hf2 (by decide)
    have hsInit : PCMSt m (S2.pre (b, o, v1, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs2.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2⟩ (Entails.refl _)))
    refine run_connFwd1 (S2 := S2) (p2Ty := constConnPtrT) (g := (b, o, v1, v2)) (R := pemp)
      hi kept rfl (by decide) rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact hrc)
      hValid2 hTerm2 ⟨b, _, rfl⟩ hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 4. `ngtcp2_conn_get_max_data_left2`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foMax, hspMax⟩ := sp_tx_max_offset; obtain ⟨foOff, hspOff⟩ := sp_tx_offset
    obtain ⟨b, o, v1, v2, rfl, hlim1, hlim2, hs2⟩ := extract2 hpre hspMax hspOff rfl rfl
    let S := conn2FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2 foMax foOff
      (anonFieldTy (connFieldTy "tx") "max_offset") (anonFieldTy (connFieldTy "tx") "offset")
    have hco : coerceCallArgs m S.paramTys false ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      change coerceCallArgs m [constConnPtrT] false [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))]
      exact coerceCallArgs_ptr1 (t := constConnPtrT) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hValid := fnValid_of_body (cfg := strict) (ext := noExt) (hfns ▸ lookup_conn_fn (fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2) (by decide) rfl)
      ⟨rfl, rfl, rfl⟩ (fun _ => maxDataLeft2_body (htags ▸ hspMax) (htags ▸ hspOff))
    have hsInit : PCMSt m (S.pre (b, o, v1, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs2.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2⟩ (Entails.refl _)))
    refine run_leaf_nonvoid_empty kept rfl (by decide) rfl rfl (Or.inl rfl)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl hco (by decide) hValid hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 5. `ngtcp2_conn_get_max_data_left_write_thresh`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foMax, hspMax⟩ := sp_tx_max_offset; obtain ⟨foOff, hspOff⟩ := sp_tx_offset
    obtain ⟨foTh, hspTh⟩ := sp_local_settings_write_thresh
    obtain ⟨b, o, v1, v2, v3, rfl, hlim1, hlim2, hlim3, hs3⟩ := extract3 hpre hspMax hspOff hspTh rfl rfl rfl
    let S := conn3FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left_write_thresh foMax foOff foTh
      (anonFieldTy (connFieldTy "tx") "max_offset")
      (anonFieldTy (connFieldTy "tx") "offset")
      (settingsFieldTy "write_stream_data_thresh")
    have hco : coerceCallArgs m S.paramTys false ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      change coerceCallArgs m [constConnPtrT] false [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))]
      exact coerceCallArgs_ptr1 (t := constConnPtrT) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hValid := fnValid_of_body (cfg := strict) (ext := noExt) (hfns ▸ lookup_conn_fn (fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left_write_thresh) (by decide) rfl)
      ⟨rfl, rfl, rfl⟩ (fun _ => maxDataWriteThresh_body (htags ▸ hspMax) (htags ▸ hspOff) (htags ▸ hspTh))
    have hsInit : PCMSt m (S.pre (b, o, v1, v2, v3) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs3.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2, hlim3⟩ (Entails.refl _)))
    refine run_leaf_nonvoid_empty kept rfl (by decide) rfl rfl (Or.inl rfl)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl hco (by decide) hValid hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 6. `ngtcp2_conn_get_streams_bidi_left`
    obtain ⟨foN, hspN⟩ := structPath_tx_bidi_next; obtain ⟨foM, hspM⟩ := structPath_tx_bidi_max
    exact runStreamsFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_streams_bidi_left)
      (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_streams_bidi_left2) (sub := "bidi")
      rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl rfl rfl rfl hspN hspM
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim)
      (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- 7. `ngtcp2_conn_get_streams_bidi_left2`
    obtain ⟨foN, hspN⟩ := structPath_tx_bidi_next; obtain ⟨foM, hspM⟩ := structPath_tx_bidi_max
    exact runStreams2 (fn := Conn.sourceTU_fn_ngtcp2_conn_get_streams_bidi_left2) (sub := "bidi")
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl rfl rfl rfl hspN hspM
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim)
      (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- 8. `ngtcp2_conn_get_streams_uni_left`
    obtain ⟨foN, hspN⟩ := structPath_tx_uni_next; obtain ⟨foM, hspM⟩ := structPath_tx_uni_max
    exact runStreamsFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_streams_uni_left)
      (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_streams_uni_left2) (sub := "uni")
      rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl rfl rfl rfl hspN hspM
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim)
      (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- 9. `ngtcp2_conn_get_streams_uni_left2`
    obtain ⟨foN, hspN⟩ := structPath_tx_uni_next; obtain ⟨foM, hspM⟩ := structPath_tx_uni_max
    exact runStreams2 (fn := Conn.sourceTU_fn_ngtcp2_conn_get_streams_uni_left2) (sub := "uni")
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl rfl rfl rfl hspN hspM
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim)
      (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- 10. `ngtcp2_conn_get_cwnd_left`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foBif, hspBif⟩ := sp_cstat_bif; obtain ⟨foCwnd, hspCwnd⟩ := sp_cstat_cwnd
    obtain ⟨b, o, v1, v2, rfl, hlim1, hlim2, hs2⟩ := extract2 hpre hspBif hspCwnd rfl rfl
    let S2 := conn2FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2 foBif foCwnd
      (cstatFieldTy "bytes_in_flight") (cstatFieldTy "cwnd")
    have hf2 : prog.fns "ngtcp2_conn_get_cwnd_left2" = some Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2 := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid2 := fnValid_of_body (cfg := strict) (ext := noExt) hf2 ⟨rfl, rfl, rfl⟩ (fun _ => cwndLeft2_body (htags ▸ hspBif) (htags ▸ hspCwnd))
    have hTerm2 : CalleeTerminates prog strict Libc.ExtStep "ngtcp2_conn_get_cwnd_left2" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2) hf2 (by decide)
    have hsInit : PCMSt m (S2.pre (b, o, v1, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs2.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2⟩ (Entails.refl _)))
    refine run_connFwd1 (S2 := S2) (p2Ty := constConnPtrT) (g := (b, o, v1, v2)) (R := pemp)
      hi kept rfl (by decide) rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact hrc)
      hValid2 hTerm2 ⟨b, _, rfl⟩ hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 11. `ngtcp2_conn_get_cwnd_left2`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    obtain ⟨foBif, hspBif⟩ := sp_cstat_bif; obtain ⟨foCwnd, hspCwnd⟩ := sp_cstat_cwnd
    obtain ⟨b, o, v1, v2, rfl, hlim1, hlim2, hs2⟩ := extract2 hpre hspBif hspCwnd rfl rfl
    let S := conn2FieldSpec prog.tags Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2 foBif foCwnd
      (cstatFieldTy "bytes_in_flight") (cstatFieldTy "cwnd")
    have hco : coerceCallArgs m S.paramTys false ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      change coerceCallArgs m [constConnPtrT] false [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))]
      exact coerceCallArgs_ptr1 (t := constConnPtrT) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hValid := fnValid_of_body (cfg := strict) (ext := noExt) (hfns ▸ lookup_conn_fn (fn := Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2) (by decide) rfl)
      ⟨rfl, rfl, rfl⟩ (fun _ => cwndLeft2_body (htags ▸ hspBif) (htags ▸ hspCwnd))
    have hsInit : PCMSt m (S.pre (b, o, v1, v2) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp) (frameHalfPCM m (writes [])) :=
      hs2.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim1, hlim2⟩ (Entails.refl _)))
    refine run_leaf_nonvoid_empty kept rfl (by decide) rfl rfl (Or.inl rfl)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl hco (by decide) hValid hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 12. `ngtcp2_conn_is_local_stream` -> `ngtcp2_conn_is_local_stream2` -> `conn_local_stream`
    have ⟨p, a2, hargs⟩ : ∃ p a2, args = [p, a2] := by
      rcases args with _ | ⟨p, _ | ⟨a2, _ | _⟩⟩ <;> simp [Conn.ngtcp2_conn_is_local_stream_contract,
        Conn.sourceTU_fn_ngtcp2_conn_is_local_stream] at hlen
      exact ⟨p, a2, rfl⟩
    subst hargs
    have hty2 : ValHasCTy i64T a2 := hty i64T a2 (by change (i64T, a2) ∈ [(connPtrT, p), (i64T, a2)]; simp)
    obtain ⟨bv2, rfl⟩ := hty2
    obtain ⟨foS, hspS⟩ := sp_server
    obtain ⟨b, o, _, vS, _, rfl, _, hlimS, _, hPT, hLB⟩ := structValid_field_pointsTo hpre (htags ▸ hspS) rfl
    have hty1 : ValHasCTy connPtrT (.ptr b (Int64.ofInt (o : Int))) := valHasCTy_ptr_of_isPtr rfl
    let SIn := connLocalSpec prog.tags foS
    let S2 := forwardPtrI64Spec Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2 SIn
    let S1 := forwardPtrI64Spec Conn.sourceTU_fn_ngtcp2_conn_is_local_stream S2
    have hfIn : prog.fns "conn_local_stream" = some Conn.sourceTU_fn_conn_local_stream := hfns ▸ lookup_conn_fn (by decide) rfl
    have hpIn : prog.fnProtos "conn_local_stream" = some (SIn.retTy, SIn.paramTys, false) :=
      hprotos ▸ lookup_conn_proto (by decide) rfl
    have hValidIn := fnValid_of_body (cfg := strict) (ext := noExt) hfIn ⟨rfl, rfl, rfl⟩ (fun _ => connLocal_body (htags ▸ hspS))
    have hTermIn : CalleeTerminates prog strict Libc.ExtStep "conn_local_stream" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_conn_local_stream) hfIn (by decide)
    have hpreExt : ∀ g args' m' F', PCMSt m' (SIn.pre g args') F' →
        ∃ (b' : BlockId) (o' : Nat) (a2' : Val), args' = [.ptr b' (Int64.ofInt (o' : Int)), a2'] ∧ o' < ptrDiffLimit ∧
          Canon (.int .i64) a2' ∧ PCMSt m' (SIn.pre g [.ptr b' (Int64.ofInt (o' : Int)), a2']) F' := by
      intro g args' m' F' hs
      rcases g with ⟨b', o', a2', vS'⟩
      obtain ⟨⟨rfl, hlim', hcan'⟩, hsP⟩ := hs.elim_pure_left
      exact ⟨b', o', a2', rfl, by omega, hcan', hsP.conseq (psep_pure_intro_left ⟨rfl, hlim', hcan'⟩ (Entails.refl _))⟩
    have hf2 : prog.fns "ngtcp2_conn_is_local_stream2" = some Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2 := hfns ▸ lookup_conn_fn (by decide) rfl
    have hp2 : prog.fnProtos "ngtcp2_conn_is_local_stream2" = some (S2.retTy, S2.paramTys, false) :=
      hprotos ▸ lookup_conn_proto (by decide) rfl
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_conn_is_local_stream2" S2 :=
      fnValid_of_body hf2 ⟨rfl, rfl, rfl⟩ (fun n => forwardPtrI64_body rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ _ _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact hrc)
        (by decide) (by decide)
        (by rw [hstat _, List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpIn (hValidIn n) hpreExt)
    have hTerm2 : CalleeTerminates prog strict Libc.ExtStep "ngtcp2_conn_is_local_stream2" :=
      calleeTerminates_dag1 (fn := Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2) hf2 (by decide)
        (by intro q hq; simp [Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2] at hq; rcases hq with rfl | rfl <;> rfl)
        (hstat "ngtcp2_conn_is_local_stream2") (init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hTermIn
    have hf1 : prog.fns "ngtcp2_conn_is_local_stream" = some Conn.sourceTU_fn_ngtcp2_conn_is_local_stream := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid1 : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_conn_is_local_stream" S1 :=
      fnValid_of_body hf1 ⟨rfl, rfl, rfl⟩ (fun n => forwardPtrI64_body rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ _ _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact hrc)
        (by decide) (by decide)
        (by rw [hstat _, List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hp2 (hValid2 n) hpreExt)
    have hco : coerceCallArgs m S1.paramTys false ([.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2] := by
      change coerceCallArgs m [connPtrT, i64T] false
        [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .i64 bv2, .void)] =
        some [.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2]
      exact coerceCallArgs_ptr_scalar (t1 := connPtrT) (t2 := i64T) rfl (Or.inl rfl) hty1 ⟨bv2, rfl⟩
    have hsInit : PCMSt m (S1.pre (b, o, .int .i64 bv2, vS) [.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      ((liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT hLB).conseq (psep_emp_right _).mpr).conseq
        (psep_mono_left (psep_pure_intro_left ⟨rfl, hlimS, rfl⟩ (Entails.refl _)))
    refine run_dag_nonvoid_empty (· == "ngtcp2_conn_is_local_stream2") kept rfl (by decide) rfl rfl (Or.inl rfl)
      hf1 (hprotos ▸ lookup_conn_proto (by decide) rfl) rfl rfl hco (by decide)
      (by intro q hq; simp [Conn.sourceTU_fn_ngtcp2_conn_is_local_stream] at hq; rcases hq with rfl | rfl <;> rfl)
      (hstat "ngtcp2_conn_is_local_stream")
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact init_globalEnv_lookup_none hi (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg, htags]; exact enumConst?_baseProg_none (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact @hTerm2)
      hValid1 hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 13. `ngtcp2_conn_is_local_stream2` -> `conn_local_stream`
    have ⟨p, a2, hargs⟩ : ∃ p a2, args = [p, a2] := by
      rcases args with _ | ⟨p, _ | ⟨a2, _ | _⟩⟩ <;> simp [Conn.ngtcp2_conn_is_local_stream2_contract,
        Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2] at hlen
      exact ⟨p, a2, rfl⟩
    subst hargs
    have hty2 : ValHasCTy i64T a2 := hty i64T a2 (by change (i64T, a2) ∈ [(constConnPtrT, p), (i64T, a2)]; simp)
    obtain ⟨bv2, rfl⟩ := hty2
    obtain ⟨foS, hspS⟩ := sp_server
    obtain ⟨b, o, _, vS, _, rfl, _, hlimS, _, hPT, hLB⟩ := structValid_field_pointsTo hpre (htags ▸ hspS) rfl
    have hty1 : ValHasCTy constConnPtrT (.ptr b (Int64.ofInt (o : Int))) := valHasCTy_ptr_of_isPtr rfl
    let SIn := connLocalSpec prog.tags foS
    let S2 := forwardPtrI64Spec Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2 SIn
    have hfIn : prog.fns "conn_local_stream" = some Conn.sourceTU_fn_conn_local_stream := hfns ▸ lookup_conn_fn (by decide) rfl
    have hpIn : prog.fnProtos "conn_local_stream" = some (SIn.retTy, SIn.paramTys, false) :=
      hprotos ▸ lookup_conn_proto (by decide) rfl
    have hValidIn := fnValid_of_body (cfg := strict) (ext := noExt) hfIn ⟨rfl, rfl, rfl⟩ (fun _ => connLocal_body (htags ▸ hspS))
    have hTermIn : CalleeTerminates prog strict Libc.ExtStep "conn_local_stream" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_conn_local_stream) hfIn (by decide)
    have hpreExt : ∀ g args' m' F', PCMSt m' (SIn.pre g args') F' →
        ∃ (b' : BlockId) (o' : Nat) (a2' : Val), args' = [.ptr b' (Int64.ofInt (o' : Int)), a2'] ∧ o' < ptrDiffLimit ∧
          Canon (.int .i64) a2' ∧ PCMSt m' (SIn.pre g [.ptr b' (Int64.ofInt (o' : Int)), a2']) F' := by
      intro g args' m' F' hs
      rcases g with ⟨b', o', a2', vS'⟩
      obtain ⟨⟨rfl, hlim', hcan'⟩, hsP⟩ := hs.elim_pure_left
      exact ⟨b', o', a2', rfl, by omega, hcan', hsP.conseq (psep_pure_intro_left ⟨rfl, hlim', hcan'⟩ (Entails.refl _))⟩
    have hf2 : prog.fns "ngtcp2_conn_is_local_stream2" = some Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2 := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_conn_is_local_stream2" S2 :=
      fnValid_of_body hf2 ⟨rfl, rfl, rfl⟩ (fun n => forwardPtrI64_body rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ _ _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact hrc)
        (by decide) (by decide)
        (by rw [hstat _, List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpIn (hValidIn n) hpreExt)
    have hco : coerceCallArgs m S2.paramTys false ([.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2] := by
      change coerceCallArgs m [constConnPtrT, i64T] false
        [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .i64 bv2, .void)] =
        some [.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2]
      exact coerceCallArgs_ptr_scalar (t1 := constConnPtrT) (t2 := i64T) rfl (Or.inl rfl) hty1 ⟨bv2, rfl⟩
    have hsInit : PCMSt m (S2.pre (b, o, .int .i64 bv2, vS) [.ptr b (Int64.ofInt (o : Int)), .int .i64 bv2] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      ((liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT hLB).conseq (psep_emp_right _).mpr).conseq
        (psep_mono_left (psep_pure_intro_left ⟨rfl, hlimS, rfl⟩ (Entails.refl _)))
    refine run_dag_nonvoid_empty (· == "conn_local_stream") kept rfl (by decide) rfl rfl (Or.inl rfl)
      hf2 (hprotos ▸ lookup_conn_proto (by decide) rfl) rfl rfl hco (by decide)
      (by intro q hq; simp [Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2] at hq; rcases hq with rfl | rfl <;> rfl)
      (hstat "ngtcp2_conn_is_local_stream2")
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact init_globalEnv_lookup_none hi (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg, htags]; exact enumConst?_baseProg_none (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact @hTermIn)
      hValid2 hsInit trivial ?_
    intro rv _ _ hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩
  · -- 14. `ngtcp2_is_bidi_stream` -> `bidi_stream`
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have htyA : ValHasCTy i64T a := hty i64T a (by change (i64T, a) ∈ [(i64T, a)]; simp)
    obtain ⟨bv, rfl⟩ := htyA
    have hfIn : prog.fns "bidi_stream" = some Conn.sourceTU_fn_bidi_stream := hfns ▸ lookup_conn_fn (by decide) rfl
    have hpIn : prog.fnProtos "bidi_stream" = some (bidiStreamSpec.retTy, bidiStreamSpec.paramTys, false) :=
      hprotos ▸ lookup_conn_proto (by decide) rfl
    have hValidIn := fnValid_of_body (cfg := strict) (ext := noExt) hfIn ⟨rfl, rfl, rfl⟩ (fun _ => bidiStream_body)
    have hTermIn : CalleeTerminates prog strict Libc.ExtStep "bidi_stream" :=
      calleeTerminates_connLeaf (fn := Conn.sourceTU_fn_bidi_stream) hfIn (by decide)
    let S := forward1Spec Conn.sourceTU_fn_ngtcp2_is_bidi_stream bidiStreamSpec
    have hf1 : prog.fns "ngtcp2_is_bidi_stream" = some Conn.sourceTU_fn_ngtcp2_is_bidi_stream := hfns ▸ lookup_conn_fn (by decide) rfl
    have hValid1 : ∀ n, PCMFnValid prog strict noExt n "ngtcp2_is_bidi_stream" S :=
      fnValid_of_body hf1 ⟨rfl, rfl, rfl⟩ (fun n => isBidiStream_body
        (by rw [hstat "ngtcp2_is_bidi_stream", List.nil_append]; exact init_globalEnv_lookup_none hi (by decide))
        (htags ▸ enumConst?_baseProg_none (by decide)) hpIn (hValidIn n))
    have hco : coerceCallArgs m S.paramTys false [(.int .i64 bv, .void)] = some [.int .i64 bv] := by
      change coerceCallArgs m [i64T] false [(.int .i64 bv, .void)] = some [.int .i64 bv]
      exact coerceCallArgs_of_typed (tys := [i64T]) (args := [.int .i64 bv])
        (by intro t ht; rw [List.mem_singleton] at ht; subst ht; exact Or.inl rfl) rfl
        (by intro ty v hv; simp at hv; obtain ⟨rfl, rfl⟩ := hv; exact ⟨bv, rfl⟩)
    have hsInit : PCMSt m (S.pre () [.int .i64 bv] ∗ pemp) (frameHalfPCM m (writes [])) :=
      (of_frameHalf_emp (m := m) (allowed := writes [])).conseq (psep_emp_right _).mpr
    refine run_dag_nonvoid_empty (· == "bidi_stream") kept rfl (by decide) rfl rfl (Or.inl rfl)
      hf1 (hprotos ▸ lookup_conn_proto (by decide) rfl) rfl rfl hco (by decide)
      (by intro q hq; simp [Conn.sourceTU_fn_ngtcp2_is_bidi_stream] at hq; subst hq; rfl)
      (hstat "ngtcp2_is_bidi_stream")
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact init_globalEnv_lookup_none hi (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg, htags]; exact enumConst?_baseProg_none (by decide))
      (fun g hg => by rw [beq_iff_eq.mp hg]; exact @hTermIn)
      hValid1 hsInit trivial ?_
    intro rv _ _ hsPost _
    have hrc : PCMRetCanon (.int .i32) rv := (hsPost.drop_right).elim_pure_only.1
    exact ⟨hrc, fun _ => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial⟩

end Ngtcp2.Proof
