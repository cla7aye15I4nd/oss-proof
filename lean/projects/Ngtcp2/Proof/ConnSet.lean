import Ngtcp2.Proof.ConnSimple

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM Ngtcp2.Spec
open Ngtcp2 Ngtcp2.Proof.PCM Ngtcp2.Proof.Leaf Ngtcp2.Proof.LoopFreeTerm

/-! # `ngtcp2_conn.c` Mutating Setter Proofs (7 functions)

1. `ngtcp2_conn_set_path_user_data` (`StructWritable`, `conn->dcid.current.ps.path.user_data = path_user_data`)
2. `ngtcp2_conn_set_tls_native_handle` (`StructWritable`, `conn->crypto.tls_native_handle = tls_native_handle`)
3. `ngtcp2_conn_set_tls_error` (`StructWritable`, `conn->crypto.tls_error = liberr`)
4. `ngtcp2_conn_set_tls_alert` (`StructWritable`, `conn->crypto.tls_alert = alert`)
5. `ngtcp2_conn_cancel_loss_detection_timer` (`StructWritable`, `conn->cstat.loss_detection_timer = UINT64_MAX`)
6. `ngtcp2_conn_set_keep_alive_timeout` (`StructWritable`, conditional clamp + `conn->keep_alive.timeout = timeout`)
7. `ngtcp2_conn_tls_handshake_completed` (`StructMutValid`, `conn->flags |= 1U; if (conn->server) { conn->flags |= 128U; }`)
-/

/-! ## 1. Reusable 2-Parameter Frame Allocator & Void Helpers -/

theorem PCMSt.free_stackSlot2 {m : Mem} {tags : TypeEnv} {b1 b2 : BlockId}
    {ty1 ty2 : CTy} {v1 v2 : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b2 ty2 v2 ∗ StackSlot tags b1 ty1 v1 ∗ R) F) :
    PCMSt (m.freeStack [b2, b1]) R F := by
  have hs1 : PCMSt m (StackOwned [b2, b1] ∗ R) F := by
    have hs2 : PCMSt m ((StackOwned [b2] ∗ pexists fun bm => BlockInfo b2 bm) ∗
        (StackOwned [b1] ∗ pexists fun bm => BlockInfo b1 bm) ∗ R) F :=
      hs.conseq (psep_mono StackSlot.to_stackOwned (psep_mono_left StackSlot.to_stackOwned))
    have hs3 : PCMSt m (((pexists fun bm => BlockInfo b2 bm) ∗ (pexists fun bm => BlockInfo b1 bm)) ∗
        ((StackOwned [b2] ∗ StackOwned [b1]) ∗ R)) F := hs2.conseq (by pcm_cancel)
    have hs4 := hs3.drop_left
    have hso : StackOwned [b2] ∗ StackOwned [b1] ⊢ StackOwned [b2, b1] := by
      simp only [StackOwned_cons, StackOwned_nil]; pcm_cancel
    exact hs4.conseq (psep_mono_left hso)
  exact PCMSt.freeStackList hs1

theorem PCMSt.free_stackSlot3 {m : Mem} {tags : TypeEnv} {b1 b2 b3 : BlockId}
    {ty1 ty2 ty3 : CTy} {v1 v2 v3 : Val} {R : PProp} {F : Heaplet}
    (hs : PCMSt m (StackSlot tags b3 ty3 v3 ∗ StackSlot tags b2 ty2 v2 ∗ StackSlot tags b1 ty1 v1 ∗ R) F) :
    PCMSt (m.freeStack [b3, b2, b1]) R F := by
  have hs1 : PCMSt m (StackOwned [b3, b2, b1] ∗ R) F := by
    have hs2 : PCMSt m ((StackOwned [b3] ∗ pexists fun bm => BlockInfo b3 bm) ∗
        (StackOwned [b2] ∗ pexists fun bm => BlockInfo b2 bm) ∗
        (StackOwned [b1] ∗ pexists fun bm => BlockInfo b1 bm) ∗ R) F :=
      hs.conseq (psep_mono StackSlot.to_stackOwned
        (psep_mono StackSlot.to_stackOwned (psep_mono_left StackSlot.to_stackOwned)))
    have hs3 : PCMSt m (((pexists fun bm => BlockInfo b3 bm) ∗ (pexists fun bm => BlockInfo b2 bm) ∗
        (pexists fun bm => BlockInfo b1 bm)) ∗
        ((StackOwned [b3] ∗ StackOwned [b2] ∗ StackOwned [b1]) ∗ R)) F := hs2.conseq (by pcm_cancel)
    have hs4 := hs3.drop_left
    have hso : StackOwned [b3] ∗ StackOwned [b2] ∗ StackOwned [b1] ⊢ StackOwned [b3, b2, b1] := by
      simp only [StackOwned_cons, StackOwned_nil]; pcm_cancel
    exact hs4.conseq (psep_mono_left hso)
  exact PCMSt.freeStackList hs1

theorem exprOk_memberChain (ok : String → Bool) :
    ∀ (rest : List String) (base : CExpr), exprOk ok base = true → exprOk ok (memberChain base rest) = true
  | [], _, h => h
  | f :: tl, base, h => exprOk_memberChain ok tl (.member base f) h

theorem with_ptr_scalar_params {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {S : PCMFnSpec} {p1Name p2Name : String} {p1Ty p2Ty : CTy}
    {sk2 : ScalarKind} {P : S.ghost → BlockId → Nat → Val → PProp}
    (hparams : fn.params = [⟨p1Name, p1Ty⟩, ⟨p2Name, p2Ty⟩])
    (hp1Ptr : p1Ty.isPtr = true) (hsk2 : scalarKind? p2Ty = some sk2)
    (hpreExtract : ∀ g args m F, PCMSt m (S.pre g args) F →
      ∃ (b : BlockId) (o : Nat) (a2 : Val), args = [.ptr b (Int64.ofInt (o : Int)), a2] ∧ o < ptrDiffLimit ∧
        Canon sk2 a2 ∧ PCMSt m (P g b o a2) F)
    (hbody : ∀ (g : S.ghost) (b bid1 bid2 : BlockId) (o : Nat) (a2 : Val)
      (F : Heaplet) (m1 : Mem) (os : OSState) (env : Env) (blks : List BlockId)
      (fs : List ExprFrame) (ctx : ExprCtx) (k : Cont) (Φ : Val → Mem → OSState → Prop),
      o < ptrDiffLimit → Canon sk2 a2 →
      PCMSt m1 (StackSlot prog.tags bid2 p2Ty a2 ∗
        StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗ P g b o a2) F →
      S.preOS g [.ptr b (Int64.ofInt (o : Int)), a2] os →
      (∀ rv m' os', PCMSt m' (S.post g [.ptr b (Int64.ofInt (o : Int)), a2] rv) F →
        S.postOS g [.ptr b (Int64.ofInt (o : Int)), a2] os rv os' →
        WP prog cfg ext n (.running (.expr (.ret (.rval rv S.retTy) fs) ctx []) env blks m' os' k) Φ) →
      WP prog cfg ext n
        (.running (.stmt fn.body)
          ((p2Name, bid2, p2Ty) :: (p1Name, bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv))
          [bid2, bid1] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    PCMBodyValid prog cfg ext n fn.name fn S := by
  intro args argVals g F m os env blks fs ctx k Φ _hco hsPre hpreOS hk
  obtain ⟨b, o, a2, rfl, hlim, hcan2, hsP⟩ := hpreExtract g args m F hsPre
  have henc1 : ∃ bs, encodeTyped? p1Ty.stripConst (.ptr b (Int64.ofInt (o : Int))) = some bs := by
    rw [← encodeTyped?_unqual, stripConst_unqual]
    unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr
    exact ⟨Mem.encodePtr b (Int64.ofInt (o : Int)), by simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]⟩
  obtain ⟨bs1, henc1⟩ := henc1
  have hsk2S : scalarKind? p2Ty.stripConst = some sk2 := by rw [scalarKind?_stripConst]; exact hsk2
  obtain ⟨bs2, henc2⟩ := encodeTyped?_of_canon hsk2S hcan2
  have hsz1 : sizeofTy prog.tags p1Ty = 8 := by
    rw [← sizeofTy_unqual]; unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr
    simp [sizeofTy, sizeofAux]
  have hal1 : alignofTy prog.tags p1Ty = 8 := by
    rw [← alignofTy_unqual]; unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr
    simp [alignofTy, alignofAux]
  have hszLt1 : max 1 (sizeofTy prog.tags p1Ty) < ptrDiffLimit := by rw [hsz1]; decide
  have halPos1 : 0 < max 1 (alignofTy prog.tags p1Ty) := by rw [hal1]; decide
  have hbaZ1 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags p1Ty) = 0 := by rw [hal1]; decide
  have hsz2Eq := sizeofTy_scalar prog.tags hsk2
  have hal2Eq := alignofTy_scalar prog.tags hsk2
  have hszLt2 : max 1 (sizeofTy prog.tags p2Ty) < ptrDiffLimit := by
    rw [hsz2Eq]
    have hle : sk2.bytes ≤ 8 := by cases sk2 <;> first | (rename_i kk; cases kk <;> decide) | decide
    have hp : ptrDiffLimit = 2 ^ 63 := ptrDiffLimit_val
    omega
  have halPos2 : 0 < max 1 (alignofTy prog.tags p2Ty) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have halPos2' : 0 < alignofTy prog.tags p2Ty := by rw [hal2Eq]; exact ScalarKind.bytes_pos sk2
  have hbaZ2 : (0 : UInt64).toNat % max 1 (alignofTy prog.tags p2Ty) = 0 := Nat.zero_mod _
  refine ⟨?_, ?_⟩
  · have hsU1 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := p1Ty) (base := 0) hsP
      hszLt1 halPos1 hbaZ1 (by rw [hal1]; decide)
    cases ha1 : m.alloc (max 1 (sizeofTy prog.tags p1Ty)) (max 1 (alignofTy prog.tags p1Ty))
        .rw .stack 0 (fun _ => .undef) hszLt1 halPos1 hbaZ1 with
    | mk bid1 mA1 =>
      simp only [ha1] at hsU1
      obtain ⟨mW1, hwr1, hsW1⟩ := PCMSt.write_stackSlotUninit hsU1 (stripConst_unqual p1Ty)
        (isConst_stripConst p1Ty) henc1
      have hsU2 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := p2Ty) (base := 0) hsW1
        hszLt2 halPos2 hbaZ2 halPos2'
      cases ha2 : mW1.alloc (max 1 (sizeofTy prog.tags p2Ty)) (max 1 (alignofTy prog.tags p2Ty))
          .rw .stack 0 (fun _ => .undef) hszLt2 halPos2 hbaZ2 with
      | mk bid2 mA2 =>
        simp only [ha2] at hsU2
        obtain ⟨mW2, hwr2, _⟩ := PCMSt.write_stackSlotUninit hsU2 (stripConst_unqual p2Ty)
          (isConst_stripConst p2Ty) henc2
        refine ⟨(p2Name, bid2, p2Ty) :: (p1Name, bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv),
          [bid2, bid1], mW2, ?_⟩
        simp only [hparams, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
          List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt1, halPos1, hbaZ1,
          hszLt2, halPos2, hbaZ2, ↓reduceDIte, ha1, hwr1, ha2, hwr2, Option.bind]
  · intro base callEnv callBlks m1 hpush
    simp only [hparams, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
      List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt1, halPos1, ↓reduceDIte] at hpush
    split at hpush
    · rename_i hba1
      cases ha1 : m.alloc (max 1 (sizeofTy prog.tags p1Ty)) (max 1 (alignofTy prog.tags p1Ty))
          .rw .stack (base 0) (fun _ => .undef) hszLt1 halPos1 hba1 with
      | mk bid1 mA1 =>
        simp only [ha1, Option.bind] at hpush
        cases hw1 : Sem.writeVal mA1 bid1 0 p1Ty.stripConst (.ptr b (Int64.ofInt (o : Int))) with
        | none => simp [hw1] at hpush
        | some mW1 =>
          simp only [hw1] at hpush
          split at hpush
          · rename_i hba2
            cases ha2 : mW1.alloc (max 1 (sizeofTy prog.tags p2Ty)) (max 1 (alignofTy prog.tags p2Ty))
                .rw .stack (base 1) (fun _ => .undef) hszLt2 halPos2 hba2 with
            | mk bid2 mA2 =>
              simp only [ha2] at hpush
              cases hw2 : Sem.writeVal mA2 bid2 0 p2Ty.stripConst a2 with
              | none => simp [hw2] at hpush
              | some mW2 =>
                simp only [hw2, Option.some.injEq, Prod.mk.injEq] at hpush
                obtain ⟨rfl, rfl, rfl⟩ := hpush
                have hsU1 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := p1Ty) hsP
                  hszLt1 halPos1 hba1 (by rw [hal1]; decide)
                simp only [ha1] at hsU1
                obtain ⟨mW1', hwr1', hsW1⟩ := PCMSt.write_stackSlotUninit hsU1 (stripConst_unqual p1Ty)
                  (isConst_stripConst p1Ty) henc1
                have hm1Eq : mW1 = mW1' := by rw [hw1] at hwr1'; exact Option.some.inj hwr1'
                subst hm1Eq
                have hsU2 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := p2Ty) hsW1
                  hszLt2 halPos2 hba2 halPos2'
                simp only [ha2] at hsU2
                obtain ⟨mW2', hwr2', hsW2⟩ := PCMSt.write_stackSlotUninit hsU2 (stripConst_unqual p2Ty)
                  (isConst_stripConst p2Ty) henc2
                have hm2Eq : mW2 = mW2' := by rw [hw2] at hwr2'; exact Option.some.inj hwr2'
                subst hm2Eq
                exact hbody g b bid1 bid2 o a2 F mW2 os env blks fs ctx k Φ hlim hcan2 hsW2 hpreOS hk
          · cases hpush
    · cases hpush

theorem coerceCallArgs_ptr_scalar {m : Mem} {t1 t2 : CTy} {v1 v2 : Val}
    (h1 : t1.isPtr = true)
    (h2 : t2.isIntLike = true ∨ t2.isPtr = true)
    (hv1 : ValHasCTy t1 v1) (hv2 : ValHasCTy t2 v2) :
    coerceCallArgs m [t1, t2] false [(v1, .void), (v2, .void)] = some [v1, v2] :=
  coerceCallArgs_of_typed (tys := [t1, t2]) (args := [v1, v2])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl h1)
        · rcases h2 with h2i | h2p
          · exact Or.inl h2i
          · exact Or.inr (Or.inl h2p))
    rfl
    (by intro ty a ha; simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hv1; exact hv2)

theorem canon_of_valHasCTy_scalar {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hv : ValHasCTy ty v) : Canon sk v := by
  unfold scalarKind? at hsk
  unfold ValHasCTy at hv
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at hsk hv; simp only [Option.some.injEq] at hsk; subst hsk
    obtain ⟨bv, rfl⟩ := hv; rfl
  | ptr _ =>
    rw [hu] at hsk hv; simp only [Option.some.injEq] at hsk; subst hsk
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> trivial
  | enumTy _ isU =>
    rw [hu] at hsk hv; simp only [Option.some.injEq] at hsk; subst hsk
    obtain ⟨bv, rfl⟩ := hv; rfl
  | fnPtr _ _ _ =>
    rw [hu] at hsk hv; simp only [Option.some.injEq] at hsk; subst hsk
    rcases hv with rfl | ⟨_, rfl⟩ <;> trivial
  | _ => rw [hu] at hsk; cases hsk

theorem castVal_self_of_canon {m : Mem} {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk) (hcan : Canon sk v) :
    castVal m ty v = some v := by
  unfold scalarKind? at hsk
  unfold castVal
  cases hu : ty.unqual with
  | «int» k =>
    rw [hu] at hsk; simp only [Option.some.injEq] at hsk; subst hsk
    cases v with
    | «int» k' bv =>
      simp only [Canon] at hcan; subst hcan
      simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, ofIntCast, Option.some.injEq]
      congr 1; cases k'.signed
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [↓reduceIte]; exact BitVec.ofInt_toInt
    | _ => simp [Canon] at hcan
  | ptr _ =>
    rw [hu] at hsk; simp only [Option.some.injEq] at hsk; subst hsk
    cases v <;> simp [Canon] at hcan ⊢
    · simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
    · simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
  | enumTy _ isU =>
    rw [hu] at hsk; simp only [Option.some.injEq] at hsk; subst hsk
    cases v with
    | «int» k' bv =>
      simp only [Canon] at hcan; subst hcan
      simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, ofIntCast, Option.some.injEq]
      congr 1; cases isU
      · simp [IntKind.signed]
      · simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
    | _ => simp [Canon] at hcan
  | fnPtr _ _ _ =>
    rw [hu] at hsk; simp only [Option.some.injEq] at hsk; subst hsk
    cases v <;> simp [Canon] at hcan ⊢
    · simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
    · simp [CTy.isVoid, CTy.intKind?, CTy.unqual]
  | _ => rw [hu] at hsk; cases hsk

private theorem int64_ofInt_toNat_self' {off : Int64} (h0 : 0 ≤ off.toInt) :
    Int64.ofInt (off.toInt.toNat : Int) = off := by
  rw [Int.toNat_of_nonneg h0]
  rcases off with ⟨⟨bv⟩⟩
  change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = Int64.ofUInt64 ⟨bv⟩
  congr 2; exact BitVec.ofInt_toInt

/-! ## 2. Generic 2-Arg Field Setter Template (`conn->p0.p1... = val;`) -/

private def connSet2Spec (tags : TypeEnv) (fn : FnDef) (foff : Nat) (fty : CTy) (sk2 : ScalarKind) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    let (b, o, a2) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), a2] ∧ o + foff < ptrDiffLimit ∧ Canon sk2 a2⌝ ∗
    PointsToAny tags b (o + foff) fty
  post := fun _ _ _ => fun _ => True

private theorem connSet2_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {p1Name p2Name f0 : String} {rest : List String}
    {p1Ty p2Ty fty : CTy} {sk2 : ScalarKind} {foff : Nat}
    (hparams : fn.params = [⟨p1Name, p1Ty⟩, ⟨p2Name, p2Ty⟩])
    (hne : p2Name ≠ p1Name)
    (hp1Unqual : ∃ inner, p1Ty.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hsk2 : scalarKind? p2Ty = some sk2)
    (hftyU : fty.unqual = p2Ty.unqual)
    (hftyNc : fty.isConst = false)
    (hretVoid : fn.retTy.isVoid = true)
    (hbody : fn.body = .block [.expr (.assign .eq (memberChain (.arrow (.var p1Name) f0) rest) (.var p2Name))])
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, fty)) :
    PCMBodyValid prog cfg ext n fn.name fn (connSet2Spec prog.tags fn foff fty sk2) := by
  have hp1Ptr : p1Ty.isPtr = true := by
    obtain ⟨inner, hu, _⟩ := hp1Unqual; unfold CTy.isPtr; rw [hu]
  have hskF : scalarKind? fty = some sk2 := by
    rw [← scalarKind?_unqual, hftyU, scalarKind?_unqual]; exact hsk2
  refine with_ptr_scalar_params (P := fun _ b o _ => ⌜o + foff < ptrDiffLimit⌝ ∗ PointsToAny prog.tags b (o + foff) fty)
    hparams hp1Ptr hsk2
    (fun g args m F hs => by
      rcases g with ⟨b, o, a2⟩
      obtain ⟨⟨rfl, hlim, hcan2⟩, hsP⟩ := hs.elim_pure_left
      exact ⟨b, o, a2, rfl, by omega, hcan2, hsP.conseq (psep_pure_intro_left hlim (Entails.refl _))⟩)
    ?_
  intro g b bid1 bid2 o a2 F m1 os env blks fs ctx k Φ _ hcan2 hsW hpreOS hk
  have ⟨hlimF, hsW'⟩ := (hsW.conseq (by pcm_cancel :
    StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜o + foff < ptrDiffLimit⌝ ∗ PointsToAny prog.tags b (o + foff) fty) ⊢
    ⌜o + foff < ptrDiffLimit⌝ ∗
      (StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + foff) fty))).elim_pure_left
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  have hlk1 : ((p2Name, bid2, p2Ty) :: (p1Name, bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup p1Name =
      some (bid1, p1Ty) := by
    simp only [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hne), beq_self_eq_true]
  have hlk2 : ((p2Name, bid2, p2Ty) :: (p1Name, bid1, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup p2Name =
      some (bid2, p2Ty) := by
    simp only [List.lookup, beq_self_eq_true]
  refine WP.eval_arrowPath_lval hlk1 hp1Unqual rfl
    (hsW'.conseq (by pcm_cancel :
      StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToAny prog.tags b (o + foff) fty ⊢
      StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
        (StackSlot prog.tags bid2 p2Ty a2 ∗ PointsToAny prog.tags b (o + foff) fty)))
    hlimF hpath ?_
  refine WP.of_det rfl ?_
  have hread2 : Sem.readVal prog.tags m1 bid2 0 p2Ty = some a2 := PCMSt.read_stackSlot rfl hsW'
  refine WP.of_exprPure (m' := m1) (mods' := [])
    (es' := .ret (.rval a2 p2Ty.decay) [.assignRhsF .eq b (Int64.ofInt ((o + foff : Nat) : Int)) fty]) ?_ ?_
  · unfold stepExprPure
    have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags p2Ty) = false := rfl
    simp only [hlk2, readPlace_scalar hsk2 hnomod hread2, Option.orElse, Option.map]
  · refine WP.assign_pointsToAny rfl hftyNc hskF rfl (castVal_self_of_canon hskF hcan2)
      (hsW'.conseq (by pcm_cancel :
        StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToAny prog.tags b (o + foff) fty ⊢
        PointsToAny prog.tags b (o + foff) fty ∗
          (StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int)))))) ?_
    intro m2 hs2
    refine WP.discard_pcm ?_
    refine WP.nop_blockEnd_empty ?_
    have hsFree := PCMSt.free_stackSlot2 (hs2.conseq (by pcm_cancel :
      PointsToRW prog.tags b (o + foff) fty a2 ∗
        (StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int)))) ⊢
      StackSlot prog.tags bid2 p2Ty a2 ∗ StackSlot prog.tags bid1 p1Ty (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + foff) fty a2))
    refine WP.nop_callFrame_pcm hretVoid hsFree (fun hsF => ?_)
    exact hk .void _ os (hsF.conseq (fun _ _ => trivial)) trivial

/-! ## 3. `ngtcp2_conn_cancel_loss_detection_timer` (`conn->cstat.loss_detection_timer = UINT64_MAX;`) -/

private def connSet1Spec (tags : TypeEnv) (fn : FnDef) (foff : Nat) (fty : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + foff < ptrDiffLimit⌝ ∗
    PointsToAny tags b (o + foff) fty
  post := fun _ _ _ => fun _ => True

private theorem cancel_ldt_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foff : Nat}
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") ["cstat", "loss_detection_timer"] =
      some (foff, cstatFieldTy "loss_detection_timer")) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_cancel_loss_detection_timer"
      Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer
      (connSet1Spec prog.tags Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer foff
        (cstatFieldTy "loss_detection_timer")) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o⟩
  obtain ⟨⟨rfl, hlimF⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer
  refine with_ptr1_param (pName := "conn") (pTy := .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))
    rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  have hsW' : PCMSt m1
      (StackSlot prog.tags bid (.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + foff) (cstatFieldTy "loss_detection_timer")) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid (.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧ o + foff < ptrDiffLimit⌝ ∗
         PointsToAny prog.tags b (o + foff) (cstatFieldTy "loss_detection_timer")) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧ o + foff < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid (.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsToAny prog.tags b (o + foff) (cstatFieldTy "loss_detection_timer")))).elim_pure_left.2
  change WP prog cfg ext n (.running (.stmt (.block [.expr (.assign .eq
    (memberChain (.arrow (.var "conn") "cstat") ["loss_detection_timer"])
    (.paren (.lit 18446744073709551615 .u64 .UL .dec none)))])) _ _ _ _ _) Φ
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  have hlk : (("conn", bid, CTy.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) ::
      (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" =
      some (bid, .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) := by simp [List.lookup]
  refine WP.eval_arrowPath_lval hlk ⟨_, rfl, rfl⟩ rfl hsW' hlimF hpath ?_
  refine WP.of_det rfl (WP.of_det rfl ?_)
  refine WP.of_exprPure (m' := m1) (mods' := [])
    (es' := .ret (.rval (ofIntCast .u64 18446744073709551615) (.int .u64))
      [.assignRhsF .eq b (Int64.ofInt ((o + foff : Nat) : Int)) (cstatFieldTy "loss_detection_timer")]) rfl ?_
  refine WP.assign_pointsToAny rfl rfl (sk := .int .u64) rfl rfl
    (castVal_self_of_canon (ty := cstatFieldTy "loss_detection_timer") (sk := .int .u64)
      (v := ofIntCast .u64 18446744073709551615) rfl rfl)
    (hsW'.conseq (psep_comm _ _).mp) ?_
  intro m2 hs2
  refine WP.discard_pcm (WP.nop_blockEnd_empty ?_)
  have hsFree := PCMSt.free_stackSlot (hs2.conseq (psep_comm _ _).mp)
  refine WP.nop_callFrame_pcm rfl hsFree (fun hsF => ?_)
  exact hk .void _ os (hsF.conseq (fun _ _ => trivial)) trivial

/-! ## 4. `ngtcp2_conn_set_keep_alive_timeout` (conditional clamp + field write) -/

private theorem set_keep_alive_timeout_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foff : Nat}
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") ["keep_alive", "timeout"] =
      some (foff, anonFieldTy (connFieldTy "keep_alive") "timeout")) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_set_keep_alive_timeout"
      Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout
      (connSet2Spec prog.tags Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout foff
        (anonFieldTy (connFieldTy "keep_alive") "timeout") (.int .u64)) := by
  let fn := Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout
  let durTy : CTy := .typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  let connTy : CTy := .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))
  refine with_ptr_scalar_params
    (P := fun _ b o _ => ⌜o + foff < ptrDiffLimit⌝ ∗
      PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout"))
    (p1Name := "conn") (p2Name := "timeout") (p1Ty := connTy) (p2Ty := durTy) (sk2 := .int .u64)
    rfl rfl rfl
    (fun g args m F hs => by
      rcases g with ⟨b, o, a2⟩
      obtain ⟨⟨rfl, hlim, hcan2⟩, hsP⟩ := hs.elim_pure_left
      exact ⟨b, o, a2, rfl, by omega, hcan2, hsP.conseq (psep_pure_intro_left hlim (Entails.refl _))⟩)
    ?_
  intro g b bid1 bid2 o a2 F m1 os env blks fs ctx k Φ _ hcan2 hsW hpreOS hk
  have ⟨hlimF, hsW'⟩ := (hsW.conseq (by pcm_cancel :
    StackSlot prog.tags bid2 durTy a2 ∗ StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜o + foff < ptrDiffLimit⌝ ∗ PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout")) ⊢
    ⌜o + foff < ptrDiffLimit⌝ ∗
      (StackSlot prog.tags bid2 durTy a2 ∗ StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
       PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout")))).elim_pure_left
  cases a2 with
  | «int» k' tv =>
    simp only [Canon] at hcan2; subst hcan2
    let callEnv := ("timeout", bid2, durTy) :: ("conn", bid1, connTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)
    have hlk1 : callEnv.lookup "conn" = some (bid1, connTy) := by simp [callEnv, List.lookup]
    have hlk2 : callEnv.lookup "timeout" = some (bid2, durTy) := by simp [callEnv, List.lookup]
    have hCont : ∀ (tv' : BitVec 64) (mC : Mem),
        PCMSt mC (StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
          StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout")) F →
        WP prog cfg ext n
          (.running (.stmt (.expr (.assign .eq
            (memberChain (.arrow (.var "conn") "keep_alive") ["timeout"]) (.var "timeout"))))
            callEnv [] mC os
            (.stmts [] (.blockEnd callEnv [bid2, bid1] (.callFrame env blks fn.retTy fn.body fs ctx k)))) Φ := by
      intro tv' mC hsC
      refine WP.of_det rfl (WP.of_det rfl ?_)
      refine WP.eval_arrowPath_lval hlk1 ⟨_, rfl, rfl⟩ rfl
        (hsC.conseq (by pcm_cancel :
          StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
            StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
            PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout") ⊢
          StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
            (StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
             PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout"))))
        hlimF hpath ?_
      refine WP.of_det rfl ?_
      have hread2 : Sem.readVal prog.tags mC bid2 0 durTy = some (.int .u64 tv') := PCMSt.read_stackSlot rfl hsC
      refine WP.of_exprPure (m' := mC) (mods' := [])
        (es' := .ret (.rval (.int .u64 tv') durTy.decay)
          [.assignRhsF .eq b (Int64.ofInt ((o + foff : Nat) : Int)) (anonFieldTy (connFieldTy "keep_alive") "timeout")]) ?_ ?_
      · unfold stepExprPure
        have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags durTy) = false := rfl
        simp only [hlk2, readPlace_scalar (sk := .int .u64) rfl hnomod hread2, Option.orElse, Option.map]
      · refine WP.assign_pointsToAny rfl rfl (sk := .int .u64) rfl rfl
          (castVal_self_of_canon (ty := anonFieldTy (connFieldTy "keep_alive") "timeout") (sk := .int .u64)
            (v := .int .u64 tv') rfl rfl)
          (hsC.conseq (by pcm_cancel :
            StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
              StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
              PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout") ⊢
            PointsToAny prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout") ∗
              (StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
               StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int)))))) ?_
        intro mD hsD
        refine WP.discard_pcm (WP.of_det rfl (WP.nop_blockEnd_empty ?_))
        have hsFree := PCMSt.free_stackSlot2 (hsD.conseq (by pcm_cancel :
          PointsToRW prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout") (.int .u64 tv') ∗
            (StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
             StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int)))) ⊢
          StackSlot prog.tags bid2 durTy (.int .u64 tv') ∗
            StackSlot prog.tags bid1 connTy (.ptr b (Int64.ofInt (o : Int))) ∗
            PointsToRW prog.tags b (o + foff) (anonFieldTy (connFieldTy "keep_alive") "timeout") (.int .u64 tv')))
        refine WP.nop_callFrame_pcm rfl hsFree (fun hsF => ?_)
        exact hk .void _ os (hsF.conseq (fun _ _ => trivial)) trivial
    change WP prog cfg ext n (.running (.stmt (.block
      [.ifStmt (.binary .eq (.var "timeout") (.lit 0 .i32 .none .dec none))
         (.block [.expr (.assign .eq (.var "timeout")
           (.paren (.lit 18446744073709551615 .u64 .UL .dec none)))])
         none,
       .expr (.assign .eq
         (memberChain (.arrow (.var "conn") "keep_alive") ["timeout"]) (.var "timeout"))]))
      callEnv [bid2, bid1] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
    have hreadT : Sem.readVal prog.tags m1 bid2 0 durTy = some (.int .u64 tv) := PCMSt.read_stackSlot rfl hsW'
    refine WP.of_exprPure (m' := m1) (mods' := [])
      (es' := .ret (.rval (.int .u64 tv) durTy.decay) [.binLhsF .eq (.lit 0 .i32 .none .dec none)]) ?_ ?_
    · unfold stepExprPure
      have hnomod : ModSet.conflicts [] bid2 0 (sizeofTy prog.tags durTy) = false := rfl
      simp only [hlk2, readPlace_scalar (sk := .int .u64) rfl hnomod hreadT, Option.orElse, Option.map]
    · refine WP.of_det rfl ?_
      refine WP.of_exprPure (m' := m1) (mods' := [])
        (es' := .ret (.rval (ofIntCast .i32 0) (.int .i32)) [.binRhsF .eq (.int .u64 tv) durTy.decay]) rfl ?_
      let cmpVal : BitVec 32 :=
        if cmpOrd .eq ((BitVec.ofInt 64 (tv.toNat : Int)).toNat : Int)
                      ((BitVec.ofInt 64 ((BitVec.ofInt 32 0).toInt)).toNat : Int) then 1 else 0
      refine WP.of_exprPure (m' := m1) (mods' := [])
        (es' := .ret (.rval (.int .i32 cmpVal) (.int .i32)) []) rfl ?_
      refine WP.branch_int (fun _ => ?_) (fun _ => ?_)
      · refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
        refine WP.eval_lval_var hlk2 ?_
        refine WP.of_det rfl (WP.of_det rfl ?_)
        refine WP.of_exprPure (m' := m1) (mods' := [])
          (es' := .ret (.rval (ofIntCast .u64 18446744073709551615) (.int .u64))
            [.assignRhsF .eq bid2 0 durTy]) rfl ?_
        refine WP.assign_stackSlot (ty := durTy) (lty := durTy) (sk := .int .u64) rfl rfl rfl rfl
          (castVal_self_of_canon (ty := durTy) (sk := .int .u64)
            (v := ofIntCast .u64 18446744073709551615) rfl rfl) hsW' ?_
        intro m2 hs2
        refine WP.discard_pcm (WP.nop_blockEnd_empty (WP.of_det rfl ?_))
        exact hCont (BitVec.ofInt 64 18446744073709551615) m2 hs2
      · refine WP.of_det rfl ?_
        exact hCont tv m1 hsW'
  | _ => simp [Canon] at hcan2

/-! ## 5. `ngtcp2_conn_tls_handshake_completed` (`StructMutValid`, 2-field `flags` + `server`) -/

private theorem flags_before_server :
    ∃ foF foS,
      fieldLayout? baseProg.tags (.structTy "ngtcp2_conn") "flags" = some (foF, connFieldTy "flags") ∧
      fieldLayout? baseProg.tags (.structTy "ngtcp2_conn") "server" = some (foS, connFieldTy "server") ∧
      foF + 4 ≤ foS := by
  obtain ⟨foF, hflF⟩ := fieldLayout?_conn (fld := "flags") rfl rfl
  obtain ⟨foS, hflS⟩ := fieldLayout?_conn (fld := "server") rfl rfl
  refine ⟨foF, foS, hflF, hflS, ?_⟩
  cases hconn : (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
  | none =>
    have hltB : (match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
      | some (.structDef _ _) => true | _ => false) = true := rfl
    rw [hconn] at hltB; cases hltB
  | some td =>
    have hdef : baseProg.tags.lookup "ngtcp2_conn" = some td :=
      lookup_tags_by_keys (xs := pre18) (x := Conn.sourceTU) (rest := [])
        rfl preTgKeys18_eq (by decide) hconn
    cases td with
    | structDef flds a =>
      have hfF : findStructField baseProg.tags 0 "flags" flds = some (foF, connFieldTy "flags") := by
        unfold fieldLayout? at hflF; simp only [CTy.unqual, hdef] at hflF; exact hflF
      have hfS : findStructField baseProg.tags 0 "server" flds = some (foS, connFieldTy "server") := by
        unfold fieldLayout? at hflS; simp only [CTy.unqual, hdef] at hflS; exact hflS
      have hltB : (match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
          | some (.structDef fs _) =>
            decide (fs.findIdx (fun p => p.1 == "flags") < fs.findIdx (fun p => p.1 == "server"))
          | _ => false) = true := rfl
      rw [hconn] at hltB
      have hidx : flds.findIdx (fun p => p.1 == "flags") < flds.findIdx (fun p => p.1 == "server") :=
        of_decide_eq_true hltB
      have hle := findStructField_le_of_before baseProg.tags "flags" "server"
        (connFieldTy "flags") (connFieldTy "server") rfl (by decide) flds 0 foF foS hfF hfS hidx
      have hsz4 : sizeofTy baseProg.tags (connFieldTy "flags") = 4 :=
        sizeofTy_scalar baseProg.tags (ty := connFieldTy "flags") (sk := .int .u32) rfl
      omega
    | _ =>
      have hltB : (match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
        | some (.structDef _ _) => true | _ => false) = true := rfl
      rw [hconn] at hltB; cases hltB

private theorem structMutValid_two_fields_pcm {tags : TypeEnv} {owned : BlockSet} {m : Mem} {p : Val}
    {st f1 f2 : String} {fo1 fo2 : Nat} {ty1 ty2 : CTy}
    (hmv : StructMutValid tags owned m p st)
    (hfl1 : fieldLayout? tags (.structTy st) f1 = some (fo1, ty1))
    (hfl2 : fieldLayout? tags (.structTy st) f2 = some (fo2, ty2))
    (hord : fo1 + sizeofTy tags ty1 ≤ fo2)
    (hscal1 : (ty1.isIntLike || ty1.isPtr) = true)
    (hscal2 : (ty2.isIntLike || ty2.isPtr) = true) :
    ∃ (b : BlockId) (o : Nat) (v1 v2 : Val) (R : PProp),
      p = .ptr b (Int64.ofInt (o : Int)) ∧ o + fo1 < ptrDiffLimit ∧ o + fo2 < ptrDiffLimit ∧
      PCMSt m (PointsToRW tags b (o + fo1) ty1 v1 ∗ PointsTo tags b (o + fo2) Frac.full ty2 v2 ∗ R)
        (frameHalfPCM m (writes [p])) := by
  obtain ⟨⟨⟨b, off, blk, rfl, hb, hin, _, hsub⟩, hrdAll⟩, ⟨b', off', blk', heq, hb', hrw, _, _⟩, _⟩ := hmv
  injection heq with hbEq hoffEq; subst hbEq; subst hoffEq
  rw [hb, Option.some.injEq] at hb'; subst hb'
  have h0 : 0 ≤ off.toInt := (inBounds_iff.mp hin).1
  have hcast := int64_ofInt_toNat_self' h0
  have hp1 := structPath?_singleton (Or.inl ⟨st, rfl⟩) hfl1
  have hp2 := structPath?_singleton (Or.inl ⟨st, rfl⟩) hfl2
  have ⟨hhi1, _⟩ := hsub [f1] fo1 ty1 hp1
  have ⟨hhi2, _⟩ := hsub [f2] fo2 ty2 hp2
  have hlim1 : off.toInt.toNat + fo1 < ptrDiffLimit := by have := blk.sizeLt; omega
  have hlim2 : off.toInt.toNat + fo2 < ptrDiffLimit := by have := blk.sizeLt; omega
  have hcast1 : Int64.ofInt (off.toInt + ↑fo1) = Int64.ofInt ((off.toInt.toNat + fo1 : Nat) : Int) := by
    congr 1; omega
  have hcast2 : Int64.ofInt (off.toInt + ↑fo2) = Int64.ofInt ((off.toInt.toNat + fo2 : Nat) : Int) := by
    congr 1; omega
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (hrdAll b off rfl [f1] fo1 ty1 hp1 hscal1)
  obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp (hrdAll b off rfl [f2] fo2 ty2 hp2 hscal2)
  rw [hcast1] at hv1; rw [hcast2] at hv2
  obtain ⟨blk1, bs1, hb1, hrb1, hal1', henc1⟩ := encodeTyped?_of_readVal hscal1 hv1
  obtain ⟨blk2, bs2, hb2, hrb2, hal2', henc2⟩ := encodeTyped?_of_readVal hscal2 hv2
  rw [hb, Option.some.injEq] at hb1 hb2; subst hb1; subst hb2
  let allBs := (List.range blk.size).map blk.bytes
  have hallLen : allBs.length = blk.size := by simp [allBs]
  have hsl1 : (allBs.drop (off.toInt.toNat + fo1)).take (sizeofTy tags ty1) = bs1 :=
    readBytes_slice_eq hb hlim1 hrb1
  have hsl2 : (allBs.drop (off.toInt.toNat + fo2)).take (sizeofTy tags ty2) = bs2 :=
    readBytes_slice_eq hb hlim2 hrb2
  have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
  have hFull := of_frameHalf_fullBlock hall hb
  have hSplit := raw_extract_two_slices (b := b)
    (o1 := off.toInt.toNat + fo1) (n1 := sizeofTy tags ty1)
    (o2 := off.toInt.toNat + fo2) (n2 := sizeofTy tags ty2) (bs := allBs)
    (by omega) (by rw [hallLen]; omega)
  rw [hsl1, hsl2] at hSplit
  have halNat1 : (blk.baseAddr.toNat + (off.toInt.toNat + fo1)) % alignofTy tags ty1 = 0 := by
    unfold Mem.isAligned at hal1'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1'
    rw [int64_ofNat_toInt hlim1, Int.toNat_natCast] at hal1'; exact hal1'.2
  have halNat2 : (blk.baseAddr.toNat + (off.toInt.toNat + fo2)) % alignofTy tags ty2 = 0 := by
    unfold Mem.isAligned at hal2'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal2'
    rw [int64_ofNat_toInt hlim2, Int.toNat_natCast] at hal2'; exact hal2'.2
  have hlen1 : bs1.length = sizeofTy tags ty1 := (encodeTyped?_length tags henc1).1
  have hlen2 : bs2.length = sizeofTy tags ty2 := (encodeTyped?_length tags henc2).1
  have hPT1' : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo1) Frac.full bs1 ⊢
      PointsTo tags b (off.toInt.toNat + fo1) Frac.full ty1 v1 := by
    unfold PointsTo
    refine pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs1 ?_)
    exact psep_pure_intro_left ⟨henc1, halNat1, by dsimp [BlockMeta.ofBlock]; omega⟩ (Entails.refl _)
  have hPT1 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo1) Frac.full bs1 ⊢
      PointsToRW tags b (off.toInt.toNat + fo1) ty1 v1 := by
    unfold PointsToRW
    have hdup1 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo1) Frac.full bs1 ⊢
        BlockInfo b (BlockMeta.ofBlock blk) ∗ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo1) Frac.full bs1) :=
      (psep_mono_left (BlockInfo_dup_equiv b (BlockMeta.ofBlock blk)).mpr).trans (psep_assoc _ _ _).mp
    exact hdup1.trans ((psep_mono_right hPT1').trans
      (pexists_intro (BlockMeta.ofBlock blk) (psep_pure_intro_left hrw (Entails.refl _))))
  have hPT2 : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo2) Frac.full bs2 ⊢
      PointsTo tags b (off.toInt.toNat + fo2) Frac.full ty2 v2 := by
    unfold PointsTo
    refine pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs2 ?_)
    exact psep_pure_intro_left ⟨henc2, halNat2, by dsimp [BlockMeta.ofBlock]; omega⟩ (Entails.refl _)
  have hDup : BlockInfo b (BlockMeta.ofBlock blk) ⊢
      BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk) :=
    (BlockInfo_dup_equiv b (BlockMeta.ofBlock blk)).mpr
  let restP : PProp :=
    PointsToRaw b 0 Frac.full (allBs.take (off.toInt.toNat + fo1)) ∗
    PointsToRaw b (off.toInt.toNat + fo1 + sizeofTy tags ty1) Frac.full
      ((allBs.drop (off.toInt.toNat + fo1 + sizeofTy tags ty1)).take
        (off.toInt.toNat + fo2 - (off.toInt.toNat + fo1 + sizeofTy tags ty1))) ∗
    PointsToRaw b (off.toInt.toNat + fo2 + sizeofTy tags ty2) Frac.full
      (allBs.drop (off.toInt.toNat + fo2 + sizeofTy tags ty2))
  have hEnt : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b 0 Frac.full allBs ⊢
      PointsToRW tags b (off.toInt.toNat + fo1) ty1 v1 ∗
      PointsTo tags b (off.toInt.toNat + fo2) Frac.full ty2 v2 ∗ restP := by
    have h1 := psep_mono hDup hSplit
    have h2 : (BlockInfo b (BlockMeta.ofBlock blk) ∗ BlockInfo b (BlockMeta.ofBlock blk)) ∗
        (PointsToRaw b (off.toInt.toNat + fo1) Frac.full bs1 ∗
         PointsToRaw b (off.toInt.toNat + fo2) Frac.full bs2 ∗ restP) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo1) Frac.full bs1) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (off.toInt.toNat + fo2) Frac.full bs2) ∗ restP := by
      pcm_cancel
    exact h1.trans (h2.trans (psep_mono hPT1 (psep_mono_left hPT2)))
  exact ⟨b, off.toInt.toNat, v1, v2, restP, by rw [hcast], hlim1, hlim2, hFull.conseq hEnt⟩

private def tlsHsCompletedSpec (tags : TypeEnv) (foF foS : Nat) : PCMFnSpec where
  paramTys := Conn.sourceTU_fn_ngtcp2_conn_tls_handshake_completed.params.map (·.ty)
  retTy := Conn.sourceTU_fn_ngtcp2_conn_tls_handshake_completed.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    let (b, o, vF, vS) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + foF < ptrDiffLimit ∧ o + foS < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + foF) (connFieldTy "flags") vF ∗
    PointsTo tags b (o + foS) Frac.full (connFieldTy "server") vS
  post := fun _ _ _ => fun _ => True

private theorem tls_hs_completed_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {foF foS : Nat}
    (hspF : structPath? prog.tags (.structTy "ngtcp2_conn") ["flags"] = some (foF, connFieldTy "flags"))
    (hspS : structPath? prog.tags (.structTy "ngtcp2_conn") ["server"] = some (foS, connFieldTy "server")) :
    PCMBodyValid prog cfg ext n "ngtcp2_conn_tls_handshake_completed"
      Conn.sourceTU_fn_ngtcp2_conn_tls_handshake_completed
      (tlsHsCompletedSpec prog.tags foF foS) := by
  intro args _ g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, vF, vS⟩
  obtain ⟨⟨rfl, hlimF, hlimS⟩, _⟩ := hsPre.elim_pure_left
  let fn := Conn.sourceTU_fn_ngtcp2_conn_tls_handshake_completed
  let connTy : CTy := .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))
  refine with_ptr1_param (pName := "conn") (pTy := connTy) rfl rfl rfl hsPre (fun bid m1 hsW => ?_)
  have hsW' : PCMSt m1 (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
      PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS) F :=
    (hsW.conseq (by pcm_cancel :
      StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
          o + foF < ptrDiffLimit ∧ o + foS < ptrDiffLimit⌝ ∗
         PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
         PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS) ⊢
      ⌜([Val.ptr b (Int64.ofInt (o : Int))] = [.ptr b (Int64.ofInt (o : Int))]) ∧
        o + foF < ptrDiffLimit ∧ o + foS < ptrDiffLimit⌝ ∗
        (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
         PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS))).elim_pure_left.2
  have hreadF : Sem.readVal prog.tags m1 b (Int64.ofInt ((o + foF : Nat) : Int)) (connFieldTy "flags") = some vF :=
    PCMSt.readPointsToRW rfl (hsW'.conseq (by pcm_cancel :
      StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
        PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS ⊢
      PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
        (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
         PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS)))
  have hcanF : Canon (.int .u32) vF := readVal_canon rfl hreadF
  cases vF with
  | «int» kF bvF =>
    simp only [Canon] at hcanF; subst hcanF
    let callEnv := ("conn", bid, connTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)
    have hlk : callEnv.lookup "conn" = some (bid, connTy) := by simp [callEnv, List.lookup]
    change WP prog cfg ext n (.running (.stmt (.block
      [.expr (.assign .orEq (memberChain (.arrow (.var "conn") "flags") []) (.lit 1 .u32 .U .dec none)),
       .ifStmt (memberChain (.arrow (.var "conn") "server") [])
         (.block [.expr (.assign .orEq (memberChain (.arrow (.var "conn") "flags") [])
           (.lit 128 .u32 .U .dec none))])
         none]))
      callEnv [bid] m1 os (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ
    -- Step 1: `conn->flags |= 1U;`
    refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
    refine WP.eval_arrowPath_lval hlk ⟨_, rfl, rfl⟩ rfl hsW' hlimF hspF ?_
    refine WP.of_det rfl ?_
    refine WP.of_exprPure (m' := m1) (mods' := [])
      (es' := .ret (.rval (ofIntCast .u32 1) (.int .u32))
        [.assignRhsF .orEq b (Int64.ofInt ((o + foF : Nat) : Int)) (connFieldTy "flags")]) rfl ?_
    let bv1 : BitVec 32 := BitVec.ofInt 32 (bvF.toNat : Int) ||| BitVec.ofInt 32 ((BitVec.ofInt 32 1).toNat : Int)
    have hbin1 : applyBinary cfg prog.tags m1 .bitOr (.int .u32 bvF) (connFieldTy "flags")
        (ofIntCast .u32 1) (.int .u32) = some (.int .u32 bv1, .int .u32) := rfl
    refine WP.assign_op_pointsToRW (bop := .bitOr) (sk := .int .u32) rfl rfl rfl rfl rfl
      (hsW'.conseq (by pcm_cancel :
        StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bvF) ∗
          PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS ⊢
        PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bvF) ∗
          (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
           PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS)))
      hbin1 (castVal_self_of_canon (ty := connFieldTy "flags") (sk := .int .u32) (v := .int .u32 bv1) rfl rfl) ?_
    intro m2 hs2
    refine WP.discard_pcm (WP.of_det rfl (WP.of_det rfl ?_))
    -- Step 2: `if (conn->server)`
    refine WP.eval_arrowPath_rval hlk ⟨_, rfl, rfl⟩ rfl rfl (sk := .int .i32) rfl
      (hs2.conseq (by pcm_cancel :
        PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv1) ∗
          (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
           PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS) ⊢
        StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS ∗
          PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv1)))
      hlimS hspS ?_
    intro hcanS
    cases vS with
    | «int» kS bvS =>
      simp only [Canon] at hcanS; subst hcanS
      refine WP.branch_int (fun _ => ?_) (fun _ => ?_)
      · -- Then branch: `{ conn->flags |= 128U; }`
        refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
        refine WP.eval_arrowPath_lval hlk ⟨_, rfl, rfl⟩ rfl
          (hs2.conseq (by pcm_cancel :
            PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv1) ∗
              (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
               PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") (.int .i32 bvS)) ⊢
            StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
              (PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv1) ∗
               PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") (.int .i32 bvS))))
          hlimF hspF ?_
        refine WP.of_det rfl ?_
        refine WP.of_exprPure (m' := m2) (mods' := [])
          (es' := .ret (.rval (ofIntCast .u32 128) (.int .u32))
            [.assignRhsF .orEq b (Int64.ofInt ((o + foF : Nat) : Int)) (connFieldTy "flags")]) rfl ?_
        let bv2 : BitVec 32 := BitVec.ofInt 32 (bv1.toNat : Int) ||| BitVec.ofInt 32 ((BitVec.ofInt 32 128).toNat : Int)
        have hbin2 : applyBinary cfg prog.tags m2 .bitOr (.int .u32 bv1) (connFieldTy "flags")
            (ofIntCast .u32 128) (.int .u32) = some (.int .u32 bv2, .int .u32) := rfl
        refine WP.assign_op_pointsToRW (bop := .bitOr) (sk := .int .u32) rfl rfl rfl rfl rfl
          hs2 hbin2 (castVal_self_of_canon (ty := connFieldTy "flags") (sk := .int .u32) (v := .int .u32 bv2) rfl rfl) ?_
        intro m3 hs3
        refine WP.discard_pcm (WP.nop_blockEnd_empty (WP.of_det rfl (WP.nop_blockEnd_empty ?_)))
        have hsFree := PCMSt.free_stackSlot (hs3.conseq (by pcm_cancel :
          PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv2) ∗
            (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
             PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") (.int .i32 bvS)) ⊢
          StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
            (PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv2) ∗
             PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") (.int .i32 bvS))))
        refine WP.nop_callFrame_pcm rfl hsFree (fun hsF => ?_)
        exact hk .void _ os (hsF.conseq (fun _ _ => trivial)) trivial
      · -- Else branch: `.nop`
        refine WP.of_det rfl (WP.nop_blockEnd_empty ?_)
        have hsFree := PCMSt.free_stackSlot (hs2.conseq (by pcm_cancel :
          PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv1) ∗
            (StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
             PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") (.int .i32 bvS)) ⊢
          StackSlot prog.tags bid connTy (.ptr b (Int64.ofInt (o : Int))) ∗
            (PointsToRW prog.tags b (o + foF) (connFieldTy "flags") (.int .u32 bv1) ∗
             PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") (.int .i32 bvS))))
        refine WP.nop_callFrame_pcm rfl hsFree (fun hsF => ?_)
        exact hk .void _ os (hsF.conseq (fun _ _ => trivial)) trivial
    | _ => simp [Canon] at hcanS
  | _ => simp [Canon] at hcanF

/-! ## 6. Master Dispatcher for All 7 `ngtcp2_conn.c` Mutating Setters -/

theorem connSet_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit)
    (hc : c ∈ [
      Conn.ngtcp2_conn_set_keep_alive_timeout_contract,
      Conn.ngtcp2_conn_tls_handshake_completed_contract,
      Conn.ngtcp2_conn_cancel_loss_detection_timer_contract,
      Conn.ngtcp2_conn_set_path_user_data_contract,
      Conn.ngtcp2_conn_set_tls_native_handle_contract,
      Conn.ngtcp2_conn_set_tls_error_contract,
      Conn.ngtcp2_conn_set_tls_alert_contract])
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  obtain ⟨htags, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have runSet2 : ∀ {fn : FnDef} {p2Name f0 : String} {rest : List String}
      {p2Ty fty : CTy} {sk2 : ScalarKind} {foff : Nat},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy.isVoid = true →
      fn.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false) →
      fn.params = [⟨"conn", .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))⟩, ⟨p2Name, p2Ty⟩] →
      p2Name ≠ "conn" →
      c.paramTys = [.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")), p2Ty] →
      (p2Ty.isIntLike = true ∨ p2Ty.isPtr = true) →
      scalarKind? p2Ty = some sk2 →
      fty.unqual = p2Ty.unqual →
      fty.isConst = false →
      fn.body = .block [.expr (.assign .eq (memberChain (.arrow (.var "conn") f0) rest) (.var p2Name))] →
      structPath? baseProg.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, fty) →
      (∀ p a2, args = [p, a2] → ValHasCTy p2Ty a2 →
        c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m [p, a2] = writes [p]) →
      (∀ p a2, args = [p, a2] → ValHasCTy p2Ty a2 →
        StructWritable prog.tags (LibGlobals os0.errnoBlk m0) m p "ngtcp2_conn") →
      (∀ p a2 m', args = [p, a2] → ValHasCTy p2Ty a2 →
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p, a2] .void m' ()) →
      SafetyOblig prog env m0 os0 c m os args := by
    intro fn p2Name f0 rest p2Ty fty sk2 foff hnm hnvC hrt hv hvar hf hp hpar hne hcpar hscal2 hsk2
      hftyU hftyNc hbd hsp hmod hw hpst
    have ⟨p, a2, hargs⟩ : ∃ p a2, args = [p, a2] := by
      rw [hcpar] at hlen
      rcases args with _ | ⟨p, _ | ⟨a2, _ | _⟩⟩ <;> simp at hlen
      exact ⟨p, a2, rfl⟩
    subst hargs
    have hty2 : ValHasCTy p2Ty a2 := hty p2Ty a2 (by rw [hcpar]; simp)
    have hwP := hw p a2 rfl hty2
    have hdisj := hwP.2.2
    obtain ⟨b, o, blk, rfl, hb, hlim, hsField⟩ := of_frameHalf_pointsToAny_structWritable hwP (htags ▸ hsp)
    have hty1 : ValHasCTy (.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) (.ptr b (Int64.ofInt (o : Int))) :=
      valHasCTy_ptr_of_isPtr rfl
    have hcan2 : Canon sk2 a2 := canon_of_valHasCTy_scalar hsk2 hty2
    have hco : coerceCallArgs m (connSet2Spec prog.tags fn foff fty sk2).paramTys false
        ([.ptr b (Int64.ofInt (o : Int)), a2].map (·, .void)) = some [.ptr b (Int64.ofInt (o : Int)), a2] := by
      simpa [connSet2Spec, hpar] using coerceCallArgs_ptr_scalar rfl hscal2 hty1 hty2
    have hlf : stmtOk (fun _ => false) fn.body = true := by
      rw [hbd]; simp only [stmtOk, stmtsOk, exprOk, Bool.and_true]
      exact exprOk_memberChain (fun _ => false) rest (.arrow (.var "conn") f0) rfl
    have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (connSet2Spec prog.tags fn foff fty sk2) :=
      fnValid_of_body hf ⟨rfl, hvar.symm, rfl⟩
        (fun _ => connSet2_body hpar hne ⟨_, rfl, rfl⟩ hsk2 hftyU hftyNc hv hbd (htags ▸ hsp))
    have hsInit : PCMSt m ((connSet2Spec prog.tags fn foff fty sk2).pre (b, o, a2)
        [.ptr b (Int64.ofInt (o : Int)), a2] ∗ pemp)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      hsField.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim, hcan2⟩ (Entails.refl _))))
    refine run_leaf_void_writes1 kept hdisj hnm hnvC hrt hv (hmod _ _ rfl hty2) hf hp rfl rfl hco hlf
      hValid hsInit trivial ?_
    intro _ m' _ _ _ _; exact hpst _ _ m' rfl hty2
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. `ngtcp2_conn_set_keep_alive_timeout`
    have ⟨p, a2, hargs⟩ : ∃ p a2, args = [p, a2] := by
      rcases args with _ | ⟨p, _ | ⟨a2, _ | _⟩⟩ <;> simp [Conn.ngtcp2_conn_set_keep_alive_timeout_contract,
        Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout] at hlen
      exact ⟨p, a2, rfl⟩
    subst hargs
    let durTy : CTy := .typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
    have hty2 : ValHasCTy durTy a2 := hty durTy a2 (by
      change (durTy, a2) ∈ [(.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")), p), (durTy, a2)]; simp)
    obtain ⟨bv2, rfl⟩ := hty2
    have hwP : StructWritable prog.tags (LibGlobals os0.errnoBlk m0) m p "ngtcp2_conn" := hpre
    have hdisj := hwP.2.2
    obtain ⟨foff, hsp⟩ := sp_keep_alive_timeout
    obtain ⟨b, o, blk, rfl, hb, hlim, hsField⟩ := of_frameHalf_pointsToAny_structWritable hwP (htags ▸ hsp)
    have hty1 : ValHasCTy (.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) (.ptr b (Int64.ofInt (o : Int))) :=
      valHasCTy_ptr_of_isPtr rfl
    have hco : coerceCallArgs m
        (connSet2Spec prog.tags Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout foff
          (anonFieldTy (connFieldTy "keep_alive") "timeout") (.int .u64)).paramTys false
        ([.ptr b (Int64.ofInt (o : Int)), .int .u64 bv2].map (·, .void)) =
        some [.ptr b (Int64.ofInt (o : Int)), .int .u64 bv2] := by
      change coerceCallArgs m [.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")), durTy] false
        [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u64 bv2, .void)] =
        some [.ptr b (Int64.ofInt (o : Int)), .int .u64 bv2]
      exact coerceCallArgs_ptr_scalar (t1 := .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))
        (t2 := durTy) rfl (Or.inl rfl) hty1 ⟨bv2, rfl⟩
    have hValid := fnValid_of_body (cfg := strict) (ext := noExt) (hfns ▸ lookup_conn_fn (fn := Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout) (by decide) rfl)
      ⟨rfl, rfl, rfl⟩ (fun _ => set_keep_alive_timeout_body (htags ▸ hsp))
    have hsInit : PCMSt m ((connSet2Spec prog.tags Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout foff
        (anonFieldTy (connFieldTy "keep_alive") "timeout") (.int .u64)).pre (b, o, .int .u64 bv2)
        [.ptr b (Int64.ofInt (o : Int)), .int .u64 bv2] ∗ pemp)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      hsField.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim, rfl⟩ (Entails.refl _))))
    refine run_leaf_void_writes1 kept hdisj rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl hco (by decide) hValid hsInit trivial ?_
    intro _ _ _ _ _ _; trivial
  · -- 2. `ngtcp2_conn_tls_handshake_completed`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have hmv : StructMutValid prog.tags (LibGlobals os0.errnoBlk m0) m p "ngtcp2_conn" := hpre
    have hdisj := hmv.2.2
    obtain ⟨foF, foS, hflF, hflS, hord⟩ := flags_before_server
    have hord' : foF + sizeofTy prog.tags (connFieldTy "flags") ≤ foS := by
      have hsz4 : sizeofTy prog.tags (connFieldTy "flags") = 4 :=
        sizeofTy_scalar prog.tags (ty := connFieldTy "flags") (sk := .int .u32) rfl
      omega
    obtain ⟨b, o, vF, vS, R, rfl, hlimF, hlimS, hs2⟩ :=
      structMutValid_two_fields_pcm hmv (htags ▸ hflF) (htags ▸ hflS) hord' rfl rfl
    have hspF : structPath? prog.tags (.structTy "ngtcp2_conn") ["flags"] = some (foF, connFieldTy "flags") :=
      structPath?_one (Or.inl ⟨"ngtcp2_conn", rfl⟩) (htags ▸ hflF)
    have hspS : structPath? prog.tags (.structTy "ngtcp2_conn") ["server"] = some (foS, connFieldTy "server") :=
      structPath?_one (Or.inl ⟨"ngtcp2_conn", rfl⟩) (htags ▸ hflS)
    have hco : coerceCallArgs m (tlsHsCompletedSpec prog.tags foF foS).paramTys false
        ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) = some [.ptr b (Int64.ofInt (o : Int))] := by
      change coerceCallArgs m [.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))] false
        [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))]
      exact coerceCallArgs_ptr1 (t := .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hValid := fnValid_of_body (cfg := strict) (ext := noExt) (hfns ▸ lookup_conn_fn (fn := Conn.sourceTU_fn_ngtcp2_conn_tls_handshake_completed) (by decide) rfl)
      ⟨rfl, rfl, rfl⟩ (fun _ => tls_hs_completed_body hspF hspS)
    have hsInit : PCMSt m ((tlsHsCompletedSpec prog.tags foF foS).pre (b, o, vF, vS)
        [.ptr b (Int64.ofInt (o : Int))] ∗ R)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      hs2.conseq (by
        have h1 : PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
            PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS ∗ R ⊢
            (PointsToRW prog.tags b (o + foF) (connFieldTy "flags") vF ∗
             PointsTo prog.tags b (o + foS) Frac.full (connFieldTy "server") vS) ∗ R := by pcm_cancel
        exact h1.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlimF, hlimS⟩ (Entails.refl _))))
    refine run_leaf_void_writes1 kept hdisj rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl hco (by decide) hValid hsInit trivial ?_
    intro _ _ _ _ _ _; trivial
  · -- 3. `ngtcp2_conn_cancel_loss_detection_timer`
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (show args.length = 1 from hlen)
    have hwP : StructWritable prog.tags (LibGlobals os0.errnoBlk m0) m p "ngtcp2_conn" := hpre
    have hdisj := hwP.2.2
    obtain ⟨foff, hsp⟩ := sp_cstat_ldt
    obtain ⟨b, o, blk, rfl, hb, hlim, hsField⟩ := of_frameHalf_pointsToAny_structWritable hwP (htags ▸ hsp)
    have hco : coerceCallArgs m
        (connSet1Spec prog.tags Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer foff
          (cstatFieldTy "loss_detection_timer")).paramTys false
        ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) = some [.ptr b (Int64.ofInt (o : Int))] := by
      change coerceCallArgs m [.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))] false
        [(.ptr b (Int64.ofInt (o : Int)), .void)] = some [.ptr b (Int64.ofInt (o : Int))]
      exact coerceCallArgs_ptr1 (t := .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hValid := fnValid_of_body (cfg := strict) (ext := noExt) (hfns ▸ lookup_conn_fn (fn := Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer) (by decide) rfl)
      ⟨rfl, rfl, rfl⟩ (fun _ => cancel_ldt_body (htags ▸ hsp))
    have hsInit : PCMSt m ((connSet1Spec prog.tags Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer foff
        (cstatFieldTy "loss_detection_timer")).pre (b, o) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) :=
      hsField.conseq ((psep_emp_right _).mpr.trans (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _))))
    refine run_leaf_void_writes1 kept hdisj rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl hco (by decide) hValid hsInit trivial ?_
    intro _ _ _ _ _ _; trivial
  · -- 4. `ngtcp2_conn_set_path_user_data`
    obtain ⟨foff, hsp⟩ := sp_dcid_current_ps_path_user_data
    exact runSet2 (fn := Conn.sourceTU_fn_ngtcp2_conn_set_path_user_data) (sk2 := .ptr)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl (by decide) rfl (Or.inr rfl) rfl rfl rfl rfl hsp
      (fun _ _ _ _ => rfl) (fun _ _ h _ => by subst h; exact hpre) (fun _ _ _ _ _ => trivial)
  · -- 5. `ngtcp2_conn_set_tls_native_handle`
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_native_handle
    exact runSet2 (fn := Conn.sourceTU_fn_ngtcp2_conn_set_tls_native_handle) (sk2 := .ptr)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl (by decide) rfl (Or.inr rfl) rfl rfl rfl rfl hsp
      (fun _ _ _ _ => rfl) (fun _ _ h _ => by subst h; exact hpre) (fun _ _ _ _ _ => trivial)
  · -- 6. `ngtcp2_conn_set_tls_error`
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_error
    exact runSet2 (fn := Conn.sourceTU_fn_ngtcp2_conn_set_tls_error) (sk2 := .int .i32)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl hsp
      (fun _ _ _ hv => by obtain ⟨_, rfl⟩ := hv; rfl)
      (fun _ _ h hv => by subst h; obtain ⟨_, rfl⟩ := hv; exact hpre)
      (fun _ _ _ _ hv => by obtain ⟨_, rfl⟩ := hv; trivial)
  · -- 7. `ngtcp2_conn_set_tls_alert`
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_alert
    exact runSet2 (fn := Conn.sourceTU_fn_ngtcp2_conn_set_tls_alert) (sk2 := .int .u8)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl hsp
      (fun _ _ _ hv => by obtain ⟨_, rfl⟩ := hv; rfl)
      (fun _ _ h hv => by subst h; obtain ⟨_, rfl⟩ := hv; exact hpre)
      (fun _ _ _ _ hv => by obtain ⟨_, rfl⟩ := hv; trivial)

end Ngtcp2.Proof
