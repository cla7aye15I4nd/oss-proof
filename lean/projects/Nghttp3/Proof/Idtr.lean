import Nghttp3.Proof.Init
import VCGen.AutoCore

/-!
# Verification of `lib/nghttp3_idtr.c`

Proves **all 5 functions** of `lib/nghttp3_idtr.c` compositionally against abstract `CallSpec`s for
`nghttp3_gaptr_{init,free,push,is_pushed}`:

1. `id_from_stream_id` (`id_from_stream_id_body`, `idFromStreamIdSpec`)
2. `nghttp3_idtr_init` (`idtr_init_body`)
3. `nghttp3_idtr_free` (`idtr_free_body`)
4. `nghttp3_idtr_is_open` (`idtr_is_open_body`)
5. `nghttp3_idtr_open` (`idtr_open_body`)
-/

namespace Nghttp3.Proof.Idtr

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Spec Nghttp3.Lib.Idtr

private abbrev i64sTy := CTy.typedef "int64_t" (CTy.typedef "__int64_t" (.int .i64))
private abbrev u64sTy := CTy.typedef "uint64_t" (CTy.typedef "__uint64_t" (.int .u64))
private abbrev memTy := CTy.typedef "nghttp3_mem" (.structTy "nghttp3_mem")
private abbrev gaptrTy := CTy.typedef "nghttp3_gaptr" (.structTy "nghttp3_gaptr")
private abbrev idtrTy := CTy.typedef "nghttp3_idtr" (.structTy "nghttp3_idtr")

private def streamIdShift (sid : BitVec IntKind.i64.bits) : BitVec IntKind.u64.bits :=
  BitVec.ofInt IntKind.u64.bits (sid.sshiftRight 2).toInt

/-! ## 1. `id_from_stream_id` -/

theorem id_from_stream_id_body (prog : Prog) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) idtrTU_fn_id_from_stream_id
      (annotateCStmt {} idtrTU_fn_id_from_stream_id.body)
      (fun _ _ args => ∃ sid : BitVec IntKind.i64.bits, args = [.int .i64 sid])
      (fun m os args rv m' os' => ∃ sid : BitVec IntKind.i64.bits, args = [.int .i64 sid] ∧
        rv = .int .u64 (streamIdShift sid) ∧
        (∀ b, m'.blocks b = m.blocks b) ∧ m.nextBlock ≤ m'.nextBlock ∧ os' = os) := by
  rintro m os args _ _ ⟨sid, rfl⟩
  dsimp only [idtrTU_fn_id_from_stream_id, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 6 vc_unfold
  have hsh : (BitVec.ofInt IntKind.i32.bits 2).toInt.toNat = 2 := rfl
  refine ⟨by decide, sid, rfl, ?_, Nat.le_refl _⟩
  simp only [streamIdShift, hsh]

def idFromStreamIdSpec (prog : Prog)
    (hfn : prog.fns "id_from_stream_id" = some idtrTU_fn_id_from_stream_id) :
    CallSpec prog strict Libc.ExtStep :=
  CallSpec.of_vcFn (SpecEnv.empty prog strict Libc.ExtStep) idtrTU_fn_id_from_stream_id
    (annotateCStmt {} idtrTU_fn_id_from_stream_id.body)
    (fun _ _ args => ∃ sid : BitVec IntKind.i64.bits, args = [.int .i64 sid])
    (fun m os args rv m' os' => ∃ sid : BitVec IntKind.i64.bits, args = [.int .i64 sid] ∧
      rv = .int .u64 (streamIdShift sid) ∧
      (∀ b, m'.blocks b = m.blocks b) ∧ m.nextBlock ≤ m'.nextBlock ∧ os' = os)
    hfn (erase_annotateCStmt {} _)
    (fun p hp => by
      change p ∈ [⟨"stream_id", i64sTy⟩] at hp
      rw [List.mem_singleton] at hp; subst hp; rfl)
    (Or.inl rfl)
    (fun _ _ _ _ _ _ _ hle heq ⟨sid, h1, h2, hblks, hnb, hos⟩ =>
      ⟨sid, h1, h2, fun b => (heq b).trans (hblks b), Nat.le_trans hnb hle, hos⟩)
    (fun _ _ _ _ _ _ hpre => hpre)
    (fun ⟨_, _, _, hblks, hnb, _⟩ => ⟨hnb, fun b blk hb _ => (hblks b).trans hb⟩)
    (fun bs hnb_c hnone hother _ _ _ ⟨sid, h1, h2, hblks, hnb, hos⟩ => by
      refine ⟨sid, h1, h2, fun b => ?_, Nat.le_trans hnb_c hnb, hos⟩
      unfold dropBlks
      by_cases hmem : b ∈ bs
      · simp [hmem, hnone b hmem]
      · simp [hmem, hblks b, hother b hmem])
    (id_from_stream_id_body prog)

/-! ## Helpers -/

private theorem idFromStreamId_spec_eq (prog : Prog)
    (hfn : prog.fns "id_from_stream_id" = some idtrTU_fn_id_from_stream_id)
    (rest : SpecEnv prog strict Libc.ExtStep) :
    Option.map CallSpec.toCallContract
      (SpecEnv.insert (idFromStreamIdSpec prog hfn) rest "id_from_stream_id") =
      some
        { sym := "id_from_stream_id"
          paramTys := [i64sTy]
          retTy := u64sTy
          variadic := false
          pre := fun _ _ args => ∃ sid : BitVec IntKind.i64.bits, args = [.int .i64 sid]
          post := fun m os args rv m' os' => ∃ sid : BitVec IntKind.i64.bits, args = [.int .i64 sid] ∧
            rv = .int .u64 (streamIdShift sid) ∧
            (∀ b, m'.blocks b = m.blocks b) ∧ m.nextBlock ≤ m'.nextBlock ∧ os' = os
          pre_mono := @(idFromStreamIdSpec prog hfn).pre_mono
          post_stack := @(idFromStreamIdSpec prog hfn).post_stack
          post_drop := @(idFromStreamIdSpec prog hfn).post_drop } := by
  simp only [SpecEnv.insert_apply, idFromStreamIdSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
    idtrTU_fn_id_from_stream_id, beq_self_eq_true, ↓reduceIte, Option.map_some, List.map]

private theorem coerce_i64 (m : Mem) (v : BitVec IntKind.i64.bits) :
    coerceCallArgs m [i64sTy] false [(.int .i64 v, .int .i64)] = some [.int .i64 v] := by
  unfold coerceCallArgs
  simp [castVal, ofIntCast, CTy.unqual, CTy.intKind?, CTy.isVoid, IntKind.signed]

private theorem coerce_ptr_mem (m : Mem) (b : BlockId) (off : Int64) (memPtr : Val)
    (hmem : ValScalarTyped (.ptr (.const_ memTy)) memPtr) :
    coerceCallArgs m [.ptr gaptrTy, .ptr (.const_ memTy)] false
      [(.ptr b off, .ptr gaptrTy), (memPtr, .ptr (.const_ memTy))] =
      some [.ptr b off, memPtr] := by
  unfold coerceCallArgs
  rcases hmem with rfl | ⟨bm, om, rfl⟩ <;>
    simp [castVal, CTy.unqual, CTy.intKind?, CTy.isVoid]

private theorem coerce_ptr_u64_u64 (m : Mem) (el el' : CTy) (b : BlockId) (off : Int64)
    (q : BitVec IntKind.u64.bits) :
    coerceCallArgs m [.ptr el, u64sTy, u64sTy] false
      [(.ptr b off, .ptr el'), (.int .u64 q, .int .u64), (.int .i32 (BitVec.ofInt IntKind.i32.bits 1), .int .i32)] =
      some [.ptr b off, .int .u64 q, .int .u64 1] := by
  unfold coerceCallArgs
  simp [castVal, ofIntCast, CTy.unqual, CTy.intKind?, CTy.isVoid, IntKind.signed]
  rfl

private theorem vcCast_i32 (m : Mem) (v : BitVec IntKind.i32.bits) (K : Val → CTy → Prop) :
    vcCast m (.int .i32) (.int .i32 v) K ↔ K (.int .i32 v) (.int .i32) := by
  unfold vcCast vcPureCast?
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, ofIntCast,
    valIntNum, IntKind.signed, BitVec.ofInt_toInt]

private theorem sizeof_u64_lt {tags : TypeEnv} (hsz : sizeofTy tags u64sTy = 8) :
    max 1 (sizeofTy tags u64sTy) < ptrDiffLimit := by
  rw [hsz]; decide

private theorem alignof_u64_pos {tags : TypeEnv} (hal : alignofTy tags u64sTy = 8) :
    0 < max 1 (alignofTy tags u64sTy) := by
  rw [hal]; decide

/-! ## 2. `nghttp3_idtr_init` -/

theorem idtr_init_body (prog : Prog)
    (gapInit : CallSpec prog strict Libc.ExtStep)
    (hGI_sym : gapInit.sym = "nghttp3_gaptr_init")
    (hGI_ret : gapInit.retTy = .void)
    (hGI_params : gapInit.paramTys = [.ptr gaptrTy, .ptr (.const_ memTy)])
    (hGI_va : gapInit.variadic = false)
    (hpGI : prog.fnProtos "nghttp3_gaptr_init" = some (.void, [.ptr gaptrTy, .ptr (.const_ memTy)], false))
    (hlookGI : (prog.fnStatics "nghttp3_idtr_init" ++ prog.globalEnv).lookup "nghttp3_gaptr_init" = none)
    (henumGI : enumConst? prog.tags "nghttp3_gaptr_init" = none)
    (hflGap : fieldLayout? prog.tags idtrTy "gap" = some (0, gaptrTy)) :
    vcFn prog strict
      (SpecEnv.insert gapInit (SpecEnv.empty prog strict Libc.ExtStep))
      idtrTU_fn_nghttp3_idtr_init
      (annotateCStmt {} idtrTU_fn_nghttp3_idtr_init.body)
      (fun m os args => ∃ b off memPtr, args = [.ptr b off, memPtr] ∧
        ValScalarTyped (.ptr (.const_ memTy)) memPtr ∧
        gapInit.pre m os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), memPtr])
      (fun m os args rv m' os' => ∃ b off memPtr, args = [.ptr b off, memPtr] ∧
        rv = .void ∧
        ∃ rv0, gapInit.post m os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), memPtr] rv0 m' os') := by
  rintro m os args _ _ ⟨b, off, memPtr, rfl, hmemTy, hpre⟩
  dsimp only [idtrTU_fn_nghttp3_idtr_init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  iterate 6 vc_unfold
  rw [hlookGI, henumGI, hpGI]; dsimp only
  have hspec : SpecEnv.insert gapInit (SpecEnv.empty prog strict Libc.ExtStep) "nghttp3_gaptr_init" = some gapInit := by
    simp [SpecEnv.insert_apply, hGI_sym]
  rw [hspec]; dsimp only [Option.map, CallSpec.toCallContract]
  rw [hGI_sym, hGI_ret, hGI_params, hGI_va]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 3 vc_unfold
  rw [hflGap]; dsimp only [addressOf, bindingFn?, Option.getD_none]
  have hmemDef : memPtr ≠ .undef := by rcases hmemTy with rfl | ⟨_, _, rfl⟩ <;> intro h <;> cases h
  refine ⟨hmemDef, ?_⟩
  have hco := coerce_ptr_mem m b (Int64.ofInt (off.toInt + (0 : Nat))) memPtr hmemTy
  rw [hco]; dsimp only
  refine ⟨hpre, fun rv0 m' os' hpost => ?_⟩
  exact ⟨b, off, memPtr, rfl, rv0, hpost⟩

/-! ## 3. `nghttp3_idtr_free` -/

theorem idtr_free_body (prog : Prog)
    (gapFree : CallSpec prog strict Libc.ExtStep)
    (hGF_sym : gapFree.sym = "nghttp3_gaptr_free")
    (hGF_ret : gapFree.retTy = .void)
    (hGF_params : gapFree.paramTys = [.ptr gaptrTy])
    (hGF_va : gapFree.variadic = false)
    (hpGF : prog.fnProtos "nghttp3_gaptr_free" = some (.void, [.ptr gaptrTy], false))
    (hlookGF : (prog.fnStatics "nghttp3_idtr_free" ++ prog.globalEnv).lookup "nghttp3_gaptr_free" = none)
    (henumGF : enumConst? prog.tags "nghttp3_gaptr_free" = none)
    (hflGap : fieldLayout? prog.tags idtrTy "gap" = some (0, gaptrTy)) :
    vcFn prog strict
      (SpecEnv.insert gapFree (SpecEnv.empty prog strict Libc.ExtStep))
      idtrTU_fn_nghttp3_idtr_free
      (annotateCStmt {} idtrTU_fn_nghttp3_idtr_free.body)
      (fun m os args =>
        args = [.null] ∨
        ∃ b off, args = [.ptr b off] ∧ gapFree.pre m os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat)))])
      (fun m os args rv m' os' => rv = .void ∧
        ((args = [.null] ∧ m' = m ∧ os' = os) ∨
         ∃ b off, args = [.ptr b off] ∧
           ∃ rv0, gapFree.post m os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat)))] rv0 m' os')) := by
  rintro m os args _ _ hpre
  rcases hpre with rfl | ⟨b, off, rfl, hpreG⟩
  · dsimp only [idtrTU_fn_nghttp3_idtr_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    iterate 8 vc_unfold
    refine ⟨fun _ => Or.inl trivial, fun h => absurd (by decide) h⟩
  · dsimp only [idtrTU_fn_nghttp3_idtr_free, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
      fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
      List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
    iterate 8 vc_unfold
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hlookGF, henumGF, hpGF]; dsimp only
    have hspec : SpecEnv.insert gapFree (SpecEnv.empty prog strict Libc.ExtStep) "nghttp3_gaptr_free" = some gapFree := by
      simp [SpecEnv.insert_apply, hGF_sym]
    rw [hspec]; dsimp only [Option.map, CallSpec.toCallContract]
    rw [hGF_sym, hGF_ret, hGF_params, hGF_va]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [hflGap]; dsimp only [addressOf, bindingFn?, Option.getD_none]
    have hco : coerceCallArgs m [.ptr gaptrTy] false [(.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .ptr gaptrTy)] =
        some [.ptr b (Int64.ofInt (off.toInt + (0 : Nat)))] := by
      unfold coerceCallArgs; simp [castVal, CTy.unqual, CTy.intKind?, CTy.isVoid]
    rw [hco]; dsimp only
    refine ⟨hpreG, fun rv0 m' os' hpost => Or.inr ⟨b, off, rfl, rv0, hpost⟩⟩

/-! ## 4. `nghttp3_idtr_is_open` -/

theorem idtr_is_open_body (prog : Prog)
    (hfId : prog.fns "id_from_stream_id" = some idtrTU_fn_id_from_stream_id)
    (hpId : prog.fnProtos "id_from_stream_id" = some (u64sTy, [i64sTy], false))
    (hlookId : (prog.fnStatics "nghttp3_idtr_is_open" ++ prog.globalEnv).lookup "id_from_stream_id" = none)
    (henumId : enumConst? prog.tags "id_from_stream_id" = none)
    (gapIsPushed : CallSpec prog strict Libc.ExtStep)
    (hGIP_sym : gapIsPushed.sym = "nghttp3_gaptr_is_pushed")
    (hGIP_ret : gapIsPushed.retTy = .int .i32)
    (hGIP_params : gapIsPushed.paramTys = [.ptr (.const_ gaptrTy), u64sTy, u64sTy])
    (hGIP_va : gapIsPushed.variadic = false)
    (hpGIP : prog.fnProtos "nghttp3_gaptr_is_pushed" = some (.int .i32, [.ptr (.const_ gaptrTy), u64sTy, u64sTy], false))
    (hlookGIP : (prog.fnStatics "nghttp3_idtr_is_open" ++ prog.globalEnv).lookup "nghttp3_gaptr_is_pushed" = none)
    (henumGIP : enumConst? prog.tags "nghttp3_gaptr_is_pushed" = none)
    (hflGap : fieldLayout? prog.tags (.const_ idtrTy) "gap" = some (0, .const_ gaptrTy))
    (hszU64 : sizeofTy prog.tags u64sTy = 8)
    (halU64 : alignofTy prog.tags u64sTy = 8)
    (hpre_blks : ∀ m1 m2 os args, (∀ b, m2.blocks b = m1.blocks b) → gapIsPushed.pre m1 os args → gapIsPushed.pre m2 os args)
    (hpost_i32 : ∀ m1 os1 args rv m2 os2, gapIsPushed.post m1 os1 args rv m2 os2 → ∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v) :
    let specs := SpecEnv.insert (idFromStreamIdSpec prog hfId)
      (SpecEnv.insert gapIsPushed (SpecEnv.empty prog strict Libc.ExtStep))
    vcFn prog strict specs
      idtrTU_fn_nghttp3_idtr_is_open
      (annotateCStmt {} idtrTU_fn_nghttp3_idtr_is_open.body)
      (fun m os args => ∃ b off sid, args = [.ptr b off, .int .i64 sid] ∧
        gapIsPushed.pre m os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .int .u64 (streamIdShift sid), .int .u64 1])
      (fun m os args rv m' os' => ∃ b off sid m1, args = [.ptr b off, .int .i64 sid] ∧
        (∀ x, m1.blocks x = m.blocks x) ∧
        gapIsPushed.post m1 os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .int .u64 (streamIdShift sid), .int .u64 1] rv m' os') := by
  intro specs
  rintro m os args _ _ ⟨b, off, sid, rfl, hpreG⟩
  dsimp only [idtrTU_fn_nghttp3_idtr_is_open, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  iterate 6 vc_unfold
  refine ⟨sizeof_u64_lt hszU64, alignof_u64_pos halU64, ?_⟩
  rw [hlookId, henumId, hpId]; dsimp only [specs]
  rw [idFromStreamId_spec_eq prog hfId]; dsimp only
  simp only [CTy.unqual, List.map, true_and]
  rw [coerce_i64]; dsimp only
  refine ⟨⟨sid, rfl⟩, ?_⟩
  rintro rv1 m1 os1 ⟨sid', hsid', rfl, hblks1, _, hos1⟩
  subst os1
  injection hsid' with hsid1; injection hsid1 with _ hsid2; cases hsid2
  iterate 5 vc_unfold
  refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
  subst bv'
  rw [hlookGIP, henumGIP, hpGIP]; dsimp only
  have hspecG : SpecEnv.insert (idFromStreamIdSpec prog hfId)
      (SpecEnv.insert gapIsPushed (SpecEnv.empty prog strict Libc.ExtStep)) "nghttp3_gaptr_is_pushed" =
      some gapIsPushed := by
    simp [SpecEnv.insert_apply, idFromStreamIdSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
      idtrTU_fn_id_from_stream_id, hGIP_sym]
  rw [hspecG]; dsimp only [Option.map, CallSpec.toCallContract]
  rw [hGIP_sym, hGIP_ret, hGIP_params, hGIP_va]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [hflGap]; dsimp only [addressOf, bindingFn?, Option.getD_none]
  rw [coerce_ptr_u64_u64 m1 (.const_ gaptrTy) (.const_ gaptrTy)]; dsimp only
  refine ⟨hpre_blks m m1 os _ hblks1 hpreG, fun rv2 m2 os2 hpost2 => ?_⟩
  obtain ⟨v2, rfl⟩ := hpost_i32 _ _ _ _ _ _ hpost2
  rw [vcCast_i32]
  exact ⟨b, off, sid, m1, rfl, hblks1, hpost2⟩

/-! ## 5. `nghttp3_idtr_open` -/

theorem idtr_open_body (prog : Prog)
    (hfId : prog.fns "id_from_stream_id" = some idtrTU_fn_id_from_stream_id)
    (hpId : prog.fnProtos "id_from_stream_id" = some (u64sTy, [i64sTy], false))
    (hlookId : (prog.fnStatics "nghttp3_idtr_open" ++ prog.globalEnv).lookup "id_from_stream_id" = none)
    (henumId : enumConst? prog.tags "id_from_stream_id" = none)
    (gapIsPushed gapPush : CallSpec prog strict Libc.ExtStep)
    (hGIP_sym : gapIsPushed.sym = "nghttp3_gaptr_is_pushed")
    (hGIP_ret : gapIsPushed.retTy = .int .i32)
    (hGIP_params : gapIsPushed.paramTys = [.ptr (.const_ gaptrTy), u64sTy, u64sTy])
    (hGIP_va : gapIsPushed.variadic = false)
    (hpGIP : prog.fnProtos "nghttp3_gaptr_is_pushed" = some (.int .i32, [.ptr (.const_ gaptrTy), u64sTy, u64sTy], false))
    (hlookGIP : (prog.fnStatics "nghttp3_idtr_open" ++ prog.globalEnv).lookup "nghttp3_gaptr_is_pushed" = none)
    (henumGIP : enumConst? prog.tags "nghttp3_gaptr_is_pushed" = none)
    (hGP_sym : gapPush.sym = "nghttp3_gaptr_push")
    (hGP_ret : gapPush.retTy = .int .i32)
    (hGP_params : gapPush.paramTys = [.ptr gaptrTy, u64sTy, u64sTy])
    (hGP_va : gapPush.variadic = false)
    (hpGP : prog.fnProtos "nghttp3_gaptr_push" = some (.int .i32, [.ptr gaptrTy, u64sTy, u64sTy], false))
    (hlookGP : (prog.fnStatics "nghttp3_idtr_open" ++ prog.globalEnv).lookup "nghttp3_gaptr_push" = none)
    (henumGP : enumConst? prog.tags "nghttp3_gaptr_push" = none)
    (hflGap : fieldLayout? prog.tags idtrTy "gap" = some (0, gaptrTy))
    (hszU64 : sizeofTy prog.tags u64sTy = 8)
    (halU64 : alignofTy prog.tags u64sTy = 8)
    (hpre_blks : ∀ m1 m2 os args, (∀ b, m2.blocks b = m1.blocks b) → gapIsPushed.pre m1 os args → gapIsPushed.pre m2 os args)
    (hpost_to_push : ∀ m1 os1 b off q rv m2 os2,
      gapIsPushed.post m1 os1 [.ptr b off, .int .u64 q, .int .u64 1] rv m2 os2 →
      (∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v) ∧
      (rv = .int .i32 0 → gapPush.pre m2 os2 [.ptr b off, .int .u64 q, .int .u64 1]))
    (hpush_i32 : ∀ m1 os1 args rv m2 os2, gapPush.post m1 os1 args rv m2 os2 → ∃ v : BitVec IntKind.i32.bits, rv = .int .i32 v) :
    let specs := SpecEnv.insert (idFromStreamIdSpec prog hfId)
      (SpecEnv.insert gapIsPushed
        (SpecEnv.insert gapPush (SpecEnv.empty prog strict Libc.ExtStep)))
    vcFn prog strict specs
      idtrTU_fn_nghttp3_idtr_open
      (annotateCStmt {} idtrTU_fn_nghttp3_idtr_open.body)
      (fun m os args => ∃ b off sid, args = [.ptr b off, .int .i64 sid] ∧
        gapIsPushed.pre m os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .int .u64 (streamIdShift sid), .int .u64 1])
      (fun m os args rv m' os' => ∃ b off sid m1, args = [.ptr b off, .int .i64 sid] ∧
        (∀ x, m1.blocks x = m.blocks x) ∧
        ((∃ v : BitVec IntKind.i32.bits, v ≠ 0 ∧
            gapIsPushed.post m1 os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .int .u64 (streamIdShift sid), .int .u64 1] (.int .i32 v) m' os' ∧
            rv = .int .i32 (BitVec.ofInt IntKind.i32.bits (-104))) ∨
         (∃ m2 os2,
            gapIsPushed.post m1 os [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .int .u64 (streamIdShift sid), .int .u64 1] (.int .i32 0) m2 os2 ∧
            gapPush.post m2 os2 [.ptr b (Int64.ofInt (off.toInt + (0 : Nat))), .int .u64 (streamIdShift sid), .int .u64 1] rv m' os'))) := by
  intro specs
  rintro m os args _ _ ⟨b, off, sid, rfl, hpreG⟩
  dsimp only [idtrTU_fn_nghttp3_idtr_open, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  iterate 6 vc_unfold
  refine ⟨sizeof_u64_lt hszU64, alignof_u64_pos halU64, ?_⟩
  rw [hlookId, henumId, hpId]; dsimp only [specs]
  rw [idFromStreamId_spec_eq prog hfId]; dsimp only
  simp only [CTy.unqual, List.map, true_and]
  rw [coerce_i64]; dsimp only
  refine ⟨⟨sid, rfl⟩, ?_⟩
  rintro rv1 m1 os1 ⟨sid', hsid', rfl, hblks1, _, hos1⟩
  subst os1
  injection hsid' with hsid1; injection hsid1 with _ hsid2; cases hsid2
  iterate 6 vc_unfold
  refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
  subst bv'
  rw [hlookGIP, henumGIP, hpGIP]; dsimp only
  have hspecGIP : SpecEnv.insert (idFromStreamIdSpec prog hfId)
      (SpecEnv.insert gapIsPushed (SpecEnv.insert gapPush (SpecEnv.empty prog strict Libc.ExtStep)))
      "nghttp3_gaptr_is_pushed" = some gapIsPushed := by
    simp [SpecEnv.insert_apply, idFromStreamIdSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
      idtrTU_fn_id_from_stream_id, hGIP_sym]
  rw [hspecGIP]; dsimp only [Option.map, CallSpec.toCallContract]
  rw [hGIP_sym, hGIP_ret, hGIP_params, hGIP_va]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [hflGap]; dsimp only [addressOf, bindingFn?, Option.getD_none]
  rw [coerce_ptr_u64_u64 m1 (.const_ gaptrTy) gaptrTy]; dsimp only
  refine ⟨hpre_blks m m1 os _ hblks1 hpreG, fun rv2 m2 os2 hpost2 => ?_⟩
  obtain ⟨⟨v2, rfl⟩, hpush_pre⟩ := hpost_to_push m1 os b (Int64.ofInt (off.toInt + (0 : Nat))) (streamIdShift sid) rv2 m2 os2 hpost2
  by_cases hv0 : v2 = 0
  · subst hv0
    dsimp only [vcBranch, vcTruthy]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    iterate 5 vc_unfold
    rw [hlookGP, henumGP, hpGP]; dsimp only
    have hspecGP : SpecEnv.insert (idFromStreamIdSpec prog hfId)
        (SpecEnv.insert gapIsPushed (SpecEnv.insert gapPush (SpecEnv.empty prog strict Libc.ExtStep)))
        "nghttp3_gaptr_push" = some gapPush := by
      simp [SpecEnv.insert_apply, idFromStreamIdSpec, CallSpec.of_vcFn, CallSpec.of_vcFn_frame,
        idtrTU_fn_id_from_stream_id, hGIP_sym, hGP_sym]
    rw [hspecGP]; dsimp only [Option.map, CallSpec.toCallContract]
    rw [hGP_sym, hGP_ret, hGP_params, hGP_va]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [coerce_ptr_u64_u64 m2 gaptrTy gaptrTy]; dsimp only
    refine ⟨hpush_pre rfl, fun rv3 m3 os3 hpost3 => ?_⟩
    obtain ⟨v3, rfl⟩ := hpush_i32 _ _ _ _ _ _ hpost3
    rw [vcCast_i32]
    exact ⟨b, off, sid, m1, rfl, hblks1, Or.inr ⟨m2, os2, hpost2, hpost3⟩⟩
  · dsimp only [vcBranch, vcTruthy]
    refine ⟨fun _ => ?_, fun h => absurd hv0 h⟩
    iterate 5 vc_unfold
    refine ⟨⟨by decide, by decide⟩, b, off, sid, m1, rfl, hblks1, Or.inl ⟨v2, hv0, hpost2, ?_⟩⟩
    rfl

end Nghttp3.Proof.Idtr
