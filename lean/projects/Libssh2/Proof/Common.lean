import Libssh2.Proof.Init
import Libssh2.Proof.PCMHelpers
import Libssh2.Proof.LoopFreeTerm

/-!
# Shared `StructObj` / `OptStruct` / `Call` Proof Combinators for `Libssh2`
-/

namespace Libssh2.Proof.Common

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen VCGen.Call SepLogic.PCM
open Libssh2.Spec Libssh2.Proof Libssh2.Proof.PCM Libssh2.Proof.LoopFreeTerm

/-! ## 1. Arithmetic & Memory Helpers -/

theorem int64_ofNat_toInt_lt {n : Nat} (hlt : n < ptrDiffLimit) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  have hlt' : n < 2 ^ 63 := hlt
  change (BitVec.ofInt 64 (n : Int)).toInt = (n : Int)
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have h1 : (n : Int) % (2 ^ 64 : Nat) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]; split <;> omega

theorem int64_add_off_eq {off : Int64} {foff : Nat} (hlo : 0 ≤ off.toInt) :
    Int64.ofInt (off.toInt + (foff : Int)) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
  congr 1; omega

theorem of_structObj_field {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {st : String} {path : List String} {b : BlockId} {off : Int64} {foff : Nat} {fty : CTy}
    (hobj : StructObj tags m st (.ptr b off))
    (hmp : memberPath? tags (.structTy st) path = some (foff, fty))
    (hval : isValueTy fty = true)
    (hfit : foff ≤ sizeofTy tags (.structTy st)) :
    ∃ v blk, m.blocks b = some blk ∧ 0 ≤ off.toInt ∧
      off.toInt.toNat + foff < ptrDiffLimit ∧
      readPath? tags m (.ptr b off) st path = some v ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty = some v ∧
      PCMSt m (PointsTo tags b (off.toInt.toNat + foff) Frac.half fty.stripConst v)
        (frameHalfPCM m allowed) := by
  obtain ⟨b', off', blk, heq, hmb, hin, _, hall⟩ := hobj
  injection heq with hb ho; subst hb ho
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  have hlim : off.toInt.toNat + foff < ptrDiffLimit := by have := blk.sizeLt; omega
  have hrSome := hall path foff fty hmp hval
  rcases Option.isSome_iff_exists.mp hrSome with ⟨v, hrv⟩
  have hadd : Int64.ofInt (off.toInt + (foff : Int)) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) :=
    int64_add_off_eq hlo
  have hrv' : Sem.readVal tags m b (Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int)) fty = some v := by
    rwa [← hadd]
  obtain ⟨blk', hmb', _, _, _, hs⟩ := of_frameHalf_readVal (allowed := allowed) hval hrv'
  rw [hmb, Option.some.injEq] at hmb'; subst hmb'
  have htoNat : (Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int)).toInt.toNat = off.toInt.toNat + foff := by
    rw [int64_ofNat_toInt_lt hlim]; omega
  rw [htoNat] at hs
  refine ⟨v, blk, hmb, hlo, hlim, ?_, hrv, hs⟩
  unfold readPath?; simp only [hmp, bind, Option.bind]; exact hrv

theorem readPath_of_pointsTo {tags : TypeEnv} {m : Mem} {st : String} {path : List String}
    {b : BlockId} {off : Int64} {foff : Nat} {fty ty : CTy} {q : Frac} {v : Val} {R : PProp} {F : Heaplet}
    (hmp : memberPath? tags (.structTy st) path = some (foff, fty))
    (hlo : 0 ≤ off.toInt)
    (hu : fty.unqual = ty.unqual)
    (hs : PCMSt m (PointsTo tags b (off.toInt.toNat + foff) q ty v ∗ R) F) :
    readPath? tags m (.ptr b off) st path = some v := by
  unfold readPath?; simp only [hmp, bind, Option.bind]
  rw [int64_add_off_eq hlo]
  exact PCMSt.readVal_unqual hu hs

theorem readPath_of_pointsToRW {tags : TypeEnv} {m : Mem} {st : String} {path : List String}
    {b : BlockId} {off : Int64} {foff : Nat} {fty ty : CTy} {v : Val} {R : PProp} {F : Heaplet}
    (hmp : memberPath? tags (.structTy st) path = some (foff, fty))
    (hlo : 0 ≤ off.toInt)
    (hu : fty.unqual = ty.unqual)
    (hs : PCMSt m (PointsToRW tags b (off.toInt.toNat + foff) ty v ∗ R) F) :
    readPath? tags m (.ptr b off) st path = some v := by
  unfold readPath?; simp only [hmp, bind, Option.bind]
  rw [int64_add_off_eq hlo]
  exact PCMSt.readPointsToRW hu hs

theorem readPath_of_frame_empty {tags : TypeEnv} {m m' : Mem} {st : String} {path : List String}
    {p : Val} {v : Val}
    (hr : readPath? tags m p st path = some v)
    (hfr : FramePreserved m m' (fun _ => False)) :
    readPath? tags m' p st path = some v := by
  cases p with
  | ptr b off =>
    unfold readPath? at hr ⊢
    simp only [bind, Option.bind] at hr ⊢
    cases hmp : memberPath? tags (.structTy st) path with
    | none => rw [hmp] at hr; cases hr
    | some fl =>
      rw [hmp] at hr
      dsimp only at hr ⊢
      cases hblk : m.blocks b with
      | some blk =>
        have hbeq : m'.blocks b = m.blocks b := hfr.1 b (by simp [hblk]) (fun h => h)
        have hrEq : Sem.readVal tags m' b (Int64.ofInt (off.toInt + fl.1)) fl.2 =
            Sem.readVal tags m b (Int64.ofInt (off.toInt + fl.1)) fl.2 := by
          unfold Sem.readVal
          cases fl.2.unqual <;> simp only [bind, Option.bind, Mem.readBytes, hbeq]
        rw [hrEq]; exact hr
      | none =>
        unfold Sem.readVal at hr ⊢
        cases hu : fl.2.unqual <;> simp only [hu, hblk, bind, Option.bind, Mem.readBytes] at hr ⊢ <;>
          first
          | exact hr
          | cases hr
          | (cases hk : Sem.fltIntKind? ‹_› <;> simp [hk] at hr)
          | (simp only [guard, failure, pure, Pure.pure] at hr; repeat (split at hr <;> simp at hr))
  | _ => simp [readPath?] at hr

/-! ## 2. Call-State & Loop-Free PCM Contract Wrapper -/

/-- Run any loop-free function proved via `PCMFnValid` against `emptyExt`, returning
`TerminatesSafely` on `Libc.ExtStep`, exact post-PCM state, and `FramePreserved`. -/
theorem exec_pcm_nonvoid {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {name : String} {fn : FnDef} {S : PCMFnSpec} {args : List Val}
    {allowed : BlockSet} {g : S.ghost} {ok : String → Bool}
    (hfn : prog.fns name = some fn)
    (hproto : prog.fnProtos name = some (fn.retTy, fn.params.map (·.ty), false))
    (hretTy : S.retTy = fn.retTy)
    (hparamTys : S.paramTys = fn.params.map (·.ty))
    (hvar : S.variadic = false)
    (hnv : fn.retTy.isVoid = false)
    (hvalid : ∀ n, PCMFnValid prog strict emptyExt n name S)
    (hok : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : envOk ok (prog.fnStatics name ++ prog.globalEnv))
    (henum : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog strict emptyExt sym)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hs : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os)
    (hcast : ∀ rv m' os', PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) →
      S.postOS g args os rv os' →
      ∃ cv, castVal m' fn.retTy rv = some cv ∧ cv = rv) :
    ∃ s0, callState prog env m os name args = some s0 ∧
      TerminatesSafely prog strict Libc.ExtStep s0 ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s0 (.returned rv m' os') →
        PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧
        S.postOS g args os rv os' ∧
        FramePreserved m m' allowed := by
  have hcs_exists : ∃ s0, callState prog env m os name args = some s0 := by
    unfold callState; rw [hproto]; cases args.reverse <;> exact ⟨_, rfl⟩
  obtain ⟨s0, hcs⟩ := hcs_exists
  have hd := stepDet_callState (cfg := strict) hproto hcs
  have hwp : ∀ n, WP prog strict emptyExt n s0
      (fun rv m' os' => PCMSt m' (S.post g args rv) (frameHalfPCM m allowed) ∧ S.postOS g args os rv os') := by
    intro n
    refine wp_of_callState (S := S) (g := g) hd (hvalid n)
      (by simp [CTy.unqual, hretTy, hparamTys, hvar]) (by rw [hvar]; exact hco) hs hpreOS hnv ?_
    intro rv m' os' hpost hpostOS
    obtain ⟨cv, hcv, rfl⟩ := hcast rv m' os' hpost hpostOS
    exact ⟨cv, hcv, hpost, hpostOS⟩
  obtain ⟨hsafeE, hpostE⟩ := adequacy_frameHalf_call (Q := S.post g args)
    (Post := fun rv _ os' => S.postOS g args os rv os')
    hd emptyExt_oob (emptyExt_newBlocksOk allowed) hwp
  have htermE := terminatesSafely_of_safe_call ok hd hfn hok hparams hgenv henum hcallees hsafeE
  refine ⟨s0, hcs, terminatesSafely_of_restrict htermE, fun rv m' os' hstar => ?_⟩
  exact hpostE rv m' os' (star_restrict_of_star hsafeE hstar)

theorem exec_pcm_void {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {name : String} {fn : FnDef} {S : PCMFnSpec} {args : List Val}
    {allowed : BlockSet} {g : S.ghost} {ok : String → Bool}
    (hfn : prog.fns name = some fn)
    (hproto : prog.fnProtos name = some (fn.retTy, fn.params.map (·.ty), false))
    (hretTy : S.retTy = fn.retTy)
    (hparamTys : S.paramTys = fn.params.map (·.ty))
    (hvar : S.variadic = false)
    (hv : fn.retTy.isVoid = true)
    (hvalid : ∀ n, PCMFnValid prog strict emptyExt n name S)
    (hok : stmtOk ok fn.body = true)
    (hparams : ∀ p ∈ fn.params, ok p.name = false)
    (hgenv : envOk ok (prog.fnStatics name ++ prog.globalEnv))
    (henum : ∀ sym, ok sym = true → enumConst? prog.tags sym = none)
    (hcallees : ∀ sym, ok sym = true → CalleeTerminates prog strict emptyExt sym)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hs : PCMSt m (S.pre g args) (frameHalfPCM m allowed))
    (hpreOS : S.preOS g args os) :
    ∃ s0, callState prog env m os name args = some s0 ∧
      TerminatesSafely prog strict Libc.ExtStep s0 ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s0 (.returned rv m' os') →
        rv = .void ∧
        (∃ rv0, PCMSt m' (S.post g args rv0) (frameHalfPCM m allowed) ∧ S.postOS g args os rv0 os') ∧
        FramePreserved m m' allowed := by
  have hcs_exists : ∃ s0, callState prog env m os name args = some s0 := by
    unfold callState; rw [hproto]; cases args.reverse <;> exact ⟨_, rfl⟩
  obtain ⟨s0, hcs⟩ := hcs_exists
  have hd := stepDet_callState (cfg := strict) hproto hcs
  have hwp : ∀ n, WP prog strict emptyExt n s0
      (fun rv m' os' => PCMSt m' (pexists fun rv0 => S.post g args rv0) (frameHalfPCM m allowed) ∧
        (rv = .void ∧ ∃ rv0, PCMSt m' (S.post g args rv0) (frameHalfPCM m allowed) ∧ S.postOS g args os rv0 os')) := by
    intro n
    refine wp_of_callState_void (S := S) (g := g) hd (hvalid n)
      (by simp [CTy.unqual, hretTy, hparamTys, hvar]) (by rw [hvar]; exact hco) hs hpreOS hv ?_
    intro rv m' os' hpost hpostOS
    exact ⟨hpost.conseq (pexists_intro rv (Entails.refl _)), rfl, rv, hpost, hpostOS⟩
  obtain ⟨hsafeE, hpostE⟩ := adequacy_frameHalf_call
    (Q := fun _ => pexists fun rv0 => S.post g args rv0)
    (Post := fun rv m' os' => rv = .void ∧ ∃ rv0, PCMSt m' (S.post g args rv0) (frameHalfPCM m allowed) ∧ S.postOS g args os rv0 os')
    hd emptyExt_oob (emptyExt_newBlocksOk allowed) hwp
  have htermE := terminatesSafely_of_safe_call ok hd hfn hok hparams hgenv henum hcallees hsafeE
  refine ⟨s0, hcs, terminatesSafely_of_restrict htermE, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, ⟨hrv, hEx⟩, hfr⟩ := hpostE rv m' os' (star_restrict_of_star hsafeE hstar)
  exact ⟨hrv, hEx, hfr⟩

/-- Coerce any `ValHasCTy` argument list via `VCGen.Call`'s `coerceCallArgs_of_valScalarTyped`. -/
theorem coerceCallArgs_of_argsOk {m : Mem} {params : List Param} {args : List Val}
    (hsc : ∀ p ∈ params, isScalarPlaceTy p.ty = true)
    (hlen : args.length = params.length)
    (hvt : ∀ ty v, (ty, v) ∈ (params.map (·.ty)).zip args → ValHasCTy ty v) :
    coerceCallArgs m (params.map (·.ty)) false (args.map (·, .void)) = some args :=
  coerceCallArgs_of_valScalarTyped hlen (paramsScalarTyped_of_valHasCTy hsc hvt)

theorem val_ptr_of_canon {v : Val} (h : Canon .ptr v) :
    v = .null ∨ ∃ b off, v = .ptr b off := by
  cases v with
  | null => exact Or.inl rfl
  | ptr b off => exact Or.inr ⟨b, off, rfl⟩
  | _ => cases h

theorem val_int_of_canon {k : IntKind} {v : Val} (h : Canon (.int k) v) :
    ∃ bv, v = .int k bv :=
  match v, h with
  | .int _ bv, rfl => ⟨bv, rfl⟩

theorem castVal_int_self {m : Mem} {ty : CTy} {k : IntKind} {bv : BitVec k.bits}
    (hu : ty.unqual = .int k) :
    castVal m ty (.int k bv) = some (.int k bv) := by
  unfold castVal
  rw [hu]
  simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte, ofIntCast]
  cases h : k.signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 2; apply BitVec.eq_of_toNat_eq; simp
  · simp only [↓reduceIte, BitVec.ofInt_toInt]

theorem castVal_ptr_self {m : Mem} {ty el : CTy} {v : Val}
    (hu : ty.unqual = .ptr el) (hv : v = .null ∨ ∃ b o, v = .ptr b o) :
    castVal m ty v = some v := by
  unfold castVal
  rw [hu]
  rcases hv with rfl | ⟨b, o, rfl⟩ <;> rfl

/-- Upgrade a `Frac.half` `PointsTo` atom on an `allowed`, `.rw` block to full `PointsToRW` ownership. -/
theorem pointsToRW_of_frameHalf {tags : TypeEnv} {m : Mem} {allowed : BlockSet}
    {b : BlockId} {blk : Block} {o : Nat} {ty : CTy} {v : Val}
    (hall : allowed b) (hmb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hs : PCMSt m (PointsTo tags b o Frac.half ty v) (frameHalfPCM m allowed)) :
    PCMSt m (PointsToRW tags b o ty v) (frameHalfPCM m allowed) := by
  obtain ⟨h, ⟨bm, bs, ha, hb, hcab, hop, ⟨⟨henc, hal, hhi⟩, rfl⟩, hb1, hb2, hc12, hop12, rfl, hraw⟩, hcF, hvF⟩ := hs
  have hv_all := ((Heaplet.ValidIn.op_iff hcF).mp hvF).1
  subst hop; rw [Heaplet.op_empty_left] at hv_all; subst hop12
  have hbm_eq : bm = BlockMeta.ofBlock blk := by
    have hmeta : (Heaplet.metaOnly b bm).blockMeta b = some bm := by simp [Heaplet.metaOnly]
    have hmeta2 : (Heaplet.op (Heaplet.metaOnly b bm) hb2).blockMeta b = some bm := by
      simp [Heaplet.op, hmeta]
    exact ((hv_all.2.1 b bm hmeta2).2 blk hmb).symm
  subst hbm_eq
  have hv2 := ((Heaplet.ValidIn.op_iff hc12).mp hv_all).2
  have hraw_eq : hb2 = Heaplet.bytesSlice b o Frac.half bs := hraw
  subst hraw_eq
  let hfull := Heaplet.bytesSlice b o Frac.full bs
  have hcFull : Heaplet.Compat hfull (frameHalfPCM m allowed) := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [hfull, Heaplet.bytesSlice] at e1
    split at e1
    · next hcond => obtain ⟨hxb, _, _⟩ := hcond; subst hxb; simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
    · cases e1
  have hvFull : Heaplet.ValidIn m hfull := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v' e
    simp only [hfull, Heaplet.bytesSlice] at e
    split at e
    · next hcond =>
      obtain ⟨hxb, hlo', hhi'⟩ := hcond
      subst hxb
      injection e with hqv; simp only [Prod.mk.injEq] at hqv; obtain ⟨_, hv'⟩ := hqv
      have heHalf : (Heaplet.bytesSlice x o Frac.half bs).bytes (x, i) = some (Frac.half, v') := by
        simp [Heaplet.bytesSlice, hlo', hhi', hv']
      exact hv2.1 x i Frac.half v' heHalf
    · cases e
  have hsRaw : PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full bs)
      (frameHalfPCM m allowed) :=
    add_blockInfo_frameHalf hmb ⟨hfull, rfl, hcFull,
      (Heaplet.ValidIn.op_iff hcFull).mpr ⟨hvFull, validIn_frameHalfPCM m allowed⟩⟩
  refine hsRaw.conseq ?_
  have hpt : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full bs ⊢
      PointsTo tags b o Frac.full ty v := by
    unfold PointsTo
    exact pexists_intro (BlockMeta.ofBlock blk) (pexists_intro bs
      (psep_pure_intro_left ⟨henc, hal, hhi⟩ (Entails.refl _)))
  have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full bs ⊢
      BlockInfo b (BlockMeta.ofBlock blk) ∗ (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full bs) := by
    pcm_cancel
  unfold PointsToRW
  exact pexists_intro (BlockMeta.ofBlock blk)
    (psep_pure_intro_left hrw (hdup.trans (psep_mono_right hpt)))

/-- Zero-extending a 32-bit unsigned `BitVec` via `BitVec.ofInt 64` preserves `toNat`. -/
theorem bv_u32_to_u64_toNat (w : BitVec 32) :
    (BitVec.ofInt 64 (w.toNat : Int)).toNat = w.toNat := by
  have hlt : w.toNat < 2 ^ 32 := w.isLt
  rw [BitVec.toNat_ofInt]
  have hmod : (w.toNat : Int) % (2 ^ 64 : Nat) = (w.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]; omega

/-- Step `if (!x) t [else f]` past the false branch when `x` holds a non-null pointer (1st slot). -/
theorem wp_if_not_ptr_skip {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bSlot b : BlockId} {o : Int64} {ty lty : CTy} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} {R : PProp} {F : Heaplet}
    (hlook : env.lookup x = some (bSlot, lty))
    (hu : lty.unqual = ty.unqual) (hsk : scalarKind? lty = some .ptr)
    (hs : PCMSt m (StackSlot prog.tags bSlot ty (.ptr b o) ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt (f?.getD .nop)) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.ifStmt (.unary .logNot (.var x)) t f?)) env blks m os k) Φ := by
  refine WP.of_det rfl (WP.of_exprPure rfl ?_)
  refine WP.read_var_stackSlot hlook hu hsk rfl hs fun _ => ?_
  refine WP.of_exprPure (es' := .ret (.rval (.int .i32 0) (.int .i32)) []) (m' := m) (mods' := [])
    (by unfold stepExprPure; simp [evalUnary, isTruthy]) ?_
  exact WP.of_det (by unfold stepDet; simp [isTruthy]) hk

/-- Step `if (!x) t [else f]` past the false branch when `x` holds a non-null pointer (2nd slot). -/
theorem wp_if_not_ptr_skip2 {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bSlot b : BlockId} {o : Int64} {ty lty : CTy} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} {A R : PProp} {F : Heaplet}
    (hlook : env.lookup x = some (bSlot, lty))
    (hu : lty.unqual = ty.unqual) (hsk : scalarKind? lty = some .ptr)
    (hs : PCMSt m (A ∗ StackSlot prog.tags bSlot ty (.ptr b o) ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt (f?.getD .nop)) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.ifStmt (.unary .logNot (.var x)) t f?)) env blks m os k) Φ :=
  wp_if_not_ptr_skip hlook hu hsk
    (hs.conseq ((psep_assoc _ _ _).mpr.trans ((psep_mono_left (psep_comm _ _).mp).trans (psep_assoc _ _ _).mp))) hk

/-- Step `if (!x) t [else f]` into `t` when `x` holds `.null` (1st slot). -/
theorem wp_if_not_ptr_take {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bSlot : BlockId} {ty lty : CTy} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} {R : PProp} {F : Heaplet}
    (hlook : env.lookup x = some (bSlot, lty))
    (hu : lty.unqual = ty.unqual) (hsk : scalarKind? lty = some .ptr)
    (hs : PCMSt m (StackSlot prog.tags bSlot ty .null ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt t) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.ifStmt (.unary .logNot (.var x)) t f?)) env blks m os k) Φ := by
  refine WP.of_det rfl (WP.of_exprPure rfl ?_)
  refine WP.read_var_stackSlot hlook hu hsk rfl hs fun _ => ?_
  refine WP.of_exprPure (es' := .ret (.rval (.int .i32 1) (.int .i32)) []) (m' := m) (mods' := [])
    (by unfold stepExprPure; simp [evalUnary, isTruthy]) ?_
  exact WP.of_det (by unfold stepDet; simp [isTruthy, IntKind.bits]) hk

/-- Step `if (x) t [else f]` into `t` when `x` holds a non-null pointer (1st slot). -/
theorem wp_if_ptr_take {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bSlot b : BlockId} {o : Int64} {ty lty : CTy} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} {R : PProp} {F : Heaplet}
    (hlook : env.lookup x = some (bSlot, lty))
    (hu : lty.unqual = ty.unqual) (hsk : scalarKind? lty = some .ptr)
    (hs : PCMSt m (StackSlot prog.tags bSlot ty (.ptr b o) ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt t) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.ifStmt (.var x) t f?)) env blks m os k) Φ := by
  refine WP.of_det rfl ?_
  refine WP.read_var_stackSlot hlook hu hsk rfl hs fun _ => ?_
  exact WP.of_det (by unfold stepDet; simp [isTruthy]) hk

/-- Step `if (x) t [else f]` past the false branch when `x` holds `.null` (1st slot). -/
theorem wp_if_ptr_skip {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {x : String} {bSlot : BlockId} {ty lty : CTy} {t : CStmt} {f? : Option CStmt}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} {R : PProp} {F : Heaplet}
    (hlook : env.lookup x = some (bSlot, lty))
    (hu : lty.unqual = ty.unqual) (hsk : scalarKind? lty = some .ptr)
    (hs : PCMSt m (StackSlot prog.tags bSlot ty .null ∗ R) F)
    (hk : WP prog cfg ext n (.running (.stmt (f?.getD .nop)) env blks m os k) Φ) :
    WP prog cfg ext n (.running (.stmt (.ifStmt (.var x) t f?)) env blks m os k) Φ := by
  refine WP.of_det rfl ?_
  refine WP.read_var_stackSlot hlook hu hsk rfl hs fun _ => ?_
  exact WP.of_det (by unfold stepDet; simp [isTruthy]) hk

/-- Step `.memberF .lval fld` on an lvalue `(b, Int64.ofInt o, sty)` (works for both structs and unions). -/
theorem wp_member_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o foff : Nat} {sty fty : CTy} {fld : String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hlim : o < ptrDiffLimit)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .lval fld :: fs)) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure readPlace
  simp only [hfl, bind, Option.bind, int64_ofNat_toInt_lt hlim, ← Int.natCast_add, pure, Pure.pure]

/-- Step `.memberF .rval fld` on an lvalue `(b, Int64.ofInt o, sty)` reading a scalar field backed by `PointsTo`. -/
theorem wp_member_read_pointsTo {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {b : BlockId} {o foff : Nat} {q : Frac} {sty fty pty : CTy} {fld : String}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags sty fld = some (foff, fty))
    (hlim : o < ptrDiffLimit)
    (hu : fty.unqual = pty.unqual) (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q pty v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) sty) (.memberF .rval fld :: fs)) ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  simp only [hfl, bind, Option.bind, int64_ofNat_toInt_lt hlim, ← Int.natCast_add,
    readPlace_scalar hsk hmods hrd, pure, Pure.pure]

/-- `GlobalsKept` is preserved when the mod set is `writes [.null]`. -/
theorem globalsKept_of_frame_null {errno : BlockId} {m0 m m' : Mem}
    (kept : GlobalsKept errno m0 m) (hfr : FramePreserved m m' (writes [.null])) :
    GlobalsKept errno m0 m' :=
  globalsKept_of_frame_disjoint (p := .null) kept (by simp [DisjointFrom, PtrBlock]) hfr

/-- Uniform per-contract safety + termination + postcondition + frame + globals-preserved goal. -/
abbrev ContractProved (prog : Prog) (env : Env) (m0 : Mem) (os0 : OSState)
    (c : FnContract Unit) : Prop :=
  ∀ m os args, GlobalsKept os0.errnoBlk m0 m →
    args.length = c.paramTys.length →
    (∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v) →
    c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args →
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m'

end Libssh2.Proof.Common
