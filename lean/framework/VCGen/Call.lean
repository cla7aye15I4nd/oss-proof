import C99.Spec
import VCGen.Core

/-!
# From a Public Call to a Verified Function Body (`VCGen.Call`)

Project-agnostic glue between the statement vocabulary of `C99.Spec` and the VC generator:

- `initProg_progOfTUs`: the program built by `Sem.initProg` has the functions, prototypes and
  tags of `Sem.progOfTUs`, so `prog.fns` / `prog.fnProtos` lookups reduce by `rfl` / `decide`.
- `stepDet_callState`: the first step of `C99.Spec.callState` is the call itself.
- `valScalarTyped_of_valHasCTy`, `paramsScalarTyped_of_valHasCTy`: the ABI typing predicate of
  the statement (`C99.Spec.ValHasCTy`) gives the VCGen's `ValScalarTyped` for scalar parameters.
- `WPTerm.callState_of_vcFn`: a discharged `vcFn` VC for the callee yields `WPTerm` (safety,
  termination, postcondition) for `callState`.
- `FramePreserved.refl` / `.mono` / `.of_blocks_eq` / `.of_unchanged`: frame bookkeeping for
  postconditions.
- `evalPtrAdd_u8`, `writeVal_u8`: in-bounds byte pointer arithmetic and byte stores, the two
  memory facts a byte-buffer loop needs from the VCs.
-/

namespace VCGen.Call

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen

/-! ## 1. `initProg` -/

theorem initProg_progOfTUs {tus : List TU} {globBase staticBase strBase : Nat → UInt64}
    {errnoBase : UInt64} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg tus globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0)) :
    prog.tags = (progOfTUs tus).tags ∧ prog.fns = (progOfTUs tus).fns ∧
      prog.fnProtos = (progOfTUs tus).fnProtos ∧ prog.globalEnv = gEnv := by
  unfold initProg at h
  simp only [bind, Option.bind] at h
  split at h <;> try contradiction
  simp only at h
  split at h <;> try contradiction
  simp only at h
  split at h <;> try contradiction
  simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, _, _⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Entering and Leaving `callState` -/

private theorem args_map_void_reverse (args : List Val) :
    match args.reverse with
    | [] => args = []
    | last :: revInit => revInit.reverse.map (fun v => (v, CTy.void)) ++ [(last, CTy.void)] =
        args.map (fun v => (v, CTy.void)) := by
  split
  · rename_i hr
    simpa using congrArg List.reverse hr
  · rename_i last revInit hr
    have hrev : args = revInit.reverse ++ [last] := by simpa using congrArg List.reverse hr
    rw [hrev, List.map_append, List.map_singleton]

/-- The first step of `callState` evaluates the call with the given arguments. -/
theorem stepDet_callState {prog : Prog} {cfg : PointerConfig} {gEnv : Env} {m : Mem}
    {os : OSState} {sym : String} {args : List Val} {s0 : RunState}
    {retTy : CTy} {paramTys : List CTy} {variadic : Bool}
    (hproto : prog.fnProtos sym = some (retTy, paramTys, variadic))
    (hcs : callState prog gEnv m os sym args = some s0) :
    Sem.stepDet prog cfg s0 = some (.callFn sym (.fnPtr retTy paramTys variadic)
      (args.map (·, .void)) [] .returnVal gEnv [] m os (.stop retTy)) := by
  unfold callState at hcs
  simp only [hproto, bind, Option.bind, pure, Pure.pure] at hcs
  have hm := args_map_void_reverse args
  revert hcs hm
  cases args.reverse with
  | nil =>
    intro hcs heq
    cases hcs
    subst heq
    rfl
  | cons last revInit =>
    intro hcs heq
    cases hcs
    rw [← heq]
    cases last <;> rfl

/-- Returning a value to the `.stop` continuation of `callState`. -/
theorem stepDet_ret_stop {prog : Prog} {cfg : PointerConfig} {gEnv : Env} {m : Mem}
    {os : OSState} {retTy : CTy} {rv : Val}
    (hret : (retTy = .void ∧ rv = .void) ∨ (retTy.isVoid = false ∧ ValScalarTyped retTy rv)) :
    Sem.stepDet prog cfg (.running (.expr (.ret (.rval rv retTy) []) .returnVal []) gEnv [] m os
      (.stop retTy)) = some (.next (.returned rv m os)) := by
  rcases hret with ⟨rfl, rfl⟩ | ⟨hnv, hval⟩
  · unfold Sem.stepDet
    simp [Sem.Cont.topRetTy, CTy.isVoid, CTy.unqual, Sem.unwindReturn, Mem.freeStack]
  · have hcast := hval.castVal_self m
    unfold Sem.stepDet
    simp [Sem.Cont.topRetTy, hnv, hcast, Sem.unwindReturn, Mem.freeStack]

/-! ## 3. Argument Typing -/

theorem valScalarTyped_of_valHasCTy {ty : CTy} {v : Val}
    (hsc : isScalarPlaceTy ty = true) (hv : ValHasCTy ty v) : ValScalarTyped ty v := by
  unfold isScalarPlaceTy at hsc
  unfold ValHasCTy at hv
  unfold ValScalarTyped
  cases h : ty.unqual <;> simp only [h] at hsc hv ⊢ <;> first | exact hv | simp at hsc

theorem paramsScalarTyped_of_valHasCTy {params : List Param} {args : List Val}
    (hsc : ∀ p ∈ params, isScalarPlaceTy p.ty = true)
    (hv : ∀ ty v, (ty, v) ∈ (params.map (·.ty)).zip args → ValHasCTy ty v) :
    ∀ pv ∈ params.zip args, ValScalarTyped pv.1.ty pv.2 := by
  intro pv hpv
  have hmem : (pv.1.ty, pv.2) ∈ (params.map (·.ty)).zip args := by
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨pv, hpv, rfl⟩
  exact valScalarTyped_of_valHasCTy (hsc _ (List.of_mem_zip hpv).1) (hv _ _ hmem)

/-! ## 4. `vcFn` at a Public Call -/

/-- A discharged `vcFn` VC for the defined, non-variadic function `fn` gives a terminating weakest
precondition for the public call state `callState prog gEnv m os fn.name args`. -/
theorem WPTerm.callState_of_vcFn {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig}
    {specs : SpecEnv prog cfg ext} {fn : FnDef} {annBody : AnnStmt}
    {pre : Mem → OSState → List Val → Prop}
    {post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hfn : prog.fns fn.name = some fn)
    (hproto : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hnonva : fn.variadic = false)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ok : (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void) ∨
      (fn.retTy.isVoid = false ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' →
        ValScalarTyped fn.retTy rv))
    (hpost_ext : ∀ m0 os0 args rv m1 m2 os', m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hvc : vcFn prog cfg specs fn annBody pre post)
    {gEnv : Env} {m : Mem} {os : OSState} {args : List Val} {s0 : RunState}
    (hlen : args.length = fn.params.length)
    (hvt : ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2)
    (hpre : pre m os args)
    (hcs : callState prog gEnv m os fn.name args = some s0)
    (cert : internalContractOK fn = true := by first | assumption | rfl) :
    WPTerm prog cfg ext (fun rv m' os' => post m os args rv m' os') s0 := by
  have hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void) := by
    rcases hret_ok with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl h1
  have hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) fn.variadic (args.map (·, .void)) =
      some args := by
    rw [hnonva]
    exact coerceCallArgs_of_valScalarTyped hlen hvt
  refine vcFn_call_sound hfn herase hsc hret_ty hpost_ext hvc
    (stepDet_callState (cfg := cfg) hproto hcs) (by simpa [hnonva] using internalContractOK.self cert) hco hpre fun rv m' os' hp => ?_
  have hret : (fn.retTy = .void ∧ rv = .void) ∨ (fn.retTy.isVoid = false ∧ ValScalarTyped fn.retTy rv) := by
    rcases hret_ok with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 _ _ _ _ _ _ hp⟩
    · exact Or.inr ⟨h1, h2 _ _ _ _ _ _ hp⟩
  exact WPTerm.of_det_state (stepDet_ret_stop hret) (WPTerm.returned hp)

/-! ## 5. Frame Bookkeeping -/

theorem _root_.C99.Spec.FramePreserved.refl (m : Mem) (allowed : BlockSet) : FramePreserved m m allowed :=
  ⟨fun _ _ _ => rfl, fun _ _ hn hs _ => by rw [hn] at hs; cases hs⟩

theorem _root_.C99.Spec.FramePreserved.mono {m m' : Mem} {a1 a2 : BlockSet}
    (hsub : ∀ b, a1 b → a2 b) (h : FramePreserved m m' a1) : FramePreserved m m' a2 :=
  ⟨fun b hs hna => h.1 b hs (fun ha => hna (hsub b ha)),
   fun b blk hn hs hna => h.2 b blk hn hs (fun ha => hna (hsub b ha))⟩

theorem _root_.C99.Spec.FramePreserved.of_blocks_eq {m m1 m2 : Mem} {allowed : BlockSet}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : FramePreserved m m1 allowed) :
    FramePreserved m m2 allowed :=
  ⟨fun b hs hna => (hblks b).trans (h.1 b hs hna),
   fun b blk hn hs hna => h.2 b blk hn ((hblks b).symm.trans hs) hna⟩

/-- If every block outside `allowed` is unchanged, the frame `allowed` is preserved. -/
theorem _root_.C99.Spec.FramePreserved.of_unchanged {m m' : Mem} {allowed : BlockSet}
    (h : ∀ b, ¬ allowed b → m'.blocks b = m.blocks b) : FramePreserved m m' allowed := by
  refine ⟨fun b _ hna => h b hna, fun b blk hn hs hna => ?_⟩
  rw [h b hna, hn] at hs
  cases hs

/-! ## 6. Byte Access -/

/-- In-bounds `unsigned char *` arithmetic (under any `PointerConfig`). -/
theorem evalPtrAdd_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {blk : Block} {idx : Int} (hb : m.blocks b = some blk)
    (hlo : 0 ≤ off.toInt + idx) (hhi : off.toInt + idx ≤ blk.size) :
    evalPtrAdd cfg tags m (.ptr b off) (.int .u8) idx = some (.ptr b (Int64.ofInt (off.toInt + idx))) := by
  have hsz : max (1 : Int) (sizeofTy tags (.int .u8) : Int) = 1 := by rw [sizeofTy_int]; rfl
  unfold evalPtrAdd
  by_cases h0 : (idx == 0 && cfg.allowAddZeroAny) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, Int.add_zero, Int64.ofInt_toInt]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hb, hsz, Int.mul_one, bind, Option.bind]
    simp only [hlo, hhi, decide_true, Bool.and_self, guard, ↓reduceIte, pure, Pure.pure]

theorem encodeInt_u8 (V : BitVec IntKind.u8.bits) :
    Mem.encodeInt .u8 V = [.byte (UInt8.ofBitVec V)] := by
  have h1 : IntKind.u8.bits / 8 = 1 := rfl
  simp only [Mem.encodeInt, IntKind.bytes, h1, List.range_one, List.map_cons, List.map_nil,
    Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, MemByte.byte.injEq, and_true]
  apply UInt8.toBitVec_inj.mp
  have hlt : V.toNat < 256 := V.isLt
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hlt]
  rfl

/-- Storing an `unsigned char` writes exactly one byte. -/
theorem writeVal_u8 {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (ho : 0 ≤ off.toInt) (V : BitVec IntKind.u8.bits) :
    writeVal m b off (.int .u8) (.int .u8 V) = m.writeBytes b off [.byte (UInt8.ofBitVec V)] := by
  have h1 : IntKind.u8.bytes = 1 := rfl
  unfold writeVal
  simp only [CTy.isConst, Bool.not_false, guard_true, hb, CTy.unqual, CTy.intKind?, IntKind.align,
    h1, isAligned_one ho, valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat,
    encodeInt_u8, bind, Option.bind]

end VCGen.Call
