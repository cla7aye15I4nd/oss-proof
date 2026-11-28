import Zlib.Proof.LocalLift
import Zlib.Proof.VCGenBridge
import Zlib.Proof.Invariant
import C99.Proof.VCGen.LibcSpecs

/-!
# Frozen Stage-1/2 Call Interfaces & Shared Environment (`Zlib.Proof.FrozenSpecs`)

Defines the frozen modular call interfaces shared across parallel Stage 1 (`Inftrees`,
`Trees`, `DeflateCore`, `Gzlib`) and Stage 2 (`Inflate`, `Infback`, `Deflate`, `Gzread`,
`Gzwrite`, `Gzclose`, `Compress`, `Uncompr`) verification:

1. **Section 1 — Generic Wrappers & Combinators**:
   `FrozenCallSpec`, `FrozenCallSafeSpec`, smart constructors wrapping
   `CallSpec.of_vcFn_local` / `CallSafeSpec.of_vcFnSafe_local` /
   `CallSafeSpec.of_vcFnSafeSplit_local`, `toCallWPTermSpec` / `toZlibCallSafeSpec`
   bridges into `Invariant.lean`, and `SpecEnv` / `SafeSpecEnv` combinators.
2. **Section 2 — Concrete Frozen Instances**:
   `zlibLibcSafeSpecEnv` / `zlibLibcSpecEnv` (all 19 `stdLibcProtos` + `"LSEEK"` alias),
   `ZutilAllocFrozenSpecs` (`zcalloc`, `zcfree`, `zError`), `Wave1FrozenSpecs`
   (`adler32_z`, `adler32`, `adler32_combine_`, `crc32_z`, `crc32`, `zlibCompileFlags`,
   `compressBound_z`, `compressBound`), `SafeUserCallbackSpecs` (`inFunc`, `outFunc`),
   and `InffastFrozenSpecs` (`load64`, `copy_back`, `inflate_fast`).
3. **Section 3 — Stage-1/2 `Type`-Valued Frozen Interface Bundles**:
   `LocalEffect`/`OSLocalEffect`-strengthened specifications and `toInvariant*`
   projections for `Inftrees`, `Trees`, `DeflateCore`/`Deflate`, `Inflate`/`Infback`,
   `Gzlib`, `Gzread`, and `Gzwrite`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-! ## Section 1 — Generic `FrozenCallSpec` / `FrozenCallSafeSpec` & `SpecEnv` Combinators -/

/-- Type-valued modular terminating call contract with definitional equalities pinning
symbol name, parameter types, return type, variadicity, precondition, and postcondition. -/
structure FrozenCallSpec (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (fn : FnDef)
    (Pre : Mem → OSState → List Val → Prop)
    (Post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Type where
  spec : C99.Proof.VCGen.CallSpec prog cfg ext
  sym_eq : spec.sym = fn.name
  paramTys_eq : spec.paramTys = fn.params.map (·.ty)
  retTy_eq : spec.retTy = fn.retTy
  variadic_eq : spec.variadic = fn.variadic
  pre_eq : spec.pre = Pre
  post_eq : spec.post = Post

/-- Type-valued conditionally terminating modular call contract (`SafeUntil` unconditionally,
and `WPTerm` whenever `os.readBudget.isSome = true`) with definitional signature equalities. -/
structure FrozenCallSafeSpec (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (fn : FnDef)
    (Pre : Mem → OSState → List Val → Prop)
    (Post : Mem → OSState → List Val → Val → Mem → OSState → Prop) : Type where
  spec : C99.Proof.VCGen.CallSafeSpec prog cfg ext
  sym_eq : spec.sym = fn.name
  paramTys_eq : spec.paramTys = fn.params.map (·.ty)
  retTy_eq : spec.retTy = fn.retTy
  variadic_eq : spec.variadic = fn.variadic
  pre_eq : spec.pre = Pre
  post_eq : spec.post = Post

/-- Smart constructor lifting a `vcFn` proof with `StackSlotExt` framing directly into a
`FrozenCallSpec`. -/
noncomputable def FrozenCallSpec.of_vcFn_local {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFn prog cfg specs fn annBody pre post) :
    FrozenCallSpec prog cfg ext fn pre post where
  spec := CallSpec.of_vcFn_local specs fn annBody pre post
    hfn herase hsc hret_ty hpost_ext hpre_mono hpost_stack hpost_drop hvc
  sym_eq := rfl
  paramTys_eq := rfl
  retTy_eq := rfl
  variadic_eq := rfl
  pre_eq := rfl
  post_eq := rfl

/-- Smart constructor lifting a `vcFnSafe` proof with `StackSlotExt` framing directly into a
`FrozenCallSafeSpec`. -/
noncomputable def FrozenCallSafeSpec.of_vcFnSafe_local {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (fn : FnDef) (annBody : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (herase : annBody.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSafe prog cfg specs fn annBody pre post) :
    FrozenCallSafeSpec prog cfg ext fn pre post where
  spec := CallSafeSpec.of_vcFnSafe_local specs fn annBody pre post
    hfn herase hsc hret_ty hpost_ext hpre_mono hpost_stack hpost_drop hvc
  sym_eq := rfl
  paramTys_eq := rfl
  retTy_eq := rfl
  variadic_eq := rfl
  pre_eq := rfl
  post_eq := rfl

/-- Smart constructor lifting a `vcFnSafeSplit` proof with `StackSlotExt` framing directly into a
`FrozenCallSafeSpec`. -/
noncomputable def FrozenCallSafeSpec.of_vcFnSafeSplit_local {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (fn : FnDef) (annSafe annTerm : AnnStmt)
    (pre : Mem → OSState → List Val → Prop)
    (post : Mem → OSState → List Val → Val → Mem → OSState → Prop)
    (hfn : prog.fns fn.name = some fn)
    (heraseSafe : annSafe.erase = fn.body)
    (heraseTerm : annTerm.erase = fn.body)
    (hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true)
    (hret_ty : fn.retTy.isVoid = false ∨
      (fn.retTy = .void ∧ ∀ m0' os0' args' rv m1' os1', post m0' os0' args' rv m1' os1' → rv = .void))
    (hpost_ext : ∀ {m0 m1 m2 : Mem} {os0 os' : OSState} {args : List Val} {rv : Val},
      m1.nextBlock ≤ m2.nextBlock → (∀ b, m2.blocks b = m1.blocks b) →
      post m0 os0 args rv m1 os' → post m0 os0 args rv m2 os')
    (hpre_mono : ∀ {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → pre m os args)
    (hpost_stack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hpost_drop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → pre m_clean os args → post m os args rv m_after os' →
      post m_clean os args rv (dropBlks m_after bs) os')
    (hvc : vcFnSafeSplit prog cfg specs fn annSafe annTerm pre post) :
    FrozenCallSafeSpec prog cfg ext fn pre post where
  spec := CallSafeSpec.of_vcFnSafeSplit_local specs fn annSafe annTerm pre post
    hfn heraseSafe heraseTerm hsc hret_ty hpost_ext hpre_mono hpost_stack hpost_drop hvc
  sym_eq := rfl
  paramTys_eq := rfl
  retTy_eq := rfl
  variadic_eq := rfl
  pre_eq := rfl
  post_eq := rfl

/-- Promote an unconditionally terminating `FrozenCallSpec` to `FrozenCallSafeSpec`. -/
def FrozenCallSpec.toSafeSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (c : FrozenCallSpec prog cfg ext fn Pre Post) :
    FrozenCallSafeSpec prog cfg ext fn Pre Post where
  spec := c.spec.toSafeSpec
  sym_eq := c.sym_eq
  paramTys_eq := c.paramTys_eq
  retTy_eq := c.retTy_eq
  variadic_eq := c.variadic_eq
  pre_eq := c.pre_eq
  post_eq := c.post_eq

private theorem wpTerm_step_of_stepDet_callFn_fs {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {Q : Val → Mem → OSState → Prop} {s s' : Sem.RunState}
    {sym : String} {fnTy : CTy} {argVals : List (Val × CTy)} {fs : List Sem.ExprFrame}
    {ctx : Sem.ExprCtx} {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Sem.Cont}
    (hd : Sem.stepDet prog cfg s = some (.callFn sym fnTy argVals fs ctx env blks m os k))
    (hw : WPTerm prog cfg ext Q s) (hst : Sem.Step prog cfg ext s s') :
    WPTerm prog cfg ext Q s' := by
  cases hw with
  | returned _ => cases hd
  | step _ _ hnext => exact hnext s' hst

private theorem coerceCallArgs_nonvar_len_fs {m : Mem} {ptys : List CTy}
    {argVals : List (Val × CTy)} {coerced : List Val}
    (hco : Sem.coerceCallArgs m ptys false argVals = some coerced) :
    argVals.length = ptys.length := by
  unfold Sem.coerceCallArgs at hco
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hco
  by_cases h : (argVals.length == ptys.length) = true
  · exact eq_of_beq h
  · simp [h, guard] at hco

/-- Lift an unconditional `C99.Proof.VCGen.CallSpec` into `WPTerm` on `fn.body` starting right
after `Sem.pushCallParams`, without any `os.readBudget` assumption. -/
theorem callSpec_to_wpTerm_body_of_coerce {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hspec : C99.Proof.VCGen.CallSpec prog cfg ext) {fn : FnDef}
    (hfn : prog.fns hspec.sym = some fn)
    (hvar : hspec.variadic = false ∧ fn.variadic = false)
    (hret : hspec.retTy = fn.retTy)
    (hptys : List.map CTy.unqual (fn.params.map (·.ty)) = List.map CTy.unqual hspec.paramTys)
    {args : List Val} {env : Env} {blks : List BlockId}
    {m m1 : Mem} {os : OSState} {base : Nat → UInt64} {callEnv : Env} {callBlks : List BlockId}
    {fs : List Sem.ExprFrame} {ctx : Sem.ExprCtx} {k : Sem.Cont}
    {Q : Val → Mem → OSState → Prop}
    (hco : Sem.coerceCallArgs m (fn.params.map (·.ty)) false (args.map (·, .void)) = some args)
    (hpush : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
        (prog.fnStatics hspec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1))
    (hpre : hspec.pre m os args)
    (hcont : ∀ ret m' os', hspec.post m os args ret m' os' →
      WPTerm prog cfg ext Q
        (.running (.expr (.ret (.rval ret fn.retTy) fs) ctx []) env blks m' os' k)) :
    WPTerm prog cfg ext Q
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) := by
  let fnTy := CTy.fnPtr hspec.retTy hspec.paramTys hspec.variadic
  let sEntry := callEntryAtState hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hd : Sem.stepDet prog cfg sEntry =
      some (.callFn hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k) :=
    stepDet_callEntryAtState prog cfg hspec.sym fnTy (args.map (·, .void)) fs ctx env blks m os k
  have hco_spec : Sem.coerceCallArgs m hspec.paramTys hspec.variadic (args.map (·, .void)) = some args := by
    rw [hvar.1, ← C99.Proof.VCGen.Refines.coerceCallArgs_of_map_unqual hptys]
    exact hco
  have hw0 : WPTerm prog cfg ext Q sEntry := by
    refine hspec.sound hd rfl (by simp) hco_spec hpre ?_
    intro rv m' os' hpost
    rw [hret]
    exact hcont rv m' os' hpost
  have hlen : args.length = fn.params.length := by
    have h1 := coerceCallArgs_nonvar_len_fs (by rw [hvar.1] at hco_spec; exact hco_spec)
    have h2 : (fn.params.map (·.ty)).length = hspec.paramTys.length := by
      have := congrArg List.length hptys
      simpa using this
    simp only [List.length_map] at h1 h2
    omega
  have hstep : Sem.Step prog cfg ext sEntry
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) :=
    Sem.Step.call_internal hd hfn (by simpa [hvar.2] using hco)
      (by rw [List.take_of_length_le (by omega)]; exact hpush)
  exact wpTerm_step_of_stepDet_callFn_fs hd hw0 hstep

/-- Normalize zero-integer arguments passed into pointer parameters (`(.int _ 0) ↦ .null`). -/
def normZeroPtrArg (p : Param) (v : Val) : Val :=
  match p.ty.unqual, v with
  | .ptr _, Val.int _ bv => if bv.toNat == 0 then Val.null else v
  | _, _ => v

private theorem normZeroPtrArg_ptr_iff {p : Param} {v : Val} {b : BlockId} {off : Int64} :
    normZeroPtrArg p v = .ptr b off ↔ v = .ptr b off := by
  unfold normZeroPtrArg
  cases p.ty.unqual <;> simp
  cases v with
  | «int» k bv => by_cases h : bv.toNat = 0 <;> simp [h]
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => simp

private theorem normZeroPtrArg_ptrBlock_eq {p : Param} {v : Val} :
    PtrBlock (normZeroPtrArg p v) = PtrBlock v := by
  unfold normZeroPtrArg
  cases p.ty.unqual <;> try rfl
  cases v with
  | «int» k bv => by_cases h : bv.toNat = 0 <;> simp [h, PtrBlock]
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => rfl

private theorem normZeroPtrArg_readable_iff {m : Mem} {p : Param} {v : Val} {n : Nat} :
    Readable m (normZeroPtrArg p v) n ↔ Readable m v n := by
  simp only [Readable, normZeroPtrArg_ptr_iff]

private theorem stripConst_unqual_eq (ty : CTy) : ty.stripConst.unqual = ty.unqual := by
  cases ty with
  | const_ t => simp only [CTy.stripConst, CTy.unqual]; exact stripConst_unqual_eq t
  | typedef _ t => simp only [CTy.stripConst, CTy.unqual]; exact stripConst_unqual_eq t
  | «void» | «int» _ | ptr _ | array _ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | enumTy _ _ | fnPtr _ _ _ | vaList => rfl

private theorem stripConst_isConst_false (ty : CTy) : ty.stripConst.isConst = false := by
  cases ty with
  | const_ t => simp only [CTy.stripConst]; exact stripConst_isConst_false t
  | typedef _ t => simp only [CTy.stripConst, CTy.isConst]; exact stripConst_isConst_false t
  | «void» | «int» _ | ptr _ | array _ _ | structTy _ | unionTy _ | anonStruct _ | anonUnion _ | enumTy _ _ | fnPtr _ _ _ | vaList => rfl

private theorem writeVal_ptr_norm {m m' : Mem} {b : BlockId} {off : Int64} {p : Param} {v : Val}
    (hptr : ∃ inner, p.ty.unqual = .ptr inner)
    (hw : Sem.writeVal m b off p.ty.stripConst v = some m') :
    Sem.writeVal m b off p.ty.stripConst (normZeroPtrArg p v) = some m' ∧
    ValScalarTyped p.ty (normZeroPtrArg p v) := by
  rcases hptr with ⟨inner, hty⟩
  unfold Sem.writeVal at hw ⊢
  simp only [stripConst_isConst_false, Bool.not_false,
    guard, ↓reduceIte, bind, Option.bind] at hw ⊢
  cases hb : m.blocks b with
  | none => simp [hb] at hw
  | some blk =>
    simp only [hb, stripConst_unqual_eq, hty] at hw ⊢
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [hal] at hw
    | true =>
      simp only [hal, ↓reduceIte] at hw ⊢
      cases v with
      | null =>
        simp only [normZeroPtrArg, hty]
        exact ⟨hw, by simp [ValScalarTyped, hty]⟩
      | ptr pb poff =>
        simp only [normZeroPtrArg, hty]
        exact ⟨hw, by simp only [ValScalarTyped, hty]; exact Or.inr ⟨pb, poff, rfl⟩⟩
      | «int» k bv =>
        by_cases hz : bv.toNat = 0
        · simp only [normZeroPtrArg, hty, hz, beq_iff_eq, ↓reduceIte] at hw ⊢
          exact ⟨hw, by simp [ValScalarTyped, hty]⟩
        · have hbeq : (bv.toNat == 0) = false := beq_false_of_ne hz
          simp [hbeq] at hw
      | «void» | undef | fnPtr _ | vaList _ => simp at hw

theorem pushCallParams_normZeroPtr {tags : TypeEnv} :
    ∀ {params : List Param} {args : List Val} {m : Mem} {base : Nat → UInt64}
      {idx : Nat} {env : Env} {blks : List BlockId} {res : Env × List BlockId × Mem},
      args.length = params.length →
      (∀ pv ∈ params.zip args, ValScalarTyped pv.1.ty pv.2 ∨ ∃ inner, pv.1.ty.unqual = .ptr inner) →
      Sem.pushCallParams tags m base idx (params.zip args) env blks = some res →
      Sem.pushCallParams tags m base idx (params.zip (List.zipWith normZeroPtrArg params args)) env blks = some res ∧
      (∀ pv ∈ params.zip (List.zipWith normZeroPtrArg params args), ValScalarTyped pv.1.ty pv.2)
  | [], [], _, _, _, _, _, _, _, _, hp => ⟨hp, fun _ h => by cases h⟩
  | p :: ps, v :: vs, m, base, idx, env, blks, res, hlen, hok, hp => by
    have hlen' : vs.length = ps.length := by simpa using hlen
    have hok_hd := hok (p, v) (by simp)
    have hok_tl : ∀ pv ∈ ps.zip vs, ValScalarTyped pv.1.ty pv.2 ∨ ∃ inner, pv.1.ty.unqual = .ptr inner :=
      fun pv hmem => hok pv (List.mem_cons_of_mem _ hmem)
    simp only [List.zip_cons_cons, Sem.pushCallParams] at hp
    by_cases hsz : max 1 (sizeofTy tags p.ty) < ptrDiffLimit
    · by_cases hal : 0 < max 1 (alignofTy tags p.ty)
      · by_cases hba : (base idx).toNat % max 1 (alignofTy tags p.ty) = 0
        · simp only [hsz, hal, hba, dite_true, Option.bind] at hp
          let a := m.alloc (max 1 (sizeofTy tags p.ty)) (max 1 (alignofTy tags p.ty))
            .rw .stack (base idx) (fun _ => .undef) hsz hal hba
          change (Sem.writeVal a.snd a.fst 0 p.ty.stripConst v).bind
            (fun m2 => Sem.pushCallParams tags m2 base (idx + 1) (ps.zip vs)
              ((p.name, a.fst, p.ty) :: env) (a.fst :: blks)) = some res at hp
          cases hw : Sem.writeVal a.snd a.fst 0 p.ty.stripConst v with
          | none => simp [hw] at hp
          | some m2 =>
            simp only [hw, Option.bind] at hp
            have ⟨hw_norm, hvt_hd⟩ :
                Sem.writeVal a.snd a.fst 0 p.ty.stripConst (normZeroPtrArg p v) = some m2 ∧
                ValScalarTyped p.ty (normZeroPtrArg p v) := by
              rcases hok_hd with hvt | hptr
              · have hnorm_eq : normZeroPtrArg p v = v := by
                  unfold normZeroPtrArg
                  cases hu : p.ty.unqual <;> try rfl
                  cases v with
                  | «int» k bv =>
                    simp only [ValScalarTyped, hu] at hvt
                    rcases hvt with h | ⟨_, _, h⟩ <;> cases h
                  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => rfl
                rw [hnorm_eq]
                exact ⟨hw, hvt⟩
              · exact writeVal_ptr_norm hptr hw
            obtain ⟨hp_tl, hvt_tl⟩ := pushCallParams_normZeroPtr hlen' hok_tl hp
            simp only [List.zipWith_cons_cons, List.zip_cons_cons, Sem.pushCallParams]
            dsimp only [a] at hw_norm
            simp only [hsz, hal, hba, dite_true, Option.bind, hw_norm]
            refine ⟨hp_tl, fun pv hpv => ?_⟩
            rcases List.mem_cons.mp hpv with rfl | hmem
            · exact hvt_hd
            · exact hvt_tl pv hmem
        · simp [hsz, hal, hba] at hp
      · simp [hsz, hal] at hp
    · simp [hsz] at hp

/-- Project a non-variadic `FrozenCallSpec` into `Zlib.Proof.CallWPTermSpec` when `Pre`
already implies `ValScalarTyped` on all parameters. -/
theorem FrozenCallSpec.toCallWPTermSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (c : FrozenCallSpec prog cfg ext fn Pre Post)
    (hfn : prog.fns fn.name = some fn)
    (hvar : fn.variadic = false)
    (hvt : ∀ m os args, Pre m os args → args.length = fn.params.length →
      ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2) :
    Zlib.Proof.CallWPTermSpec prog cfg ext fn Pre Post := by
  intro args env blks m m1 os base callEnv callBlks fs ctx k Q hpre hlen hpush hcont
  have hfn' : prog.fns c.spec.sym = some fn := c.sym_eq ▸ hfn
  have hvar' : c.spec.variadic = false ∧ fn.variadic = false := ⟨c.variadic_eq.trans hvar, hvar⟩
  have hptys : List.map CTy.unqual (fn.params.map (·.ty)) = List.map CTy.unqual c.spec.paramTys := by
    rw [c.paramTys_eq]
  have hco := coerceCallArgs_of_valScalarTyped (m := m) hlen (hvt m os args hpre hlen)
  have hpush' : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args)
      (prog.fnStatics c.spec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) :=
    c.sym_eq ▸ hpush
  refine callSpec_to_wpTerm_body_of_coerce c.spec hfn' hvar' c.retTy_eq hptys hco hpush'
    ?_ (fun ret m' os' hp => hcont ret m' os' (by rw [← c.post_eq]; exact hp))
  rw [c.pre_eq]; exact hpre

/-- Project a non-variadic `FrozenCallSpec` into `Zlib.Proof.CallWPTermSpec` even when optional
zero-byte buffer pointer arguments are unconstrained (`normZeroPtrArg` invariance). -/
theorem FrozenCallSpec.toCallWPTermSpec_of_norm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (c : FrozenCallSpec prog cfg ext fn Pre Post)
    (hfn : prog.fns fn.name = some fn)
    (hvar : fn.variadic = false)
    (hok : ∀ m os args, Pre m os args → args.length = fn.params.length →
      ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2 ∨ ∃ inner, pv.1.ty.unqual = .ptr inner)
    (hpre_norm : ∀ m os args, Pre m os args → Pre m os (List.zipWith normZeroPtrArg fn.params args))
    (hpost_norm : ∀ m os args ret m' os', Pre m os args →
      Post m os (List.zipWith normZeroPtrArg fn.params args) ret m' os' → Post m os args ret m' os') :
    Zlib.Proof.CallWPTermSpec prog cfg ext fn Pre Post := by
  intro args env blks m m1 os base callEnv callBlks fs ctx k Q hpre hlen hpush hcont
  let args' := List.zipWith normZeroPtrArg fn.params args
  have hlen' : args'.length = fn.params.length := by simp [args', hlen]
  obtain ⟨hpush_norm, hvt_norm⟩ :=
    pushCallParams_normZeroPtr hlen (hok m os args hpre hlen) hpush
  have hfn' : prog.fns c.spec.sym = some fn := c.sym_eq ▸ hfn
  have hvar' : c.spec.variadic = false ∧ fn.variadic = false := ⟨c.variadic_eq.trans hvar, hvar⟩
  have hptys : List.map CTy.unqual (fn.params.map (·.ty)) = List.map CTy.unqual c.spec.paramTys := by
    rw [c.paramTys_eq]
  have hco := coerceCallArgs_of_valScalarTyped (m := m) hlen' hvt_norm
  have hpush' : Sem.pushCallParams prog.tags m base 0 (fn.params.zip args')
      (prog.fnStatics c.spec.sym ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) :=
    c.sym_eq ▸ hpush_norm
  refine callSpec_to_wpTerm_body_of_coerce c.spec hfn' hvar' c.retTy_eq hptys hco hpush'
    ?_ (fun ret m' os' hp => hcont ret m' os' (hpost_norm m os args ret m' os' hpre (by rw [← c.post_eq]; exact hp)))
  rw [c.pre_eq]; exact hpre_norm m os args hpre

/-- Project a non-variadic `FrozenCallSafeSpec` into `Zlib.Proof.CallSafeSpec` when `Pre`
already implies `ValScalarTyped` on all parameters. -/
theorem FrozenCallSafeSpec.toZlibCallSafeSpec {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (c : FrozenCallSafeSpec prog cfg ext fn Pre Post)
    (hfn : prog.fns fn.name = some fn)
    (hvar : fn.variadic = false)
    (hbud : ∀ m os args ret m' os', Pre m os args → Post m os args ret m' os' →
      os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (hvt : ∀ m os args, Pre m os args →
      args.length = fn.params.length ∧ ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2) :
    Zlib.Proof.CallSafeSpec prog cfg ext fn Pre Post := by
  have hfn' : prog.fns c.spec.sym = some fn := c.sym_eq ▸ hfn
  have hvar' : c.spec.variadic = false ∧ fn.variadic = false := ⟨c.variadic_eq.trans hvar, hvar⟩
  have hptys : List.map CTy.unqual (fn.params.map (·.ty)) = List.map CTy.unqual c.spec.paramTys := by
    rw [c.paramTys_eq]
  have hspec_z := c.spec.to_zlibCallSafeSpec_of_scalar hfn' c.sym_eq hvar' c.retTy_eq hptys
    (fun m os args ret m' os' hp hpo hb =>
      hbud m os args ret m' os' (by rw [← c.pre_eq]; exact hp) (by rw [← c.post_eq]; exact hpo) hb)
    (fun m os args hp => hvt m os args (by rw [← c.pre_eq]; exact hp))
  rw [c.pre_eq, c.post_eq] at hspec_z
  exact hspec_z

/-- Project a non-variadic `FrozenCallSafeSpec` into `Zlib.Proof.CallSafeSpec` using
`normZeroPtrArg` normalization for optional zero-byte buffer pointers. -/
theorem FrozenCallSafeSpec.toZlibCallSafeSpec_of_norm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {Pre : Mem → OSState → List Val → Prop}
    {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (c : FrozenCallSafeSpec prog cfg ext fn Pre Post)
    (hfn : prog.fns fn.name = some fn)
    (hvar : fn.variadic = false)
    (hbud : ∀ m os args ret m' os', Pre m os args → Post m os args ret m' os' →
      os.readBudget.isSome = true → os'.readBudget.isSome = true)
    (hok : ∀ m os args, Pre m os args → args.length = fn.params.length →
      ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2 ∨ ∃ inner, pv.1.ty.unqual = .ptr inner)
    (hpre_norm : ∀ m os args, Pre m os args → Pre m os (List.zipWith normZeroPtrArg fn.params args))
    (hpost_norm : ∀ m os args ret m' os', Pre m os args →
      Post m os (List.zipWith normZeroPtrArg fn.params args) ret m' os' → Post m os args ret m' os') :
    Zlib.Proof.CallSafeSpec prog cfg ext fn Pre Post := by
  have hfn' : prog.fns c.spec.sym = some fn := c.sym_eq ▸ hfn
  have hvar' : c.spec.variadic = false ∧ fn.variadic = false := ⟨c.variadic_eq.trans hvar, hvar⟩
  have hptys : List.map CTy.unqual (fn.params.map (·.ty)) = List.map CTy.unqual c.spec.paramTys := by
    rw [c.paramTys_eq]
  have hspec_z := c.spec.to_zlibCallSafeSpec hfn' c.sym_eq hvar' c.retTy_eq hptys
    (fun m os args ret m' os' hp hpo hb =>
      hbud m os args ret m' os' (by rw [← c.pre_eq]; exact hp) (by rw [← c.post_eq]; exact hpo) hb)
  intro args env blks m m1 os base callEnv callBlks fs ctx k Q hpre hlen hpush hcont
  let args' := List.zipWith normZeroPtrArg fn.params args
  have hlen' : args'.length = fn.params.length := by simp [args', hlen]
  obtain ⟨hpush_norm, hvt_norm⟩ := pushCallParams_normZeroPtr hlen (hok m os args hpre hlen) hpush
  have hco := coerceCallArgs_of_valScalarTyped (m := m) hlen' hvt_norm
  refine hspec_z args' env blks m m1 os base callEnv callBlks fs ctx k Q
    ⟨by rw [c.pre_eq]; exact hpre_norm m os args hpre, hco⟩ hlen' hpush_norm
    (fun ret m' os' hp => hcont ret m' os' (hpost_norm m os args ret m' os' hpre (by rw [← c.post_eq]; exact hp)))

abbrev SpecEnv.insert {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (c : C99.Proof.VCGen.CallSpec prog cfg ext) :
    SpecEnv prog cfg ext :=
  insertSpec c specs

abbrev SafeSpecEnv.insert {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) :
    SafeSpecEnv prog cfg ext :=
  insertSafeSpec c specs

@[simp] theorem SpecEnv.insert_self {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (c : C99.Proof.VCGen.CallSpec prog cfg ext) :
    SpecEnv.insert specs c c.sym = some c :=
  insertSpec_self c specs

@[simp] theorem SpecEnv.insert_ne {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SpecEnv prog cfg ext) (c : C99.Proof.VCGen.CallSpec prog cfg ext)
    {sym : String} (hne : sym ≠ c.sym) :
    SpecEnv.insert specs c sym = specs sym :=
  insertSpec_ne c specs hne

@[simp] theorem SafeSpecEnv.insert_self {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) :
    SafeSpecEnv.insert specs c c.sym = some c :=
  insertSafeSpec_self c specs

@[simp] theorem SafeSpecEnv.insert_ne {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (specs : SafeSpecEnv prog cfg ext) (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext)
    {sym : String} (hne : sym ≠ c.sym) :
    SafeSpecEnv.insert specs c sym = specs sym :=
  insertSafeSpec_ne c specs hne

/-! ## Section 2 — Concrete Frozen Instances (`Libc`, `ZutilAlloc`, `Wave1`, `Callbacks`, `Inffast`) -/

private theorem stdLibc_mem_allStdLibc :
    (stdLibcNames.all fun s => allStdLibcNames.contains s) = true := by decide

private theorem stdLibc_props :
    (stdLibcNames.all fun s => (s != "LSEEK") && isStdLibcSym s) = true := by decide

private theorem zlibLibc_hnfn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) :
    ∀ s ∈ stdLibcNames, prog.fns s = none :=
  fun s hs => by
    have hm : s ∈ allStdLibcNames := by
      have := List.all_eq_true.mp stdLibc_mem_allStdLibc s hs
      simpa using this
    exact hlib.prog_fns_eq ▸ prog0_fns_none_of_not_mem (stdLibc_not_mem_allFiles_fnNames hm)

private theorem zlibLibc_hext (userExt : ExtHandler) :
    ∀ s ∈ stdLibcNames, ∀ args m os out,
      Zlib.Spec.zlibExt userExt s args m os out ↔ Libc.ExtStep s args m os out :=
  fun s hs args m os out => by
    have hp := List.all_eq_true.mp stdLibc_props s hs
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    rcases hp with ⟨hnl, hstd⟩
    simp [zlibExt, hnl, hstd]

@[simp] theorem lseekAliasSpec_sym {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym targetSym : String) (htgt : targetSym = "lseek" ∨ targetSym = "lseek64")
    (hnfn : prog.fns sym = none)
    (hext : ∀ args m os out, ext sym args m os out ↔ Libc.ExtStep targetSym args m os out) :
    (lseekAliasSpec (prog := prog) (cfg := cfg) (ext := ext) sym targetSym htgt hnfn hext).sym = sym := rfl

@[simp] theorem lseekAliasSpec_paramTys {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym targetSym : String) (htgt : targetSym = "lseek" ∨ targetSym = "lseek64")
    (hnfn : prog.fns sym = none)
    (hext : ∀ args m os out, ext sym args m os out ↔ Libc.ExtStep targetSym args m os out) :
    (lseekAliasSpec (prog := prog) (cfg := cfg) (ext := ext) sym targetSym htgt hnfn hext).paramTys =
      [.int .i32, .int .i64, .int .i32] := rfl

@[simp] theorem lseekAliasSpec_retTy {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym targetSym : String) (htgt : targetSym = "lseek" ∨ targetSym = "lseek64")
    (hnfn : prog.fns sym = none)
    (hext : ∀ args m os out, ext sym args m os out ↔ Libc.ExtStep targetSym args m os out) :
    (lseekAliasSpec (prog := prog) (cfg := cfg) (ext := ext) sym targetSym htgt hnfn hext).retTy =
      .int .i64 := rfl

@[simp] theorem lseekAliasSpec_variadic {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym targetSym : String) (htgt : targetSym = "lseek" ∨ targetSym = "lseek64")
    (hnfn : prog.fns sym = none)
    (hext : ∀ args m os out, ext sym args m os out ↔ Libc.ExtStep targetSym args m os out) :
    (lseekAliasSpec (prog := prog) (cfg := cfg) (ext := ext) sym targetSym htgt hnfn hext).variadic =
      false := rfl

@[simp] theorem lseekAliasSpec_pre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym targetSym : String) (htgt : targetSym = "lseek" ∨ targetSym = "lseek64")
    (hnfn : prog.fns sym = none)
    (hext : ∀ args m os out, ext sym args m os out ↔ Libc.ExtStep targetSym args m os out) :
    (lseekAliasSpec (prog := prog) (cfg := cfg) (ext := ext) sym targetSym htgt hnfn hext).pre =
      LseekPre := rfl

@[simp] theorem lseekAliasSpec_post {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (sym targetSym : String) (htgt : targetSym = "lseek" ∨ targetSym = "lseek64")
    (hnfn : prog.fns sym = none)
    (hext : ∀ args m os out, ext sym args m os out ↔ Libc.ExtStep targetSym args m os out) :
    (lseekAliasSpec (prog := prog) (cfg := cfg) (ext := ext) sym targetSym htgt hnfn hext).post =
      LseekPost := rfl

@[simp] theorem callSpec_toSafeSpec_sym {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSpec prog cfg ext) : c.toSafeSpec.sym = c.sym := rfl
@[simp] theorem callSpec_toSafeSpec_paramTys {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSpec prog cfg ext) : c.toSafeSpec.paramTys = c.paramTys := rfl
@[simp] theorem callSpec_toSafeSpec_retTy {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSpec prog cfg ext) : c.toSafeSpec.retTy = c.retTy := rfl
@[simp] theorem callSpec_toSafeSpec_variadic {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSpec prog cfg ext) : c.toSafeSpec.variadic = c.variadic := rfl
@[simp] theorem callSpec_toSafeSpec_pre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSpec prog cfg ext) : c.toSafeSpec.pre = c.pre := rfl
@[simp] theorem callSpec_toSafeSpec_post {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSpec prog cfg ext) : c.toSafeSpec.post = c.post := rfl

@[simp] theorem callSafeSpec_toTermSpec_sym {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) : c.toTermSpec.sym = c.sym := rfl
@[simp] theorem callSafeSpec_toTermSpec_paramTys {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) : c.toTermSpec.paramTys = c.paramTys := rfl
@[simp] theorem callSafeSpec_toTermSpec_retTy {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) : c.toTermSpec.retTy = c.retTy := rfl
@[simp] theorem callSafeSpec_toTermSpec_variadic {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) : c.toTermSpec.variadic = c.variadic := rfl
@[simp] theorem callSafeSpec_toTermSpec_pre {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) :
    c.toTermSpec.pre = fun m os args => os.readBudget.isSome = true ∧ c.pre m os args := rfl
@[simp] theorem callSafeSpec_toTermSpec_post {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (c : C99.Proof.VCGen.CallSafeSpec prog cfg ext) : c.toTermSpec.post = c.post := rfl

/-- Frozen `CallSpec` for patched zlib's `"LSEEK"` alias (mapped to `Libc.ExtStep "lseek64"`). -/
def zlibLseekSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  lseekAliasSpec "LSEEK" "lseek64" (.inr rfl)
    (hlib.prog_fns_eq ▸ prog0_fns_LSEEK)
    (fun _ _ _ _ => by simp [zlibExt])

/-- Shared `SafeSpecEnv` covering all 19 `stdLibcProtos` functions plus patched zlib's `"LSEEK"`
alias (mapped to `Libc.ExtStep "lseek64"`). -/
def zlibLibcSafeSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SafeSpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  SafeSpecEnv.insert
    (stdLibcSafeSpecEnv (zlibLibc_hnfn hlib) (zlibLibc_hext userExt))
    (zlibLseekSpec hlib userExt).toSafeSpec

/-- Shared terminating `SpecEnv` obtained from `zlibLibcSafeSpecEnv` (for modules that do not
require unbounded `read`). -/
def zlibLibcSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  (zlibLibcSafeSpecEnv hlib userExt).toTermSpecs

@[simp] theorem zlibLibcSafeSpecEnv_LSEEK
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    zlibLibcSafeSpecEnv hlib userExt "LSEEK" = some (zlibLseekSpec hlib userExt).toSafeSpec := by
  simp [zlibLibcSafeSpecEnv, zlibLseekSpec]

@[simp] theorem zlibLibcSpecEnv_LSEEK
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    zlibLibcSpecEnv hlib userExt "LSEEK" = some (zlibLseekSpec hlib userExt).toSafeSpec.toTermSpec := by
  simp [zlibLibcSpecEnv]

@[simp] theorem zlibLibcSafeSpecEnv_ne_LSEEK
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler)
    {sym : String} (hne : sym ≠ "LSEEK") :
    zlibLibcSafeSpecEnv hlib userExt sym =
      stdLibcSafeSpecEnv (zlibLibc_hnfn hlib) (zlibLibc_hext userExt) sym := by
  unfold zlibLibcSafeSpecEnv
  rw [SafeSpecEnv.insert_ne _ _ (by simpa [zlibLseekSpec] using hne)]

@[simp] theorem zlibLibcSpecEnv_ne_LSEEK
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler)
    {sym : String} (hne : sym ≠ "LSEEK") :
    zlibLibcSpecEnv hlib userExt sym =
      (stdLibcSafeSpecEnv (zlibLibc_hnfn hlib) (zlibLibc_hext userExt) sym).map
        CallSafeSpec.toTermSpec := by
  simp [zlibLibcSpecEnv, hne]

/-- Frozen `zutil` allocator and error-string specs (`zcalloc`, `zcfree`, `zError`). -/
structure ZutilAllocFrozenSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  zcalloc : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zcallocSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zcfree : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zcfreeSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zError : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zErrorSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)

/-- Concrete `ZutilAllocFrozenSpecs` instance instantiated from `LocalLift` / `VCGenBridge`. -/
def zutilAllocFrozenSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ZutilAllocFrozenSpecs prog gEnv m0 os0 userExt where
  zcalloc := zcallocCallSpec hlib
  zcallocSafe := zcallocCallSafeSpec hlib
  zcfree := zcfreeCallSpec hlib
  zcfreeSafe := zcfreeCallSafeSpec hlib
  zError := zErrorCallSpec hlib
  zErrorSafe := zErrorCallSafeSpec hlib

/-- Frozen Wave 1 utility and checksum `CallSpec` / `CallSafeSpec` bundle. -/
structure Wave1FrozenSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  adler32_z : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  adler32_zSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  adler32 : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  adler32Safe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  adler32_combine_ : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  adler32_combine_Safe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  crc32_z : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  crc32_zSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  crc32 : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  crc32Safe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zlibCompileFlags : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  zlibCompileFlagsSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  compressBound_z : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  compressBound_zSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  compressBound : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  compressBoundSafe : C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)

/-- Concrete `Wave1FrozenSpecs` instance instantiated from `VCGenBridge`. -/
def wave1FrozenSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hlib : InitLibzProps prog gEnv m0 os0) (userExt : ExtHandler) :
    Wave1FrozenSpecs prog gEnv m0 os0 userExt where
  adler32_z := adler32_z_vcTermSpec hlib
  adler32_zSafe := adler32_z_vcSpec hlib
  adler32 := adler32_vcTermSpec hlib
  adler32Safe := adler32_vcSpec hlib
  adler32_combine_ := adler32_combine__vcTermSpec hlib
  adler32_combine_Safe := adler32_combine__vcSpec hlib
  crc32_z := crc32_z_vcTermSpec hlib
  crc32_zSafe := crc32_z_vcSpec hlib
  crc32 := crc32_vcTermSpec hlib
  crc32Safe := crc32_vcSpec hlib
  zlibCompileFlags := zlibCompileFlags_vcTermSpec hlib
  zlibCompileFlagsSafe := zlibCompileFlags_vcSpec hlib
  compressBound_z := compressBound_z_vcTermSpec hlib
  compressBound_zSafe := compressBound_z_vcSpec hlib
  compressBound := compressBound_vcTermSpec hlib
  compressBoundSafe := compressBound_vcSpec hlib

/-- Convert Wave-1 read-only extension `ROExt m m'` into a pure `LocalEffect`. -/
theorem wave1_roExt_to_localEffect {m m' : Mem} {os : OSState} (hro : ROExt m m') :
    LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False) :=
  LocalEffect.of_roExt hro

/-- Frozen indirect user-callback wrappers for `inflateBack`'s `in_func` and `out_func`. -/
structure SafeUserCallbackSpecs (prog : Prog) (m0 : Mem) (v : ClientView)
    (owned userWrite : BlockSet) (userExt : ExtHandler) : Type where
  inFunc : (sym : String) → prog.fns sym = none → sym ≠ "LSEEK" →
    Zlib.Spec.isStdLibcSym sym = false →
    C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  outFunc : (sym : String) → prog.fns sym = none → sym ≠ "LSEEK" →
    Zlib.Spec.isStdLibcSym sym = false →
    C99.Proof.VCGen.CallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)

/-- Concrete `SafeUserCallbackSpecs` instance under `SafeUserCallbacks`. -/
def safeUserCallbackSpecs {prog : Prog} {m0 : Mem} {v : ClientView}
    {owned userWrite : BlockSet} {userExt : ExtHandler}
    (hsafe : Zlib.Spec.SafeUserCallbacks prog.tags m0 v owned userWrite userExt) :
    SafeUserCallbackSpecs prog m0 v owned userWrite userExt where
  inFunc sym hnfn hnl hnstd := inFuncCallbackSpec sym hnfn hnl hnstd hsafe
  outFunc sym hnfn hnl hnstd := outFuncCallbackSpec sym hnfn hnl hnstd hsafe

/-- Local-footprint-strengthened postcondition for `inflate_fast` (definitionally identical
to `Zlib.Proof.InflateFastLocalPost`, decoupled here so `FrozenSpecs` does not import the
heavy `Zlib.Proof.Inffast` proof module). -/
def FrozenInflateFastPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateFastPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (sb ob stBid : BlockId) (soff ooff : Int64) (availOut : Nat),
    args.head? = some (.ptr sb soff) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr stBid 0) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    LocalEffect m m' os os'
      [(sb, soff.toInt.toNat, soff.toInt.toNat + 12),
       (sb, soff.toInt.toNat + 24, soff.toInt.toNat + 36),
       (sb, soff.toInt.toNat + 48, soff.toInt.toNat + 56),
       (ob, ooff.toInt.toNat, ooff.toInt.toNat + availOut),
       (stBid, 8, 12),
       (stBid, 96, 108)]
      (fun _ => False) (fun _ => False) (fun _ => False) ∧
    (readNatField? prog.tags m' (.ptr stBid 0) "inflate_state" "mode" = some 16209 →
      ∃ mb blk, readField? prog.tags m' (.ptr sb soff) "z_stream_s" "msg" = some (.ptr mb 0) ∧
        m'.blocks mb = some blk ∧ blk.kind = .global ∧ blk.perm = .ro)

/-- Concrete frozen verification bundle for `Zlib.Inffast` (`load64`, `copy_back`,
`inflate_fast`) and its Stage-3 `InffastSpecs` projection.
Instantiated in `Zlib/Proof/InffastFrozen.lean`. -/
structure InffastFrozenSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  load64 : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  copy_back : C99.Proof.VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
  inflate_fast : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inffast.inffastTU_fn_inflate_fast
    (InflateFastPre prog gEnv m0 os0) (FrozenInflateFastPost prog gEnv m0 os0)
  toInvariant : InffastSpecs prog gEnv m0 os0 userExt

/-! ## Section 3 — Stage-1 & Stage-2 `LocalEffect`-Strengthened Interface Bundles -/

/-! ### 3.1 `Inftrees` (M1A output, M2A/M2B/M3 input) -/

def FrozenInflateTablePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateTablePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (typeCode : BitVec 32) (lensPtr : Val) (codesVal : BitVec 32)
    (tablePtr bitsPtr workPtr : Val) (tpb bpb tb wb : BlockId)
    (tpo bpo toff woff : Int64) (cap : Nat),
    args = [.int .u32 typeCode, lensPtr, .int .u32 codesVal, tablePtr, bitsPtr, workPtr] ∧
    tablePtr = .ptr tpb tpo ∧
    Sem.readVal prog.tags m tpb tpo huffCodeCTy.ptr = some (.ptr tb toff) ∧
    bitsPtr = .ptr bpb bpo ∧
    workPtr = .ptr wb woff ∧
    inflateTableMinCap typeCode.toNat ≤ cap ∧
    LocalEffect m m' os os'
      [(tpb, tpo.toInt.toNat, tpo.toInt.toNat + 8),
       (bpb, bpo.toInt.toNat, bpo.toInt.toNat + 4),
       (tb, toff.toInt.toNat, toff.toInt.toNat + 4 * cap),
       (wb, woff.toInt.toNat, woff.toInt.toNat + 2 * 288)]
      (fun _ => False) (fun _ => False) (fun _ => False)

def InflateFixedPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ statePtr stBid stOff, args = [statePtr] ∧ statePtr = .ptr stBid stOff ∧
    TypedCell prog.tags m statePtr (.structTy "inflate_state")

def InflateFixedPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ statePtr stBid stOff, args = [statePtr] ∧ statePtr = .ptr stBid stOff ∧
    FramePreserved m m' (fun b => b = stBid) ∧
    StackPostPreserved m m' (fun b => b = stBid) ∧
    (∀ fld, fld ∉ (["lencode", "lenbits", "distcode", "distbits"] : List String) →
      readField? prog.tags m' statePtr "inflate_state" fld =
        readField? prog.tags m statePtr "inflate_state" fld) ∧
    (∃ lfb lfty lblk, gEnv.lookup "lenfix" = some (lfb, lfty) ∧ m'.blocks lfb = some lblk ∧
      readField? prog.tags m' statePtr "inflate_state" "lencode" = some (.ptr lfb 0)) ∧
    (∃ dfb dfty dblk, gEnv.lookup "distfix" = some (dfb, dfty) ∧ m'.blocks dfb = some dblk ∧
      readField? prog.tags m' statePtr "inflate_state" "distcode" = some (.ptr dfb 0)) ∧
    readNatField? prog.tags m' statePtr "inflate_state" "lenbits" = some 9 ∧
    readNatField? prog.tags m' statePtr "inflate_state" "distbits" = some 5

def FrozenInflateFixedPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateFixedPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ statePtr stBid stOff, args = [statePtr] ∧ statePtr = .ptr stBid stOff ∧
    LocalEffect m m' os os' [] (fun b => b = stBid) (fun _ => False) (fun _ => False)

/-- Frozen `Type`-valued interface for `Zlib.Inftrees` (M1A). -/
structure FrozenInftreesSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  inflate_table : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_table
    (InflateTablePre prog gEnv m0 os0) (FrozenInflateTablePost prog gEnv m0 os0)
  inflate_fixed : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inftrees.inftreesTU_fn_inflate_fixed
    (InflateFixedPre prog gEnv m0 os0) (FrozenInflateFixedPost prog gEnv m0 os0)

/-- Project `FrozenInftreesSpecs` into `Invariant.InftreesSpecs` for Stage 3. -/
theorem FrozenInftreesSpecs.toInvariant {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (s : FrozenInftreesSpecs prog gEnv m0 os0 userExt) :
    InftreesSpecs prog gEnv m0 os0 userExt where
  inflate_table_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateTablePre prog gEnv m0 os0)
      (Post1 := FrozenInflateTablePost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.inflate_table.toCallWPTermSpec h.prog_fns_inflate_table rfl fun m os args hpre hlen pv hpv => ?_
    rcases hpre with ⟨_, tc, lensPtr, codesVal, tablePtr, bitsPtr, workPtr,
      lb, tpb, bpb, tb, wb, loff, tpo, bpo, toff, woff, _, _, _, _, rfl,
      _, _, _, _, _, _, _, rfl, _, _, _, rfl, _, _, _, _, _, _, _, rfl, _, _, _, _, rfl, _⟩
    simp only [Zlib.Inftrees.inftreesTU_fn_inflate_table, List.zip, List.zipWith,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨tc, rfl⟩
    · exact Or.inr ⟨lb, loff, rfl⟩
    · exact ⟨codesVal, rfl⟩
    · exact Or.inr ⟨tpb, tpo, rfl⟩
    · exact Or.inr ⟨bpb, bpo, rfl⟩
    · exact Or.inr ⟨wb, woff, rfl⟩
  inflate_fixed_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateFixedPre prog gEnv m0 os0)
      (Post1 := FrozenInflateFixedPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.inflate_fixed.toCallWPTermSpec h.prog_fns_inflate_fixed rfl fun m os args hpre hlen pv hpv => ?_
    rcases hpre with ⟨_, statePtr, stBid, stOff, rfl, rfl, _⟩
    simp only [Zlib.Inftrees.inftreesTU_fn_inflate_fixed, List.zip, List.zipWith,
      List.mem_singleton] at hpv
    subst hpv
    exact Or.inr ⟨stBid, stOff, rfl⟩

/-! ### 3.2 `Trees` (M1B output, M1C/M2C/M3 input) -/

def TrInitPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr stBid, args = [sPtr] ∧ sPtr = .ptr stBid 0 ∧
    HeapRwBlock m stBid 5968 8 ∧
    TypedCell prog.tags m sPtr (.structTy "internal_state")

def TrInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr stBid, args = [sPtr] ∧ sPtr = .ptr stBid 0 ∧
    FramePreserved m m' (fun b => b = stBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False) ∧
    (∀ fld, fld ∉ (["l_desc", "d_desc", "bl_desc", "bi_buf", "bi_valid", "bi_used",
        "dyn_ltree", "dyn_dtree", "bl_tree", "opt_len", "static_len", "sym_next",
        "matches"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∃ b_sld b_sdd b_sbld,
      gEnv.lookup "static_l_desc" = some (b_sld, staticTreeDescConstTy) ∧
      gEnv.lookup "static_d_desc" = some (b_sdd, staticTreeDescConstTy) ∧
      gEnv.lookup "static_bl_desc" = some (b_sbld, staticTreeDescConstTy) ∧
      Sem.readVal prog.tags m' stBid 2904 (.ptr ctDataCTy) = some (.ptr stBid 212) ∧
      Sem.readVal prog.tags m' stBid 2920 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
        some (.ptr b_sld 0) ∧
      Sem.readVal prog.tags m' stBid 2928 (.ptr ctDataCTy) = some (.ptr stBid 2504) ∧
      Sem.readVal prog.tags m' stBid 2944 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
        some (.ptr b_sdd 0) ∧
      Sem.readVal prog.tags m' stBid 2952 (.ptr ctDataCTy) = some (.ptr stBid 2748) ∧
      Sem.readVal prog.tags m' stBid 2968 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
        some (.ptr b_sbld 0)) ∧
    Sem.readVal prog.tags m' stBid 2912 (.int .i32) = Sem.readVal prog.tags m stBid 2912 (.int .i32) ∧
    Sem.readVal prog.tags m' stBid 2936 (.int .i32) = Sem.readVal prog.tags m stBid 2936 (.int .i32) ∧
    Sem.readVal prog.tags m' stBid 2960 (.int .i32) = Sem.readVal prog.tags m stBid 2960 (.int .i32) ∧
    readNatField? prog.tags m' sPtr "internal_state" "bi_buf" = some 0 ∧
    readNatField? prog.tags m' sPtr "internal_state" "bi_valid" = some 0 ∧
    readNatField? prog.tags m' sPtr "internal_state" "bi_used" = some 0 ∧
    readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
    readNatField? prog.tags m' sPtr "internal_state" "opt_len" = some 0 ∧
    readNatField? prog.tags m' sPtr "internal_state" "static_len" = some 0 ∧
    readNatField? prog.tags m' sPtr "internal_state" "matches" = some 0 ∧
    (∀ i < 286, Sem.readVal prog.tags m' stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (if i = 256 then 1 else 0)))) ∧
    (∀ i < 30, Sem.readVal prog.tags m' stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 0#16)) ∧
    (∀ i < 19, Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
      some (.int .u16 0#16)) ∧
    (∀ i < 573, Sem.readVal prog.tags m' stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
      Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16)) ∧
    (∀ i, 286 ≤ i → i < 573 →
      Sem.readVal prog.tags m' stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * i)) (.int .u16)) ∧
    (∀ i < 61, Sem.readVal prog.tags m' stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
      Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16)) ∧
    (∀ i, 30 ≤ i → i < 61 →
      Sem.readVal prog.tags m' stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16)) ∧
    (∀ i < 39, Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) =
      Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16)) ∧
    (∀ i, 19 ≤ i → i < 39 →
      Sem.readVal prog.tags m' stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) =
        Sem.readVal prog.tags m stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16)) ∧
    (∀ i < 16, Sem.readVal prog.tags m' stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16) =
      Sem.readVal prog.tags m stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16)) ∧
    (∀ i < 573, Sem.readVal prog.tags m' stBid (Int64.ofNat (5308 + i)) (.int .u8) =
      Sem.readVal prog.tags m stBid (Int64.ofNat (5308 + i)) (.int .u8))

def FrozenTrInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sPtr stBid, args = [sPtr] ∧ sPtr = .ptr stBid 0 ∧
    LocalEffect m m' os os' [] (fun b => b = stBid) (fun _ => False) (fun _ => False)

def TrStoredBlockPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr bufPtr storedLen last strmPtr sb soff dw pend bv pbsz,
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    (last.toInt = 0 ∨ last.toInt = 1) ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    pend + (bv + 10) / 8 + 4 + storedLen.toNat ≤ pbsz ∧
    (storedLen.toNat = 0 ∨
      (Readable m bufPtr storedLen.toNat ∧
        DisjointFrom bufPtr (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = sb)))

def TrStoredBlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr bufPtr storedLen last strmPtr dw pend bv pend',
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some pend' ∧
    pend' = pend + (bv + 10) / 8 + 4 + storedLen.toNat ∧
    readIntField? prog.tags m' sPtr "internal_state" "bi_valid" = some 0 ∧
    4 + storedLen.toNat ≤ pend' ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenTrStoredBlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrStoredBlockPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

def TrFlushBitsPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr strmPtr sb soff dw bv pend pbsz,
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvCore prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    (8 ≤ bv → readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)) ∧
    (16 ≤ bv → pend + 2 ≤ pbsz) ∧
    (8 ≤ bv → pend + 1 ≤ pbsz)

def TrFlushBitsPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr strmPtr dw pend pend' bv bv', args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInvCore prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some pend' ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' sPtr "internal_state" "bi_valid" = some bv' ∧
    bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv) ∧
    pend' = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0) ∧
    (bv < 8 →
      readField? prog.tags m' sPtr "internal_state" "bi_buf" =
        readField? prog.tags m sPtr "internal_state" "bi_buf") ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenTrFlushBitsPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrFlushBitsPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (dw : DeflateWitness) (bv : Nat), args = [.ptr dw.stBid 0] ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid))
      (fun _ => False) (fun _ => False)

def TrAlignPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr strmPtr sb soff dw pend pbsz,
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    pend + 10 ≤ pbsz

def TrAlignPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr strmPtr dw pend pend', args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some pend' ∧
    pend' ≤ pend + 4 ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenTrAlignPost := TrAlignPost

def FrozenTrAlignLocalPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrAlignPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args = [.ptr dw.stBid 0] ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

def TrFlushBlockPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr bufPtr storedLen last strmPtr sb soff dw lvl pend bv pbsz,
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    (last.toInt = 0 ∨ last.toInt = 1) ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    (∃ status, readIntField? prog.tags m sPtr "internal_state" "status" = some status ∧ 113 ≤ status) ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧
    (lvl ≤ 0 ∨ ∃ dt, readIntField? prog.tags m strmPtr "z_stream_s" "data_type" = some dt) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    storedLen.toNat + 4 < 2 ^ 64 ∧
    (lvl ≤ 0 →
      readNatField? prog.tags m sPtr "internal_state" "matches" = some 0 ∧
      (∃ bb bo, bufPtr = .ptr bb bo) ∧
      pend + (bv + 10) / 8 + 4 + storedLen.toNat ≤ pbsz) ∧
    (0 < lvl → pend = 0) ∧
    (storedLen.toNat = 0 ∨ bufPtr = .null ∨
      (Readable m bufPtr storedLen.toNat ∧
        DisjointFrom bufPtr (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = sb)))

def TrFlushBlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr bufPtr storedLen last strmPtr sb soff dw,
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
        "block_start", "lookahead", "match_available", "match_length", "prev_length",
        "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
        "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end",
        "strm"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
        "total_out", "adler", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun b => b = sb) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenTrFlushBlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrFlushBlockPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, ∃ sb soff, args.head? = some (.ptr dw.stBid 0) ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

def TrTallyPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr dist lc strmPtr sb soff dw symNext symEnd,
    args = [sPtr, .int .u32 dist, .int .u32 lc] ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
    (∀ lvl, readIntField? prog.tags m sPtr "internal_state" "level" = some lvl →
      lvl = 0 → dist = 0#32) ∧
    readNatField? prog.tags m sPtr "internal_state" "sym_next" = some symNext ∧
    readNatField? prog.tags m sPtr "internal_state" "sym_end" = some symEnd ∧
    symNext + 3 ≤ symEnd ∧ lc.toNat < 256 ∧ dist.toNat ≤ 32768

def TrTallyPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr dist lc strmPtr dw symNext symEnd r,
    args = [sPtr, .int .u32 dist, .int .u32 lc] ∧
    sPtr = .ptr dw.stBid 0 ∧
    ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = 1) ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "sym_next" = some symNext ∧
    readNatField? prog.tags m sPtr "internal_state" "sym_end" = some symEnd ∧
    readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some (symNext + 3) ∧
    (r.toInt = 0 → symNext + 6 ≤ symEnd) ∧
    (∀ fld, fld ∉ (["sym_buf", "sym_next", "opt_len", "static_len", "matches",
        "dyn_ltree", "dyn_dtree"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenTrTallyPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrTallyPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

/-- Frozen `Type`-valued interface for `Zlib.Trees` (M1B). -/
structure FrozenTreesSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  _tr_init : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Trees.treesTU_fn__tr_init
    (TrInitPre prog gEnv m0 os0) (FrozenTrInitPost prog gEnv m0 os0)
  _tr_stored_block : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Trees.treesTU_fn__tr_stored_block
    (TrStoredBlockPre prog gEnv m0 os0) (FrozenTrStoredBlockPost prog gEnv m0 os0)
  _tr_flush_bits : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Trees.treesTU_fn__tr_flush_bits
    (TrFlushBitsPre prog gEnv m0 os0) (FrozenTrFlushBitsPost prog gEnv m0 os0)
  _tr_align : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Trees.treesTU_fn__tr_align
    (TrAlignPre prog gEnv m0 os0) (FrozenTrAlignLocalPost prog gEnv m0 os0)
  _tr_flush_block : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Trees.treesTU_fn__tr_flush_block
    (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0)
  _tr_tally : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Trees.treesTU_fn__tr_tally
    (TrTallyPre prog gEnv m0 os0) (FrozenTrTallyPost prog gEnv m0 os0)

/-- Project `FrozenTreesSpecs` into `Invariant.TreesSpecs` for Stage 3. -/
theorem FrozenTreesSpecs.toInvariant {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (s : FrozenTreesSpecs prog gEnv m0 os0 userExt) :
    TreesSpecs prog gEnv m0 os0 userExt where
  _tr_init_spec := by
    refine CallWPTermSpec.mono (Pre1 := TrInitPre prog gEnv m0 os0)
      (Post1 := FrozenTrInitPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s._tr_init.toCallWPTermSpec h.prog_fns__tr_init rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, stBid, rfl, rfl, _⟩
    simp only [Zlib.Trees.treesTU_fn__tr_init, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨stBid, 0, rfl⟩
  _tr_stored_block_spec := by
    refine CallWPTermSpec.mono (Pre1 := TrStoredBlockPre prog gEnv m0 os0)
      (Post1 := FrozenTrStoredBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s._tr_stored_block.toCallWPTermSpec_of_norm h.prog_fns__tr_stored_block rfl ?_ ?_ ?_
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨_, sPtr, bufPtr, storedLen, last, _, _, _, dw, _, _, _, rfl, _, rfl, _⟩
      simp only [Zlib.Trees.treesTU_fn__tr_stored_block, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨dw.stBid, 0, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨storedLen, rfl⟩
      · exact Or.inl ⟨last, rfl⟩
    · intro m os args hpre
      rcases hpre with ⟨hl, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw,
        pend, bv, pbsz, rfl, hlast, hsp, hst, hinv, hsb, hpo, hpd, hbv, hpbs, hbd, hbuf⟩
      subst hsp hst
      dsimp only [Zlib.Trees.treesTU_fn__tr_stored_block, List.zipWith, normZeroPtrArg, CTy.unqual]
      refine ⟨hl, .ptr dw.stBid 0, _,
        storedLen, last, .ptr sb soff, sb, soff, dw, pend, bv, pbsz, rfl, hlast, rfl, rfl, hinv, hsb, hpo,
        hpd, hbv, hpbs, hbd, ?_⟩
      rcases hbuf with h0 | ⟨hrd, hdisj⟩
      · exact Or.inl h0
      · rcases hrd with ⟨bb, bo, bblk, hbp, hrest⟩
        subst hbp
        exact Or.inr ⟨⟨bb, bo, bblk, rfl, hrest⟩, hdisj⟩
    · intro m os args ret m' os' hpre ⟨⟨hrv, hos, hl', sPtr, _, storedLen, last, strmPtr, dw, pend, bv, pend',
        hargs, hsp, hinv, hinv', hpd0, hbv0, hpd, hpeq, hbv', h4, hfld, hfp, hsp', hnhl⟩, dw1, hhd1, heff1⟩
      rcases hpre with ⟨_, sPtr0, bufPtr0, storedLen0, last0, _, _, _, dw0, _, _, _, rfl, _, hsp0, _⟩
      subst hsp0
      dsimp only [Zlib.Trees.treesTU_fn__tr_stored_block, List.zipWith, normZeroPtrArg, CTy.unqual] at hargs hhd1
      injection hargs with h1 h2; injection h2 with _ h4a; injection h4a with h5 h6
      cases h5; cases h6
      exact ⟨⟨hrv, hos, hl', sPtr, bufPtr0, storedLen, last, strmPtr, dw, pend, bv, pend',
          by subst h1; rfl, hsp, hinv, hinv', hpd0, hbv0, hpd, hpeq, hbv', h4, hfld, hfp, hsp', hnhl⟩,
        dw1, by simpa [h1] using hhd1, heff1⟩
  _tr_flush_bits_spec := by
    refine CallWPTermSpec.mono (Pre1 := TrFlushBitsPre prog gEnv m0 os0)
      (Post1 := FrozenTrFlushBitsPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s._tr_flush_bits.toCallWPTermSpec h.prog_fns__tr_flush_bits rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, _, _, _, dw, _, _, _, rfl, rfl, _⟩
    simp only [Zlib.Trees.treesTU_fn__tr_flush_bits, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨dw.stBid, 0, rfl⟩
  _tr_align_spec := by
    refine CallWPTermSpec.mono (Pre1 := TrAlignPre prog gEnv m0 os0)
      (Post1 := FrozenTrAlignLocalPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s._tr_align.toCallWPTermSpec h.prog_fns__tr_align rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, _, _, _, dw, _, _, rfl, rfl, _⟩
    simp only [Zlib.Trees.treesTU_fn__tr_align, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨dw.stBid, 0, rfl⟩
  _tr_flush_block_spec := by
    refine CallWPTermSpec.mono (Pre1 := TrFlushBlockPre prog gEnv m0 os0)
      (Post1 := FrozenTrFlushBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s._tr_flush_block.toCallWPTermSpec_of_norm h.prog_fns__tr_flush_block rfl ?_ ?_ ?_
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨_, sPtr, bufPtr, storedLen, last, _, _, _, dw, _, _, _, _, rfl, _, rfl, _⟩
      simp only [Zlib.Trees.treesTU_fn__tr_flush_block, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨dw.stBid, 0, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨storedLen, rfl⟩
      · exact Or.inl ⟨last, rfl⟩
    · intro m os args hpre
      rcases hpre with ⟨hl, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw,
        lvl, pend, bv, pbsz, rfl, hlast, hsp, hst, hinv, htc, hst113, hlv, hdt, hsb, hpo, hpd, hbv, hpbs,
        hsl64, hl0, hlpos, hbuf⟩
      subst hsp hst
      dsimp only [Zlib.Trees.treesTU_fn__tr_flush_block, List.zipWith, normZeroPtrArg, CTy.unqual]
      refine ⟨hl, .ptr dw.stBid 0, _,
        storedLen, last, .ptr sb soff, sb, soff, dw, lvl, pend, bv, pbsz,
        rfl, hlast, rfl, rfl, hinv, htc, hst113, hlv, hdt, hsb, hpo, hpd, hbv, hpbs, hsl64, ?_, hlpos, ?_⟩
      · intro hle0
        obtain ⟨hmt0, ⟨bb, bo, rfl⟩, hbd⟩ := hl0 hle0
        exact ⟨hmt0, ⟨bb, bo, rfl⟩, hbd⟩
      · rcases hbuf with h0 | hnull | ⟨hrd, hdisj⟩
        · exact Or.inl h0
        · subst hnull; exact Or.inr (Or.inl rfl)
        · rcases hrd with ⟨bb, bo, bblk, hbp, hrest⟩
          subst hbp
          exact Or.inr (Or.inr ⟨⟨bb, bo, bblk, rfl, hrest⟩, hdisj⟩)
    · intro m os args ret m' os' hpre ⟨⟨hrv, hos, hl', sPtr, _, storedLen, last, strmPtr, sb, soff, dw,
        hargs, hsp, hst, hinv, hinv', hacc, hsn, hfi, hfs, hpor, hfp, hsp', hnhl⟩, dw1, sb1, soff1, hhd1, hstrm1, heff1⟩
      rcases hpre with ⟨_, sPtr0, bufPtr0, storedLen0, last0, _, _, _, dw0, _, _, _, _, rfl, _, hsp0, _⟩
      subst hsp0
      dsimp only [Zlib.Trees.treesTU_fn__tr_flush_block, List.zipWith, normZeroPtrArg, CTy.unqual] at hargs hhd1
      injection hargs with h1 h2; injection h2 with _ h4a; injection h4a with h5 h6
      cases h5; cases h6
      exact ⟨⟨hrv, hos, hl', sPtr, bufPtr0, storedLen, last, strmPtr, sb, soff, dw,
          by subst h1; rfl, hsp, hst, hinv, hinv', hacc, hsn, hfi, hfs, hpor, hfp, hsp', hnhl⟩,
        dw1, sb1, soff1, by simpa [h1] using hhd1, hstrm1, heff1⟩
  _tr_tally_spec := by
    refine CallWPTermSpec.mono (Pre1 := TrTallyPre prog gEnv m0 os0)
      (Post1 := FrozenTrTallyPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s._tr_tally.toCallWPTermSpec h.prog_fns__tr_tally rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, dist, lc, _, _, _, dw, _, _, rfl, rfl, _⟩
    simp only [Zlib.Trees.treesTU_fn__tr_tally, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl
    · exact Or.inr ⟨dw.stBid, 0, rfl⟩
    · exact ⟨dist, rfl⟩
    · exact ⟨lc, rfl⟩

/-! ### 3.3 `Deflate` Internal (`M1C`) & Export (`M2C`) -/

def DeflateStateCheckPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       ((readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some .null ∨
         readField? prog.tags m strmPtr "z_stream_s" "zfree" = some .null ∨
         readField? prog.tags m strmPtr "z_stream_s" "state" = some .null) ∨
        ∃ stBid, DeflateStateCheckReady prog.tags m strmPtr stBid))

def DeflateStateCheckPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr, args = [strmPtr] ∧
    (((strmPtr = .null ∨
       readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some .null ∨
       readField? prog.tags m strmPtr "z_stream_s" "zfree" = some .null ∨
       readField? prog.tags m strmPtr "z_stream_s" "state" = some .null) ∧ ret = .int .i32 1) ∨
     ((∃ stBid, DeflateStateCheckReady prog.tags m strmPtr stBid) ∧ ret = .int .i32 0))

def DeflateResetKeepPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff dw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateAllocInv prog.tags m strmPtr dw ∧
    sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList

def DeflateResetKeepPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateAllocInv prog.tags m strmPtr dw ∧
    DeflateLmInitReady prog.tags gEnv m' strmPtr dw ∧
    (DeflateStateInv prog.tags gEnv m strmPtr dw →
      DeflateStateInv prog.tags gEnv m' strmPtr dw) ∧
    StreamAccumulatorsInit prog.tags m' strmPtr ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
    readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
    (∀ wrap0, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" =
        some (if wrap0 < 0 then -wrap0 else wrap0)) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenDeflateResetKeepPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateResetKeepPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw, args = [.ptr sb soff] ∧ DeflateAllocInv prog.tags m (.ptr sb soff) dw ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False)

def LmInitPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr strmPtr sb soff dw, args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    strmPtr = .ptr sb soff ∧ DeflateLmInitReady prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList

def LmInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr strmPtr dw, args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    DeflateLmInitReady prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex",
        "method", "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size",
        "pending_buf", "pending_buf_size", "pending_out", "pending", "sym_buf",
        "lit_bufsize", "sym_next", "sym_end", "bi_buf", "bi_valid", "bi_used",
        "strm"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.headBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenLmInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  LmInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args = [.ptr dw.stBid 0] ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False)

def PutShortMSBPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr bval strmPtr sb soff dw pend pbsz,
    args = [sPtr, .int .u32 bval] ∧ sPtr = .ptr dw.stBid 0 ∧
    strmPtr = .ptr sb soff ∧ DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    pend + 2 ≤ pbsz

def PutShortMSBPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr bval strmPtr dw pend,
    args = [sPtr, .int .u32 bval] ∧ sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some (pend + 2) ∧
    (∀ fld, fld ≠ "pending" →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenPutShortMSBPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  PutShortMSBPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

def FlushPendingPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff dw nextOut availOut,
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    (availOut = 0 ∨ (Writable m nextOut availOut ∧
      DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb)))

def FlushPendingPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw nextOut nextOut' availOut availOut' pend pend' bv bv',
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pend' ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv' ∧
    bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv) ∧
    (bv < 8 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf") ∧
    let pendAfterBits := pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)
    let len := min pendAfterBits availOut
    availOut' = availOut - len ∧ pend' = pendAfterBits - len ∧
    (pend' = 0 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid 0)) ∧
    (len = 0 → nextOut' = nextOut) ∧
    (len > 0 → ∃ ob ooff, nextOut = .ptr ob ooff ∧
      nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + len)) ∧
      Readable m' nextOut len ∧
      PreservesOutsideRange m m' ob ooff availOut ∧
      (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b =>
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨
        (len > 0 ∧ PtrBlock nextOut = some b)) ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (len > 0 ∧ PtrBlock nextOut = some b)) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenFlushPendingPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FlushPendingPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw nextOut availOut pend bv mr mb,
    args = [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    let pendAfterBits := pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨
        (min pendAfterBits availOut > 0 ∧ PtrBlock nextOut = some b))

def ReadBufPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr bufPtr size sb soff dw nextIn availIn,
    args = [strmPtr, bufPtr, .int .u32 size] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    (availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList))) ∧
    (size.toNat = 0 ∨ availIn = 0 ∨
      (Writable m bufPtr (min availIn size.toNat) ∧
        DisjointFrom bufPtr (fun b => b = sb ∨ b = dw.stBid) ∧
        PtrBlock nextIn ≠ PtrBlock bufPtr))

def ReadBufPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr bufPtr size sb soff dw nextIn nextIn' availIn availIn' r,
    args = [strmPtr, bufPtr, .int .u32 size] ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (∀ fld, readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
    ret = .int .u32 r ∧ r.toNat = min availIn size.toNat ∧
    availIn' = availIn - r.toNat ∧
    (r.toNat = 0 → nextIn' = nextIn) ∧
    (r.toNat > 0 → ∃ ib ioff bb boff, nextIn = .ptr ib ioff ∧ bufPtr = .ptr bb boff ∧
      nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + r.toNat)) ∧
      (availIn' = 0 ∨ Readable m' nextIn' availIn') ∧
      Readable m' bufPtr r.toNat ∧
      PreservesOutsideRange m m' bb boff r.toNat) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ (r.toNat > 0 ∧ PtrBlock bufPtr = some b)) ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (r.toNat > 0 ∧ PtrBlock bufPtr = some b)) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenReadBufPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ReadBufPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff bufPtr size availIn mr mb,
    args = [.ptr sb soff, bufPtr, .int .u32 size] ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some availIn ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b = sb ∨ (min availIn size.toNat > 0 ∧ PtrBlock bufPtr = some b))

def FillWindowPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr strmPtr sb soff dw nextIn availIn look,
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
    sb ∉ dw.ownedList ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some look ∧ look < 262 ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    (availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b = sb ∨ b ∈ dw.ownedList)))

def FillWindowPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr strmPtr sb soff dw nextIn nextIn' availIn availIn' look look',
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some look ∧
    readNatField? prog.tags m' sPtr "internal_state" "lookahead" = some look' ∧
    availIn' ≤ availIn ∧ availIn' + look' = availIn + look ∧
    (availIn' = availIn → nextIn' = nextIn) ∧
    (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
      nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
      (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (∀ fld, fld ∈ (["sym_next", "status", "wrap", "pending", "pending_out", "pending_buf",
        "pending_buf_size", "last_flush", "match_available", "level", "strategy",
        "gzhead", "gzindex", "method", "w_size", "w_bits", "w_mask", "bi_buf",
        "bi_valid", "bi_used"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∀ str0 bks0,
      readNatField? prog.tags m sPtr "internal_state" "strstart" = some str0 →
      readIntField? prog.tags m sPtr "internal_state" "block_start" = some bks0 →
      ∃ str1 bks1,
        readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
        readIntField? prog.tags m' sPtr "internal_state" "block_start" = some bks1 ∧
        (str1 : Int) - bks1 = (str0 : Int) - bks0) ∧
    (∃ str1 hw1 winSize,
      readNatField? prog.tags m' sPtr "internal_state" "strstart" = some str1 ∧
      readNatField? prog.tags m' sPtr "internal_state" "high_water" = some hw1 ∧
      readNatField? prog.tags m' sPtr "internal_state" "window_size" = some winSize ∧
      str1 + 263 ≤ winSize ∧
      min winSize (str1 + look' + 258) ≤ hw1 ∧
      (1 ≤ look' → str1 + 259 ≤ hw1)) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b =>
      b = sb ∨ b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid) ∧
    StackPostPreserved m m' (fun b => b = sb) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenFillWindowPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FillWindowPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, ∃ sb soff, args = [.ptr dw.stBid 0] ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)

def SlideHashPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ dw : DeflateWitness, ∃ sPtr wsize hsize hblk,
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    dw.ownedList.Nodup ∧
    HeapRwBlock m dw.stBid 5968 8 ∧
    TypedCell prog.tags m sPtr (.structTy "internal_state") ∧
    readNatField? prog.tags m sPtr "internal_state" "w_size" = some wsize ∧
    readNatField? prog.tags m sPtr "internal_state" "hash_size" = some hsize ∧
    512 ≤ wsize ∧ wsize ≤ 32768 ∧ 256 ≤ hsize ∧ hsize ≤ 65536 ∧
    readField? prog.tags m sPtr "internal_state" "prev" = some (.ptr dw.prevBid 0) ∧
    HeapRwBlock m dw.prevBid (2 * wsize) 2 ∧
    NonPtrBytes m dw.prevBid (2 * wsize) ∧
    readField? prog.tags m sPtr "internal_state" "head" = some (.ptr dw.headBid 0) ∧
    m.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
    2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧
    (∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv))

def SlideHashPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ dw : DeflateWitness, ∃ sPtr wsize hsize slidOff,
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    readNatField? prog.tags m sPtr "internal_state" "w_size" = some wsize ∧
    readNatField? prog.tags m sPtr "internal_state" "hash_size" = some hsize ∧
    readIntField? prog.tags m' sPtr "internal_state" "slid" = some 1 ∧
    (∀ fld, fld ≠ "slid" →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    slidOff + 4 ≤ 212 ∧
    PreservesOutsideRange m m' dw.stBid (Int64.ofNat slidOff) 4 ∧
    NonPtrBytes m' dw.prevBid (2 * wsize) ∧
    (∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      Sem.readVal prog.tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
        some (.int .u16 (if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16))) ∧
    (∀ j < wsize,
      (∃ pv' : BitVec 16,
        Sem.readVal prog.tags m' dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 pv')) ∧
      (∀ pv : BitVec 16,
        Sem.readVal prog.tags m dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 pv) →
        Sem.readVal prog.tags m' dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
          some (.int .u16 (if wsize ≤ pv.toNat then BitVec.ofNat 16 (pv.toNat - wsize) else 0#16)))) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenSlideHashPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  SlideHashPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args = [.ptr dw.stBid 0] ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False)

def LongestMatchPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr curMatch strmPtr dw lvl wsize strstart lookahead prevLen highWater,
    args = [sPtr, .int .u32 curMatch] ∧ sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ lvl ≠ 0 ∧
    readNatField? prog.tags m sPtr "internal_state" "w_size" = some wsize ∧
    readNatField? prog.tags m sPtr "internal_state" "strstart" = some strstart ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some lookahead ∧
    readNatField? prog.tags m sPtr "internal_state" "prev_length" = some prevLen ∧
    readNatField? prog.tags m sPtr "internal_state" "high_water" = some highWater ∧
    0 < curMatch.toNat ∧ curMatch.toNat < strstart ∧
    strstart - curMatch.toNat ≤ wsize - 262 ∧
    3 ≤ lookahead ∧ prevLen ≤ 258 ∧
    strstart + 259 ≤ highWater

def LongestMatchPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr curMatch strmPtr dw wsize strstart lookahead prevLen matchStart' r,
    args = [sPtr, .int .u32 curMatch] ∧ sPtr = .ptr dw.stBid 0 ∧
    ret = .int .u32 r ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "w_size" = some wsize ∧
    readNatField? prog.tags m sPtr "internal_state" "strstart" = some strstart ∧
    readNatField? prog.tags m sPtr "internal_state" "lookahead" = some lookahead ∧
    readNatField? prog.tags m sPtr "internal_state" "prev_length" = some prevLen ∧
    readNatField? prog.tags m' sPtr "internal_state" "match_start" = some matchStart' ∧
    r.toNat ≤ lookahead ∧ r.toNat ≤ 258 ∧
    (prevLen < r.toNat → 1 ≤ strstart - matchStart' ∧ strstart - matchStart' ≤ wsize - 262) ∧
    (∀ fld, fld ≠ "match_start" →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenLongestMatchPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  LongestMatchPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False)

def DeflateStoredPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DeflateBlockPre prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some 0

def DeflateFastPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DeflateBlockPre prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl ∧
    readIntField? prog.tags m sPtr "internal_state" "match_available" = some 0

def DeflateLevelPosPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DeflateBlockPre prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl

def FrozenDeflateBlockPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateBlockPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, ∃ sb soff nextOut availOut availOut' mr mb,
    args.head? = some (.ptr dw.stBid 0) ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b))

/-- Frozen `Type`-valued interface for all 14 internal `Zlib.Deflate` functions (M1C output,
M2C input). -/
structure FrozenDeflateInternalSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  deflateStateCheck : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateStateCheck
    (DeflateStateCheckPre prog gEnv m0 os0) (DeflateStateCheckPost prog gEnv m0 os0)
  deflateResetKeep : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateResetKeep
    (DeflateResetKeepPre prog gEnv m0 os0) (FrozenDeflateResetKeepPost prog gEnv m0 os0)
  lm_init : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_lm_init
    (LmInitPre prog gEnv m0 os0) (FrozenLmInitPost prog gEnv m0 os0)
  putShortMSB : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_putShortMSB
    (PutShortMSBPre prog gEnv m0 os0) (FrozenPutShortMSBPost prog gEnv m0 os0)
  flush_pending : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_flush_pending
    (FlushPendingPre prog gEnv m0 os0) (FrozenFlushPendingPost prog gEnv m0 os0)
  read_buf : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_read_buf
    (ReadBufPre prog gEnv m0 os0) (FrozenReadBufPost prog gEnv m0 os0)
  fill_window : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_fill_window
    (FillWindowPre prog gEnv m0 os0) (FrozenFillWindowPost prog gEnv m0 os0)
  slide_hash : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_slide_hash
    (SlideHashPre prog gEnv m0 os0) (FrozenSlideHashPost prog gEnv m0 os0)
  longest_match : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_longest_match
    (LongestMatchPre prog gEnv m0 os0) (FrozenLongestMatchPost prog gEnv m0 os0)
  deflate_stored : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflate_stored
    (DeflateStoredPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  deflate_fast : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflate_fast
    (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  deflate_slow : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflate_slow
    (DeflateLevelPosPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  deflate_rle : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflate_rle
    (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  deflate_huff : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflate_huff
    (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)

private theorem deflateBlockPre_valScalarTyped {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} (fn : FnDef)
    (hfn : ∃ sty, fn.params.map (·.ty) = [.ptr sty, CTy.int .i32])
    (hpre : DeflateBlockPre prog gEnv m0 os0 m os args) :
    args.length = fn.params.length ∧ ∀ pv ∈ fn.params.zip args, ValScalarTyped pv.1.ty pv.2 := by
  rcases hpre with ⟨_, sPtr, flush, _, _, _, dw, _, _, _, _, rfl, rfl, _⟩
  rcases hfn with ⟨sty, hfn⟩
  have hlen : [Val.ptr dw.stBid 0, Val.int IntKind.i32 flush].length = fn.params.length := by
    have := congrArg List.length hfn; simpa using this.symm
  refine ⟨hlen, fun pv hpv => ?_⟩
  rcases fn with ⟨_, _, _, params, _, _⟩
  dsimp only at hfn hpv
  cases params with
  | nil => simp at hfn
  | cons p1 rest =>
    cases rest with
    | nil => simp at hfn
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hfn
      | nil =>
        simp only [List.map, List.cons.injEq, and_true] at hfn
        rcases hfn with ⟨ht1, ht2⟩
        simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · simp only [ValScalarTyped, CTy.unqual, ht1]; exact Or.inr ⟨dw.stBid, 0, rfl⟩
        · simp only [ValScalarTyped, ht2]; exact ⟨flush, rfl⟩

/-- Project `FrozenDeflateInternalSpecs` into `Invariant.DeflateBlocksSpecs` for Stage 3. -/
theorem FrozenDeflateInternalSpecs.toDeflateBlocksSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (s : FrozenDeflateInternalSpecs prog gEnv m0 os0 userExt) :
    DeflateBlocksSpecs prog gEnv m0 os0 userExt where
  longest_match_spec := by
    refine CallWPTermSpec.mono (Pre1 := LongestMatchPre prog gEnv m0 os0)
      (Post1 := FrozenLongestMatchPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.longest_match.toCallWPTermSpec h.prog_fns_longest_match rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, curMatch, _, dw, _, _, _, _, _, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_longest_match, List.zip, List.zipWith,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · exact Or.inr ⟨dw.stBid, 0, rfl⟩
    · exact ⟨curMatch, rfl⟩
  deflate_stored_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateStoredPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    exact s.deflate_stored.toCallWPTermSpec h.prog_fns_deflate_stored rfl
      fun m os args hpre hlen => (deflateBlockPre_valScalarTyped _ ⟨_, rfl⟩ hpre.1).2
  deflate_fast_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateFastPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    exact s.deflate_fast.toCallWPTermSpec h.prog_fns_deflate_fast rfl
      fun m os args hpre hlen => (deflateBlockPre_valScalarTyped _ ⟨_, rfl⟩ hpre.1).2
  deflate_slow_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateLevelPosPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    exact s.deflate_slow.toCallWPTermSpec h.prog_fns_deflate_slow rfl
      fun m os args hpre hlen => (deflateBlockPre_valScalarTyped _ ⟨_, rfl⟩ hpre.1).2
  deflate_rle_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateFastPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    exact s.deflate_rle.toCallWPTermSpec h.prog_fns_deflate_rle rfl
      fun m os args hpre hlen => (deflateBlockPre_valScalarTyped _ ⟨_, rfl⟩ hpre.1).2
  deflate_huff_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateFastPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateBlockPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    exact s.deflate_huff.toCallWPTermSpec h.prog_fns_deflate_huff rfl
      fun m os args hpre hlen => (deflateBlockPre_valScalarTyped _ ⟨_, rfl⟩ hpre.1).2

def DeflateResetPre := DeflateResetKeepPre

def DeflateResetPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateAllocInv prog.tags m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    StreamAccumulatorsInit prog.tags m' strmPtr ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
    readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
    (∀ wrap0, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" =
        some (if wrap0 < 0 then -wrap0 else wrap0)) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenDeflateResetPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateResetPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw, args = [.ptr sb soff] ∧ DeflateAllocInv prog.tags m (.ptr sb soff) dw ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False)

def DeflateInit2Pre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr level method wb ml strat streamSz verPtr,
    args = [strmPtr, .int .i32 level, .int .i32 method, .int .i32 wb,
      .int .i32 ml, .int .i32 strat, verPtr, .int .i32 streamSz] ∧
    OptCString m verPtr ∧
    (strmPtr = .null ∨
      ∃ sb soff, strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        (∃ za, readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some za ∧
          (za = .null ∨ (za = .fnPtr "zcalloc" ∧ ∃ op,
            readField? prog.tags m strmPtr "z_stream_s" "opaque" = some op ∧
            (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)))) ∧
        (∃ zf, readField? prog.tags m strmPtr "z_stream_s" "zfree" = some zf ∧
          (zf = .null ∨ zf = .fnPtr "zcfree")))

def DeflateInit2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr level method wb ml strat streamSz verPtr r,
    args = [strmPtr, .int .i32 level, .int .i32 method, .int .i32 wb,
      .int .i32 ml, .int .i32 strat, verPtr, .int .i32 streamSz] ∧
    ret = .int .i32 r ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    ((r.toInt = 0 ∧ ∃ sb soff dw,
        strmPtr = .ptr sb soff ∧ sb ∉ dw.ownedList ∧
        (∀ b ∈ dw.ownedList, (m.blocks b).isNone = true) ∧
        HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
        DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
        StreamAccumulatorsInit prog.tags m' strmPtr ∧
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
        readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" =
          some (if wb.toInt < 0 then 0 else if wb.toInt > 15 then 2 else 1) ∧
        (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
          readField? prog.tags m' strmPtr "z_stream_s" fld =
            readField? prog.tags m strmPtr "z_stream_s" fld) ∧
        readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
        NoHeapLeak m m' (fun b => b ∈ dw.ownedList)) ∨
     (r.toInt ≠ 0 ∧
        (∀ sb soff, strmPtr = .ptr sb soff → PreservesOutsideRange m m' sb soff 112) ∧
        FramePreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
        NoHeapLeak m m' (fun _ => False)))

def FrozenDeflateInit2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateInit2Post prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb alloced, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb alloced (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → PtrBlock strmPtr = some b) ∧
    (∀ b, alloced b →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
      ∃ sb soff dw, strmPtr = .ptr sb soff ∧ DeflateStateInv prog.tags gEnv m' strmPtr dw ∧ b ∈ dw.ownedList)

def DeflateInitPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr level streamSz verPtr,
    args = [strmPtr, .int .i32 level, verPtr, .int .i32 streamSz] ∧
    OptCString m verPtr ∧
    (strmPtr = .null ∨
      ∃ sb soff, strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        (∃ za, readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some za ∧
          (za = .null ∨ (za = .fnPtr "zcalloc" ∧ ∃ op,
            readField? prog.tags m strmPtr "z_stream_s" "opaque" = some op ∧
            (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)))) ∧
        (∃ zf, readField? prog.tags m strmPtr "z_stream_s" "zfree" = some zf ∧
          (zf = .null ∨ zf = .fnPtr "zcfree")))

def DeflateInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr level streamSz verPtr r,
    args = [strmPtr, .int .i32 level, verPtr, .int .i32 streamSz] ∧
    ret = .int .i32 r ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    ((r.toInt = 0 ∧ ∃ sb soff dw,
        strmPtr = .ptr sb soff ∧ sb ∉ dw.ownedList ∧
        (∀ b ∈ dw.ownedList, (m.blocks b).isNone = true) ∧
        HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
        DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
        StreamAccumulatorsInit prog.tags m' strmPtr ∧
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null ∧
        readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some 1 ∧
        (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
          readField? prog.tags m' strmPtr "z_stream_s" fld =
            readField? prog.tags m strmPtr "z_stream_s" fld) ∧
        readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
        NoHeapLeak m m' (fun b => b ∈ dw.ownedList)) ∨
     (r.toInt ≠ 0 ∧
        (∀ sb soff, strmPtr = .ptr sb soff → PreservesOutsideRange m m' sb soff 112) ∧
        FramePreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
        NoHeapLeak m m' (fun _ => False)))

def FrozenDeflateInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb alloced, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb alloced (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → PtrBlock strmPtr = some b) ∧
    (∀ b, alloced b →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
      ∃ sb soff dw, strmPtr = .ptr sb soff ∧ DeflateStateInv prog.tags gEnv m' strmPtr dw ∧ b ∈ dw.ownedList)

def DeflateEndPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff dw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList

def DeflateEndPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw r, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = 1) ∧
    (∀ b ∈ dw.ownedList, m'.blocks b = none) ∧
    readField? prog.tags m' strmPtr "z_stream_s" "state" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ dw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenDeflateEndPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateEndPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw, args = [.ptr sb soff] ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun b => b ∈ dw.ownedList)

def DeflateParamsPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr level strat, args = [strmPtr, .int .i32 level, .int .i32 strat] ∧
    (strmPtr = .null ∨
      ∃ sb soff dw nextIn nextOut availIn availOut owned hd,
        strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        DeflateStateInv prog.tags gEnv m strmPtr dw ∧
        (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
        (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
        (∃ dt, readIntField? prog.tags m strmPtr "z_stream_s" "data_type" = some dt) ∧
        (∀ b ∈ dw.ownedList, owned b) ∧
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd ∧
        Zlib.Spec.DeflateHeaderReady prog.tags owned m hd ∧
        (hd = .null ∨
          (Zlib.Spec.HeaderDisjoint prog.tags m hd strmPtr ∧
           (availOut = 0 ∨ Zlib.Spec.HeaderDisjoint prog.tags m hd nextOut) ∧
           (∀ status gzidx,
             readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status →
             readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex" = some gzidx →
             (status = 69 → ∀ elen, readNatField? prog.tags m hd "gz_header_s" "extra_len" = some elen →
               gzidx ≤ elen % 65536) ∧
             (status = 73 → ∀ np nb noff nlen,
               readField? prog.tags m hd "gz_header_s" "name" = some np →
               np = .ptr nb noff → m.strlenAt nb noff = some nlen → gzidx ≤ nlen) ∧
             (status = 91 → ∀ cp cb coff clen,
               readField? prog.tags m hd "gz_header_s" "comment" = some cp →
               cp = .ptr cb coff → m.strlenAt cb coff = some clen → gzidx ≤ clen)))) ∧
        sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        (availIn = 0 ∨ (Readable m nextIn availIn ∧
          DisjointFrom nextIn (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
        (availOut = 0 ∨ (Writable m nextOut availOut ∧
          DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
        (availIn = 0 ∨ availOut = 0 ∨ PtrBlock nextIn ≠ PtrBlock nextOut))

def DeflateParamsPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr level strat r,
    args = [strmPtr, .int .i32 level, .int .i32 strat] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff dw nextIn nextIn' nextOut nextOut' availIn availIn' availOut availOut',
        strmPtr = .ptr sb soff ∧
        DeflateStateInv prog.tags gEnv m strmPtr dw ∧
        DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
        (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" =
          readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" ∧
        (∀ wrap0, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 →
          wrap0 ≠ 0 → ∃ wrap',
            readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap' ∧
            wrap' ≠ 0) ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
        availIn' ≤ availIn ∧ availOut' ≤ availOut ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
        (availOut' = availOut → nextOut' = nextOut) ∧
        (availOut' < availOut → ∃ ob ooff, nextOut = .ptr ob ooff ∧
          nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + (availOut - availOut'))) ∧
          Readable m' nextOut (availOut - availOut') ∧
          PreservesOutsideRange m m' ob ooff availOut ∧
          (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b =>
          b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        StackPostPreserved m m' (fun b => b = sb ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        NoHeapLeak m m' (fun b => b ∈ dw.ownedList)))

def FrozenDeflateParamsPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateParamsPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    (strmPtr = .null → mr = [] ∧ ∀ b, ¬ mb b) ∧
    (∀ sb soff dw nextOut availOut availOut',
      strmPtr = .ptr sb soff → DeflateStateInv prog.tags gEnv m strmPtr dw →
      readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut →
      readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut →
      readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' →
      ∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b))

def DeflatePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr flush, args = [strmPtr, .int .i32 flush] ∧
    (strmPtr = .null ∨
      ∃ sb soff dw nextIn nextOut availIn availOut owned hd,
        strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        DeflateStateInv prog.tags gEnv m strmPtr dw ∧
        (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
        (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
        (∃ dt, readIntField? prog.tags m strmPtr "z_stream_s" "data_type" = some dt) ∧
        (∀ b ∈ dw.ownedList, owned b) ∧
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd ∧
        Zlib.Spec.DeflateHeaderReady prog.tags owned m hd ∧
        (hd = .null ∨
          (Zlib.Spec.HeaderDisjoint prog.tags m hd strmPtr ∧
           (availOut = 0 ∨ Zlib.Spec.HeaderDisjoint prog.tags m hd nextOut) ∧
           (∀ status gzidx,
             readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status →
             readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzindex" = some gzidx →
             (status = 69 → ∀ elen, readNatField? prog.tags m hd "gz_header_s" "extra_len" = some elen →
               gzidx ≤ elen % 65536) ∧
             (status = 73 → ∀ np nb noff nlen,
               readField? prog.tags m hd "gz_header_s" "name" = some np →
               np = .ptr nb noff → m.strlenAt nb noff = some nlen → gzidx ≤ nlen) ∧
             (status = 91 → ∀ cp cb coff clen,
               readField? prog.tags m hd "gz_header_s" "comment" = some cp →
               cp = .ptr cb coff → m.strlenAt cb coff = some clen → gzidx ≤ clen)))) ∧
        sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        (availIn = 0 ∨ (Readable m nextIn availIn ∧
          DisjointFrom nextIn (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
        (availOut = 0 ∨ (Writable m nextOut availOut ∧
          DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
        (availIn = 0 ∨ availOut = 0 ∨ PtrBlock nextIn ≠ PtrBlock nextOut))

def DeflatePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr flush r,
    args = [strmPtr, .int .i32 flush] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff dw nextIn nextIn' nextOut nextOut' availIn availIn' availOut availOut'
        wrap0 hd0,
        strmPtr = .ptr sb soff ∧
        DeflateStateInv prog.tags gEnv m strmPtr dw ∧
        DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
        (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 ∧
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 ∧
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 ∧
        (wrap0 ≠ 0 → ∃ wrap',
          readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap' ∧
          wrap' ≠ 0) ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
        availIn' ≤ availIn ∧ availOut' ≤ availOut ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
        (availOut' = availOut → nextOut' = nextOut) ∧
        (availOut' < availOut → ∃ ob ooff, nextOut = .ptr ob ooff ∧
          nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + (availOut - availOut'))) ∧
          Readable m' nextOut (availOut - availOut') ∧
          PreservesOutsideRange m m' ob ooff availOut ∧
          (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
        (availOut = 0 → r.toInt ≠ 0 ∧ r.toInt ≠ 1) ∧
        (wrap0 ≠ 0 → hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 4 →
          r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut) ∧
        (hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 →
          availOut' < availOut →
          (availOut' > 0 →
            Tuple5Le (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
              (deflateEmitTuple prog.tags m dw availIn flush.toInt)) ∧
          (availOut' = 0 → availOut ≥ 8 →
            Tuple5Lt (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
              (deflateEmitTuple prog.tags m dw availIn flush.toInt))) ∧
        (hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 →
          availOut > 0 → r.toInt ≠ -2 → availOut' = availOut →
          (flush.toInt ≠ 4 ∨ readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) →
          availIn' = 0) ∧
        (∀ msg0, readField? prog.tags m strmPtr "z_stream_s" "msg" = some msg0 →
          (msg0 = .null ∨ ∃ mb0 mblk0, msg0 = .ptr mb0 0 ∧ m.blocks mb0 = some mblk0 ∧
            mblk0.kind = .global ∧ mblk0.perm = .ro ∧ CString m msg0) →
          ∃ msg', readField? prog.tags m' strmPtr "z_stream_s" "msg" = some msg' ∧
            (msg' = .null ∨ ∃ mb' mblk', msg' = .ptr mb' 0 ∧ m'.blocks mb' = some mblk' ∧
              mblk'.kind = .global ∧ mblk'.perm = .ro ∧ CString m' msg')) ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b =>
          b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        StackPostPreserved m m' (fun b => b = sb ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        NoHeapLeak m m' (fun b => b ∈ dw.ownedList)))

def FrozenDeflatePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    (strmPtr = .null → mr = [] ∧ ∀ b, ¬ mb b) ∧
    (∀ sb soff dw nextOut availOut availOut',
      strmPtr = .ptr sb soff → DeflateStateInv prog.tags gEnv m strmPtr dw →
      readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut →
      readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut →
      readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' →
      ∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b))

/-- Frozen cross-module `deflate.c` export bundle + public `ContractSafe` fields (M2C output,
consumed by `Compress`, `Gzwrite`, and M3). -/
structure FrozenDeflateExportSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Type where
  deflateInit__safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateInit__contract
  deflateInit2__safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateInit2__contract
  deflateSetDictionary_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateSetDictionary_contract
  deflateGetDictionary_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateGetDictionary_contract
  deflateReset_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateReset_contract
  deflateSetHeader_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateSetHeader_contract
  deflatePending_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflatePending_contract
  deflateUsed_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateUsed_contract
  deflatePrime_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflatePrime_contract
  deflateTune_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateTune_contract
  deflateBound_z_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateBound_z_contract
  deflateBound_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateBound_contract
  deflateEnd_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateEnd_contract
  deflateCopy_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateCopy_contract
  deflate_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflate_contract
  deflateParams_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Deflate.deflateParams_contract
  deflateInit_ : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateInit_
    (DeflateInitPre prog gEnv m0 os0) (FrozenDeflateInitPost prog gEnv m0 os0)
  deflateInit2_ : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateInit2_
    (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0)
  deflateReset : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateReset
    (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0)
  deflateEnd : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateEnd
    (DeflateEndPre prog gEnv m0 os0) (FrozenDeflateEndPost prog gEnv m0 os0)
  deflateParams : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflateParams
    (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0)
  deflate : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Deflate.deflateTU_fn_deflate
    (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0)

/-- Combine `FrozenDeflateInternalSpecs` (M1C) and `FrozenDeflateExportSpecs` (M2C) into
`Invariant.DeflateCoreSpecs` for Stage 3. -/
theorem toInvariantDeflateCoreSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (sint : FrozenDeflateInternalSpecs prog gEnv m0 os0 userExt)
    (sexp : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    DeflateCoreSpecs prog gEnv m0 os0 userWrite userExt where
  deflateInit__safe := sexp.deflateInit__safe
  deflateInit2__safe := sexp.deflateInit2__safe
  deflateSetDictionary_safe := sexp.deflateSetDictionary_safe
  deflateGetDictionary_safe := sexp.deflateGetDictionary_safe
  deflateReset_safe := sexp.deflateReset_safe
  deflateSetHeader_safe := sexp.deflateSetHeader_safe
  deflatePending_safe := sexp.deflatePending_safe
  deflateUsed_safe := sexp.deflateUsed_safe
  deflatePrime_safe := sexp.deflatePrime_safe
  deflateTune_safe := sexp.deflateTune_safe
  deflateBound_z_safe := sexp.deflateBound_z_safe
  deflateBound_safe := sexp.deflateBound_safe
  deflateEnd_safe := sexp.deflateEnd_safe
  deflateCopy_safe := sexp.deflateCopy_safe
  deflateStateCheck_spec := by
    refine sint.deflateStateCheck.toCallWPTermSpec h.prog_fns_deflateStateCheck rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, rfl, hst⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateStateCheck, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hst with rfl | ⟨sb, soff, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨sb, soff, rfl⟩
  deflateResetKeep_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateResetKeepPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateResetKeepPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.deflateResetKeep.toCallWPTermSpec h.prog_fns_deflateResetKeep rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateResetKeep, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  lm_init_spec := by
    refine CallWPTermSpec.mono (Pre1 := LmInitPre prog gEnv m0 os0)
      (Post1 := FrozenLmInitPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.lm_init.toCallWPTermSpec h.prog_fns_lm_init rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, _, _, _, dw, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_lm_init, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨dw.stBid, 0, rfl⟩
  deflateReset_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateResetPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateResetPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.deflateReset.toCallWPTermSpec h.prog_fns_deflateReset rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateReset, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  deflateInit2__spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateInit2Pre prog gEnv m0 os0)
      (Post1 := FrozenDeflateInit2Post prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.deflateInit2_.toCallWPTermSpec h.prog_fns_deflateInit2_ rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, lvl, meth, wb, ml, strat, ssz, verPtr, rfl, hcs, hst⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateInit2_, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨lvl, rfl⟩
    · exact ⟨meth, rfl⟩
    · exact ⟨wb, rfl⟩
    · exact ⟨ml, rfl⟩
    · exact ⟨strat, rfl⟩
    · rcases hcs with rfl | ⟨vb, vo, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨vb, vo, rfl⟩
    · exact ⟨ssz, rfl⟩
  deflateInit__spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateInitPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateInitPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.deflateInit_.toCallWPTermSpec h.prog_fns_deflateInit_ rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, lvl, ssz, verPtr, rfl, hcs, hst⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateInit_, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨lvl, rfl⟩
    · rcases hcs with rfl | ⟨vb, vo, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨vb, vo, rfl⟩
    · exact ⟨ssz, rfl⟩
  deflateEnd_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateEndPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateEndPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.deflateEnd.toCallWPTermSpec h.prog_fns_deflateEnd rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateEnd, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  putShortMSB_spec := by
    refine CallWPTermSpec.mono (Pre1 := PutShortMSBPre prog gEnv m0 os0)
      (Post1 := FrozenPutShortMSBPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.putShortMSB.toCallWPTermSpec h.prog_fns_putShortMSB rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, bval, _, _, _, dw, _, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_putShortMSB, List.zip, List.zipWith,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · exact Or.inr ⟨dw.stBid, 0, rfl⟩
    · exact ⟨bval, rfl⟩
  flush_pending_spec := by
    refine CallWPTermSpec.mono (Pre1 := FlushPendingPre prog gEnv m0 os0)
      (Post1 := FrozenFlushPendingPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.flush_pending.toCallWPTermSpec h.prog_fns_flush_pending rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, _, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_flush_pending, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  read_buf_spec := by
    refine CallWPTermSpec.mono (Pre1 := ReadBufPre prog gEnv m0 os0)
      (Post1 := FrozenReadBufPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.read_buf.toCallWPTermSpec_of_norm h.prog_fns_read_buf rfl ?_ ?_ ?_
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨_, strmPtr, bufPtr, size, sb, soff, _, _, _, rfl, rfl, _⟩
      simp only [Zlib.Deflate.deflateTU_fn_read_buf, List.zip, List.zipWith, List.mem_cons,
        List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨sb, soff, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨size, rfl⟩
    · intro m os args hpre
      rcases hpre with ⟨hl, strmPtr, bufPtr, size, sb, soff, dw, nextIn, availIn,
        rfl, rfl, htc, hinv, hti, hsb, hni, hai, hni_rd, hbuf⟩
      dsimp only [Zlib.Deflate.deflateTU_fn_read_buf, List.zipWith, normZeroPtrArg, CTy.unqual]
      refine ⟨hl, .ptr sb soff, _,
        size, sb, soff, dw, nextIn, availIn, rfl, rfl, htc, hinv, hti, hsb, hni, hai, hni_rd, ?_⟩
      rcases hbuf with h0 | h0 | ⟨hwr, hdisj, hneq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · rcases hwr with ⟨bb, bo, bblk, hbp, hrest⟩
        subst hbp
        exact Or.inr (Or.inr ⟨⟨bb, bo, bblk, rfl, hrest⟩, hdisj, hneq⟩)
    · intro m os args ret m' os' hpre ⟨⟨hos, hl', strmPtr, bufPtr, size, sb, soff, dw, nextIn, nextIn',
        availIn, availIn', r, hargs, hsp, hinv, hinv', hacc, hfs, hfi, hni, hai, hni', hai',
        hr, hreq, hai_eq, h0, hgt, hpor, hfp, hsp', hnhl⟩, sb1, soff1, bufPtr1, size1, av1, mr1, mb1,
        hargs1, hai1, heff1, hmod1⟩
      rcases hpre with ⟨_, strmPtr0, bufPtr0, size0, sb0, soff0, _, _, _, rfl, hsp0, _⟩
      subst hsp0
      dsimp only [Zlib.Deflate.deflateTU_fn_read_buf, List.zipWith] at hargs hargs1
      change [normZeroPtrArg { name := "strm", ty := (CTy.typedef "z_streamp" (CTy.structTy "z_stream_s").ptr) } (.ptr sb0 soff0), _, _] = _ at hargs
      change [normZeroPtrArg { name := "strm", ty := (CTy.typedef "z_streamp" (CTy.structTy "z_stream_s").ptr) } (.ptr sb0 soff0), _, _] = _ at hargs1
      have hstrm_norm : normZeroPtrArg { name := "strm", ty := (CTy.typedef "z_streamp" (CTy.structTy "z_stream_s").ptr) } (.ptr sb0 soff0) = .ptr sb0 soff0 := rfl
      rw [hstrm_norm] at hargs hargs1
      injection hargs with h1 h2; injection h2 with hbuf_eq h4
      cases h4
      refine ⟨⟨hos, hl', strmPtr, bufPtr0, size, sb, soff, dw, nextIn, nextIn', availIn, availIn', r,
        by subst h1; rfl, hsp, hinv, hinv', hacc, hfs, hfi, hni, hai, hni', hai', hr, hreq, hai_eq,
        h0, ?_, hpor, ?_, ?_, hnhl⟩,
        sb1, soff1, bufPtr0, size1, av1, mr1, mb1,
        by injection hargs1 with h1' h2'; injection h2' with _ h4'; cases h4'; rw [h1'],
        hai1, heff1, ?_⟩
      · intro hrpos
        obtain ⟨ib, ioff, bb, boff, hnib, hnorm, hnext', hav', hrd, hpres⟩ := hgt hrpos
        rw [← hbuf_eq] at hnorm hrd
        exact ⟨ib, ioff, bb, boff, hnib, normZeroPtrArg_ptr_iff.mp hnorm,
          hnext', hav', normZeroPtrArg_readable_iff.mp hrd, hpres⟩
      · by_cases hr0 : r.toNat = 0
        · simpa [hr0] using hfp
        · have hrpos : 0 < r.toNat := Nat.pos_of_ne_zero hr0
          obtain ⟨_, _, bb, boff, _, hnorm, _⟩ := hgt hrpos
          rw [← hbuf_eq] at hnorm
          have hbp0 : bufPtr0 = .ptr bb boff := normZeroPtrArg_ptr_iff.mp hnorm
          rw [← hbuf_eq] at hfp
          simp only [normZeroPtrArg_ptrBlock_eq] at hfp
          simpa [hbp0, hr0] using hfp
      · by_cases hr0 : r.toNat = 0
        · simpa [hr0] using hsp'
        · have hrpos : 0 < r.toNat := Nat.pos_of_ne_zero hr0
          obtain ⟨_, _, bb, boff, _, hnorm, _⟩ := hgt hrpos
          rw [← hbuf_eq] at hnorm
          have hbp0 : bufPtr0 = .ptr bb boff := normZeroPtrArg_ptr_iff.mp hnorm
          rw [← hbuf_eq] at hsp'
          simp only [normZeroPtrArg_ptrBlock_eq] at hsp'
          simpa [hbp0, hr0] using hsp'
      · intro b hb
        have hm := hmod1 b hb
        by_cases hr0 : min av1 size1.toNat = 0
        · simp [hr0] at hm ⊢; exact hm
        · have hrpos : 0 < r.toNat := by
            injection hargs1 with h1' h2'; injection h2' with _ h4'
            have hav : availIn = av1 := by
              rw [← h1, h1'] at hai
              rw [hai] at hai1
              cases hai1
              rfl
            cases h4'
            rw [hreq, hav]; exact Nat.pos_of_ne_zero hr0
          obtain ⟨_, _, bb, boff, _, hnorm, _⟩ := hgt hrpos
          rw [← hbuf_eq] at hnorm
          have hbp0 : bufPtr0 = .ptr bb boff := normZeroPtrArg_ptr_iff.mp hnorm
          injection hargs1 with _ ha2; injection ha2 with hbuf1_eq _
          rw [← hbuf1_eq] at hm
          simp only [normZeroPtrArg_ptrBlock_eq] at hm
          simpa [hbp0, hr0] using hm
  fill_window_spec := by
    refine CallWPTermSpec.mono (Pre1 := FillWindowPre prog gEnv m0 os0)
      (Post1 := FrozenFillWindowPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.fill_window.toCallWPTermSpec h.prog_fns_fill_window rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, sPtr, _, _, _, dw, _, _, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_fill_window, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨dw.stBid, 0, rfl⟩
  slide_hash_spec := by
    refine CallWPTermSpec.mono (Pre1 := SlideHashPre prog gEnv m0 os0)
      (Post1 := FrozenSlideHashPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.slide_hash.toCallWPTermSpec h.prog_fns_slide_hash rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, dw, sPtr, _, _, _, rfl, rfl, _⟩
    simp only [Zlib.Deflate.deflateTU_fn_slide_hash, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨dw.stBid, 0, rfl⟩

/-- Project `FrozenDeflateExportSpecs` into `Invariant.DeflateMainSpecs` for Stage 3. -/
theorem FrozenDeflateExportSpecs.toDeflateMainSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (sexp : FrozenDeflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    DeflateMainSpecs prog gEnv m0 os0 userWrite userExt where
  deflate_safe := sexp.deflate_safe
  deflateParams_safe := sexp.deflateParams_safe
  deflateParams_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflateParamsPre prog gEnv m0 os0)
      (Post1 := FrozenDeflateParamsPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.deflateParams.toCallWPTermSpec h.prog_fns_deflateParams rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, level, strat, rfl, hst⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflateParams, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, _, _, _, _, _, _, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨level, rfl⟩
    · exact ⟨strat, rfl⟩
  deflate_spec := by
    refine CallWPTermSpec.mono (Pre1 := DeflatePre prog gEnv m0 os0)
      (Post1 := FrozenDeflatePost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.deflate.toCallWPTermSpec h.prog_fns_deflate rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, flush, rfl, hst⟩
    simp only [Zlib.Deflate.deflateTU_fn_deflate, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, _, _, _, _, _, _, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨flush, rfl⟩

/-! ### 3.4 `Inflate` Internal & Export (`M2A`) and `Infback` (`M2B`) -/

def InflateStateCheckPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr, args = [strmPtr] ∧ (strmPtr = .null ∨ ∃ iw, InflateStateInv prog.tags gEnv m strmPtr iw)

def InflateStateCheckPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr, args = [strmPtr] ∧
    ((strmPtr = .null ∧ ret = .int .i32 1) ∨
     ((∃ iw, InflateStateInv prog.tags gEnv m strmPtr iw) ∧ ret = .int .i32 0))

def InflateResetKeepPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff iw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList

def InflateResetKeepPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff iw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    InflateStateInv prog.tags gEnv m' strmPtr iw ∧
    (∀ wrap, readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap →
      InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
    (StreamAccumulatorsInit prog.tags m strmPtr →
      StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
    readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 ∧
    readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "last" = some 0 ∧
    readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "head" = some .null ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b = iw.stBid) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenInflateResetKeepPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateResetKeepPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff iw, args = [.ptr sb soff] ∧ InflateStateInv prog.tags gEnv m (.ptr sb soff) iw ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = iw.stBid) (fun _ => False) (fun _ => False)

def InflateResetPre := InflateResetKeepPre

def InflateResetPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff iw iw', args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    iw'.stBid = iw.stBid ∧
    (iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none)) ∧
    InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some 0 ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some 0 ∧
    (∀ wrap, readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wrap" = some wrap →
      InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
    (StreamAccumulatorsInit prog.tags m strmPtr →
      StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
    readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "last" = some 0 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wsize" = some 0 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "whave" = some 0 ∧
    readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wnext" = some 0 ∧
    readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun b => b ∈ iw'.ownedList)

def FrozenInflateResetPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateResetPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (sb : BlockId) (soff : Int64) (iw iw' : InflateWitness) (freed : BlockId → Prop),
    args = [.ptr sb soff] ∧ InflateStateInv prog.tags gEnv m (.ptr sb soff) iw ∧
    iw'.stBid = iw.stBid ∧
    (iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none)) ∧
    (∀ b, freed b → iw.win? = some b ∧ iw'.win? = none) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = iw.stBid) (fun _ => False) freed

def InflateReset2Pre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff wb iw,
    args = [strmPtr, .int .i32 wb] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList

def InflateReset2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff wb iw r,
    args = [strmPtr, .int .i32 wb] ∧ strmPtr = .ptr sb soff ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    ret = .int .i32 r ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    ((r.toInt = 0 ∧ ∃ iw',
        iw'.stBid = iw.stBid ∧
        (iw'.win? = iw.win? ∨ (iw'.win? = none ∧ ∀ w, iw.win? = some w → m'.blocks w = none)) ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
        (∀ wrap, readIntField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "wrap" = some wrap →
          InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
        (StreamAccumulatorsInit prog.tags m strmPtr →
          StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
          readField? prog.tags m' strmPtr "z_stream_s" fld =
            readField? prog.tags m strmPtr "z_stream_s" fld) ∧
        readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
        readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
        readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
        readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
        NoHeapLeak m m' (fun b => b ∈ iw'.ownedList)) ∨
     (r.toInt = -2 ∧ MemBlocksUnchanged m m'))

def FrozenInflateReset2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateReset2Post prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff iw mr mb freed, args.head? = some (.ptr sb soff) ∧
    InflateStateInv prog.tags gEnv m (.ptr sb soff) iw ∧
    LocalEffect m m' os os' mr mb (fun _ => False) freed ∧
    (∀ b, (TouchesBlock mr b ∨ mb b ∨ freed b) → b = sb ∨ b ∈ iw.ownedList)

def InflateInit2Pre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr wb streamSz verPtr,
    args = [strmPtr, .int .i32 wb, verPtr, .int .i32 streamSz] ∧
    OptCString m verPtr ∧
    (strmPtr = .null ∨
      ∃ sb soff, strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        (∃ za, readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some za ∧
          (za = .null ∨ (za = .fnPtr "zcalloc" ∧ ∃ op,
            readField? prog.tags m strmPtr "z_stream_s" "opaque" = some op ∧
            (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)))) ∧
        (∃ zf, readField? prog.tags m strmPtr "z_stream_s" "zfree" = some zf ∧
          (zf = .null ∨ zf = .fnPtr "zcfree")))

def InflateInit2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr wb streamSz verPtr r,
    args = [strmPtr, .int .i32 wb, verPtr, .int .i32 streamSz] ∧
    ret = .int .i32 r ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    ((r.toInt = 0 ∧ ∃ sb soff iw,
        strmPtr = .ptr sb soff ∧ iw.win? = none ∧
        (m.blocks iw.stBid).isNone = true ∧ iw.stBid ≠ sb ∧
        (m0.blocks iw.stBid).isNone = true ∧ iw.stBid ≠ os0.errnoBlk ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw ∧
        (∀ wrap, readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap →
          InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
        (StreamAccumulatorsInit prog.tags m strmPtr →
          StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        (0 ≤ wb.toInt → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
          readField? prog.tags m' strmPtr "z_stream_s" fld =
            readField? prog.tags m strmPtr "z_stream_s" fld) ∧
        readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
        readNatField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 ∧
        readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "head" = some .null ∧
        readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b => b = sb ∨ b = iw.stBid) ∧
        NoHeapLeak m m' (fun b => b = iw.stBid)) ∨
     (r.toInt ≠ 0 ∧
        (∀ sb soff, strmPtr = .ptr sb soff → PreservesOutsideRange m m' sb soff 112) ∧
        FramePreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
        NoHeapLeak m m' (fun _ => False)))

def FrozenInflateInit2Post (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateInit2Post prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb alloced, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb alloced (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → PtrBlock strmPtr = some b) ∧
    (∀ b, alloced b →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
      ∃ sb soff iw, strmPtr = .ptr sb soff ∧ InflateStateInv prog.tags gEnv m' strmPtr iw ∧ b = iw.stBid)

def InflateInitPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr verPtr streamSz,
    args = [strmPtr, verPtr, .int .i32 streamSz] ∧
    OptCString m verPtr ∧
    (strmPtr = .null ∨
      ∃ sb soff, strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        (∃ za, readField? prog.tags m strmPtr "z_stream_s" "zalloc" = some za ∧
          (za = .null ∨ (za = .fnPtr "zcalloc" ∧ ∃ op,
            readField? prog.tags m strmPtr "z_stream_s" "opaque" = some op ∧
            (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)))) ∧
        (∃ zf, readField? prog.tags m strmPtr "z_stream_s" "zfree" = some zf ∧
          (zf = .null ∨ zf = .fnPtr "zcfree")))

def InflateInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr verPtr streamSz r,
    args = [strmPtr, verPtr, .int .i32 streamSz] ∧
    ret = .int .i32 r ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    ((r.toInt = 0 ∧ ∃ sb soff iw,
        strmPtr = .ptr sb soff ∧ iw.win? = none ∧
        (m.blocks iw.stBid).isNone = true ∧ iw.stBid ≠ sb ∧
        (m0.blocks iw.stBid).isNone = true ∧ iw.stBid ≠ os0.errnoBlk ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw ∧
        (∀ wrap, readIntField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap →
          InflateAccumulatorsInit prog.tags m' strmPtr wrap) ∧
        StreamAccumulatorsInit prog.tags m' strmPtr ∧
        (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
          readField? prog.tags m' strmPtr "z_stream_s" fld =
            readField? prog.tags m strmPtr "z_stream_s" fld) ∧
        readField? prog.tags m' (.ptr iw.stBid 0) "inflate_state" "head" = some .null ∧
        readField? prog.tags m' strmPtr "z_stream_s" "msg" = some .null ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b => b = sb ∨ b = iw.stBid) ∧
        NoHeapLeak m m' (fun b => b = iw.stBid)) ∨
     (r.toInt ≠ 0 ∧
        (∀ sb soff, strmPtr = .ptr sb soff → PreservesOutsideRange m m' sb soff 112) ∧
        FramePreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
        NoHeapLeak m m' (fun _ => False)))

def FrozenInflateInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb alloced, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb alloced (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → PtrBlock strmPtr = some b) ∧
    (∀ b, alloced b →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
      ∃ sb soff iw, strmPtr = .ptr sb soff ∧ InflateStateInv prog.tags gEnv m' strmPtr iw ∧ b = iw.stBid)

def InflateEndPre := InflateResetKeepPre

def InflateEndPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .int .i32 0 ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff iw, args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    (∀ b ∈ iw.ownedList, m'.blocks b = none) ∧
    readField? prog.tags m' strmPtr "z_stream_s" "state" = some .null ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b ∈ iw.ownedList) ∧
    StackPostPreserved m m' (fun b => PtrBlock strmPtr = some b) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenInflateEndPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflateEndPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff iw, args = [.ptr sb soff] ∧ InflateStateInv prog.tags gEnv m (.ptr sb soff) iw ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList)

def UpdatewindowPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff endPtr copy iw,
    args = [strmPtr, endPtr, .int .u32 copy] ∧ strmPtr = .ptr sb soff ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    (∃ wbits, readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits ∧
      8 ≤ wbits) ∧
    sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList ∧
    ∃ eb eoff, endPtr = .ptr eb eoff ∧ copy.toNat ≤ eoff.toInt ∧
      Readable m (.ptr eb (Int64.ofInt (eoff.toInt - copy.toNat))) copy.toNat ∧
      (copy.toNat = 0 ∨ eb ∉ iw.ownedList) ∧ (copy.toNat = 0 ∨ eb ≠ sb)

def UpdatewindowPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff endPtr copy iw r,
    args = [strmPtr, endPtr, .int .u32 copy] ∧ strmPtr = .ptr sb soff ∧
    InflateStateInv prog.tags gEnv m strmPtr iw ∧
    ret = .int .i32 r ∧
    StackPostPreserved m m' (fun _ => False) ∧
    ((r.toInt = 0 ∧ ∃ iw',
        iw'.stBid = iw.stBid ∧
        (iw'.win? = iw.win? ∨
          (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
            (m.blocks wb).isNone = true ∧ wb ≠ sb ∧
            (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList)) ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
        FramePreserved m m' (fun b => b ∈ iw'.ownedList) ∧
        NoHeapLeak m m' (fun b => b ∈ iw'.ownedList)) ∨
     (r.toInt = 1 ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw ∧
        FramePreserved m m' (fun b => b ∈ iw.ownedList) ∧
        NoHeapLeak m m' (fun b => b ∈ iw.ownedList)))

def FrozenUpdatewindowPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  UpdatewindowPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff iw mb alloced, args.head? = some (.ptr sb soff) ∧
    InflateStateInv prog.tags gEnv m (.ptr sb soff) iw ∧
    LocalEffect m m' os os' [] mb alloced (fun _ => False) ∧
    (∀ b, mb b → b ∈ iw.ownedList) ∧
    (∀ b, alloced b →
      (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
      b ≠ sb ∧ b ∉ iw.ownedList ∧
      ∃ iw', InflateStateInv prog.tags gEnv m' (.ptr sb soff) iw' ∧ iw'.win? = some b)

def SyncsearchPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ havePtr bufPtr len have0,
    args = [havePtr, bufPtr, .int .u32 len] ∧
    TypedCell prog.tags m havePtr (.int .u32) ∧
    (∃ hb hoff, havePtr = .ptr hb hoff ∧
      Sem.readVal prog.tags m hb hoff (.int .u32) = some (.int .u32 have0)) ∧
    (len.toNat = 0 ∨ (Readable m bufPtr len.toNat ∧ PtrBlock bufPtr ≠ PtrBlock havePtr))

def SyncsearchPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ havePtr bufPtr len hb hoff have' r,
    args = [havePtr, bufPtr, .int .u32 len] ∧ havePtr = .ptr hb hoff ∧
    ret = .int .u32 r ∧ r.toNat ≤ len.toNat ∧
    Sem.readVal prog.tags m' hb hoff (.int .u32) = some (.int .u32 have') ∧
    (∀ have0, Sem.readVal prog.tags m hb hoff (.int .u32) = some (.int .u32 have0) →
      have0.toNat ≤ 4 → have'.toNat ≤ 4) ∧
    FramePreserved m m' (fun b => b = hb) ∧
    StackPostPreserved m m' (fun b => b = hb) ∧
    NoHeapLeak m m' (fun _ => False)

def FrozenSyncsearchPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  SyncsearchPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ hb hoff, args.head? = some (.ptr hb hoff) ∧
    LocalEffect m m' os os' [(hb, hoff.toInt.toNat, hoff.toInt.toNat + 4)]
      (fun _ => False) (fun _ => False) (fun _ => False)

def InflatePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr flush, args = [strmPtr, .int .i32 flush] ∧
    (strmPtr = .null ∨
      ∃ sb soff iw nextIn nextOut availIn availOut,
        strmPtr = .ptr sb soff ∧
        TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
        InflateStateInv prog.tags gEnv m strmPtr iw ∧
        (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
        (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
        sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList ∧
        (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        (availIn = 0 ∨ (Readable m nextIn availIn ∧
          DisjointFrom nextIn (fun b => b ∈ iw.ownedList ∨ b = sb))) ∧
        (availOut = 0 ∨ (Writable m nextOut availOut ∧
          DisjointFrom nextOut (fun b => b ∈ iw.ownedList ∨ b = sb))) ∧
        (availIn = 0 ∨ availOut = 0 ∨ PtrBlock nextIn ≠ PtrBlock nextOut) ∧
        (availOut = 0 → ∀ ws,
          readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "wsize" = some ws →
          ws = 0 ∨ Readable m nextOut 0) ∧
        (∀ hd, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some hd →
          hd = .null))

def InflatePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr flush r,
    args = [strmPtr, .int .i32 flush] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff iw iw' nextIn nextIn' nextOut nextOut' availIn availIn' availOut availOut',
        strmPtr = .ptr sb soff ∧
        InflateStateInv prog.tags gEnv m strmPtr iw ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
        (∃ ti', readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some ti') ∧
        (∃ to_', readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some to_') ∧
        (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" = some .null ∧
        iw'.stBid = iw.stBid ∧
        (iw'.win? = iw.win? ∨
          (availOut' < availOut ∧ iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
            (m.blocks wb).isNone = true ∧ wb ≠ sb ∧
            (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList)) ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
        availIn' ≤ availIn ∧ availOut' ≤ availOut ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
        (availOut' = availOut → nextOut' = nextOut) ∧
        (availOut' < availOut → ∃ ob ooff, nextOut = .ptr ob ooff ∧
          nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + (availOut - availOut'))) ∧
          Readable m' nextOut (availOut - availOut') ∧
          PreservesOutsideRange m m' ob ooff availOut ∧
          (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
        (r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut) ∧
        (flush.toInt = 0 → availIn > 0 → availOut > 0 →
          r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = -2 ∨ r.toInt = -3 ∨ r.toInt = -4) ∧
        (readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 →
          readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 →
          r.toInt = 1 → availIn' < availIn) ∧
        (∀ msg0, readField? prog.tags m strmPtr "z_stream_s" "msg" = some msg0 →
          (msg0 = .null ∨ ∃ mb0 mblk0, msg0 = .ptr mb0 0 ∧ m.blocks mb0 = some mblk0 ∧
            mblk0.kind = .global ∧ mblk0.perm = .ro ∧ CString m msg0) →
          ∃ msg', readField? prog.tags m' strmPtr "z_stream_s" "msg" = some msg' ∧
            (msg' = .null ∨ ∃ mb' mblk', msg' = .ptr mb' 0 ∧ m'.blocks mb' = some mblk' ∧
              mblk'.kind = .global ∧ mblk'.perm = .ro ∧ CString m' msg')) ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b =>
          b = sb ∨ b ∈ iw'.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        StackPostPreserved m m' (fun b =>
          b = sb ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        NoHeapLeak m m' (fun b => b ∈ iw'.ownedList)))

def FrozenInflatePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflatePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb alloced, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb alloced (fun _ => False) ∧
    (strmPtr = .null → mr = [] ∧ (∀ b, ¬ mb b) ∧ (∀ b, ¬ alloced b)) ∧
    (∀ sb soff iw nextOut availOut availOut',
      strmPtr = .ptr sb soff → InflateStateInv prog.tags gEnv m strmPtr iw →
      readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut →
      readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut →
      readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' →
      (∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ iw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
      (∀ b, alloced b →
        (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
        b ≠ sb ∧ b ∉ iw.ownedList ∧
        ∃ iw', InflateStateInv prog.tags gEnv m' strmPtr iw' ∧ iw'.win? = some b))

/-- Internal helper specs proved inside `Zlib.Inflate` (M2A). -/
structure FrozenInflateInternalSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userExt : ExtHandler) : Type where
  inflateStateCheck : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateStateCheck
    (InflateStateCheckPre prog gEnv m0 os0) (InflateStateCheckPost prog gEnv m0 os0)
  inflateResetKeep : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateResetKeep
    (InflateResetKeepPre prog gEnv m0 os0) (FrozenInflateResetKeepPost prog gEnv m0 os0)
  inflateReset2 : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateReset2
    (InflateReset2Pre prog gEnv m0 os0) (FrozenInflateReset2Post prog gEnv m0 os0)
  updatewindow : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_updatewindow
    (UpdatewindowPre prog gEnv m0 os0) (FrozenUpdatewindowPost prog gEnv m0 os0)
  syncsearch : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_syncsearch
    (SyncsearchPre prog gEnv m0 os0) (FrozenSyncsearchPost prog gEnv m0 os0)

/-- Cross-module `inflate.c` export specs + public `ContractSafe` fields (M2A output,
consumed by `Uncompr`, `Gzread`, and M3). -/
structure FrozenInflateExportSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Type where
  inflateReset_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateReset_contract
  inflateReset2_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateReset2_contract
  inflateInit2__safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateInit2__contract
  inflateInit__safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateInit__contract
  inflatePrime_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflatePrime_contract
  inflateEnd_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateEnd_contract
  inflateGetDictionary_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateGetDictionary_contract
  inflateSetDictionary_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateSetDictionary_contract
  inflateGetHeader_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateGetHeader_contract
  inflateSync_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateSync_contract
  inflateCopy_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateCopy_contract
  inflateMark_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflateMark_contract
  inflate_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Inflate.inflate_contract
  inflateInit_ : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateInit_
    (InflateInitPre prog gEnv m0 os0) (FrozenInflateInitPost prog gEnv m0 os0)
  inflateInit2_ : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateInit2_
    (InflateInit2Pre prog gEnv m0 os0) (FrozenInflateInit2Post prog gEnv m0 os0)
  inflateReset : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateReset
    (InflateResetPre prog gEnv m0 os0) (FrozenInflateResetPost prog gEnv m0 os0)
  inflateEnd : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflateEnd
    (InflateEndPre prog gEnv m0 os0) (FrozenInflateEndPost prog gEnv m0 os0)
  inflate : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (FrozenInflatePost prog gEnv m0 os0)

/-- Project `FrozenInflateInternalSpecs` + `FrozenInflateExportSpecs` into `Invariant.InflateCoreSpecs`. -/
theorem toInvariantInflateCoreSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (sint : FrozenInflateInternalSpecs prog gEnv m0 os0 userExt)
    (sexp : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    InflateCoreSpecs prog gEnv m0 os0 userWrite userExt where
  inflateReset_safe := sexp.inflateReset_safe
  inflateReset2_safe := sexp.inflateReset2_safe
  inflateInit2__safe := sexp.inflateInit2__safe
  inflateInit__safe := sexp.inflateInit__safe
  inflatePrime_safe := sexp.inflatePrime_safe
  inflateEnd_safe := sexp.inflateEnd_safe
  inflateGetDictionary_safe := sexp.inflateGetDictionary_safe
  inflateSetDictionary_safe := sexp.inflateSetDictionary_safe
  inflateGetHeader_safe := sexp.inflateGetHeader_safe
  inflateSync_safe := sexp.inflateSync_safe
  inflateCopy_safe := sexp.inflateCopy_safe
  inflateMark_safe := sexp.inflateMark_safe
  inflateStateCheck_spec := by
    refine sint.inflateStateCheck.toCallWPTermSpec h.prog_fns_inflateStateCheck rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, rfl, hst⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateStateCheck, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hst with rfl | ⟨iw, hiw⟩
    · exact Or.inl rfl
    · have hst_f := hiw.2.2.1
      cases strmPtr with
      | ptr sb soff => exact Or.inr ⟨sb, soff, rfl⟩
      | undef | «void» | «int» _ _ | null | fnPtr _ | vaList _ => simp [readField?] at hst_f
  inflateResetKeep_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateResetKeepPre prog gEnv m0 os0)
      (Post1 := FrozenInflateResetKeepPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.inflateResetKeep.toCallWPTermSpec h.prog_fns_inflateResetKeep rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, rfl, rfl, _⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateResetKeep, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  inflateReset_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateResetPre prog gEnv m0 os0)
      (Post1 := FrozenInflateResetPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.inflateReset.toCallWPTermSpec h.prog_fns_inflateReset rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, rfl, rfl, _⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateReset, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  inflateReset2_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateReset2Pre prog gEnv m0 os0)
      (Post1 := FrozenInflateReset2Post prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.inflateReset2.toCallWPTermSpec h.prog_fns_inflateReset2 rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, wb, _, rfl, rfl, _⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateReset2, List.zip, List.zipWith,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨wb, rfl⟩
  inflateInit2__spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateInit2Pre prog gEnv m0 os0)
      (Post1 := FrozenInflateInit2Post prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.inflateInit2_.toCallWPTermSpec h.prog_fns_inflateInit2_ rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, wb, ssz, verPtr, rfl, hcs, hst⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateInit2_, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨wb, rfl⟩
    · rcases hcs with rfl | ⟨vb, vo, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨vb, vo, rfl⟩
    · exact ⟨ssz, rfl⟩
  inflateInit__spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateInitPre prog gEnv m0 os0)
      (Post1 := FrozenInflateInitPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.inflateInit_.toCallWPTermSpec h.prog_fns_inflateInit_ rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, verPtr, ssz, rfl, hcs, hst⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateInit_, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · rcases hcs with rfl | ⟨vb, vo, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨vb, vo, rfl⟩
    · exact ⟨ssz, rfl⟩
  inflateEnd_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflateEndPre prog gEnv m0 os0)
      (Post1 := FrozenInflateEndPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.inflateEnd.toCallWPTermSpec h.prog_fns_inflateEnd rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, _, rfl, rfl, _⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflateEnd, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨sb, soff, rfl⟩
  updatewindow_spec := by
    refine CallWPTermSpec.mono (Pre1 := UpdatewindowPre prog gEnv m0 os0)
      (Post1 := FrozenUpdatewindowPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.updatewindow.toCallWPTermSpec h.prog_fns_updatewindow rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, sb, soff, endPtr, copy, _, rfl, rfl, _, _, _, _, eb, eoff, rfl, _⟩
    simp only [Zlib.Inflate.inflateTU_fn_updatewindow, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl
    · exact Or.inr ⟨sb, soff, rfl⟩
    · exact Or.inr ⟨eb, eoff, rfl⟩
    · exact ⟨copy, rfl⟩
  syncsearch_spec := by
    refine CallWPTermSpec.mono (Pre1 := SyncsearchPre prog gEnv m0 os0)
      (Post1 := FrozenSyncsearchPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sint.syncsearch.toCallWPTermSpec_of_norm h.prog_fns_syncsearch rfl ?_ ?_ ?_
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨_, havePtr, bufPtr, len, _, rfl, _, ⟨hb, hoff, rfl, _⟩, _⟩
      simp only [Zlib.Inflate.inflateTU_fn_syncsearch, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨hb, hoff, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨len, rfl⟩
    · intro m os args hpre
      rcases hpre with ⟨hl, havePtr, bufPtr, len, have0, rfl, htc, ⟨hb, hoff, rfl, hrv⟩, hbuf⟩
      dsimp only [Zlib.Inflate.inflateTU_fn_syncsearch, List.zipWith, normZeroPtrArg, CTy.unqual]
      refine ⟨hl, .ptr hb hoff, _,
        len, have0, rfl, htc, ⟨hb, hoff, rfl, hrv⟩, ?_⟩
      rcases hbuf with h0 | ⟨⟨bb, bo, bblk, hbp, hrest⟩, hneq⟩
      · exact Or.inl h0
      · subst hbp
        exact Or.inr ⟨⟨bb, bo, bblk, rfl, hrest⟩, hneq⟩
    · intro m os args ret m' os' hpre ⟨⟨hos, hl', havePtr, _, len, hb, hoff, have', r,
        hargs, hp, hr, hle, hrv', h4, hfp, hsp, hnhl⟩, hb1, hoff1, hhd1, heff1⟩
      rcases hpre with ⟨_, havePtr0, bufPtr0, len0, _, rfl, _, ⟨hb0, hoff0, hhave0, _⟩, _⟩
      subst hhave0
      dsimp only [Zlib.Inflate.inflateTU_fn_syncsearch, List.zipWith, normZeroPtrArg, CTy.unqual] at hargs hhd1
      injection hargs with h1 h2; injection h2 with _ h4a
      cases h4a
      exact ⟨⟨hos, hl', havePtr, bufPtr0, len, hb, hoff, have', r,
          by subst h1; rfl, hp, hr, hle, hrv', h4, hfp, hsp, hnhl⟩,
        hb1, hoff1, by simpa [h1] using hhd1, heff1⟩

/-- Project `FrozenInflateExportSpecs` into `Invariant.InflateMainSpecs` for Stage 3. -/
theorem FrozenInflateExportSpecs.toInflateMainSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (sexp : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    InflateMainSpecs prog gEnv m0 os0 userWrite userExt where
  inflate_safe := sexp.inflate_safe
  inflate_spec := by
    refine CallWPTermSpec.mono (Pre1 := InflatePre prog gEnv m0 os0)
      (Post1 := FrozenInflatePost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine sexp.inflate.toCallWPTermSpec h.prog_fns_inflate rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, strmPtr, flush, rfl, hst⟩
    simp only [Zlib.Inflate.inflateTU_fn_inflate, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · rcases hst with rfl | ⟨sb, soff, _, _, _, _, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨sb, soff, rfl⟩
    · exact ⟨flush, rfl⟩

/-- Frozen interface for `Zlib.Infback` (M2B), projecting directly to `Invariant.InfbackSpecs`. -/
structure FrozenInfbackSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Type where
  inflateBackInit__safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Infback.inflateBackInit__contract
  inflateBack_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Infback.inflateBack_contract
  inflateBackEnd_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Infback.inflateBackEnd_contract

theorem FrozenInfbackSpecs.toInvariant {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (s : FrozenInfbackSpecs prog gEnv m0 os0 userWrite userExt) :
    InfbackSpecs prog gEnv m0 os0 userWrite userExt :=
  ⟨s.inflateBackInit__safe, s.inflateBack_safe, s.inflateBackEnd_safe⟩

/-! ### 3.5 `Gzlib` (M1D output, M2D/M3 input) -/

def GzOpenPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ pathPtr fd modePtr, args = [pathPtr, .int .i32 fd, modePtr] ∧
    OptCString m pathPtr ∧ OptCString m modePtr ∧
    DisjointFrom pathPtr (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    DisjointFrom modePtr (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)

def GzOpenPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (_ : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  os'.errnoBlk = os.errnoBlk ∧ os'.strerrorBlk = os.strerrorBlk ∧
  StackPostPreserved m m' (fun _ => False) ∧ os'.readBudget = os.readBudget ∧
  ((ret = .null ∧ FramePreserved m m' (fun b => b = os.errnoBlk) ∧ NoHeapLeak m m' (fun _ => False)) ∨
   (∃ gw : GzWitness, ret = .ptr gw.gzBid 0 ∧
      gw.in? = none ∧ gw.out? = none ∧ gw.msg? = none ∧ gw.stream? = none ∧
      (∀ b ∈ gw.ownedList, (m.blocks b).isNone = true) ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧
      GzStateInv prog.tags gEnv m' gw ∧
      FramePreserved m m' (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk) ∧
      NoHeapLeak m m' (fun b => b ∈ gw.ownedList)))

def FrozenGzOpenPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzOpenPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ alloced,
    OSLocalEffect m m' os os' [] (fun _ => False) alloced (fun _ => False) ∧
    (ret = .null → ∀ b, ¬ alloced b) ∧
    (∀ gw : GzWitness, ret = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m' gw →
      ∀ b, alloced b → b ∈ gw.ownedList ∧ (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)

def FrozenGzResetPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzResetPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw : GzWitness, args = [.ptr gw.gzBid 0] ∧ GzStateInv prog.tags gEnv m' { gw with msg? := none } ∧
    OSLocalEffect m m' os os' [] (fun b => b = gw.gzBid) (fun _ => False) (fun b => gw.msg? = some b)

def FrozenGzErrorPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzErrorPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (gzBid : BlockId) (msgBid? msgBid'? : Option BlockId),
    args.head? = some (.ptr gzBid 0) ∧
    OSLocalEffect m m' os os' [] (fun b => b = gzBid)
      (fun b => msgBid'? = some b) (fun b => msgBid? = some b) ∧
    (∀ mb, msgBid? = some mb →
      readField? prog.tags m (.ptr gzBid 0) "gz_state" "msg" = some (.ptr mb 0) ∧
      ∃ e : Int, readIntField? prog.tags m (.ptr gzBid 0) "gz_state" "err" = some e ∧ e ≠ -4) ∧
    (match msgBid'? with
     | none => True
     | some mb' => (m.blocks mb').isNone = true ∧ (m0.blocks mb').isNone = true ∧ mb' ≠ os0.errnoBlk)

def GzIntmaxPre (_ : Mem) (_ : OSState) (args : List Val) : Prop :=
  args = []

def GzIntmaxPost (m : Mem) (os : OSState) (_ : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemBlocksUnchanged m m' ∧ os' = os ∧ ∃ u : BitVec 32, ret = .int .u32 u ∧ u.toNat > 0

/-- Frozen `Type`-valued interface for `Zlib.Gzlib` (M1D output, M2D/M3 input). -/
structure FrozenGzlibSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Type where
  gzopen_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzopen_contract
  gzopen64_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzopen64_contract
  gzdopen_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzdopen_contract
  gzbuffer_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzbuffer_contract
  gzrewind_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzrewind_contract
  gzseek64_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzseek64_contract
  gzseek_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzseek_contract
  gztell64_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gztell64_contract
  gztell_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gztell_contract
  gzoffset64_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzoffset64_contract
  gzoffset_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzoffset_contract
  gzeof_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzeof_contract
  gzerror_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzerror_contract
  gzclearerr_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzlib.gzclearerr_contract
  gz_open : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzlib.gzlibTU_fn_gz_open
    (GzOpenPre prog gEnv m0 os0) (FrozenGzOpenPost prog gEnv m0 os0)
  gz_reset : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzlib.gzlibTU_fn_gz_reset
    (GzResetPre prog gEnv m0 os0) (FrozenGzResetPost prog gEnv m0 os0)
  gz_error : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzlib.gzlibTU_fn_gz_error
    (GzErrorPre prog gEnv m0 os0) (FrozenGzErrorPost prog gEnv m0 os0)
  gz_intmax : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzlib.gzlibTU_fn_gz_intmax GzIntmaxPre GzIntmaxPost

/-- Project `FrozenGzlibSpecs` into `Invariant.GzlibSpecs` for Stage 3. -/
theorem FrozenGzlibSpecs.toInvariant {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (s : FrozenGzlibSpecs prog gEnv m0 os0 userWrite userExt) :
    GzlibSpecs prog gEnv m0 os0 userWrite userExt where
  gzopen_safe := s.gzopen_safe
  gzopen64_safe := s.gzopen64_safe
  gzdopen_safe := s.gzdopen_safe
  gzbuffer_safe := s.gzbuffer_safe
  gzrewind_safe := s.gzrewind_safe
  gzseek64_safe := s.gzseek64_safe
  gzseek_safe := s.gzseek_safe
  gztell64_safe := s.gztell64_safe
  gztell_safe := s.gztell_safe
  gzoffset64_safe := s.gzoffset64_safe
  gzoffset_safe := s.gzoffset_safe
  gzeof_safe := s.gzeof_safe
  gzerror_safe := s.gzerror_safe
  gzclearerr_safe := s.gzclearerr_safe
  gz_open_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzOpenPre prog gEnv m0 os0)
      (Post1 := FrozenGzOpenPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_open.toCallWPTermSpec h.prog_fns_gz_open rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, pathPtr, fd, modePtr, rfl, hp, hm, _⟩
    simp only [Zlib.Gzlib.gzlibTU_fn_gz_open, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl
    · rcases hp with rfl | ⟨pb, po, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨pb, po, rfl⟩
    · exact ⟨fd, rfl⟩
    · rcases hm with rfl | ⟨mb, mo, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨mb, mo, rfl⟩
  gz_reset_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzResetPre prog gEnv m0 os0)
      (Post1 := FrozenGzResetPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_reset.toCallWPTermSpec h.prog_fns_gz_reset rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, statePtr, gw, rfl, rfl, _⟩
    simp only [Zlib.Gzlib.gzlibTU_fn_gz_reset, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_error_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzErrorPre prog gEnv m0 os0)
      (Post1 := FrozenGzErrorPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_error.toCallWPTermSpec h.prog_fns_gz_error rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨_, statePtr, errVal, msgArg, gzBid, _, _, rfl, rfl, _, _, _, _, _, _, _, hmsg, _⟩
    simp only [Zlib.Gzlib.gzlibTU_fn_gz_error, List.zip, List.zipWith, List.mem_cons,
      List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl | rfl
    · exact Or.inr ⟨gzBid, 0, rfl⟩
    · exact ⟨errVal, rfl⟩
    · rcases hmsg with rfl | ⟨mb, mo, _, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨mb, mo, rfl⟩
  gz_intmax_spec := by
    refine s.gz_intmax.toCallWPTermSpec h.prog_fns_gz_intmax rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with rfl
    cases hpv

/-! ### 3.6 `Gzread` & `Gzwrite` (M2D output, M3 input) -/

def FrozenGzReadStepPostCore (checkReadX : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (gw : GzWitness) (extraMod : BlockSet)
    (m' : Mem) (os' : OSState) (gw' : GzWitness) : Prop :=
  GzReadStepPostCore checkReadX prog gEnv m0 os0 m os gw extraMod m' os' gw' ∧
  ∃ mr mb,
    OSLocalEffect m m' os os' mr mb
      (fun b => b ∈ gw'.ownedList ∧ b ∉ gw.ownedList)
      (fun b => b ∈ gw.ownedList ∧ b ∉ gw'.ownedList) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ extraMod b)

abbrev FrozenGzReadStepPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (gw : GzWitness) (extraMod : BlockSet)
    (m' : Mem) (os' : OSState) (gw' : GzWitness) : Prop :=
  FrozenGzReadStepPostCore true prog gEnv m0 os0 m os gw extraMod m' os' gw'

def GzCloseRPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ v owned file, args = [file] ∧ ZlibInv prog gEnv m0 os0 v owned m os ∧ GzReady v file

def GzCloseRPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ v owned file, args = [file] → ZlibInv prog gEnv m0 os0 v owned m os → GzReady v file →
  ∃ owned' v',
    Zlib.Gzread.gzclose_r_contract.post prog.tags owned v m [file] ret m' v' ∧
    ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
    OwnedFresh m owned owned' ∧
    OSStepPreserved m os os' ∧
    FramePreserved m m' (fun b =>
      owned b ∨ owned' b ∨ Zlib.Gzread.gzclose_r_contract.modSet prog.tags owned v m [file] b ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
    NoHeapLeak m m' owned' ∧
    (v'.isEmpty → ∀ b, ¬ owned' b) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    os'.readBudget = os.readBudget

def FrozenGzCloseRPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzCloseRPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ v owned file, args = [file] → ZlibInv prog gEnv m0 os0 v owned m os → GzReady v file →
  ∃ mr mb alloced freed,
    OSLocalEffect m m' os os' mr mb alloced freed ∧ os'.readBudget = os.readBudget ∧
    (∀ b, (TouchesBlock mr b ∨ mb b ∨ freed b) → owned b ∨
      Zlib.Gzread.gzclose_r_contract.modSet prog.tags owned v m [file] b) ∧
    (∀ b, alloced b → False)

def GzLoadPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw bufPtr len havePtr hb hoff,
    args = [.ptr gw.gzBid 0, bufPtr, .int .u32 len, havePtr] ∧
    GzReadStepPre prog gEnv m0 os0 m os gw ∧
    havePtr = .ptr hb hoff ∧ TypedCell prog.tags m havePtr (.int .u32) ∧
    hb ≠ gw.pathBid ∧ (∀ mb, gw.msg? = some mb → hb ≠ mb) ∧
    hb ≠ os.errnoBlk ∧ (∀ b, os.strerrorBlk = some b → hb ≠ b) ∧
    (∀ b ∈ GzWitness.streamOwnedList gw.stream?, hb ≠ b) ∧
    (∀ b, gw.in? = some b → hb ≠ b) ∧ (∀ b, gw.out? = some b → hb ≠ b) ∧
    (hb = gw.gzBid → hoff = 0) ∧
    Writable m bufPtr len.toNat ∧
    DisjointFrom bufPtr (fun b =>
      b = gw.gzBid ∨ b = gw.pathBid ∨ gw.msg? = some b ∨
      b ∈ GzWitness.streamOwnedList gw.stream? ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) ∧
    (hb = gw.gzBid →
      ∃ sz ob,
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧
        gw.out? = some ob ∧ bufPtr = .ptr ob 0 ∧ len.toNat ≤ 2 * sz ∧
        readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob 0)) ∧
    DisjointFrom bufPtr (fun b => b = hb)

def GzLoadPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw bufPtr len havePtr hb hoff r have' gw',
    args = [.ptr gw.gzBid 0, bufPtr, .int .u32 len, havePtr] ∧
    havePtr = .ptr hb hoff ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    Sem.readVal prog.tags m' hb hoff (.int .u32) = some (.int .u32 have') ∧
    have'.toNat ≤ len.toNat ∧ (have'.toNat = 0 ∨ Readable m' bufPtr have'.toNat) ∧
    (∀ bb boff, bufPtr = .ptr bb boff → PreservesOutsideRange m m' bb boff len.toNat) ∧
    gw'.in? = gw.in? ∧ gw'.out? = gw.out? ∧ gw'.stream? = gw.stream? ∧
    (∀ ob, gw.out? = some ob → (len.toNat = 0 ∨ PtrBlock bufPtr ≠ some ob) →
      m'.blocks ob = m.blocks ob) ∧
    (r.toInt = -1 →
      ∃ err', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (r.toInt = 0 → have'.toNat = 0 →
      (∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
      os'.readBudget = os.readBudget) ∧
    (r.toInt = 0 → have'.toNat > 0 →
      ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "next_out", "avail_out"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw
      (fun b => (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock bufPtr = some b))
      m' os' gw'

def FrozenGzLoadPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzLoadPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw' : GzWitness, ∃ bufPtr len hb hoff mr mb,
    args = [.ptr gw.gzBid 0, bufPtr, .int .u32 len, .ptr hb hoff] ∧
    OSLocalEffect m m' os os' mr mb
      (fun b => b ∈ gw'.ownedList ∧ b ∉ gw.ownedList)
      (fun b => b ∈ gw.ownedList ∧ b ∉ gw'.ownedList) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨
      (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock bufPtr = some b))

def GzAvailPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw sz, args = [.ptr gw.gzBid 0] ∧ GzReadStepPre prog gEnv m0 os0 m os gw ∧
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ sz > 0

def GzAvailPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    gw'.in? = gw.in? ∧ gw'.out? = gw.out? ∧ gw'.stream? = gw.stream? ∧
    (∀ ob, gw.out? = some ob → m'.blocks ob = m.blocks ob) ∧
    (∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
    (∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
    (r.toInt = -1 →
      ∃ err', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (r.toInt = 0 →
      ∀ availIn0 availIn',
        readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
        (availIn' = 0 →
          ∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        (availIn' = availIn0 →
          os'.readBudget = os.readBudget ∧
          (readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 →
            ∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0)) ∧
        (availIn0 < availIn' →
          ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb) ∧
        availIn0 ≤ availIn') ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def FrozenGzAvailPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzAvailPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def GzRoomPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw max, args = [.ptr gw.gzBid 0, .int .u32 max] ∧
    GzReadStepPre prog gEnv m0 os0 m os gw ∧ max.toNat ≥ 1

def GzRoomPost (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  MemBlocksUnchanged m m' ∧ os' = os ∧
  ∃ max r, args.tail = [.int .u32 max] ∧ ret = .int .u32 r ∧ r.toNat ≤ max.toNat

def GzLookPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw, args = [.ptr gw.gzBid 0] ∧ GzReadStepPre prog gEnv m0 os0 m os gw

def GzLookPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw') ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      r.toInt = -1 → readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0) ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      r.toInt = 0 →
      readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some 0 →
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0 ∧
      (((∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
       ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb)) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw' ∧
    (r.toInt = 0 →
      ∃ sz how',
        readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8 ∧
        readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some how' ∧
        (how' = 0 ∨ how' = 1 ∨ how' = 2) ∧
        (how' = 2 →
          ∃ iw', gw'.stream? = some (.inl iw') ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
            ∀ rb, os.readBudget = some rb →
              ∃ rb', os'.readBudget = some rb' ∧
                (rb' < rb ∨
                  (rb' = rb ∧
                    ∀ availIn0 availIn',
                      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                      readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                      availIn' ≤ availIn0))))

def FrozenGzLookPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzLookPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw', args = [.ptr gw.gzBid 0] ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def GzDecompPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw sz availOut nextOut, args = [.ptr gw.gzBid 0] ∧
    GzReadStepPre prog gEnv m0 os0 m os gw ∧
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8 ∧
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "how" = some 2 ∧
    readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some availOut ∧
    availOut > 0 ∧ Writable m nextOut availOut ∧
    DisjointFrom nextOut (fun b =>
      b = gw.gzBid ∨ b = gw.pathBid ∨ gw.msg? = some b ∨ b = os.errnoBlk ∨
      os.strerrorBlk = some b ∨ gw.in? = some b ∨ b ∈ GzWitness.streamOwnedList gw.stream?)

def GzDecompPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw' nextOut availOut xHave' availOut', args = [.ptr gw.gzBid 0] ∧
    ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some xHave' ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_out" = some availOut' ∧
    availOut' ≤ availOut ∧ xHave' = availOut - availOut' ∧
    readField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "next" = some nextOut ∧
    (xHave' = 0 ∨ Readable m' nextOut xHave') ∧
    (∀ ob ooff, nextOut = .ptr ob ooff → PreservesOutsideRange m m' ob ooff availOut) ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    gw'.out? = gw.out? ∧ gw'.in? = gw.in? ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∧
    (r.toInt = 0 → xHave' = 0 →
      ((∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      (readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some 0 ∧
        ∀ rb, os.readBudget = some rb →
          ∃ rb', os'.readBudget = some rb' ∧
            (rb' < rb ∨
              (rb' = rb ∧
                ∀ availIn0 availIn',
                  readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                  readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                  availIn' ≤ availIn0 ∧
                  ((∃ iw, gw.stream? = some (.inl iw) ∧
                      readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
                      readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some 0) →
                    availIn' < availIn0))))) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPostCore false prog gEnv m0 os0 m os gw (fun b => PtrBlock nextOut = some b) m' os' gw'

def FrozenGzDecompPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzDecompPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw' nextOut, args = [.ptr gw.gzBid 0] ∧
    readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
    FrozenGzReadStepPostCore false prog gEnv m0 os0 m os gw (fun b => PtrBlock nextOut = some b) m' os' gw'

def GzFetchPre := GzLookPre

def GzFetchPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    (∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m' gw') ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      r.toInt = 0 →
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0 →
      ((∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def FrozenGzFetchPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzFetchPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw', args = [.ptr gw.gzBid 0] ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def GzSkipHavePre := GzLookPre

def GzSkipHavePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧
  ∃ gw, args = [.ptr gw.gzBid 0] ∧
    (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw) ∧
    (∀ xHave skip,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip →
      xHave > 0 → skip > 0 →
      ∃ skip', readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some skip' ∧ skip' < skip) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw

def FrozenGzSkipHavePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzSkipHavePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw, args = [.ptr gw.gzBid 0] ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw

def GzSkipPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw, args = [.ptr gw.gzBid 0] ∧ GzReadStepPre prog gEnv m0 os0 m os gw ∧
    ∃ skip, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip ∧ skip > 0

def GzSkipPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw') ∧
    (r.toInt = 0 → readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" = some 0) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def FrozenGzSkipPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzSkipPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw', args = [.ptr gw.gzBid 0] ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

def GzReadPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw bufPtr len, args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧
    GzReadStepPre prog gEnv m0 os0 m os gw ∧
    (len.toNat = 0 ∨ Writable m bufPtr len.toNat) ∧
    DisjointFrom bufPtr (fun b =>
      b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)

def GzReadPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw bufPtr len r gw',
    args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧
    ret = .int .u64 r ∧ r.toNat ≤ len.toNat ∧
    (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw') ∧
    (r.toNat = 0 ∨ Readable m' bufPtr r.toNat) ∧
    (∀ bb boff, bufPtr = .ptr bb boff → PreservesOutsideRange m m' bb boff len.toNat) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun b => len.toNat > 0 ∧ PtrBlock bufPtr = some b) m' os' gw'

def FrozenGzReadPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzReadPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw bufPtr len gw', args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun b => len.toNat > 0 ∧ PtrBlock bufPtr = some b) m' os' gw'

/-- Frozen `Type`-valued interface for `Zlib.Gzread` (M2D). -/
structure FrozenGzreadSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Type where
  gzread_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzread_contract
  gzfread_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzfread_contract
  gzgetc_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzgetc_contract
  gzgetc__safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzgetc__contract
  gzungetc_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzungetc_contract
  gzgets_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzgets_contract
  gzdirect_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzdirect_contract
  gzclose_r_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzread.gzclose_r_contract
  gzclose_r : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gzclose_r
    (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0)
  gz_load : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_load
    (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPost prog gEnv m0 os0)
  gz_avail : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPost prog gEnv m0 os0)
  gz_room : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_room
    (GzRoomPre prog gEnv m0 os0) GzRoomPost
  gz_look : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_look
    (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0)
  gz_decomp : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_decomp
    (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPost prog gEnv m0 os0)
  gz_fetch : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_fetch
    (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPost prog gEnv m0 os0)
  gz_skip_have : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_skip_have
    (GzSkipHavePre prog gEnv m0 os0) (FrozenGzSkipHavePost prog gEnv m0 os0)
  gz_skip : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_skip
    (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPost prog gEnv m0 os0)
  gz_read : FrozenCallSafeSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzread.gzreadTU_fn_gz_read
    (GzReadPre prog gEnv m0 os0) (FrozenGzReadPost prog gEnv m0 os0)

/-- Project `FrozenGzreadSpecs` into `Invariant.GzreadSpecs` for Stage 3. -/
theorem FrozenGzreadSpecs.toInvariant {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (s : FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt) :
    GzreadSpecs prog gEnv m0 os0 userWrite userExt where
  gzread_safe := s.gzread_safe
  gzfread_safe := s.gzfread_safe
  gzgetc_safe := s.gzgetc_safe
  gzgetc__safe := s.gzgetc__safe
  gzungetc_safe := s.gzungetc_safe
  gzgets_safe := s.gzgets_safe
  gzdirect_safe := s.gzdirect_safe
  gzclose_r_safe := s.gzclose_r_safe
  gzclose_r_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzCloseRPre prog gEnv m0 os0)
      (Post1 := FrozenGzCloseRPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gzclose_r.toCallWPTermSpec h.prog_fns_gzclose_r rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
    simp only [Zlib.Gzread.gzreadTU_fn_gzclose_r, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  gz_load_spec := by
    refine CallSafeSpec.mono (Pre1 := GzLoadPre prog gEnv m0 os0)
      (Post1 := FrozenGzLoadPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_load.toZlibCallSafeSpec h.prog_fns_gz_load rfl ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre
      rcases hpre with ⟨gw, bufPtr, len, havePtr, hb, hoff, rfl, _, rfl, _, _, _, _, _, _, _, _, _,
        ⟨bb, boff, _, hbp, _⟩, _⟩
      subst hbp
      refine ⟨rfl, fun pv hpv => ?_⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_load, List.zip, List.zipWith, List.mem_cons,
        List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨gw.gzBid, 0, rfl⟩
      · exact Or.inr ⟨bb, boff, rfl⟩
      · exact ⟨len, rfl⟩
      · exact Or.inr ⟨hb, hoff, rfl⟩
  gz_avail_spec := by
    refine CallSafeSpec.mono (Pre1 := GzAvailPre prog gEnv m0 os0)
      (Post1 := FrozenGzAvailPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_avail.toZlibCallSafeSpec h.prog_fns_gz_avail rfl ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre
      rcases hpre with ⟨gw, _, rfl, _⟩
      refine ⟨rfl, fun pv hpv => ?_⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_avail, List.zip, List.zipWith, List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_room_spec := by
    refine s.gz_room.toCallWPTermSpec h.prog_fns_gz_room rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨gw, max, rfl, _⟩
    simp only [Zlib.Gzread.gzreadTU_fn_gz_room, List.zip, List.zipWith,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · exact Or.inr ⟨gw.gzBid, 0, rfl⟩
    · exact ⟨max, rfl⟩
  gz_look_spec := by
    refine CallSafeSpec.mono (Pre1 := GzLookPre prog gEnv m0 os0)
      (Post1 := FrozenGzLookPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_look.toZlibCallSafeSpec h.prog_fns_gz_look rfl ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre
      rcases hpre with ⟨gw, rfl, _⟩
      refine ⟨rfl, fun pv hpv => ?_⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_look, List.zip, List.zipWith, List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_decomp_spec := by
    refine CallSafeSpec.mono (Pre1 := GzDecompPre prog gEnv m0 os0)
      (Post1 := FrozenGzDecompPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_decomp.toZlibCallSafeSpec h.prog_fns_gz_decomp rfl ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre
      rcases hpre with ⟨gw, _, _, _, rfl, _⟩
      refine ⟨rfl, fun pv hpv => ?_⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_decomp, List.zip, List.zipWith, List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_fetch_spec := by
    refine CallSafeSpec.mono (Pre1 := GzFetchPre prog gEnv m0 os0)
      (Post1 := FrozenGzFetchPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_fetch.toZlibCallSafeSpec h.prog_fns_gz_fetch rfl ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre
      rcases hpre with ⟨gw, rfl, _⟩
      refine ⟨rfl, fun pv hpv => ?_⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_fetch, List.zip, List.zipWith, List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_skip_have_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzSkipHavePre prog gEnv m0 os0)
      (Post1 := FrozenGzSkipHavePost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_skip_have.toCallWPTermSpec h.prog_fns_gz_skip_have rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨gw, rfl, _⟩
    simp only [Zlib.Gzread.gzreadTU_fn_gz_skip_have, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_skip_spec := by
    refine CallSafeSpec.mono (Pre1 := GzSkipPre prog gEnv m0 os0)
      (Post1 := FrozenGzSkipPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_skip.toZlibCallSafeSpec h.prog_fns_gz_skip rfl ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre
      rcases hpre with ⟨gw, rfl, _⟩
      refine ⟨rfl, fun pv hpv => ?_⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_skip, List.zip, List.zipWith, List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_read_spec := by
    refine CallSafeSpec.mono (Pre1 := GzReadPre prog gEnv m0 os0)
      (Post1 := FrozenGzReadPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_read.toZlibCallSafeSpec_of_norm h.prog_fns_gz_read rfl ?_ ?_ ?_ ?_
    · intro m os args ret m' os' _ hp hb
      rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbud, _⟩
      exact hbud hb
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨gw, bufPtr, len, rfl, _⟩
      simp only [Zlib.Gzread.gzreadTU_fn_gz_read, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨gw.gzBid, 0, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨len, rfl⟩
    · intro m os args hpre
      rcases hpre with ⟨gw, bufPtr, len, rfl, hstep, hbuf, hdisj⟩
      dsimp only [Zlib.Gzread.gzreadTU_fn_gz_read, List.zipWith, normZeroPtrArg, CTy.unqual]
      refine ⟨gw, _, len, rfl, hstep, ?_, ?_⟩
      · rcases hbuf with h0 | hwr
        · exact Or.inl h0
        · rcases hwr with ⟨bb, bo, bblk, hbp, hrest⟩
          subst hbp
          exact Or.inr ⟨bb, bo, bblk, rfl, hrest⟩
      · cases bufPtr with
        | ptr _ _ => exact hdisj
        | null | «void» | undef | fnPtr _ | vaList _ =>
          simp [DisjointFrom, PtrBlock]
        | «int» _ bv =>
          by_cases hbz : bv.toNat = 0 <;> simp [hbz, DisjointFrom, PtrBlock]
    · intro m os args ret m' os' hpre ⟨⟨gw, bufPtr, len, r, gw', hargs, hret, hle, hinv_imp, hrd_or, hpor_b, hrb_le, hbud, hpost⟩,
        gw1, bufPtr1, len1, gw1', hargs1, hf1⟩
      rcases hpre with ⟨gw0, bufPtr0, len0, rfl, _⟩
      dsimp only [Zlib.Gzread.gzreadTU_fn_gz_read, List.zipWith] at hargs hargs1
      have harg_head : normZeroPtrArg Zlib.Gzread.gzreadTU_fn_gz_read.params[0] (.ptr gw0.gzBid 0) = .ptr gw0.gzBid 0 := rfl
      change [normZeroPtrArg Zlib.Gzread.gzreadTU_fn_gz_read.params[0] (.ptr gw0.gzBid 0),
        normZeroPtrArg Zlib.Gzread.gzreadTU_fn_gz_read.params[1] bufPtr0,
        .int .u64 len0] = _ at hargs hargs1
      rw [harg_head] at hargs hargs1
      injection hargs with h1 h2; injection h2 with hbuf_eq h4
      cases h4
      refine ⟨⟨gw, bufPtr0, len, r, gw', by rw [h1], hret, hle, hinv_imp, ?_, ?_, hrb_le, hbud, ?_⟩,
        gw1, bufPtr0, len1, gw1',
        by injection hargs1 with ha1 ha2; injection ha2 with _ ha4; cases ha4; rw [ha1], ?_⟩
      · rw [← hbuf_eq] at hrd_or
        exact hrd_or.imp id normZeroPtrArg_readable_iff.mp
      · intro bb boff hbp0
        have hnorm : normZeroPtrArg Zlib.Gzread.gzreadTU_fn_gz_read.params[1] bufPtr0 = .ptr bb boff :=
          normZeroPtrArg_ptr_iff.mpr hbp0
        rw [hbuf_eq] at hnorm
        exact hpor_b bb boff hnorm
      · rw [← hbuf_eq] at hpost
        simpa only [normZeroPtrArg_ptrBlock_eq] using hpost
      · injection hargs1 with _ ha2; injection ha2 with hbuf1_eq _
        rw [← hbuf1_eq] at hf1
        simpa only [normZeroPtrArg_ptrBlock_eq] using hf1

/-! ### 3.7 `Gzwrite` (M2D output, M3 input) -/

def FrozenGzWriteStepPostCore (checkWriteIn : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (gw : GzWitness) (m' : Mem) (os' : OSState) (gw' : GzWitness) : Prop :=
  GzWriteStepPostCore checkWriteIn prog gEnv m0 os0 m os gw m' os' gw' ∧
  ∃ mr mb,
    OSLocalEffect m m' os os' mr mb
      (fun b => b ∈ gw'.ownedList ∧ b ∉ gw.ownedList)
      (fun b => b ∈ gw.ownedList ∧ b ∉ gw'.ownedList) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList ∨ b ∈ gw'.ownedList)

abbrev FrozenGzWriteStepPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (gw : GzWitness) (m' : Mem) (os' : OSState) (gw' : GzWitness) : Prop :=
  FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gw m' os' gw'

def GzCloseWPre := GzCloseRPre

def GzCloseWPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ v owned file, args = [file] → ZlibInv prog gEnv m0 os0 v owned m os → GzReady v file →
  ∃ owned' v',
    Zlib.Gzwrite.gzclose_w_contract.post prog.tags owned v m [file] ret m' v' ∧
    ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
    OwnedFresh m owned owned' ∧
    OSStepPreserved m os os' ∧
    FramePreserved m m' (fun b =>
      owned b ∨ owned' b ∨ Zlib.Gzwrite.gzclose_w_contract.modSet prog.tags owned v m [file] b ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
    NoHeapLeak m m' owned' ∧
    (v'.isEmpty → ∀ b, ¬ owned' b) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    os'.readBudget = os.readBudget

def FrozenGzCloseWPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzCloseWPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ v owned file, args = [file] → ZlibInv prog gEnv m0 os0 v owned m os → GzReady v file →
  ∃ mr mb alloced freed,
    OSLocalEffect m m' os os' mr mb alloced freed ∧ os'.readBudget = os.readBudget ∧
    (∀ b, (TouchesBlock mr b ∨ mb b ∨ freed b) → owned b ∨
      Zlib.Gzwrite.gzclose_w_contract.modSet prog.tags owned v m [file] b) ∧
    (∀ b, alloced b → False)

def GzInitPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw, args = [.ptr gw.gzBid 0] ∧ GzWriteStepPre prog gEnv m0 os0 m os gw ∧
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0

def GzInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    GzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
    (∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    (r.toInt = -1 → ∃ err', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (r.toInt = 0 →
      readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
      ∃ sz, readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8)

def FrozenGzInitPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw', args = [.ptr gw.gzBid 0] ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

def GzCompPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw flush,
    args = [.ptr gw.gzBid 0, .int .i32 flush] ∧
    GzWriteStepPreCore false prog gEnv m0 os0 m os gw ∧
    0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 ∨
     ∃ sz nextIn availIn,
       readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ sz > 0 ∧
       readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
       readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
       (availIn = 0 ∨ Readable m nextIn availIn) ∧
       DisjointFrom nextIn (fun b =>
         b = gw.gzBid ∨ b = gw.pathBid ∨ gw.msg? = some b ∨ b = os.errnoBlk ∨
         os.strerrorBlk = some b ∨ gw.out? = some b ∨ b ∈ GzWitness.streamOwnedList gw.stream?))

def GzCompPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw flush r gw',
    args = [.ptr gw.gzBid 0, .int .i32 flush] ∧
    ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    (∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
    (r.toInt = -1 → ∃ err', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0 →
      GzStateInv prog.tags gEnv m' gw') ∧
    (∀ sz nextIn availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      gw'.in? = gw.in? ∧
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧
      (∀ ib, gw.in? = some ib → m'.blocks ib = m.blocks ib) ∧
      ∃ nextIn' availIn',
        readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        availIn' ≤ availIn ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
        (flush.toInt ≠ 4 → r.toInt = 0 → availIn' = 0)) ∧
    GzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw'

def FrozenGzCompPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzCompPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw flush gw', args = [.ptr gw.gzBid 0, .int .i32 flush] ∧
    FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw'

def GzZeroPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw, args = [.ptr gw.gzBid 0] ∧ GzWriteStepPre prog gEnv m0 os0 m os gw

def GzZeroPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
    GzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
    (∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
    (∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 →
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz) ∧
    (r.toInt = -1 → ∃ err', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (r.toInt = 0 → readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" = some 0)

def FrozenGzZeroPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzZeroPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw', args = [.ptr gw.gzBid 0] ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

def GzWritePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw bufPtr len, args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧
    GzWriteStepPre prog gEnv m0 os0 m os gw ∧
    (len.toNat = 0 ∨ Readable m bufPtr len.toNat) ∧
    DisjointFrom bufPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)

def GzWritePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw bufPtr len r gw',
    args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧
    ret = .int .u64 r ∧ r.toNat ≤ len.toNat ∧
    GzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

def FrozenGzWritePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzWritePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw bufPtr len gw', args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

def GzVacatePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ gw sz, args = [.ptr gw.gzBid 0] ∧ GzWriteStepPre prog gEnv m0 os0 m os gw ∧
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz ∧ sz > 0

def GzVacatePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = 1) ∧
    GzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    (∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz > 0 →
      gw'.in? = gw.in?) ∧
    (r.toInt = 0 →
      ∀ sz', readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz' → sz' > 0 →
      ∃ nextIn' availIn',
        readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        ((nextIn' = .null ∧ availIn' = 0) ∨
         (∃ o' ib', gw'.in? = some ib' ∧
            nextIn' = .ptr ib' (Int64.ofNat o') ∧ o' + availIn' ≤ sz'))) ∧
    (r.toInt = 1 →
      ∃ err' sz' ib' availIn',
        readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0 ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz' ∧
        gw'.in? = some ib' ∧
        readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib' 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' ∧
        sz' < availIn')

def FrozenGzVacatePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzVacatePost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ gw gw', args = [.ptr gw.gzBid 0] ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw'

def GzVprintfPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ file fmtPtr, args = [file, fmtPtr, .vaList true] ∧
    (file = .null ∨
      (∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧
        LibGlobalsOk prog gEnv m0 os0 m os ∧ GzStateInv prog.tags gEnv m gw ∧
        HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧
        OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) ∧
        SafeFmtString m fmtPtr ∧
        DisjointFrom fmtPtr (fun b =>
          b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)))

def GzVprintfPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ file fmtPtr r, args = [file, fmtPtr, .vaList true] ∧ ret = .int .i32 r ∧
    StackPostPreserved m m' (fun _ => False) ∧ os'.readBudget = os.readBudget ∧
    ((file = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m' ∧ os' = os) ∨
     (∃ gw gw' : GzWitness, file = .ptr gw.gzBid 0 ∧
        LibGlobalsOk prog gEnv m0 os0 m' os' ∧ os'.errnoBlk = os.errnoBlk ∧
        gw'.gzBid = gw.gzBid ∧ gw'.pathBid = gw.pathBid ∧
        GzStateInv prog.tags gEnv m' gw' ∧ HeapBlocksFreshFromLib m0 os0 gw'.ownedList ∧
        (∀ b ∈ gw'.ownedList, b ∉ gw.ownedList → (m.blocks b).isNone = true) ∧
        OsStrerrorValid m0 m' os' (fun b => b ∈ gw'.ownedList) ∧
        (∀ b, os'.strerrorBlk = some b → os.strerrorBlk = some b ∨ (m.blocks b).isNone = true) ∧
        FramePreserved m m' (fun b =>
          b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ b = os.errnoBlk ∨
          os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        NoHeapLeak m m' (fun b => b ∈ gw'.ownedList)))

def FrozenGzVprintfPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzVprintfPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ file mr mb alloced freed, args.head? = some file ∧
    OSLocalEffect m m' os os' mr mb alloced freed ∧ os'.readBudget = os.readBudget ∧
    (file = .null → mr = [] ∧ (∀ b, ¬ mb b) ∧ (∀ b, ¬ alloced b) ∧ (∀ b, ¬ freed b)) ∧
    (∀ gw : GzWitness, file = .ptr gw.gzBid 0 → GzStateInv prog.tags gEnv m gw →
      ∃ gw' : GzWitness, GzStateInv prog.tags gEnv m' gw' ∧
        (∀ b, (TouchesBlock mr b ∨ mb b ∨ freed b) → b ∈ gw.ownedList ∨ b ∈ gw'.ownedList) ∧
        (∀ b, alloced b → b ∈ gw'.ownedList ∧ (m.blocks b).isNone = true))

/-- Frozen `Type`-valued interface for `Zlib.Gzwrite` (M2D). -/
structure FrozenGzwriteSpecs (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (userWrite : BlockSet) (userExt : ExtHandler) : Type where
  gzwrite_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzwrite_contract
  gzfwrite_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzfwrite_contract
  gzputc_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzputc_contract
  gzputs_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzputs_contract
  gzprintf_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzprintf_contract
  gzflush_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzflush_contract
  gzsetparams_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzsetparams_contract
  gzclose_w_safe :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Gzwrite.gzclose_w_contract
  gzclose_w : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gzclose_w
    (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0)
  gz_init : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gz_init
    (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0)
  gz_comp : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gz_comp
    (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0)
  gz_zero : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gz_zero
    (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0)
  gz_write : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gz_write
    (GzWritePre prog gEnv m0 os0) (FrozenGzWritePost prog gEnv m0 os0)
  gz_vacate : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gz_vacate
    (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0)
  gzvprintf : FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
    Zlib.Gzwrite.gzwriteTU_fn_gzvprintf
    (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0)

/-- Project `FrozenGzwriteSpecs` into `Invariant.GzwriteSpecs` for Stage 3. -/
theorem FrozenGzwriteSpecs.toInvariant {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (s : FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt) :
    GzwriteSpecs prog gEnv m0 os0 userWrite userExt where
  gzwrite_safe := s.gzwrite_safe
  gzfwrite_safe := s.gzfwrite_safe
  gzputc_safe := s.gzputc_safe
  gzputs_safe := s.gzputs_safe
  gzprintf_safe := s.gzprintf_safe
  gzflush_safe := s.gzflush_safe
  gzsetparams_safe := s.gzsetparams_safe
  gzclose_w_safe := s.gzclose_w_safe
  gzclose_w_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzCloseWPre prog gEnv m0 os0)
      (Post1 := FrozenGzCloseWPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gzclose_w.toCallWPTermSpec h.prog_fns_gzclose_w rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
    simp only [Zlib.Gzwrite.gzwriteTU_fn_gzclose_w, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  gz_init_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzInitPre prog gEnv m0 os0)
      (Post1 := FrozenGzInitPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_init.toCallWPTermSpec h.prog_fns_gz_init rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨gw, rfl, _⟩
    simp only [Zlib.Gzwrite.gzwriteTU_fn_gz_init, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_comp_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzCompPre prog gEnv m0 os0)
      (Post1 := FrozenGzCompPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_comp.toCallWPTermSpec h.prog_fns_gz_comp rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨gw, flush, rfl, _⟩
    simp only [Zlib.Gzwrite.gzwriteTU_fn_gz_comp, List.zip, List.zipWith,
      List.mem_cons, List.not_mem_nil, or_false] at hpv
    rcases hpv with rfl | rfl
    · exact Or.inr ⟨gw.gzBid, 0, rfl⟩
    · exact ⟨flush, rfl⟩
  gz_zero_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzZeroPre prog gEnv m0 os0)
      (Post1 := FrozenGzZeroPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_zero.toCallWPTermSpec h.prog_fns_gz_zero rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨gw, rfl, _⟩
    simp only [Zlib.Gzwrite.gzwriteTU_fn_gz_zero, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gz_write_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzWritePre prog gEnv m0 os0)
      (Post1 := FrozenGzWritePost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_write.toCallWPTermSpec_of_norm h.prog_fns_gz_write rfl ?_ ?_ ?_
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨gw, bufPtr, len, rfl, _⟩
      simp only [Zlib.Gzwrite.gzwriteTU_fn_gz_write, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨gw.gzBid, 0, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨len, rfl⟩
    · intro m os args hpre
      rcases hpre with ⟨gw, bufPtr, len, rfl, hstep, hbuf, hdisj⟩
      dsimp only [Zlib.Gzwrite.gzwriteTU_fn_gz_write, List.zipWith, normZeroPtrArg, CTy.unqual]
      refine ⟨gw, _, len, rfl, hstep, ?_, ?_⟩
      · rcases hbuf with h0 | hrd
        · exact Or.inl h0
        · rcases hrd with ⟨bb, bo, bblk, hbp, hrest⟩
          subst hbp
          exact Or.inr ⟨bb, bo, bblk, rfl, hrest⟩
      · cases bufPtr with
        | ptr _ _ => exact hdisj
        | null | «void» | undef | fnPtr _ | vaList _ =>
          simp [DisjointFrom, PtrBlock]
        | «int» _ bv =>
          by_cases hbz : bv.toNat = 0 <;> simp [hbz, DisjointFrom, PtrBlock]
    · intro m os args ret m' os' hpre ⟨⟨gw, _, len, r, gw', hargs, hret, hle, hpost⟩,
        gw1, _, len1, gw1', hargs1, hf1⟩
      rcases hpre with ⟨gw0, bufPtr0, len0, rfl, _⟩
      dsimp only [Zlib.Gzwrite.gzwriteTU_fn_gz_write, List.zipWith, normZeroPtrArg, CTy.unqual] at hargs hargs1
      injection hargs with h1 h2; injection h2 with _ h4
      cases h4
      exact ⟨⟨gw, bufPtr0, len, r, gw', by rw [h1], hret, hle, hpost⟩,
        gw1, bufPtr0, len1, gw1',
        by injection hargs1 with ha1 ha2; injection ha2 with _ ha4; cases ha4; rw [ha1], hf1⟩
  gz_vacate_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzVacatePre prog gEnv m0 os0)
      (Post1 := FrozenGzVacatePost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gz_vacate.toCallWPTermSpec h.prog_fns_gz_vacate rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨gw, _, rfl, _⟩
    simp only [Zlib.Gzwrite.gzwriteTU_fn_gz_vacate, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv; exact Or.inr ⟨gw.gzBid, 0, rfl⟩
  gzvprintf_spec := by
    refine CallWPTermSpec.mono (Pre1 := GzVprintfPre prog gEnv m0 os0)
      (Post1 := FrozenGzVprintfPost prog gEnv m0 os0)
      (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
    refine s.gzvprintf.toCallWPTermSpec_of_norm h.prog_fns_gzvprintf rfl ?_ ?_ ?_
    · intro m os args hpre _ pv hpv
      rcases hpre with ⟨file, fmtPtr, rfl, hf⟩
      simp only [Zlib.Gzwrite.gzwriteTU_fn_gzvprintf, List.zip, List.zipWith,
        List.mem_cons, List.not_mem_nil, or_false] at hpv
      rcases hpv with rfl | rfl | rfl
      · rcases hf with rfl | ⟨gw, rfl, _⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨gw.gzBid, 0, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · intro m os args hpre
      rcases hpre with ⟨file, fmtPtr, rfl, hf⟩
      dsimp only [Zlib.Gzwrite.gzwriteTU_fn_gzvprintf, List.zipWith, normZeroPtrArg, CTy.unqual]
      have hfile : normZeroPtrArg { name := "file", ty := CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr } file = file := by
        rcases hf with rfl | ⟨gw, rfl, _⟩ <;> rfl
      dsimp only [normZeroPtrArg, CTy.unqual] at hfile
      rw [hfile]
      refine ⟨file, _, rfl, ?_⟩
      rcases hf with rfl | ⟨gw, rfl, h1, h2, h3, h4, hsfmt, hdisj⟩
      · exact Or.inl rfl
      · rcases hsfmt with ⟨fb, fo, hfp, hok⟩
        subst hfp
        exact Or.inr ⟨gw, rfl, h1, h2, h3, h4, ⟨fb, fo, rfl, hok⟩, hdisj⟩
    · intro m os args ret m' os' hpre ⟨⟨file, _, r, hargs, hr, hsp, hbud, hbr⟩,
        file1, mr1, mb1, a1, f1, hargs1, heff1, hbud1, hnull1, hnz1⟩
      rcases hpre with ⟨file0, fmtPtr0, rfl, hf0⟩
      dsimp only [Zlib.Gzwrite.gzwriteTU_fn_gzvprintf, List.zipWith, normZeroPtrArg, CTy.unqual] at hargs hargs1
      have hfile0 : normZeroPtrArg { name := "file", ty := CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr } file0 = file0 := by
        rcases hf0 with rfl | ⟨gw, rfl, _⟩ <;> rfl
      dsimp only [normZeroPtrArg, CTy.unqual] at hfile0
      rw [hfile0] at hargs hargs1
      injection hargs with h1 h2; injection h2 with _ h4
      exact ⟨⟨file, fmtPtr0, r, by subst h1; rfl, hr, hsp, hbud, hbr⟩,
        file1, mr1, mb1, a1, f1,
        by injection hargs1 with ha1; subst ha1; rfl, heff1, hbud1, hnull1, hnz1⟩

end Zlib.Proof
