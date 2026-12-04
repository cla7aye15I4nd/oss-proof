import Libpsl.Proof.InitBuiltin
import Libpsl.Safety
import SepLogic.Adequacy
import SepLogic.Global
import SepLogic.CStr
import SepLogic.AutoSmall

/-!
# Adequacy Bridge for `Libpsl` Public API Proofs (`Libpsl.Proof.Psl.SepBridge`)

Reusable helpers connecting `SepLogic` (`BodyValid` / `TableValid`) and `SepLogic.Adequacy`
to `Libpsl.Spec.ApiCallSafeAt` for the linked `Libpsl.allFiles` program.
-/

namespace Libpsl.Proof.Psl

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic Libpsl.Spec

/-- Extract `FVal` from a live frame block and its `readVal` in any memory containing that block. -/
theorem fval_of_readVal {tags : TypeEnv} {F : PMem} {m : Mem} {b : BlockId} {blk : Block}
    {ty : CTy} {v : Val}
    (hF : F b = some blk) (hm : m.blocks b = some blk) (hrd : readVal tags m b 0 ty = some v) :
    FVal tags F b ty v := by
  refine ⟨blk, hF, fun m' hm' => ?_⟩
  have heq : readVal tags m b 0 ty = readVal tags m' b 0 ty := by
    unfold readVal Mem.readBytes
    rw [hm, hm']
  rw [← heq]
  exact hrd

private theorem strlenAt_go_strBlk {blk : Block} {base : Nat} :
    ∀ {pos n : Nat}, Mem.strlenAt.go blk base pos = some n →
      base ≤ pos →
      pos ≤ base + n ∧ base + n < blk.size ∧
      blk.bytes (base + n) = .byte 0 ∧
      (∀ i, pos - base ≤ i → i < n → ∃ x : UInt8, blk.bytes (base + i) = .byte x ∧ x ≠ 0) := by
  intro pos n hgo hle
  unfold Mem.strlenAt.go at hgo
  split at hgo
  · next hlt =>
    cases hbyte : blk.bytes pos with
    | undef | ptrFrag _ _ _ | fnFrag _ _ => simp [hbyte] at hgo
    | byte u =>
      simp only [hbyte] at hgo
      by_cases hu : u = 0
      · subst hu
        simp only [Option.some.injEq] at hgo
        subst hgo
        refine ⟨by omega, by omega, ?_, fun i hi1 hi2 => by omega⟩
        simpa [show base + (pos - base) = pos by omega] using hbyte
      · have hgo' : Mem.strlenAt.go blk base (pos + 1) = some n := by
          simpa [hu] using hgo
        obtain ⟨hpos1, hsz, hz, hnz⟩ := strlenAt_go_strBlk hgo' (by omega)
        refine ⟨by omega, hsz, hz, ?_⟩
        intro i hi1 hi2
        by_cases heq : i = pos - base
        · subst heq
          exact ⟨u, by simpa [show base + (pos - base) = pos by omega] using hbyte, hu⟩
        · exact hnz i (by omega) hi2
  · simp at hgo
termination_by pos => blk.size - pos
decreasing_by omega

/-- Convert `Mem.strlenAt` into `C99.Logic.StrBlk` + non-negative offset. -/
theorem strBlk_of_strlenAt {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {n : Nat}
    (hb : m.blocks b = some blk) (hs : m.strlenAt b off = some n) :
    0 ≤ off.toInt ∧ StrBlk blk off.toInt.toNat n := by
  unfold Mem.strlenAt at hs
  simp only [hb, bind, Option.bind] at hs
  by_cases hcond : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat ≤ blk.size)) = true
  · simp only [hcond, guard_true] at hs
    have h0 : 0 ≤ off.toInt := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
    obtain ⟨_, hsz, hz, hnz⟩ := strlenAt_go_strBlk hs (Nat.le_refl _)
    refine ⟨h0, hsz, ?_, hz⟩
    intro i hi
    exact hnz i (by omega) hi
  · have hfalse : (decide (0 ≤ off.toInt) && decide (off.toInt.toNat ≤ blk.size)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hfalse, guard, Bool.false_eq_true, ↓reduceIte] at hs
    have hfail : (failure : Option Unit) = none := rfl
    rw [hfail] at hs
    simp at hs

theorem int64_ofInt_toInt_self (off : Int64) : Int64.ofInt off.toInt = off :=
  Int64.ofInt_toInt off

/-- Convert `C99.Spec.CString` into `C99.Logic.FStr` when the string's block lies in `F`. -/
theorem fstr_of_cString {m : Mem} {F : PMem} {b : BlockId} {blk : Block} {off : Int64} {origin : Option PtrOrigin}
    (hb : m.blocks b = some blk) (hF : F b = some blk)
    (hcs : C99.Spec.CString m (.ptr b off origin)) :
    ∃ n, FStr F b off.toInt n ∧ Int64.ofInt off.toInt = off := by
  obtain ⟨b', off', n, _, hptr, hlen, _⟩ := hcs
  cases hptr
  obtain ⟨h0, hsb⟩ := strBlk_of_strlenAt hb hlen
  exact ⟨n, ⟨h0, blk, hF, hsb⟩, int64_ofInt_toInt_self off⟩

/-- Convert a zero-offset `C99.Spec.CString` into `C99.Logic.CStr` (no prefix bytes to prove). -/
theorem cstr_of_cString_zero {tags : TypeEnv} {m : Mem} {F : PMem} {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hF : F b = some blk)
    (hcs : C99.Spec.CString m (.ptr b 0)) :
    ∃ n, CStr tags F b (.int .i8) 0 n := by
  obtain ⟨n, ⟨h0, blk', hF', hsb⟩, _⟩ := fstr_of_cString hb hF hcs
  have hblkEq : blk' = blk := Option.some.inj (hF'.symm.trans hF)
  subst blk'
  have hsb0 : StrBlk blk (0 : Int).toNat n := by simpa using hsb
  exact ⟨n, CStr.of_block hF ⟨rfl, rfl⟩ (by omega) hsb0 (fun i hi => by simp at hi)⟩

/-- Convert `FStr` back into `C99.Spec.CString` whenever the frame holds in `m`. -/
theorem cString_of_fstr {m : Mem} {h F : PMem} {b : BlockId} {o : Int} {n : Nat}
    (hH : Holds m h F) (hf : FStr F b o n) (origin : Option PtrOrigin := none)
    (hbound : PtrOrigin.covers origin o (n + 1) = true := by rfl) :
    C99.Spec.CString m (.ptr b (Int64.ofInt o) origin) := by
  obtain ⟨h0, blk, hF, hsb⟩ := hf
  have hsize := hsb.1
  have hlim := blk.sizeLt
  unfold ptrDiffLimit at hlim
  have hoff := C99.Proof.int64_ofInt_toInt (x := o) (by omega) (by omega)
  exact ⟨b, Int64.ofInt o, n, origin, rfl, strlenAt_of_block (hH.2 b blk (.inr hF)) h0 hsb,
    by simpa only [hoff] using hbound⟩

/-- Single pure `BodyValid` proof (polymorphic over `ext`) lifts directly to `ApiCallSafeAt`. -/
theorem apiCallSafe_of_pure_body
    {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {view : Libpsl.Contract.ApiView}
    {c : FnContract Libpsl.Contract.ApiView} {fn : FnDef} {S : FnSpec} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (hname : c.fnName = fn.name)
    (hfn : prog.fns fn.name = some fn)
    (hproto : prog.fnProtos fn.name = some (S.retTy, S.paramTys, S.variadic))
    (hok : FnDefOK fn S)
    (hnonva : S.variadic = false)
    (hptys : c.paramTys = S.paramTys)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (hbody : ∀ (ext' : ExtHandler) (n : Nat),
      BodyValid prog strictPointerConfig ext' G n fn.name fn S)
    (hprep : ∀ (os : OSState) (args : List Val), os.errnoBlk = view.errnoBlock →
      c.pre prog.tags (fun _ => False) view m args → ArgsWellTyped c.paramTys args →
      ∃ (g : S.ghost) (h : PMem),
        S.pre g args h ∧
        (∀ b blk, h b = some blk → m.blocks b = some blk ∧
          c.modSet prog.tags (fun _ => False) view m args b) ∧
        S.ro g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ∧
        (∀ b blk, G b = some blk → m.blocks b = some blk ∧
          ¬ c.modSet prog.tags (fun _ => False) view m args b) ∧
        (∀ rv h' m', S.post g args rv h' →
          S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) ∧
        (∀ ret m', RetPost S g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ret m' →
          c.post prog.tags (fun _ => False) view m args ret m' view)) :
    ApiCallSafeAt prog gEnv ext view m c := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let Γ : SpecTable := SpecTable.ofList [(fn.name, S)]
  have hΓ : ∀ (ext' : ExtHandler) (n : Nat), TableValid prog strictPointerConfig ext' G Γ n :=
    fun ext' => table_valid_ofList [(fn.name, S)]
      ⟨.body fn hfn hok (fun n _ => hbody ext' n), trivial⟩
  intro os args s0 herrno hpre htyped hcs
  have hcs' : callState prog gEnv m os fn.name args = some s0 := by simpa [hname] using hcs
  have htyped' : ArgsWellTyped S.paramTys args := by simpa [hptys] using htyped
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]
    exact coerceCallArgs_of_valHasCTy m htyped'.1 hparamKind htyped'.2
  obtain ⟨g, h, hSpre, hdom, hro, hG, hret, hpost⟩ := hprep os args herrno hpre htyped
  obtain ⟨hsafe, hres⟩ := tableValid_callState_pure_adequacy
    (cfg := strictPointerConfig) (ext := ext) (G := G) (Γ := Γ) (f := fn.name) (S := S)
    defs hundef hΓ (by simp [Γ, SpecTable.ofList]) hproto hcs' hco hSpre hdom hro hG hret
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos, hretPost, hframe⟩ := hres ret m' os' hstar
  exact ⟨hos ▸ herrno, hpost ret m' hretPost, hframe⟩

/-- Restricted-external `TableValid` proof lifts directly to `ApiCallSafeAt`. -/
theorem apiCallSafe_of_restrict_table
    {gb sb lb : Nat → UInt64} {eb : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    {ext : ExtHandler} {view : Libpsl.Contract.ApiView}
    {c : FnContract Libpsl.Contract.ApiView} {Γ : SpecTable} {S : FnSpec} {G : PMem}
    (init : initProg Libpsl.allFiles gb sb lb eb = some (prog, gEnv, m0, os0))
    (extSyms : List String)
    (hΓ : ∀ obs Q, obs ∉ extSyms →
      prog.fns obs = none →
      ∀ n, TableValid prog strictPointerConfig (withObserver (restrictExt ext extSyms) obs Q) G Γ n)
    (hf : Γ c.fnName = some S)
    (hproto : prog.fnProtos c.fnName = some (S.retTy, S.paramTys, S.variadic))
    (hnonva : S.variadic = false)
    (hptys : c.paramTys = S.paramTys)
    (hparamKind : ∀ ty ∈ S.paramTys, match ty.unqual with
      | .int _ | .enumTy _ _ | .ptr _ | .fnPtr _ _ _ | .vaList | .void => True
      | _ => False)
    (hOS_ext : ∀ sym ∈ extSyms, ∀ args' m1 o1 rv m2 o2,
      ext sym args' m1 o1 (.ok rv m2 o2) → o2.errnoBlk = o1.errnoBlk)
    (hprep : ∀ (os : OSState) (args : List Val), os.errnoBlk = view.errnoBlock →
      c.pre prog.tags (fun _ => False) view m args → ArgsWellTyped c.paramTys args →
      ExtNewBlocksOkOn ext extSyms (c.modSet prog.tags (fun _ => False) view m args) ∧
      ∃ (g : S.ghost) (h : PMem),
        S.pre g args h ∧
        (∀ b blk, h b = some blk → m.blocks b = some blk ∧
          c.modSet prog.tags (fun _ => False) view m args b) ∧
        S.ro g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ∧
        (∀ b blk, G b = some blk → m.blocks b = some blk ∧
          ¬ c.modSet prog.tags (fun _ => False) view m args b) ∧
        (∀ rv h' m', S.post g args rv h' →
          S.retTy.isVoid = true ∨ ∃ cv, castVal m' S.retTy rv = some cv) ∧
        (∀ ret m', RetPost S g args (frameOutside m (c.modSet prog.tags (fun _ => False) view m args)) ret m' →
          c.post prog.tags (fun _ => False) view m args ret m' view)) :
    ApiCallSafeAt prog gEnv ext view m c := by
  obtain ⟨defs, hundef⟩ := initProg_fin_fns init
  let reserved := defs ++ extSyms
  have hundefR : ∀ obs, obs ∉ reserved → prog.fns obs = none :=
    fun obs hnr => hundef obs (fun hm => hnr (List.mem_append_left _ hm))
  have hΓR : ∀ obs Q, obs ∉ reserved → ∀ n,
      TableValid prog strictPointerConfig (withObserver (restrictExt ext extSyms) obs Q) G Γ n :=
    fun obs Q hnr => hΓ obs Q (fun hm => hnr (List.mem_append_right _ hm)) (hundefR obs hnr)
  intro os args s0 herrno hpre htyped hcs
  have htyped' : ArgsWellTyped S.paramTys args := by simpa [hptys] using htyped
  have hco : coerceCallArgs m S.paramTys S.variadic (args.map (·, .void)) = some args := by
    rw [hnonva]
    exact coerceCallArgs_of_valHasCTy m htyped'.1 hparamKind htyped'.2
  obtain ⟨hNew, g, h, hSpre, hdom, hro, hG, hret, hpost⟩ := hprep os args herrno hpre htyped
  obtain ⟨hsafe, hres⟩ := tableValid_callState_adequacy_restrict
    (cfg := strictPointerConfig) (ext := ext) (G := G) (Γ := Γ) (f := c.fnName) (S := S)
    (R_os := fun o1 o2 => o2.errnoBlk = o1.errnoBlk)
    extSyms reserved hundefR hΓR hf hproto hcs hco hSpre hdom hro hG hret
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) hOS_ext hNew
  refine ⟨hsafe, fun ret m' os' hstar => ?_⟩
  obtain ⟨hos, hretPost, hframe⟩ := hres ret m' os' hstar
  exact ⟨hos.trans herrno, hpost ret m' hretPost, hframe⟩

end Libpsl.Proof.Psl
