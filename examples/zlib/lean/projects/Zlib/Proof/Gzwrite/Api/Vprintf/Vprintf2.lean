import Zlib.Proof.Gzwrite.Api.Vprintf.Basic
import Zlib.Proof.Gzwrite.Api.Rest
import Zlib.Proof.Gzwrite.Api.ErrOk

/-! # `gzvprintf` against a corrected spec (`Zlib.Proof.GzwriteApiVprintf2`)

`GzwaVprintfPreC` / `GzwaVprintfPostC`: the frozen `GzVprintfPre` / `FrozenGzVprintfPost` with the handle's rest
point at entry and its re-establishment at exit (W22).  `gzwa_vprintfPost_of_step` builds the corrected post from a
coherent write step; `gzwa_vprintf_vcC` is the `vcFn` from the entry segments (`file == NULL`, `strm = …`, the
mode / error test, `gz_error(state, Z_OK, NULL)`) and the named continuation `GzwaVprintfTail2HypC`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Corrected `gzvprintf` pre: the frozen one plus the handle's rest point. -/
def GzwaVprintfPreC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  GzVprintfPre prog gEnv m0 os0 m os args ∧
  ∀ gz, args.head? = some (.ptr gz 0) → GzwaRest prog.tags m gz

/-- Corrected `gzvprintf` post: the frozen one, the rest implication, an `int` result and either no effect or one
coherent write step of the handle (the shape of `GzwaPost`). -/
def GzwaVprintfPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzVprintfPost prog gEnv m0 os0 m os args ret m' os' ∧
  (∀ gz, args.head? = some (.ptr gz 0) → GzwaRest prog.tags m gz → GzwaRest prog.tags m' gz) ∧
  (∃ r : BitVec 32, ret = .int .i32 r) ∧
  ((OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      os'.strerrorBlk = os.strerrorBlk) ∨
   ∃ gb, args[0]? = some (.ptr gb 0) ∧
     ∀ gw : GzWitness, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw →
       ∃ gw', FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
         (GzwaRest prog.tags m gb → GzwaRest prog.tags m' gb))

/-- The corrected post from a coherent write step of the handle. -/
theorem gzwa_vprintfPost_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {fmtPtr : Val} {r : BitVec 32}
    (hinv : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw')
    (hR : GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m' gw.gzBid) :
    GzwaVprintfPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, fmtPtr, .vaList true] (.int .i32 r) m' os' := by
  have F0 := F
  obtain ⟨⟨hlib', herr, hbud, hbid, hpath, hinv', _, hfr', hnew, hstrv', hstrc, hfp, hspp, hnhl, hms'⟩,
    mr, mb, heff, hmod⟩ := F
  refine ⟨⟨⟨_, fmtPtr, r, rfl, rfl, hspp, hbud, Or.inr ⟨gw, gw', rfl, hlib', herr, hbid, hpath, hinv', hfr', hnew,
    hstrv', hms', hstrc, hfp, hnhl⟩⟩, _, mr, mb, _, _, rfl, heff, hbud, fun h => Val.noConfusion h,
    fun gw0 hf hi => ?_⟩, fun gz hgz hr => ?_, ⟨r, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb hi => ?_⟩⟩
  · simp only [Val.ptr.injEq, and_true] at hf
    cases gzWitness_eq_of_inv hf.symm hi hinv
    exact ⟨gw', hinv', fun b hb => by
      rcases hb with hb | hb | ⟨hb, _⟩
      · exact hmod b (Or.inl hb)
      · exact hmod b (Or.inr hb)
      · exact Or.inl hb, fun b ⟨h1, h2⟩ => ⟨h1, hnew b h1 h2⟩⟩
  · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hgz
    subst hgz; exact hR hr
  · cases gzWitness_eq_of_inv hb hi hinv
    exact ⟨gw', F0, hR⟩

/-- The corrected post of an effect-free return on a live handle (any mode). -/
theorem gzwa_vprintfPost_noop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr : Val} {r : BitVec 32}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv : GzStateInv prog.tags gEnv m gw)
    (hfr : HeapBlocksFreshFromLib m0 os0 gw.ownedList) (hstrv : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList))
    (hms : GzStrmMsgSafe prog.tags m os gw.gzBid) :
    GzwaVprintfPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0, fmtPtr, .vaList true] (.int .i32 r) m os := by
  refine ⟨⟨⟨_, fmtPtr, r, rfl, rfl, StackPostPreserved.refl m _, rfl, Or.inr ⟨gw, gw, rfl, hlib, rfl, rfl, rfl,
    hinv, hfr, fun b h1 h2 => absurd h1 h2, hstrv, hms, fun b hb => Or.inl hb,
    ⟨fun _ _ _ => rfl, fun b blk h1 h2 _ => by rw [h1] at h2; cases h2⟩,
    fun b blk hb _ => Or.inl (by simp [hb])⟩⟩, _, [], fun _ => False, fun _ => False, fun _ => False, rfl,
    OSLocalEffect.refl m os, rfl, fun h => Val.noConfusion h, fun gw0 _ hi => ⟨gw0, hi, fun b hb => ?_,
    fun _ h => h.elim⟩⟩, fun _ _ hr => hr, ⟨r, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  rcases hb with ht | h | h
  · exact absurd ht (touchesBlock_nil b)
  · exact h.elim
  · exact h.elim

abbrev gzwaVprintfRegs3 (gz : BlockId) (fmtPtr : Val) : RegEnv :=
  gzwaVprintfRegs gz fmtPtr

/-- Named continuation: `gzvprintf` after `gz_error(state, Z_OK, NULL);`. -/
def GzwaVprintfTail2HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m3 : Mem),
    GzStateInv prog.tags gEnv m gw → SafeFmtString m fmtPtr →
    DisjointFrom fmtPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    LibGlobalsOk prog gEnv m0 os0 m3 os →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    (GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m3 gw.gzBid) → GzwaRest prog.tags m gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegs gw.gzBid fmtPtr, stack := [], mem := m3, os := os } (gzwaVprintfTail.drop 2)

theorem gzwa_vprintf_vcC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (hlu_e : specs.toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT : GzwaVprintfTail2HypC prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzvprintf (annotateCStmt {} gzwriteTU_fn_gzvprintf.body)
      (GzwaVprintfPreC prog gEnv m0 os0) (GzwaVprintfPostC prog gEnv m0 os0) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ ⟨hpre, hrestA⟩
  obtain ⟨file, fmtPtr, rfl, hcase⟩ := hpre
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzvprintf" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzvprintf, List.nil_append]
  dsimp only [gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState,
    fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  gz_file_entry hfn_ne
  rcases hcase with rfl | ⟨gw, rfl, hlib, hgz_inv, hfresh, hstrv, hms, hfmt, hdj⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    refine ⟨⟨⟨.null, fmtPtr, _, rfl, rfl, StackPostPreserved.refl m _, rfl,
      Or.inl ⟨rfl, by decide, MemBlocksUnchanged.refl m, rfl⟩⟩,
      .null, [], fun _ => False, fun _ => False, fun _ => False, rfl, OSLocalEffect.refl m os, rfl,
      fun _ => ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩, fun gw hp => by cases hp⟩, fun gz hgz => ?_,
      ⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
    simp at hgz
  · have hrest : GzwaRest prog.tags m gw.gzBid := hrestA gw.gzBid rfl
    refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]
    rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
    dsimp only
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, ?_⟩
    rw [vcCast_ptr]
    have hpc : vcPureCast? gzwStrmTy
        (Val.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
        some (Val.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
    rw [hpc]
    dsimp only
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    rw [vcBindVal_ptr]
    intro off' hoff'
    subst hoff'
    simp only [string_beq_eq_decide, decide_true, ↓reduceIte, RegEnv.set]
    rw [vcStmtListGen_cons_mk]
    refine gzwa_modeTest h rfl hgz_inv ?_ (fun hmode _ => ?_)
    · unfold vcStmtGen
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]; rw [hfs]
      exact gzwa_vprintfPost_noop hlib hgz_inv hfresh hstrv hms
    · exact gzwa_errOk h userExt hlu_e rfl rfl hlib hgz_inv hfresh hstrv hmode
        (fun m3 hlib3 F he _ hR3 => HT m os gw fmtPtr _ m3 hgz_inv hfmt hdj hlib3 F he hR3 hrest rfl)

end Zlib.Proof.GzwriteApi
