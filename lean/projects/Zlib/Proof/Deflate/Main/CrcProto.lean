import Zlib.Proof.Deflate.WinReadHelpers

/-!
# `crc32_z` through its prototype (`Zlib.Proof.DeflateMainCrcProto`)

Z6: `deflate()` calls `crc32_z` through the prototype `crc32_z(uLong, const Bytef *, z_size_t)`; the contract in
`deflateMainSpecs` must carry the prototype's parameter types (as `crc32ProtoCallSpec` does for `crc32`).
`dmCrc32zProtoCallSpec` is `crc32_z_vcTermSpec` with those parameter types (adapted from `crc32ProtoCallSpec`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def dmCrc32zProtoParamTys : List CTy :=
  [.typedef "uLong" (.int .u64),
   .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
   .typedef "z_size_t" (.int .u64)]

private theorem dm_coerceCallArgs_crc32zProto (m : Mem) (argVals : List (Val × CTy)) :
    Sem.coerceCallArgs m dmCrc32zProtoParamTys false argVals =
      Sem.coerceCallArgs m (Zlib.Crc32.crc32TU_fn_crc32_z.params.map (·.ty)) false argVals := by
  rcases argVals with _ | ⟨⟨v0, _⟩, _ | ⟨⟨v1, _⟩, _ | ⟨⟨v2, _⟩, _ | _⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases v1 <;> rfl
  · rfl

private theorem dm_crc32zProto_sound {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn "crc32_z" fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr Zlib.Crc32.crc32TU_fn_crc32_z.retTy ptys false →
      ptys.map Sem.dispatchParameter = dmCrc32zProtoParamTys.map Sem.dispatchParameter →
      Sem.coerceCallArgs m dmCrc32zProtoParamTys false argVals = some args →
      (crc32_z_vcTermSpec (ext := ext) hlib).pre m os args →
      (∀ rv m' os', (crc32_z_vcTermSpec (ext := ext) hlib).post m os args rv m' os' →
        WPTerm prog zlibPointerConfig ext Q
          (.running (.expr (.ret (.rval rv Zlib.Crc32.crc32TU_fn_crc32_z.retTy) fs) ctx []) env blks m' os' k)) →
      WPTerm prog zlibPointerConfig ext Q s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q hd shape params hco hpre hcont
  have hsig : internalCallCompatible fnTy Zlib.Crc32.crc32TU_fn_crc32_z = true :=
    internalCallCompatible_of_callTypes shape params rfl
  have hco0 := (dm_coerceCallArgs_crc32zProto m argVals).symm.trans hco
  have hsimp : ∀ p ∈ Zlib.Crc32.crc32TU_fn_crc32_z.params, IsSimpleParamTy p.ty := fun p hp => by
    simp only [Zlib.Crc32.crc32TU_fn_crc32_z, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual]
  exact (crc32_z_spec ext hlib).to_callWPTermSpec.call hd (prog_fns_crc32_z hlib) rfl rfl hco0 hpre hsimp hcont

private theorem dm_crc32zProto_sound_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    ∀ {s : RunState} {fnTy : CTy} {ptys : List CTy} {argVals : List (Val × CTy)} {args : List Val}
      {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
      {m : Mem} {os : OSState} {k : Cont} {Q : Val → Mem → OSState → Prop} {R : RunState → Prop},
      Sem.stepDet prog zlibPointerConfig s = some (.callFn "crc32_z" fnTy argVals fs ctx env blks m os k) →
      fnTy.unqual = .fnPtr Zlib.Crc32.crc32TU_fn_crc32_z.retTy ptys false →
      ptys.map Sem.dispatchParameter = dmCrc32zProtoParamTys.map Sem.dispatchParameter →
      Sem.coerceCallArgs m dmCrc32zProtoParamTys false argVals = some args →
      (crc32_z_vcTermSpec (ext := ext) hlib).pre m os args →
      (∀ rv m' os', (crc32_z_vcTermSpec (ext := ext) hlib).post m os args rv m' os' →
        SafeUntil prog zlibPointerConfig ext Q R
          (.running (.expr (.ret (.rval rv Zlib.Crc32.crc32TU_fn_crc32_z.retTy) fs) ctx []) env blks m' os' k)) →
      SafeUntil prog zlibPointerConfig ext Q R s := by
  intro s fnTy ptys argVals args fs ctx env blks m os k Q R hd shape params hco hpre hcont
  have hsig : internalCallCompatible fnTy Zlib.Crc32.crc32TU_fn_crc32_z = true :=
    internalCallCompatible_of_callTypes shape params rfl
  let fn := Zlib.Crc32.crc32TU_fn_crc32_z
  have hfn : prog.fns fn.name = some fn := prog_fns_crc32_z hlib
  have hsc : ∀ p ∈ fn.params, isScalarPlaceTy p.ty = true := fun p hp =>
    isScalarPlaceTy_of_isSimpleParamTy (by
      simp only [fn, Zlib.Crc32.crc32TU_fn_crc32_z, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
  have hco0 := (dm_coerceCallArgs_crc32zProto m argVals).symm.trans hco
  obtain ⟨hlen, hvt⟩ := coerceCallArgs_scalar hsc hco0
  simp only [fn, Zlib.Crc32.crc32TU_fn_crc32_z, Bool.false_eq_true, ↓reduceIte] at hlen
  have htake : List.take fn.params.length args = args := by
    dsimp only [fn, Zlib.Crc32.crc32TU_fn_crc32_z]
    exact List.take_of_length_le (by omega)
  have hr_init := Refines.init prog.tags (prog.fnStatics fn.name ++ prog.globalEnv) m os
  obtain ⟨cEnv0, cBlks0, cm0', hpush0⟩ := pushCallParams_exists_of_scalar prog.tags
    (prog.fnStatics fn.name ++ prog.globalEnv) []
    { regs := [], stack := [], mem := m, os := os }
    (prog.fnStatics fn.name ++ prog.globalEnv) [] m 0 hr_init rfl
    (fn.params.zip (args.take fn.params.length)) hvt
  refine SafeUntil.of_call_internal hd hfn hsig hco0 ⟨cEnv0, cBlks0, cm0', hpush0⟩
    fun baseAddr callEnv callBlks m1 hpush => ?_
  rw [htake] at hpush
  have ht_bot : WPTerm prog zlibPointerConfig ext
      (fun ret m' os' => (crc32_z_vcTermSpec (ext := ext) hlib).post m os args ret m' os')
      (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame [] [] fn.retTy fn.body [] .returnVal (.stop fn.retTy))) := by
    refine (crc32_z_spec ext hlib).to_callWPTermSpec args [] [] m m1 os baseAddr callEnv callBlks
      [] .returnVal (.stop fn.retTy) _ hpre hlen hpush ?_
    rintro ret m' os' ⟨hos, hro, bv, rfl⟩
    have hdet : Sem.stepDet prog zlibPointerConfig
        (.running (.expr (.ret (.rval (.int .u64 bv) fn.retTy) []) .returnVal [])
          [] [] m' os' (.stop fn.retTy)) =
        some (.next (.returned (.int .u64 bv) m' os')) := by
      have h64 : BitVec.ofInt 64 (bv.toNat : Int) = bv := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq bv
      unfold Sem.stepDet
      simp only [fn, Zlib.Crc32.crc32TU_fn_crc32_z, Sem.Cont.topRetTy, Sem.unwindReturn, Sem.castVal,
        CTy.isVoid, CTy.unqual, CTy.intKind?, Sem.ofIntCast, IntKind.signed, IntKind.bits,
        Bool.false_eq_true, ↓reduceIte, Option.map, h64, freeStack_nil]
    exact WPTerm.of_det hdet (.returned ⟨hos, hro, bv, rfl⟩)
  exact wpTerm_runStateLift_safeUntil (env := env) (blks := blks) (rt := fn.retTy)
    (fnBody := fn.body) (fs := fs) (ctx := ctx) (k := k)
    (by intro hv; simp [fn, Zlib.Crc32.crc32TU_fn_crc32_z, CTy.isVoid, CTy.unqual] at hv)
    rfl
    ht_bot (RunStateLift.inside ContLift.base) hcont

def dmCrc32zProtoCallSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ext : ExtHandler} (hlib : InitLibzProps prog gEnv m0 os0) :
    CallSpec prog zlibPointerConfig ext :=
  let base := crc32_z_vcTermSpec (ext := ext) hlib
  { sym := "crc32_z"
    paramTys := dmCrc32zProtoParamTys
    retTy := Zlib.Crc32.crc32TU_fn_crc32_z.retTy
    variadic := false
    pre := base.pre
    post := base.post
    pre_mono := base.pre_mono
    post_stack := base.post_stack
    post_drop := base.post_drop
    sound := dm_crc32zProto_sound hlib
    sound_safe := dm_crc32zProto_sound_safe hlib }

end Zlib.Proof
