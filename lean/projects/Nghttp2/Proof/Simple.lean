import Nghttp2.Proof.Callbacks
import Nghttp2.Proof.LoopFreeTerm

/-!
# Verified Safety & Termination Proofs for `debug`, `priority_spec`, `ratelim`, `extpri` (`Nghttp2.Proof.Simple`)

Proves all 6 public APIs across 4 translation units on the real linked program
(`Nghttp2.Proof.linked`) using `SepLogic.PCM` + `LoopFreeTerm`:
- `lib/nghttp2_debug.c` (1): `nghttp2_set_debug_vprintf_callback`
- `lib/nghttp2_priority_spec.c` (2): `nghttp2_priority_spec_check_default`,
  `nghttp2_priority_spec_normalize_weight`
- `lib/nghttp2_ratelim.c` (2): `nghttp2_ratelim_update` (with static helper `nghttp2_min_uint64`),
  `nghttp2_ratelim_drain`
- `lib/nghttp2_extpri.c` (1): `nghttp2_extpri_to_uint8`
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Proof.Simple

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic VCGen.Call SepLogic.PCM
open Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.PCM Nghttp2.Proof.Callbacks Nghttp2.Proof.LoopFreeTerm
open Nghttp2.Lib.Debug Nghttp2.Lib.PrioritySpec Nghttp2.Lib.Ratelim Nghttp2.Lib.Extpri

/-! ## 0. Shared Scalar Read / Slice Bridges -/

theorem raw_pointsToRW_of_readVal_gen {tags : TypeEnv} {m : Mem} {b o : Nat} {blk : Block}
    {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk)
    (hb : m.blocks b = some blk) (hrw : blk.perm = .rw)
    (hlim : o + sizeofTy tags ty < ptrDiffLimit)
    (hrd : readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o (sizeofTy tags ty)) ⊢
      PointsToRW tags b o ty v := by
  obtain ⟨blk', bs, hb', _, hhi, hal, hrb, henc⟩ := readVal_to_raw hsk hrd
  rw [hb, Option.some.injEq] at hb'; subst hb'
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  have ho : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  rw [ho, Int.toNat_natCast] at hhi hal
  have hslice : blkSlice blk o (sizeofTy tags ty) = bs := by
    rw [← hlen]
    have h := (blkSlice_eq_of_readBytes hb hrb).symm
    rwa [ho, Int.toNat_natCast] at h
  rw [hslice]
  exact pointsToRW_of_raw_slice hrw hal hhi henc

theorem raw_pointsTo_of_readVal_gen {tags : TypeEnv} {m : Mem} {b o : Nat} {blk : Block}
    {q : Frac} {ty : CTy} {sk : ScalarKind} {v : Val}
    (hsk : scalarKind? ty = some sk)
    (hb : m.blocks b = some blk)
    (hlim : o + sizeofTy tags ty < ptrDiffLimit)
    (hrd : readVal tags m b (Int64.ofInt (o : Int)) ty = some v) :
    BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o q (blkSlice blk o (sizeofTy tags ty)) ⊢
      PointsTo tags b o q ty v := by
  obtain ⟨blk', bs, hb', _, hhi, hal, hrb, henc⟩ := readVal_to_raw hsk hrd
  rw [hb, Option.some.injEq] at hb'; subst hb'
  have hlen : bs.length = sizeofTy tags ty := (encodeTyped?_length tags henc).1
  have ho : (Int64.ofInt (o : Int)).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  rw [ho, Int.toNat_natCast] at hhi hal
  have hslice : blkSlice blk o (sizeofTy tags ty) = bs := by
    rw [← hlen]
    have h := (blkSlice_eq_of_readBytes hb hrb).symm
    rwa [ho, Int.toNat_natCast] at h
  rw [hslice]
  exact PointsTo_of_raw henc hal hhi

theorem readVal_int_tags_irrel (tags1 tags2 : TypeEnv) (m : Mem) (b : BlockId) (off : Int64)
    (ty : CTy) (k : IntKind) (hu : ty.unqual = .int k) :
    readVal tags1 m b off ty = readVal tags2 m b off ty := by
  unfold readVal; rw [hu]

theorem readVal_int_unqual (tags : TypeEnv) (m : Mem) (b : BlockId) (off : Int64)
    (ty : CTy) (k : IntKind) (hu : ty.unqual = .int k) :
    readVal tags m b off ty = readVal tags m b off (.int k) := by
  unfold readVal; rw [hu]; rfl

theorem framePreserved_false_of_writes_nil {m m' : Mem}
    (h : FramePreserved m m' (writes [])) : FramePreserved m m' (fun _ => False) :=
  ⟨fun b hb _ => h.1 b hb (by simp [writes]),
   fun b hb blk hblk _ => h.2 b hb blk hblk (by simp [writes])⟩

private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev u32Td : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev u64Td : CTy := .typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))

theorem valHasCTy_i32_ret (bv : BitVec 32) : ValHasCTy (.int .i32) (.int .i32 bv) :=
  ⟨bv, rfl⟩

theorem valHasCTy_u8_ret (bv : BitVec 8) : ValHasCTy u8Td (.int .u8 bv) :=
  ⟨bv, rfl⟩

private theorem bv64_ofInt_toNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _

private theorem bv32_ofInt_toNat (x : BitVec 32) : BitVec.ofInt 32 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact BitVec.setWidth_eq _

private theorem bv32_ofInt_toInt (x : BitVec 32) : BitVec.ofInt 32 x.toInt = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by have := x.le_toInt; omega) (by have := x.toInt_lt; omega)

/-! ## 1. `lib/nghttp2_debug.c`: `nghttp2_set_debug_vprintf_callback` -/

private abbrev debugCbTy : CTy :=
  .typedef "nghttp2_debug_vprintf_callback"
    (.fnPtr .void [.ptr (.const_ (.int .i8)), .vaList] false)

private def debugSetSpec : PCMFnSpec where
  paramTys := [debugCbTy]
  retTy := .void
  ghost := Val
  pre := fun g args => ⌜args = [g]⌝
  post := fun _ _ rv => ⌜rv = .void⌝

private theorem debug_set_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_set_debug_vprintf_callback"
      debugTU_fn_nghttp2_set_debug_vprintf_callback debugSetSpec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "debug_vprintf_callback", ty := debugCbTy }]
    .void
    debugTU_fn_nghttp2_set_debug_vprintf_callback.body
    debugSetSpec.pre debugSetSpec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, debugCbTy]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, debugSetSpec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1; subst a1
  have hlook : (("debug_vprintf_callback", b1, debugCbTy) ::
      (prog.fnStatics "nghttp2_set_debug_vprintf_callback" ++ prog.globalEnv)).lookup
      "debug_vprintf_callback" = some (b1, debugCbTy) := rfl
  have hread := PCMSt.read_stackSlot (ty := debugCbTy) (lty := debugCbTy) rfl hSt
  dsimp only [debugTU_fn_nghttp2_set_debug_vprintf_callback]
  refine WP.of_det rfl ?_ -- block [expr] -> expr
  refine WP.of_det rfl ?_ -- expr -> eval cast
  refine WP.of_det rfl ?_ -- cast -> eval var
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hread, debugCbTy, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure rfl ?_ -- castF void
  refine WP.of_det rfl ?_ -- discard
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det rfl ?_ -- blockEnd
  have hsFree : PCMSt m1 (StackSlot prog.tags b1 debugCbTy g ∗ ⌜Val.void = .void⌝) F :=
    hSt.conseq (psep_mono_right (ppure_intro rfl))
  have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
  refine WP.of_det rfl ?_
  exact hk .void (m1.freeStack [b1]) os hsPost trivial

theorem debug_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ debugTUContracts)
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
  simp only [debugTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only [nghttp2_set_debug_vprintf_callback_contract] at hlen hty hpre ⊢
  rcases args with _ | ⟨cb, _ | _⟩ <;> try cases hlen
  have hcbShape : cb = .null ∨ ∃ s, cb = .fnPtr s := by
    simpa [ValHasCTy, CTy.unqual, debugCbTy] using hty _ _ (List.Mem.head _)
  have hfn : linked.fns "nghttp2_set_debug_vprintf_callback" =
      some debugTU_fn_nghttp2_set_debug_vprintf_callback := rfl
  have hproto : linked.fnProtos "nghttp2_set_debug_vprintf_callback" =
      some (.void, [debugCbTy], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_set_debug_vprintf_callback"
      debugSetSpec :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => debug_set_body (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_set_debug_vprintf_callback" [cb] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_set_debug_vprintf_callback"
      (.fnPtr .void [debugCbTy] false) [(cb, .void)] [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs
    rcases hcbShape with rfl | ⟨_, rfl⟩ <;> rfl
  have hco : coerceCallArgs m [debugCbTy] false [(cb, .void)] = some [cb] := by
    have h1c : castVal m debugCbTy cb = some cb := by rcases hcbShape with rfl | ⟨_, rfl⟩ <;> rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, pure, Pure.pure]
  have hsEmpty : PCMSt m pemp (frameHalfPCM m (writes [])) := of_frameHalf_emp m (writes [])
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ rv = .void) := by
    intro n
    have hpreSt : PCMSt m (debugSetSpec.pre cb [cb]) (frameHalfPCM m (writes [])) :=
      hsEmpty.intro_pure_only rfl
    refine wp_of_callState_void hd (hvalid n) rfl hco hpreSt trivial rfl ?_
    intro rv m' os' hsPost _
    obtain ⟨rfl, hEmp⟩ := hsPost.elim_pure_only
    exact ⟨hEmp, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  exact ⟨fun h => absurd h (by decide), rfl, trivial, framePreserved_false_of_writes_nil hfr,
    globalsKept_of_framePreserved_empty kept hfr⟩

/-! ## 2. `lib/nghttp2_priority_spec.c` (2 APIs) -/

private abbrev priSpecFields : List (String × CTy) :=
  [("stream_id", i32Td), ("weight", i32Td), ("exclusive", u8Td)]

private abbrev priSpecTy : CTy :=
  .typedef "nghttp2_priority_spec" (.anonStruct priSpecFields)

private theorem priSpec_field_stream_id (tags : TypeEnv) :
    fieldLayout? tags priSpecTy "stream_id" = some (0, i32Td) := by
  change fieldLayout? tags (.anonStruct priSpecFields) "stream_id" = _
  rw [fieldLayout_anonStruct_eq_fast (fs := priSpecFields) rfl "stream_id"]; rfl

private theorem priSpec_field_weight (tags : TypeEnv) :
    fieldLayout? tags priSpecTy "weight" = some (4, i32Td) := by
  change fieldLayout? tags (.anonStruct priSpecFields) "weight" = _
  rw [fieldLayout_anonStruct_eq_fast (fs := priSpecFields) rfl "weight"]; rfl

private theorem priSpec_field_exclusive (tags : TypeEnv) :
    fieldLayout? tags priSpecTy "exclusive" = some (8, u8Td) := by
  change fieldLayout? tags (.anonStruct priSpecFields) "exclusive" = _
  rw [fieldLayout_anonStruct_eq_fast (fs := priSpecFields) rfl "exclusive"]; rfl

private theorem priSpec_const_field_stream_id (tags : TypeEnv) :
    fieldLayout? tags (.const_ priSpecTy) "stream_id" = some (0, i32Td) := by
  simpa [fieldLayout?, CTy.unqual] using priSpec_field_stream_id tags

private theorem priSpec_const_field_weight (tags : TypeEnv) :
    fieldLayout? tags (.const_ priSpecTy) "weight" = some (4, i32Td) := by
  simpa [fieldLayout?, CTy.unqual] using priSpec_field_weight tags

private theorem priSpec_const_field_exclusive (tags : TypeEnv) :
    fieldLayout? tags (.const_ priSpecTy) "exclusive" = some (8, u8Td) := by
  simpa [fieldLayout?, CTy.unqual] using priSpec_field_exclusive tags

/-! ### 2a. `nghttp2_priority_spec_check_default` -/

private def priCheckDefaultSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ priSpecTy)]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 8
  pre := fun g args =>
    let (b, o, sid, w, ex) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 12 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half i32Td (.int .i32 sid) ∗
    PointsTo tags b (o + 4) Frac.half i32Td (.int .i32 w) ∗
    PointsTo tags b (o + 8) Frac.half u8Td (.int .u8 ex)
  post := fun g _ rv =>
    let (b, o, sid, w, ex) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝ ∗
    PointsTo tags b o Frac.half i32Td (.int .i32 sid) ∗
    PointsTo tags b (o + 4) Frac.half i32Td (.int .i32 w) ∗
    PointsTo tags b (o + 8) Frac.half u8Td (.int .u8 ex)

private theorem pri_check_default_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_priority_spec_check_default"
      prioritySpecTU_fn_nghttp2_priority_spec_check_default (priCheckDefaultSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "pri_spec", ty := .ptr (.const_ priSpecTy) }]
    (.int .i32)
    prioritySpecTU_fn_nghttp2_priority_spec_check_default.body
    (priCheckDefaultSpec prog.tags).pre (priCheckDefaultSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, sid, w, ex⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, priCheckDefaultSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("pri_spec", b1, .ptr (.const_ priSpecTy)) ::
      (prog.fnStatics "nghttp2_priority_spec_check_default" ++ prog.globalEnv)).lookup "pri_spec" =
      some (b1, .ptr (.const_ priSpecTy)) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr (.const_ priSpecTy)) =
      some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ priSpecTy)) (lty := .ptr (.const_ priSpecTy)) rfl
      (hSt.conseq (by pcm_frame))
  have hreadSid : readVal prog.tags m1 b (Int64.ofInt (o : Int)) i32Td = some (.int .i32 sid) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have hreadW : readVal prog.tags m1 b (Int64.ofInt ((o + 4 : Nat) : Int)) i32Td = some (.int .i32 w) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have hreadEx : readVal prog.tags m1 b (Int64.ofInt ((o + 8 : Nat) : Int)) u8Td = some (.int .u8 ex) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have hflSid := priSpec_const_field_stream_id prog.tags
  have hflW := priSpec_const_field_weight prog.tags
  have hflEx := priSpec_const_field_exclusive prog.tags
  have hadd0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hadd4 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) = Int64.ofInt ((o + 4 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hadd8 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (8 : Nat)) = Int64.ofInt ((o + 8 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hlit0 : ofIntCast .i32 0 = .int .i32 0#32 := rfl
  have hlit16 : ofIntCast .i32 16 = .int .i32 16#32 := rfl
  have hret : ∀ (rv : BitVec 32), (rv = 0#32 ∨ rv = 1#32) →
      WP prog cfg ext n
        (.running (.expr (.ret (.rval (.int .i32 rv) (.int .i32)) []) .returnVal [])
          (("pri_spec", b1, .ptr (.const_ priSpecTy)) ::
            (prog.fnStatics "nghttp2_priority_spec_check_default" ++ prog.globalEnv))
          [] m1 os
          (.blockEnd
            (("pri_spec", b1, .ptr (.const_ priSpecTy)) ::
              (prog.fnStatics "nghttp2_priority_spec_check_default" ++ prog.globalEnv))
            [b1] (.callFrame env blks (.int .i32) prioritySpecTU_fn_nghttp2_priority_spec_check_default.body fs ctx k))) Φ := by
    intro rv hrv
    have hcastRet := castVal_int_self m1 (.int .i32) .i32 rfl rv
    refine WP.of_det (by
      change ((castVal m1 (.int .i32) (.int .i32 rv)).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m1]
    have hsFree : PCMSt m1 (StackSlot prog.tags b1 (.ptr (.const_ priSpecTy)) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 1#32⌝ ∗
          PointsTo prog.tags b o Frac.half i32Td (.int .i32 sid) ∗
          PointsTo prog.tags b (o + 4) Frac.half i32Td (.int .i32 w) ∗
          PointsTo prog.tags b (o + 8) Frac.half u8Td (.int .u8 ex))) F := by
      have hp : Val.int .i32 rv = .int .i32 0#32 ∨ Val.int .i32 rv = .int .i32 1#32 := by
        rcases hrv with rfl | rfl <;> simp
      refine (hSt.conseq (by pcm_cancel :
        (StackSlot prog.tags b1 (.ptr (.const_ priSpecTy)) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) ∗
          PointsTo prog.tags b o Frac.half i32Td (.int .i32 sid) ∗
          PointsTo prog.tags b (o + 4) Frac.half i32Td (.int .i32 w) ∗
          PointsTo prog.tags b (o + 8) Frac.half u8Td (.int .u8 ex) ⊢
        StackSlot prog.tags b1 (.ptr (.const_ priSpecTy)) (.ptr b (Int64.ofInt (o : Int))) ∗
          (PointsTo prog.tags b o Frac.half i32Td (.int .i32 sid) ∗
           PointsTo prog.tags b (o + 4) Frac.half i32Td (.int .i32 w) ∗
           PointsTo prog.tags b (o + 8) Frac.half u8Td (.int .u8 ex)))).conseq ?_
      exact psep_mono_right (psep_pure_intro_left hp (Entails.refl _))
    have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
    exact hk (.int .i32 rv) (m1.freeStack [b1]) os hsPost trivial
  dsimp only [prioritySpecTU_fn_nghttp2_priority_spec_check_default]
  refine WP.of_det rfl ?_ -- block
  refine WP.of_det rfl ?_ -- returnStmt
  refine WP.of_det rfl ?_ -- outer logAnd
  refine WP.of_det rfl ?_ -- inner logAnd
  refine WP.of_det rfl ?_ -- eq (stream_id == 0)
  refine WP.of_det rfl ?_ -- arrow stream_id
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags (.const_ priSpecTy) "stream_id").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflSid]; dsimp only [Option.bind]; rw [hadd0]
    simp only [readPlace, hreadSid, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF eq
  refine WP.of_det rfl ?_ -- lit 0
  have hcmp1 : applyBinary cfg prog.tags m1 .eq (.int .i32 sid) i32Td.decay (.int .i32 0#32) (.int .i32) =
      some (.int .i32 (if sid.toInt == (0#32 : BitVec 32).toInt then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if (BitVec.ofInt 32 sid.toInt).toInt == (BitVec.ofInt 32 (0#32 : BitVec 32).toInt).toInt then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv32_ofInt_toInt, bv32_ofInt_toInt]
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit0]; simp only [hcmp1, Option.map]; rfl) ?_
  by_cases hsid : sid.toInt == (0#32 : BitVec 32).toInt
  · simp only [hsid, ↓reduceIte]
    refine WP.of_det rfl ?_ -- inner logAndF true -> eval weight == 16
    refine WP.of_det rfl ?_ -- eq
    refine WP.of_det rfl ?_ -- arrow weight
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags (.const_ priSpecTy) "weight").bind fun (foff, fty) =>
        (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
          some (ExprState.ret r _, m1, [])) = _
      rw [hflW]; dsimp only [Option.bind]; rw [hadd4]
      simp only [readPlace, hreadW, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- binLhsF eq
    refine WP.of_det rfl ?_ -- lit 16
    have hcmp2 : applyBinary cfg prog.tags m1 .eq (.int .i32 w) i32Td.decay (.int .i32 16#32) (.int .i32) =
        some (.int .i32 (if w.toInt == (16#32 : BitVec 32).toInt then 1#32 else 0#32), .int .i32) := by
      change some (Val.int .i32 (if (BitVec.ofInt 32 w.toInt).toInt == (BitVec.ofInt 32 (16#32 : BitVec 32).toInt).toInt then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv32_ofInt_toInt, bv32_ofInt_toInt]
    refine WP.of_exprPure (by unfold stepExprPure; rw [hlit16]; simp only [hcmp2, Option.map]; rfl) ?_
    by_cases hw : w.toInt == (16#32 : BitVec 32).toInt
    · simp only [hw, ↓reduceIte]
      refine WP.of_det rfl ?_ -- inner logAndEndF -> 1
      refine WP.of_det rfl ?_ -- outer logAndF true -> eval exclusive == 0
      refine WP.of_det rfl ?_ -- eq
      refine WP.of_det rfl ?_ -- arrow exclusive
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        change ((fieldLayout? prog.tags (.const_ priSpecTy) "exclusive").bind fun (foff, fty) =>
          (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
            some (ExprState.ret r _, m1, [])) = _
        rw [hflEx]; dsimp only [Option.bind]; rw [hadd8]
        simp only [readPlace, hreadEx, u8Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_ -- binLhsF eq
      refine WP.of_det rfl ?_ -- lit 0
      have hcmp3 : applyBinary cfg prog.tags m1 .eq (.int .u8 ex) u8Td.decay (.int .i32 0#32) (.int .i32) =
          some (.int .i32 (if (ex.toNat : Int) == (0#32 : BitVec 32).toInt then 1#32 else 0#32), .int .i32) := by
        change some (Val.int .i32 (if (BitVec.ofInt 32 (ex.toNat : Int)).toInt == (BitVec.ofInt 32 (0#32 : BitVec 32).toInt).toInt then 1#32 else 0#32), CTy.int .i32) = _
        have hexToInt : (BitVec.ofInt 32 (ex.toNat : Int)).toInt = (ex.toNat : Int) := by
          have := ex.isLt; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [hexToInt, bv32_ofInt_toInt]
      refine WP.of_exprPure (by unfold stepExprPure; rw [hlit0]; simp only [hcmp3, Option.map]; rfl) ?_
      by_cases hex : (ex.toNat : Int) == (0#32 : BitVec 32).toInt
      · simp only [hex, ↓reduceIte]
        refine WP.of_det rfl ?_
        simp only [List.isEmpty, ↓reduceIte]
        exact hret 1#32 (Or.inr rfl)
      · simp only [hex, Bool.false_eq_true, ↓reduceIte]
        refine WP.of_det rfl ?_
        simp only [List.isEmpty, ↓reduceIte]
        exact hret 0#32 (Or.inl rfl)
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      refine WP.of_det rfl ?_
      refine WP.of_det rfl ?_
      simp only [List.isEmpty, ↓reduceIte]
      exact hret 0#32 (Or.inl rfl)
  · simp only [hsid, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_
    refine WP.of_det rfl ?_
    simp only [List.isEmpty, ↓reduceIte]
    exact hret 0#32 (Or.inl rfl)

private theorem pri_check_default_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {p : Val}
    (hpre : PriSpecCell (LibGlobals os0.errnoBlk m0) m p false) :
    ∃ s, callState prog env m os "nghttp2_priority_spec_check_default" [p] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧
        (match rv with | .int .i32 bv => Int32.ofBitVec bv = 0 ∨ Int32.ofBitVec bv = 1 | _ => False) ∧
        FramePreserved m m' (writes []) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  obtain ⟨b, off, blk, rfl, hb, _, hin, _, hrW, hfls⟩ := hpre
  obtain ⟨hrSid, hrEx⟩ := hfls rfl
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi
  have hlim : o + 12 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  obtain ⟨vSid, hvSid⟩ := Option.isSome_iff_exists.mp hrSid
  obtain ⟨vW, hvW⟩ := Option.isSome_iff_exists.mp hrW
  obtain ⟨vEx, hvEx⟩ := Option.isSome_iff_exists.mp hrEx
  have hvSid' : readVal linked.tags m b (Int64.ofInt (o : Int)) i32Td = some vSid := by
    rw [readVal_int_unqual linked.tags m b _ i32Td .i32 rfl, readVal_int_tags_irrel linked.tags [] m b _ (.int .i32) .i32 rfl]
    exact hvSid
  have hvW' : readVal linked.tags m b (Int64.ofInt ((o + 4 : Nat) : Int)) i32Td = some vW := by
    rw [readVal_int_unqual linked.tags m b _ i32Td .i32 rfl, readVal_int_tags_irrel linked.tags [] m b _ (.int .i32) .i32 rfl]
    have h4 : Int64.ofInt ((o + 4 : Nat) : Int) = Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) := by
      rw [int64_ofNat_toInt (by omega), Int.natCast_add]
    rwa [h4]
  have hvEx' : readVal linked.tags m b (Int64.ofInt ((o + 8 : Nat) : Int)) u8Td = some vEx := by
    rw [readVal_int_unqual linked.tags m b _ u8Td .u8 rfl, readVal_int_tags_irrel linked.tags [] m b _ (.int .u8) .u8 rfl]
    have h8 : Int64.ofInt ((o + 8 : Nat) : Int) = Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (8 : Nat)) := by
      rw [int64_ofNat_toInt (by omega), Int.natCast_add]
    rwa [h8]
  obtain ⟨sid, rfl⟩ : ∃ x, vSid = .int .i32 x := by
    have hcan := readVal_canon (sk := .int .i32) rfl hvSid'
    rcases vSid with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
    exact ⟨bv, rfl⟩
  obtain ⟨w, rfl⟩ : ∃ x, vW = .int .i32 x := by
    have hcan := readVal_canon (sk := .int .i32) rfl hvW'
    rcases vW with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
    exact ⟨bv, rfl⟩
  obtain ⟨ex, rfl⟩ : ∃ x, vEx = .int .u8 x := by
    have hcan := readVal_canon (sk := .int .u8) rfl hvEx'
    rcases vEx with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
    exact ⟨bv, rfl⟩
  have hpd : rangesPairwiseDisjoint [(o, 4), (o + 4, 4), (o + 8, 1)] := by
    refine ⟨?_, ?_, (fun _ h => by cases h), trivial⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> (unfold rangeDisjoint; omega)
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; unfold rangeDisjoint; omega
  have hbounds : ∀ q ∈ [(o, 4), (o + 4, 4), (o + 8, 1)], q.1 + q.2 ≤ blk.size := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> omega
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes []) (q := Frac.half) hb (Or.inl rfl)
    [(o, 4), (o + 4, 4), (o + 8, 1)] hpd hbounds
  have hszI32 : sizeofTy linked.tags i32Td = 4 := sizeofTy_scalar linked.tags (sk := .int .i32) rfl
  have hszU8 : sizeofTy linked.tags u8Td = 1 := sizeofTy_scalar linked.tags (sk := .int .u8) rfl
  have hpSid := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .i32) rfl hb (by omega) hvSid'
  have hpW := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .i32) rfl hb (by omega) hvW'
  have hpEx := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .u8) rfl hb (by omega) hvEx'
  rw [hszI32] at hpSid hpW; rw [hszU8] at hpEx
  have hSt0 : PCMSt m ((priCheckDefaultSpec linked.tags).pre (b, o, sid, w, ex) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (writes [])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, priCheckDefaultSpec]
    have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗
        (PointsToRaw b o Frac.half (blkSlice blk o 4) ∗
         PointsToRaw b (o + 4) Frac.half (blkSlice blk (o + 4) 4) ∗
         PointsToRaw b (o + 8) Frac.half (blkSlice blk (o + 8) 1) ∗ pemp) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o 4)) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 4) Frac.half (blkSlice blk (o + 4) 4)) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.half (blkSlice blk (o + 8) 1)) := by
      refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))).trans ?_
      refine (psep_mono_left (psep_mono_right (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk))))).trans ?_
      pcm_cancel
    exact hdup.trans ((psep_mono hpSid (psep_mono hpW hpEx)).trans
      (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_priority_spec_check_default" =
      some prioritySpecTU_fn_nghttp2_priority_spec_check_default := rfl
  have hproto : linked.fnProtos "nghttp2_priority_spec_check_default" =
      some (.int .i32, [.ptr (.const_ priSpecTy)], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_priority_spec_check_default"
      (priCheckDefaultSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => pri_check_default_body (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_priority_spec_check_default"
      [.ptr b (Int64.ofInt (o : Int))] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_priority_spec_check_default"
      (.fnPtr (.int .i32) [.ptr (.const_ priSpecTy)] false) [(.ptr b (Int64.ofInt (o : Int)), .void)]
      [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr (.const_ priSpecTy)] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    have h1c : castVal m (.ptr (.const_ priSpecTy)) (.ptr b (Int64.ofInt (o : Int))) =
        some (.ptr b (Int64.ofInt (o : Int))) := rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32)) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [priCheckDefaultSpec] at hsPost
    obtain ⟨hrv, hRest⟩ := hsPost.elim_pure_left
    rcases hrv with rfl | rfl
    · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hRest.pemp_of_any, Or.inl rfl⟩
    · exact ⟨.int .i32 1#32, castVal_int_self m' (.int .i32) .i32 rfl 1#32, hRest.pemp_of_any, Or.inr rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨_, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  refine ⟨?_, ?_, hfr, globalsKept_of_framePreserved_empty kept hfr⟩
  · rcases hrv with rfl | rfl <;> exact valHasCTy_i32_ret _
  · rcases hrv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ### 2b. `nghttp2_priority_spec_normalize_weight` -/

private def priNormWeightSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr priSpecTy]
  retTy := .void
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    let (b, o, w) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 12 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 4) i32Td (.int .i32 w)
  post := fun g _ rv =>
    let (b, o, _) := g
    ⌜rv = .void⌝ ∗
    pexists fun (w' : BitVec 32) =>
      ⌜1 ≤ w'.toInt ∧ w'.toInt ≤ 256⌝ ∗ PointsToRW tags b (o + 4) i32Td (.int .i32 w')

private theorem pri_norm_weight_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_priority_spec_normalize_weight"
      prioritySpecTU_fn_nghttp2_priority_spec_normalize_weight (priNormWeightSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "pri_spec", ty := .ptr priSpecTy }]
    .void
    prioritySpecTU_fn_nghttp2_priority_spec_normalize_weight.body
    (priNormWeightSpec prog.tags).pre (priNormWeightSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, w⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, priNormWeightSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hlook : (("pri_spec", b1, .ptr priSpecTy) ::
      (prog.fnStatics "nghttp2_priority_spec_normalize_weight" ++ prog.globalEnv)).lookup "pri_spec" =
      some (b1, .ptr priSpecTy) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr priSpecTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr priSpecTy) (lty := .ptr priSpecTy) rfl (hSt.conseq (by pcm_frame))
  have hreadW : readVal prog.tags m1 b (Int64.ofInt ((o + 4 : Nat) : Int)) i32Td = some (.int .i32 w) :=
    PCMSt.readPointsToRW rfl (hSt.conseq (by pcm_frame))
  have hflW := priSpec_field_weight prog.tags
  have hadd4 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) = Int64.ofInt ((o + 4 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hlit1 : ofIntCast .i32 1 = .int .i32 1#32 := rfl
  have hlit256 : ofIntCast .i32 256 = .int .i32 256#32 := rfl
  have hfinish : ∀ (w' : BitVec 32) (m3 : Mem), 1 ≤ w'.toInt → w'.toInt ≤ 256 →
      PCMSt m3 (StackSlot prog.tags b1 (.ptr priSpecTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        PointsToRW prog.tags b (o + 4) i32Td (.int .i32 w')) F →
      WP prog cfg ext n
        (.running (.stmt .nop)
          (("pri_spec", b1, .ptr priSpecTy) ::
            (prog.fnStatics "nghttp2_priority_spec_normalize_weight" ++ prog.globalEnv))
          [] m3 os
          (.blockEnd
            (("pri_spec", b1, .ptr priSpecTy) ::
              (prog.fnStatics "nghttp2_priority_spec_normalize_weight" ++ prog.globalEnv))
            [b1] (.callFrame env blks .void prioritySpecTU_fn_nghttp2_priority_spec_normalize_weight.body fs ctx k))) Φ := by
    intro w' m3 hge hle hSt3
    refine WP.of_det rfl ?_
    rw [freeStack_nil m3]
    have hsFree : PCMSt m3 (StackSlot prog.tags b1 (.ptr priSpecTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.void = .void⌝ ∗
          pexists fun (ww : BitVec 32) =>
            ⌜1 ≤ ww.toInt ∧ ww.toInt ≤ 256⌝ ∗ PointsToRW prog.tags b (o + 4) i32Td (.int .i32 ww))) F := by
      refine hSt3.conseq (psep_mono_right ?_)
      exact psep_pure_intro_left rfl
        (pexists_intro w' (psep_pure_intro_left ⟨hge, hle⟩ (Entails.refl _)))
    have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
    refine WP.of_det rfl ?_
    exact hk .void (m3.freeStack [b1]) os hsPost trivial
  dsimp only [prioritySpecTU_fn_nghttp2_priority_spec_normalize_weight]
  refine WP.of_det rfl ?_ -- block
  refine WP.of_det rfl ?_ -- ifStmt (weight < 1)
  refine WP.of_det rfl ?_ -- lt
  refine WP.of_det rfl ?_ -- arrow weight
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags priSpecTy "weight").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflW]; dsimp only [Option.bind]; rw [hadd4]
    simp only [readPlace, hreadW, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF lt
  refine WP.of_det rfl ?_ -- lit 1
  have hlt1 : applyBinary cfg prog.tags m1 .lt (.int .i32 w) i32Td.decay (.int .i32 1#32) (.int .i32) =
      some (.int .i32 (if decide (w.toInt < (1#32 : BitVec 32).toInt) then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if decide ((BitVec.ofInt 32 w.toInt).toInt < (BitVec.ofInt 32 (1#32 : BitVec 32).toInt).toInt) then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv32_ofInt_toInt, bv32_ofInt_toInt]
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit1]; simp only [hlt1, Option.map]; rfl) ?_
  by_cases h1 : w.toInt < 1
  · have h1' : decide (w.toInt < (1#32 : BitVec 32).toInt) = true := by
      have : (1#32 : BitVec 32).toInt = 1 := rfl; simp [this, h1]
    simp only [h1', ↓reduceIte]
    refine WP.of_det rfl ?_ -- branch true
    refine WP.of_det rfl ?_ -- block
    refine WP.of_det rfl ?_ -- expr
    refine WP.of_det rfl ?_ -- assign
    refine WP.of_det rfl ?_ -- arrow lval
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags priSpecTy "weight").bind fun (foff, fty) =>
        (readPlace prog.tags m1 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
          some (ExprState.ret r _, m1, [])) = _
      rw [hflW]; dsimp only [Option.bind]; rw [hadd4]; rfl) ?_
    refine WP.of_det rfl ?_ -- assignLhsF
    refine WP.of_det rfl ?_ -- lit 1
    have hStW : PCMSt m1 (PointsToRW prog.tags b (o + 4) i32Td (.int .i32 w) ∗
        StackSlot prog.tags b1 (.ptr priSpecTy) (.ptr b (Int64.ofInt (o : Int)))) F :=
      hSt.conseq (by pcm_cancel)
    obtain ⟨bs1, henc1⟩ := encodeTyped?_of_canon (ty := i32Td) (sk := .int .i32) (v := .int .i32 1#32) rfl rfl
    obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToRW hStW rfl rfl henc1
    have hcast1 := castVal_int_self m1 i32Td .i32 rfl 1#32
    have hwp3 := writePlace_rval (tags := prog.tags) (ty := i32Td) (rty := .int .i32) hcast1 hwr3
    refine WP.of_exprPure (by rw [hlit1]; exact stepExprPure_assignEq hwp3) ?_
    refine WP.of_det rfl ?_ -- discard
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det rfl ?_ -- blockEnd
    rw [freeStack_nil m3]
    exact hfinish 1#32 m3 (by decide) (by decide) (hSt3.conseq (by pcm_cancel))
  · have h1' : decide (w.toInt < (1#32 : BitVec 32).toInt) = false := by
      have : (1#32 : BitVec 32).toInt = 1 := rfl; simp [this, h1]
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_ -- branch false -> if (weight > 256)
    refine WP.of_det rfl ?_ -- ifStmt
    refine WP.of_det rfl ?_ -- gt
    refine WP.of_det rfl ?_ -- arrow weight
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags priSpecTy "weight").bind fun (foff, fty) =>
        (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
          some (ExprState.ret r _, m1, [])) = _
      rw [hflW]; dsimp only [Option.bind]; rw [hadd4]
      simp only [readPlace, hreadW, i32Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- binLhsF gt
    refine WP.of_det rfl ?_ -- lit 256
    have hgt256 : applyBinary cfg prog.tags m1 .gt (.int .i32 w) i32Td.decay (.int .i32 256#32) (.int .i32) =
        some (.int .i32 (if decide (w.toInt > (256#32 : BitVec 32).toInt) then 1#32 else 0#32), .int .i32) := by
      change some (Val.int .i32 (if decide ((BitVec.ofInt 32 w.toInt).toInt > (BitVec.ofInt 32 (256#32 : BitVec 32).toInt).toInt) then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv32_ofInt_toInt, bv32_ofInt_toInt]
    refine WP.of_exprPure (by unfold stepExprPure; rw [hlit256]; simp only [hgt256, Option.map]; rfl) ?_
    by_cases h2 : w.toInt > 256
    · have h2' : decide (w.toInt > (256#32 : BitVec 32).toInt) = true := by
        have : (256#32 : BitVec 32).toInt = 256 := rfl; simp [this, h2]
      simp only [h2', ↓reduceIte]
      refine WP.of_det rfl ?_ -- branch true
      refine WP.of_det rfl ?_ -- block
      refine WP.of_det rfl ?_ -- expr
      refine WP.of_det rfl ?_ -- assign
      refine WP.of_det rfl ?_ -- arrow lval
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        change ((fieldLayout? prog.tags priSpecTy "weight").bind fun (foff, fty) =>
          (readPlace prog.tags m1 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
            some (ExprState.ret r _, m1, [])) = _
        rw [hflW]; dsimp only [Option.bind]; rw [hadd4]; rfl) ?_
      refine WP.of_det rfl ?_ -- assignLhsF
      refine WP.of_det rfl ?_ -- lit 256
      have hStW : PCMSt m1 (PointsToRW prog.tags b (o + 4) i32Td (.int .i32 w) ∗
          StackSlot prog.tags b1 (.ptr priSpecTy) (.ptr b (Int64.ofInt (o : Int)))) F :=
        hSt.conseq (by pcm_cancel)
      obtain ⟨bs2, henc2⟩ := encodeTyped?_of_canon (ty := i32Td) (sk := .int .i32) (v := .int .i32 256#32) rfl rfl
      obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToRW hStW rfl rfl henc2
      have hcast256 := castVal_int_self m1 i32Td .i32 rfl 256#32
      have hwp3 := writePlace_rval (tags := prog.tags) (ty := i32Td) (rty := .int .i32) hcast256 hwr3
      refine WP.of_exprPure (by rw [hlit256]; exact stepExprPure_assignEq hwp3) ?_
      refine WP.of_det rfl ?_ -- discard
      simp only [List.isEmpty, ↓reduceIte]
      refine WP.of_det rfl ?_ -- blockEnd
      rw [freeStack_nil m3]
      exact hfinish 256#32 m3 (by decide) (by decide) (hSt3.conseq (by pcm_cancel))
    · have h2' : decide (w.toInt > (256#32 : BitVec 32).toInt) = false := by
        have : (256#32 : BitVec 32).toInt = 256 := rfl; simp [this, h2]
      simp only [h2', Bool.false_eq_true, ↓reduceIte]
      refine WP.of_det rfl ?_ -- branch false -> .nop
      simp only [List.isEmpty, ↓reduceIte]
      exact hfinish w m1 (by omega) (by omega) (hSt.conseq (by pcm_cancel))

private theorem pri_norm_weight_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {p : Val}
    (hpre : PriSpecCell (LibGlobals os0.errnoBlk m0) m p true) :
    ∃ s, callState prog env m os "nghttp2_priority_spec_normalize_weight" [p] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match rv with | .void => PriSpecWeightClamped m' p | _ => False) ∧
        FramePreserved m m' (writes [p]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  obtain ⟨b, off, blk, rfl, hb, htr, hin, _, hrW, _⟩ := hpre
  obtain ⟨hrw, hdisj⟩ := htr rfl
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi
  have hlim : o + 12 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  obtain ⟨vW, hvW⟩ := Option.isSome_iff_exists.mp hrW
  have hvW' : readVal linked.tags m b (Int64.ofInt ((o + 4 : Nat) : Int)) i32Td = some vW := by
    rw [readVal_int_unqual linked.tags m b _ i32Td .i32 rfl, readVal_int_tags_irrel linked.tags [] m b _ (.int .i32) .i32 rfl]
    have h4 : Int64.ofInt ((o + 4 : Nat) : Int) = Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) := by
      rw [int64_ofNat_toInt (by omega), Int.natCast_add]
    rwa [h4]
  obtain ⟨w, rfl⟩ : ∃ x, vW = .int .i32 x := by
    have hcan := readVal_canon (sk := .int .i32) rfl hvW'
    rcases vW with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
    exact ⟨bv, rfl⟩
  have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
    (q := Frac.full) hb (Or.inr hall) [(o + 4, 4)] ⟨(fun _ h => by cases h), trivial⟩
    (fun q hq => by simp at hq; subst hq; omega)
  have hszI32 : sizeofTy linked.tags i32Td = 4 := sizeofTy_scalar linked.tags (sk := .int .i32) rfl
  have hpW := raw_pointsToRW_of_readVal_gen (sk := .int .i32) rfl hb hrw (by omega) hvW'
  rw [hszI32] at hpW
  have hSt0 : PCMSt m ((priNormWeightSpec linked.tags).pre (b, o, w) [.ptr b (Int64.ofInt (o : Int))])
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, priNormWeightSpec]
    exact (psep_mono_right (psep_emp_right _).mp).trans (hpW.trans (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_priority_spec_normalize_weight" =
      some prioritySpecTU_fn_nghttp2_priority_spec_normalize_weight := rfl
  have hproto : linked.fnProtos "nghttp2_priority_spec_normalize_weight" =
      some (.void, [.ptr priSpecTy], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_priority_spec_normalize_weight"
      (priNormWeightSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => pri_norm_weight_body (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_priority_spec_normalize_weight"
      [.ptr b (Int64.ofInt (o : Int))] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_priority_spec_normalize_weight"
      (.fnPtr .void [.ptr priSpecTy] false) [(.ptr b (Int64.ofInt (o : Int)), .void)]
      [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr priSpecTy] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    have h1c : castVal m (.ptr priSpecTy) (.ptr b (Int64.ofInt (o : Int))) =
        some (.ptr b (Int64.ofInt (o : Int))) := rfl
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (pexists fun (w' : BitVec 32) =>
        ⌜1 ≤ w'.toInt ∧ w'.toInt ≤ 256⌝ ∗ PointsToRW linked.tags b (o + 4) i32Td (.int .i32 w'))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [priNormWeightSpec] at hsPost
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨hsQ, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsEx, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  obtain ⟨w', hsW0⟩ := hsEx.elim_exists
  obtain ⟨⟨hge, hle⟩, hsW⟩ := hsW0.elim_pure_left
  have hrd := PCMSt.readPointsToRW (R := pemp) rfl (hsW.conseq (psep_emp_right _).mpr)
  have hrd' : readVal [] m' b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + 4)) (.int .i32) = some (.int .i32 w') := by
    have h4 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) = Int64.ofInt ((o + 4 : Nat) : Int) := by
      rw [int64_ofNat_toInt (by omega), Int.natCast_add]
    rw [show (4 : Int) = (4 : Nat) from rfl, h4, ← readVal_int_tags_irrel linked.tags [] m' b _ (.int .i32) .i32 rfl,
      ← readVal_int_unqual linked.tags m' b _ i32Td .i32 rfl]
    exact hrd
  exact ⟨rfl, ⟨b, Int64.ofInt (o : Int), w', rfl, hrd', hge, hle⟩, hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩

theorem prioritySpec_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ prioritySpecTUContracts)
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
  simp only [prioritySpecTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · dsimp only [nghttp2_priority_spec_check_default_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcs, hs, ht, hp⟩ := pri_check_default_call_ok hi kept os hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨fun h => absurd h (by decide), h1, h2, framePreserved_false_of_writes_nil h3, h4⟩⟩
  · dsimp only [nghttp2_priority_spec_normalize_weight_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hcs, hs, ht, hp⟩ := pri_norm_weight_call_ok hi kept os hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨fun h => absurd h (by decide), h1, h2, h3, h4⟩⟩

/-! ## 3. `lib/nghttp2_ratelim.c` (2 APIs + static helper `nghttp2_min_uint64`) -/

private abbrev ratelimFields : List (String × CTy) :=
  [("burst", u64Td), ("rate", u64Td), ("val", u64Td), ("tstamp", u64Td)]

private abbrev ratelimTy : CTy :=
  .typedef "nghttp2_ratelim" (.structTy "nghttp2_ratelim")

private theorem linked_tags_ratelim :
    linked.tags.lookup "nghttp2_ratelim" = some (.structDef ratelimFields) := rfl

private theorem ratelim_size : sizeofTy linked.tags (.structTy "nghttp2_ratelim") = 32 :=
  (sizeofTy_struct_eq_fast linked_tags_ratelim rfl).trans (by decide +kernel)

private theorem ratelim_align : alignofTy linked.tags (.structTy "nghttp2_ratelim") = 8 :=
  (alignofTy_struct_eq_fast linked_tags_ratelim rfl).trans (by decide +kernel)

private theorem ratelim_field (fld : String) (foff : Nat) (fty : CTy)
    (h : findStructFieldFast 0 fld ratelimFields = some (foff, fty)) :
    fieldLayout? linked.tags (.structTy "nghttp2_ratelim") fld = some (foff, fty) :=
  (fieldLayout_struct_eq_fast linked_tags_ratelim rfl fld).trans h

private theorem ratelim_field_burst :
    fieldLayout? linked.tags (.structTy "nghttp2_ratelim") "burst" = some (0, u64Td) :=
  ratelim_field "burst" 0 u64Td rfl
private theorem ratelim_field_rate :
    fieldLayout? linked.tags (.structTy "nghttp2_ratelim") "rate" = some (8, u64Td) :=
  ratelim_field "rate" 8 u64Td rfl
private theorem ratelim_field_val :
    fieldLayout? linked.tags (.structTy "nghttp2_ratelim") "val" = some (16, u64Td) :=
  ratelim_field "val" 16 u64Td rfl
private theorem ratelim_field_tstamp :
    fieldLayout? linked.tags (.structTy "nghttp2_ratelim") "tstamp" = some (24, u64Td) :=
  ratelim_field "tstamp" 24 u64Td rfl

/-! ### 3a. Static helper `nghttp2_min_uint64` -/

private def minU64Spec : PCMFnSpec where
  paramTys := [u64Td, u64Td]
  retTy := u64Td
  ghost := BitVec 64 × BitVec 64
  pre := fun g args => let (a, b) := g; ⌜args = [.int .u64 a, .int .u64 b]⌝
  post := fun g _ rv => let (a, b) := g; ⌜rv = .int .u64 (if a.toNat < b.toNat then a else b)⌝

private theorem min_u64_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_min_uint64"
      ratelimTU_fn_nghttp2_min_uint64 minU64Spec := by
  refine PCMBodyValid.enter_explicit
    [{ name := "a", ty := u64Td }, { name := "b", ty := u64Td }]
    u64Td
    ratelimTU_fn_nghttp2_min_uint64.body
    minU64Spec.pre minU64Spec.post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, u64Td]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨av, bv⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, minU64Spec] at hSt ⊢
  obtain ⟨hargs, hSt⟩ := (hSt.conseq (psep_comm _ _).mp).elim_pure_left
  injection hargs with ha1 ha23; injection ha23 with ha2; subst a1; subst a2
  have hlookA : (("b", b2, u64Td) :: ("a", b1, u64Td) ::
      (prog.fnStatics "nghttp2_min_uint64" ++ prog.globalEnv)).lookup "a" = some (b1, u64Td) := rfl
  have hlookB : (("b", b2, u64Td) :: ("a", b1, u64Td) ::
      (prog.fnStatics "nghttp2_min_uint64" ++ prog.globalEnv)).lookup "b" = some (b2, u64Td) := rfl
  have hreadA : readVal prog.tags m1 b1 0 u64Td = some (.int .u64 av) :=
    PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hSt.conseq (by pcm_frame))
  have hreadB : readVal prog.tags m1 b2 0 u64Td = some (.int .u64 bv) :=
    PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hSt.conseq (by pcm_frame))
  have hlt : applyBinary cfg prog.tags m1 .lt (.int .u64 av) u64Td.decay (.int .u64 bv) u64Td.decay =
      some (.int .i32 (if decide ((av.toNat : Int) < (bv.toNat : Int)) then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (av.toNat : Int)).toNat : Int) <
      ((BitVec.ofInt 64 (bv.toNat : Int)).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
  dsimp only [ratelimTU_fn_nghttp2_min_uint64]
  refine WP.of_det rfl ?_ -- block
  refine WP.of_det rfl ?_ -- returnStmt
  refine WP.of_det rfl ?_ -- cond
  refine WP.of_det rfl ?_ -- lt
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookA, hreadA, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF lt
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookB, hreadB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hlt, Option.map]; rfl) ?_
  by_cases h : av.toNat < bv.toNat
  · have hc : decide ((av.toNat : Int) < (bv.toNat : Int)) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    refine WP.of_det rfl ?_ -- condF true -> a
    refine WP.of_exprPure (by
      change stepExprPure prog cfg _ m1 [] (.eval .rval (.var "a") []) = _
      unfold stepExprPure readPlace
      simp only [hlookA, hreadA, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    have hcastRet := castVal_int_self m1 u64Td .u64 rfl av
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det (by
      change ((castVal m1 u64Td (.int .u64 av)).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv u64Td) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b2, b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m1]
    have hsFree : PCMSt m1 (StackSlot prog.tags b2 u64Td (.int .u64 bv) ∗
        StackSlot prog.tags b1 u64Td (.int .u64 av) ∗
        ⌜Val.int .u64 av = .int .u64 (if av.toNat < bv.toNat then av else bv)⌝) F := by
      have hp : Val.int .u64 av = .int .u64 (if av.toNat < bv.toNat then av else bv) := by simp [h]
      exact (hSt.conseq (by pcm_cancel :
        StackSlot prog.tags b1 u64Td (.int .u64 av) ∗ StackSlot prog.tags b2 u64Td (.int .u64 bv) ∗ pemp ⊢
        StackSlot prog.tags b2 u64Td (.int .u64 bv) ∗ StackSlot prog.tags b1 u64Td (.int .u64 av) ∗ pemp)).conseq
          (psep_mono_right (psep_mono_right (ppure_intro hp)))
    have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
    exact hk (.int .u64 av) (m1.freeStack [b2, b1]) os hsPost trivial
  · have hc : decide ((av.toNat : Int) < (bv.toNat : Int)) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_ -- condF false -> b
    refine WP.of_exprPure (by
      change stepExprPure prog cfg _ m1 [] (.eval .rval (.var "b") []) = _
      unfold stepExprPure readPlace
      simp only [hlookB, hreadB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    have hcastRet := castVal_int_self m1 u64Td .u64 rfl bv
    simp only [List.isEmpty, ↓reduceIte]
    refine WP.of_det (by
      change ((castVal m1 u64Td (.int .u64 bv)).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv u64Td) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b2, b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m1]
    have hsFree : PCMSt m1 (StackSlot prog.tags b2 u64Td (.int .u64 bv) ∗
        StackSlot prog.tags b1 u64Td (.int .u64 av) ∗
        ⌜Val.int .u64 bv = .int .u64 (if av.toNat < bv.toNat then av else bv)⌝) F := by
      have hp : Val.int .u64 bv = .int .u64 (if av.toNat < bv.toNat then av else bv) := by simp [h]
      exact (hSt.conseq (by pcm_cancel :
        StackSlot prog.tags b1 u64Td (.int .u64 av) ∗ StackSlot prog.tags b2 u64Td (.int .u64 bv) ∗ pemp ⊢
        StackSlot prog.tags b2 u64Td (.int .u64 bv) ∗ StackSlot prog.tags b1 u64Td (.int .u64 av) ∗ pemp)).conseq
          (psep_mono_right (psep_mono_right (ppure_intro hp)))
    have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
    exact hk (.int .u64 bv) (m1.freeStack [b2, b1]) os hsPost trivial

private theorem linked_fn_min_u64 :
    linked.fns "nghttp2_min_uint64" = some ratelimTU_fn_nghttp2_min_uint64 := rfl

private theorem linked_proto_min_u64 :
    linked.fnProtos "nghttp2_min_uint64" = some (u64Td, [u64Td, u64Td], false) := rfl

private theorem enumConst_min_u64 : enumConst? linked.tags "nghttp2_min_uint64" = none := by
  rw [enumConst_eq_aux]; rfl

/-! ### 3b. `nghttp2_ratelim_update` -/

private def ratelimUpdateSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr ratelimTy, u64Td]
  retTy := .void
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, burst, rate, val, ts0, ts) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 ts] ∧ o + 32 < ptrDiffLimit⌝ ∗
    PointsToRW tags b o u64Td (.int .u64 burst) ∗
    PointsToRW tags b (o + 8) u64Td (.int .u64 rate) ∗
    PointsToRW tags b (o + 16) u64Td (.int .u64 val) ∗
    PointsToRW tags b (o + 24) u64Td (.int .u64 ts0)
  post := fun g _ rv =>
    let (b, o, burst, rate, _, _, ts) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o u64Td (.int .u64 burst) ∗
    PointsToRW tags b (o + 8) u64Td (.int .u64 rate) ∗
    (pexists fun (val' : BitVec 64) => PointsToRW tags b (o + 16) u64Td (.int .u64 val')) ∗
    PointsToRW tags b (o + 24) u64Td (.int .u64 ts)

private theorem ratelim_update_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflB : fieldLayout? prog.tags (.structTy "nghttp2_ratelim") "burst" = some (0, u64Td))
    (hflR : fieldLayout? prog.tags (.structTy "nghttp2_ratelim") "rate" = some (8, u64Td))
    (hflV : fieldLayout? prog.tags (.structTy "nghttp2_ratelim") "val" = some (16, u64Td))
    (hflT : fieldLayout? prog.tags (.structTy "nghttp2_ratelim") "tstamp" = some (24, u64Td))
    (hminValid : PCMFnValid prog cfg ext n "nghttp2_min_uint64" minU64Spec)
    (hminProto : prog.fnProtos "nghttp2_min_uint64" = some (u64Td, [u64Td, u64Td], false))
    (hminEnum : enumConst? prog.tags "nghttp2_min_uint64" = none)
    (hminLookup : (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv).lookup "nghttp2_min_uint64" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_ratelim_update"
      ratelimTU_fn_nghttp2_ratelim_update (ratelimUpdateSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "rl", ty := .ptr ratelimTy }, { name := "tstamp", ty := u64Td }]
    .void
    ratelimTU_fn_nghttp2_ratelim_update.body
    (ratelimUpdateSpec prog.tags).pre (ratelimUpdateSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, u64Td]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, burst, rate, val, ts0, ts⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, ratelimUpdateSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; subst a1; subst a2
  have hflB' : fieldLayout? prog.tags ratelimTy "burst" = some (0, u64Td) := by simpa [fieldLayout?, CTy.unqual] using hflB
  have hflR' : fieldLayout? prog.tags ratelimTy "rate" = some (8, u64Td) := by simpa [fieldLayout?, CTy.unqual] using hflR
  have hflV' : fieldLayout? prog.tags ratelimTy "val" = some (16, u64Td) := by simpa [fieldLayout?, CTy.unqual] using hflV
  have hflT' : fieldLayout? prog.tags ratelimTy "tstamp" = some (24, u64Td) := by simpa [fieldLayout?, CTy.unqual] using hflT
  have hadd0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hadd8 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (8 : Nat)) = Int64.ofInt ((o + 8 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hadd16 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  have hadd24 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (24 : Nat)) = Int64.ofInt ((o + 24 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  dsimp only [ratelimTU_fn_nghttp2_ratelim_update]
  refine WP.of_det rfl ?_ -- block
  refine WP.of_det rfl ?_ -- decl -> decls [d]
  refine WP.localDecl_none_pcm (sk := .int .u64) rfl rfl rfl hSt ?_
  intro bD m3 hSt3
  refine WP.of_det rfl ?_ -- decls []
  refine WP.of_det rfl ?_ -- stmts: decl gain
  refine WP.of_det rfl ?_ -- decl -> decls [gain]
  refine WP.localDecl_none_pcm (sk := .int .u64) rfl rfl rfl hSt3 ?_
  intro bG m4 hSt4
  refine WP.of_det rfl ?_ -- decls []
  let env4 : Env := ("gain", bG, u64Td) :: ("d", bD, u64Td) ::
    ("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
    (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv)
  have hlookRl : List.lookup "rl" (("gain", bG, u64Td) :: ("d", bD, u64Td) ::
      ("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv)) = some (b1, .ptr ratelimTy) := rfl
  have hlookTs : List.lookup "tstamp" (("gain", bG, u64Td) :: ("d", bD, u64Td) ::
      ("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv)) = some (b2, u64Td) := rfl
  have hlookD : List.lookup "d" (("gain", bG, u64Td) :: ("d", bD, u64Td) ::
      ("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv)) = some (bD, u64Td) := rfl
  have hlookG : List.lookup "gain" (("gain", bG, u64Td) :: ("d", bD, u64Td) ::
      ("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv)) = some (bG, u64Td) := rfl
  have hlookMin : List.lookup "nghttp2_min_uint64" (("gain", bG, u64Td) :: ("d", bD, u64Td) ::
      ("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv)) = none := by
    simpa [List.lookup] using hminLookup
  have hreadRl4 : readVal prog.tags m4 b1 0 (.ptr ratelimTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr ratelimTy) (lty := .ptr ratelimTy) rfl (hSt4.conseq (by pcm_frame))
  have hreadTs4 : readVal prog.tags m4 b2 0 u64Td = some (.int .u64 ts) :=
    PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hSt4.conseq (by pcm_frame))
  have hreadT4 : readVal prog.tags m4 b (Int64.ofInt ((o + 24 : Nat) : Int)) u64Td = some (.int .u64 ts0) :=
    PCMSt.readPointsToRW rfl (hSt4.conseq (by pcm_frame))
  -- 1. if (tstamp == rl->tstamp) { return; }
  refine WP.of_det rfl ?_ -- stmts: if (tstamp == rl->tstamp)
  refine WP.of_det rfl ?_ -- ifStmt
  refine WP.of_det rfl ?_ -- eq
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookTs, hreadTs4, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF eq
  refine WP.of_det rfl ?_ -- arrow tstamp
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookRl, hreadRl4, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags ratelimTy "tstamp").bind fun (foff, fty) =>
      (readPlace prog.tags m4 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m4, [])) = _
    rw [hflT']; dsimp only [Option.bind]; rw [hadd24]
    simp only [readPlace, hreadT4, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have heqTs : applyBinary cfg prog.tags m4 .eq (.int .u64 ts) u64Td.decay (.int .u64 ts0) u64Td.decay =
      some (.int .i32 (if (ts.toNat : Int) == (ts0.toNat : Int) then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if ((BitVec.ofInt 64 (ts.toNat : Int)).toNat : Int) ==
      ((BitVec.ofInt 64 (ts0.toNat : Int)).toNat : Int) then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
  refine WP.of_exprPure (by unfold stepExprPure; simp only [heqTs, Option.map]; rfl) ?_
  by_cases hsame : ts = ts0
  · subst hsame
    have htsEq : ((ts.toNat : Int) == (ts.toNat : Int)) = true := by simp
    simp only [htsEq, ↓reduceIte]
    refine WP.of_det rfl ?_ -- branch true
    refine WP.of_det rfl ?_ -- block
    refine WP.of_det rfl ?_ -- returnStmt none
    rw [freeStack_nil m4]
    have hsFree : PCMSt m4 (StackSlotUninit prog.tags bG u64Td ∗ StackSlotUninit prog.tags bD u64Td ∗
        StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
        StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.void = .void⌝ ∗
          PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
          PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
          (pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val')) ∗
          PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts))) F := by
      refine (hSt4.conseq (by pcm_cancel :
        StackSlotUninit prog.tags bG u64Td ∗ StackSlotUninit prog.tags bD u64Td ∗
          (StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗ pemp) ∗
          PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
          PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
          PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
          PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ⊢
        StackSlotUninit prog.tags bG u64Td ∗ StackSlotUninit prog.tags bD u64Td ∗
          StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
          StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          (PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
           PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
           PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
           PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts)))).conseq ?_
      refine psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right ?_)))
      exact psep_pure_intro_left rfl (psep_mono_right (psep_mono_right (psep_mono_left (pexists_intro val (Entails.refl _)))))
    have hsMid : PCMSt (m4.freeStack [bG, bD])
        (StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
         StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
         (⌜Val.void = .void⌝ ∗
           PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
           PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
           (pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val')) ∗
           PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts))) F :=
      PCMSt.freeStack_step_uninit hsFree (fun h1 => PCMSt.freeStack_step_uninit h1 PCMSt.freeStack_empty)
    have hsPost : PCMSt ((m4.freeStack [bG, bD]).freeStack [b2, b1])
        (⌜Val.void = .void⌝ ∗
          PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
          PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
          (pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val')) ∗
          PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts)) F :=
      PCMSt.freeStack_step_slot hsMid (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
    exact hk .void ((m4.freeStack [bG, bD]).freeStack [b2, b1]) os hsPost trivial
  · have htsNe : ((ts.toNat : Int) == (ts0.toNat : Int)) = false := by
      have hne : ts.toNat ≠ ts0.toNat := fun h => hsame (BitVec.eq_of_toNat_eq h)
      simp; omega
    simp only [htsNe, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_ -- branch false -> nop
    refine WP.of_det rfl ?_ -- stmts: if (tstamp > rl->tstamp)
    -- Shared continuation after `d` is initialized with `dVal.toNat ≠ 0`
    have hTail : ∀ (dVal : BitVec 64) (mA : Mem), dVal.toNat ≠ 0 →
        PCMSt mA (StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
          StackSlotUninit prog.tags bG u64Td ∗
          StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
          PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
          PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
          PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
          PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts0)) F →
        WP prog cfg ext n
          (.running (.stmt .nop) env4 [bG, bD] mA os
            (.stmts
              (match ratelimTU_fn_nghttp2_ratelim_update.body with
               | .block (_ :: _ :: _ :: _ :: rest) => rest
               | _ => [])
              (.blockEnd
                (("tstamp", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
                  (prog.fnStatics "nghttp2_ratelim_update" ++ prog.globalEnv))
                [b2, b1]
                (.callFrame env blks .void ratelimTU_fn_nghttp2_ratelim_update.body fs ctx k)))) Φ := by
      intro dVal mA hdNe hStA
      dsimp only [ratelimTU_fn_nghttp2_ratelim_update, env4]
      have hreadRlA : readVal prog.tags mA b1 0 (.ptr ratelimTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
        PCMSt.read_stackSlot (ty := .ptr ratelimTy) (lty := .ptr ratelimTy) rfl (hStA.conseq (by pcm_frame))
      have hreadTsA : readVal prog.tags mA b2 0 u64Td = some (.int .u64 ts) :=
        PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hStA.conseq (by pcm_frame))
      -- Step 1: rl->tstamp = tstamp;
      refine WP.of_det rfl ?_ -- stmts
      refine WP.of_det rfl ?_ -- expr
      refine WP.of_det rfl ?_ -- assign
      refine WP.of_det rfl ?_ -- arrow lval
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookRl, hreadRlA, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        change ((fieldLayout? prog.tags ratelimTy "tstamp").bind fun (foff, fty) =>
          (readPlace prog.tags mA [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
            some (ExprState.ret r _, mA, [])) = _
        rw [hflT']; dsimp only [Option.bind]; rw [hadd24]; rfl) ?_
      refine WP.of_det rfl ?_ -- assignLhsF
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookTs, hreadTsA, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      obtain ⟨bsTs, hencTs⟩ := encodeTyped?_of_canon (ty := u64Td) (sk := .int .u64) (v := .int .u64 ts) rfl rfl
      have hStAT : PCMSt mA (PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts0) ∗
          (StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
           StackSlotUninit prog.tags bG u64Td ∗
           StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
           PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
           PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
           PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val))) F :=
        hStA.conseq (by pcm_cancel)
      obtain ⟨mB, hwrB, hStB⟩ := PCMSt.writePointsToRW hStAT rfl rfl hencTs
      have hcastTs := castVal_int_self mA u64Td .u64 rfl ts
      refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval hcastTs hwrB)) ?_
      refine WP.of_det rfl ?_ -- discard
      -- Step 2: if (18446744073709551615UL / d < rl->rate) { rl->val = rl->burst; return; }
      have hreadRlB : readVal prog.tags mB b1 0 (.ptr ratelimTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
        PCMSt.read_stackSlot (ty := .ptr ratelimTy) (lty := .ptr ratelimTy) rfl (hStB.conseq (by pcm_frame))
      have hreadDB : readVal prog.tags mB bD 0 u64Td = some (.int .u64 dVal) :=
        PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hStB.conseq (by pcm_frame))
      have hreadRateB : readVal prog.tags mB b (Int64.ofInt ((o + 8 : Nat) : Int)) u64Td = some (.int .u64 rate) :=
        PCMSt.readPointsToRW rfl (hStB.conseq (by pcm_frame))
      have hreadBurstB : readVal prog.tags mB b (Int64.ofInt (o : Int)) u64Td = some (.int .u64 burst) :=
        PCMSt.readPointsToRW rfl (hStB.conseq (by pcm_frame))
      let maxU64 : BitVec 64 := 18446744073709551615#64
      let quot : BitVec 64 := BitVec.ofInt 64 ((maxU64.toNat : Int).tdiv (dVal.toNat : Int))
      have hdivMax : applyBinary cfg prog.tags mB .div (.int .u64 maxU64) (.int .u64) (.int .u64 dVal) u64Td.decay =
          some (.int .u64 quot, .int .u64) := by
        have hdneI : ((dVal.toNat : Int) == 0) = false := by simp; omega
        change ((if ((BitVec.ofInt 64 (dVal.toNat : Int)).toNat : Int) == 0 then none
          else some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (maxU64.toNat : Int)).toNat : Int).tdiv
            ((BitVec.ofInt 64 (dVal.toNat : Int)).toNat : Int))))).bind fun x => some (x, CTy.int .u64)) = _
        rw [bv64_ofInt_toNat, bv64_ofInt_toNat, hdneI]; rfl
      refine WP.of_det rfl ?_ -- stmts
      refine WP.of_det rfl ?_ -- ifStmt
      refine WP.of_det rfl ?_ -- lt
      refine WP.of_det rfl ?_ -- div
      refine WP.of_det rfl ?_ -- paren
      refine WP.of_det rfl ?_ -- lit max
      refine WP.of_det rfl ?_ -- binLhsF div
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookD, hreadDB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      have hlitMax : ofIntCast .u64 18446744073709551615 = .int .u64 maxU64 := rfl
      refine WP.of_exprPure (by unfold stepExprPure; rw [hlitMax]; simp only [hdivMax, Option.map]; rfl) ?_
      refine WP.of_det rfl ?_ -- binLhsF lt
      refine WP.of_det rfl ?_ -- arrow rate
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookRl, hreadRlB, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        change ((fieldLayout? prog.tags ratelimTy "rate").bind fun (foff, fty) =>
          (readPlace prog.tags mB [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
            some (ExprState.ret r _, mB, [])) = _
        rw [hflR']; dsimp only [Option.bind]; rw [hadd8]
        simp only [readPlace, hreadRateB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      have hcmp1 : applyBinary cfg prog.tags mB .lt (.int .u64 quot) (.int .u64) (.int .u64 rate) u64Td.decay =
          some (.int .i32 (if decide ((quot.toNat : Int) < (rate.toNat : Int)) then 1#32 else 0#32), .int .i32) := by
        change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (quot.toNat : Int)).toNat : Int) <
          ((BitVec.ofInt 64 (rate.toNat : Int)).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
        rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
      refine WP.of_exprPure (by unfold stepExprPure; simp only [hcmp1, Option.map]; rfl) ?_
      by_cases hovf1 : (quot.toNat : Int) < (rate.toNat : Int)
      · have hc : decide ((quot.toNat : Int) < (rate.toNat : Int)) = true := by simp [hovf1]
        simp only [hc, ↓reduceIte]
        refine WP.of_det rfl ?_ -- branch true
        refine WP.of_det rfl ?_ -- block
        refine WP.of_det rfl ?_ -- expr
        refine WP.of_det rfl ?_ -- assign
        refine WP.of_det rfl ?_ -- arrow val lval
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookRl, hreadRlB, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
            guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_exprPure (by
          change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
            (readPlace prog.tags mB [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
              some (ExprState.ret r _, mB, [])) = _
          rw [hflV']; dsimp only [Option.bind]; rw [hadd16]; rfl) ?_
        refine WP.of_det rfl ?_ -- assignLhsF
        refine WP.of_det rfl ?_ -- arrow burst rval
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookRl, hreadRlB, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
            guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_exprPure (by
          change ((fieldLayout? prog.tags ratelimTy "burst").bind fun (foff, fty) =>
            (readPlace prog.tags mB [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
              some (ExprState.ret r _, mB, [])) = _
          rw [hflB']; dsimp only [Option.bind]; rw [hadd0]
          simp only [readPlace, hreadBurstB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        obtain ⟨bsBu, hencBu⟩ := encodeTyped?_of_canon (ty := u64Td) (sk := .int .u64) (v := .int .u64 burst) rfl rfl
        have hStBV : PCMSt mB (PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
            (PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ∗
             StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
             StackSlotUninit prog.tags bG u64Td ∗
             StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
             StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
             PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
             PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate))) F :=
          hStB.conseq (by pcm_cancel)
        obtain ⟨mC, hwrC, hStC⟩ := PCMSt.writePointsToRW hStBV rfl rfl hencBu
        have hcastBu := castVal_int_self mB u64Td .u64 rfl burst
        refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval hcastBu hwrC)) ?_
        refine WP.of_det rfl ?_ -- discard
        refine WP.of_det rfl ?_ -- stmts: return;
        refine WP.of_det rfl ?_ -- returnStmt none
        rw [freeStack_nil mC]
        have hsFree : PCMSt mC (StackSlotUninit prog.tags bG u64Td ∗
            StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
            StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
            StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
            (⌜Val.void = .void⌝ ∗
              PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
              PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
              (pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val')) ∗
              PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts))) F := by
          refine (hStC.conseq (by pcm_cancel :
            PointsToRW prog.tags b (o + 16) u64Td (.int .u64 burst) ∗
              (PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ∗
               StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
               StackSlotUninit prog.tags bG u64Td ∗
               StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
               StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
               PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate)) ⊢
            StackSlotUninit prog.tags bG u64Td ∗
              StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
              StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
              StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
              (PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
               PointsToRW prog.tags b (o + 16) u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts)))).conseq ?_
          refine psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right ?_)))
          exact psep_pure_intro_left rfl (psep_mono_right (psep_mono_right (psep_mono_left (pexists_intro burst (Entails.refl _)))))
        have hsMid : PCMSt (mC.freeStack [bG, bD])
            (StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
             StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
             (⌜Val.void = .void⌝ ∗
               PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
               (pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val')) ∗
               PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts))) F :=
          PCMSt.freeStack_step_uninit hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
        have hsPost : PCMSt ((mC.freeStack [bG, bD]).freeStack [b2, b1])
            (⌜Val.void = .void⌝ ∗
              PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
              PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
              (pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val')) ∗
              PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts)) F :=
          PCMSt.freeStack_step_slot hsMid (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
        exact hk .void ((mC.freeStack [bG, bD]).freeStack [b2, b1]) os hsPost trivial
      · have hc : decide ((quot.toNat : Int) < (rate.toNat : Int)) = false := by simp [hovf1]
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine WP.of_det rfl ?_ -- branch false -> nop
        -- Step 3: gain = rl->rate * d;
        refine WP.of_det rfl ?_ -- stmts: gain = rl->rate * d
        refine WP.of_det rfl ?_ -- expr
        refine WP.of_det rfl ?_ -- assign
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookG]; rfl) ?_
        refine WP.of_det rfl ?_ -- assignLhsF
        refine WP.of_det rfl ?_ -- mul
        refine WP.of_det rfl ?_ -- arrow rate
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookRl, hreadRlB, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
            guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_exprPure (by
          change ((fieldLayout? prog.tags ratelimTy "rate").bind fun (foff, fty) =>
            (readPlace prog.tags mB [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
              some (ExprState.ret r _, mB, [])) = _
          rw [hflR']; dsimp only [Option.bind]; rw [hadd8]
          simp only [readPlace, hreadRateB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_det rfl ?_ -- binLhsF mul
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookD, hreadDB, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        let gainV : BitVec 64 := BitVec.ofInt 64 ((rate.toNat : Int) * (dVal.toNat : Int))
        have hmul : applyBinary cfg prog.tags mB .mul (.int .u64 rate) u64Td.decay (.int .u64 dVal) u64Td.decay =
            some (.int .u64 gainV, .int .u64) := by
          change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (rate.toNat : Int)).toNat : Int) *
            ((BitVec.ofInt 64 (dVal.toNat : Int)).toNat : Int))), CTy.int .u64) = _
          rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
        refine WP.of_exprPure (by unfold stepExprPure; simp only [hmul, Option.map]; rfl) ?_
        have hStBG : PCMSt mB (StackSlotUninit prog.tags bG u64Td ∗
            (PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ∗
             StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
             StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
             StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
             PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
             PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
             PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val))) F :=
          hStB.conseq (by pcm_cancel)
        have hcastG := castVal_int_self mB u64Td .u64 rfl gainV
        refine WP.assign_stackSlotUninit (sk := .int .u64) rfl rfl rfl rfl hcastG hStBG ?_
        intro mC hStC
        refine WP.of_det rfl ?_ -- discard
        -- Step 4: if (18446744073709551615UL - gain < rl->val) { rl->val = rl->burst; return; }
        have hreadRlC : readVal prog.tags mC b1 0 (.ptr ratelimTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
          PCMSt.read_stackSlot (ty := .ptr ratelimTy) (lty := .ptr ratelimTy) rfl (hStC.conseq (by pcm_frame))
        have hreadGC : readVal prog.tags mC bG 0 u64Td = some (.int .u64 gainV) :=
          PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hStC.conseq (by pcm_frame))
        have hreadValC : readVal prog.tags mC b (Int64.ofInt ((o + 16 : Nat) : Int)) u64Td = some (.int .u64 val) :=
          PCMSt.readPointsToRW rfl (hStC.conseq (by pcm_frame))
        have hreadBurstC : readVal prog.tags mC b (Int64.ofInt (o : Int)) u64Td = some (.int .u64 burst) :=
          PCMSt.readPointsToRW rfl (hStC.conseq (by pcm_frame))
        let diffMax : BitVec 64 := BitVec.ofInt 64 ((maxU64.toNat : Int) - (gainV.toNat : Int))
        have hsubMax : applyBinary cfg prog.tags mC .sub (.int .u64 maxU64) (.int .u64) (.int .u64 gainV) u64Td.decay =
            some (.int .u64 diffMax, .int .u64) := by
          change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (maxU64.toNat : Int)).toNat : Int) -
            ((BitVec.ofInt 64 (gainV.toNat : Int)).toNat : Int))), CTy.int .u64) = _
          rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
        refine WP.of_det rfl ?_ -- stmts: if (max - gain < rl->val)
        refine WP.of_det rfl ?_ -- ifStmt
        refine WP.of_det rfl ?_ -- lt
        refine WP.of_det rfl ?_ -- sub
        refine WP.of_det rfl ?_ -- paren
        refine WP.of_det rfl ?_ -- lit max
        refine WP.of_det rfl ?_ -- binLhsF sub
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookG, hreadGC, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_exprPure (by unfold stepExprPure; rw [hlitMax]; simp only [hsubMax, Option.map]; rfl) ?_
        refine WP.of_det rfl ?_ -- binLhsF lt
        refine WP.of_det rfl ?_ -- arrow val
        refine WP.of_exprPure (by
          unfold stepExprPure readPlace
          simp only [hlookRl, hreadRlC, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
            guard_true, bind, Option.bind_some]; rfl) ?_
        refine WP.of_exprPure (by
          change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
            (readPlace prog.tags mC [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
              some (ExprState.ret r _, mC, [])) = _
          rw [hflV']; dsimp only [Option.bind]; rw [hadd16]
          simp only [readPlace, hreadValC, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
            Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
        have hcmp2 : applyBinary cfg prog.tags mC .lt (.int .u64 diffMax) (.int .u64) (.int .u64 val) u64Td.decay =
            some (.int .i32 (if decide ((diffMax.toNat : Int) < (val.toNat : Int)) then 1#32 else 0#32), .int .i32) := by
          change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (diffMax.toNat : Int)).toNat : Int) <
            ((BitVec.ofInt 64 (val.toNat : Int)).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
          rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
        refine WP.of_exprPure (by unfold stepExprPure; simp only [hcmp2, Option.map]; rfl) ?_
        have hfreeAll : ∀ (val' : BitVec 64) (mZ : Mem),
            PCMSt mZ (StackSlot prog.tags bG u64Td (.int .u64 gainV) ∗
              StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
              StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
              StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
              PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
              PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
              PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val') ∗
              PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts)) F →
            PCMSt ((mZ.freeStack [bG, bD]).freeStack [b2, b1])
              (⌜Val.void = .void⌝ ∗
                PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
                PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
                (pexists fun (v' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 v')) ∗
                PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts)) F := by
          intro val' mZ hStZ
          have hsFree : PCMSt mZ (StackSlot prog.tags bG u64Td (.int .u64 gainV) ∗
              StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
              StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
              StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
              (⌜Val.void = .void⌝ ∗
                PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
                PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
                (pexists fun (v' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 v')) ∗
                PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts))) F := by
            refine hStZ.conseq (psep_mono_right (psep_mono_right (psep_mono_right (psep_mono_right ?_))))
            exact psep_pure_intro_left rfl (psep_mono_right (psep_mono_right (psep_mono_left (pexists_intro val' (Entails.refl _)))))
          have hsMid : PCMSt (mZ.freeStack [bG, bD])
              (StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
               StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
               (⌜Val.void = .void⌝ ∗
                 PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
                 PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
                 (pexists fun (v' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 v')) ∗
                 PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts))) F :=
            PCMSt.freeStack_step_slot hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
          exact PCMSt.freeStack_step_slot hsMid (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
        by_cases hovf2 : (diffMax.toNat : Int) < (val.toNat : Int)
        · have hc : decide ((diffMax.toNat : Int) < (val.toNat : Int)) = true := by simp [hovf2]
          simp only [hc, ↓reduceIte]
          refine WP.of_det rfl ?_ -- branch true
          refine WP.of_det rfl ?_ -- block
          refine WP.of_det rfl ?_ -- expr
          refine WP.of_det rfl ?_ -- assign
          refine WP.of_det rfl ?_ -- arrow val lval
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookRl, hreadRlC, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_exprPure (by
            change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
              (readPlace prog.tags mC [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
                some (ExprState.ret r _, mC, [])) = _
            rw [hflV']; dsimp only [Option.bind]; rw [hadd16]; rfl) ?_
          refine WP.of_det rfl ?_ -- assignLhsF
          refine WP.of_det rfl ?_ -- arrow burst rval
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookRl, hreadRlC, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_exprPure (by
            change ((fieldLayout? prog.tags ratelimTy "burst").bind fun (foff, fty) =>
              (readPlace prog.tags mC [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
                some (ExprState.ret r _, mC, [])) = _
            rw [hflB']; dsimp only [Option.bind]; rw [hadd0]
            simp only [readPlace, hreadBurstC, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
              Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
          obtain ⟨bsBu, hencBu⟩ := encodeTyped?_of_canon (ty := u64Td) (sk := .int .u64) (v := .int .u64 burst) rfl rfl
          have hStCV : PCMSt mC (PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
              (StackSlot prog.tags bG u64Td (.int .u64 gainV) ∗
               PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ∗
               StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
               StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
               StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
               PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate))) F :=
            hStC.conseq (by pcm_cancel)
          obtain ⟨mD, hwrD, hStD⟩ := PCMSt.writePointsToRW hStCV rfl rfl hencBu
          have hcastBu := castVal_int_self mC u64Td .u64 rfl burst
          refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval hcastBu hwrD)) ?_
          refine WP.of_det rfl ?_ -- discard
          refine WP.of_det rfl ?_ -- stmts: return;
          refine WP.of_det rfl ?_ -- returnStmt none
          rw [freeStack_nil mD]
          exact hk .void ((mD.freeStack [bG, bD]).freeStack [b2, b1]) os
            (hfreeAll burst mD (hStD.conseq (by pcm_cancel))) trivial
        · have hc : decide ((diffMax.toNat : Int) < (val.toNat : Int)) = false := by simp [hovf2]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          refine WP.of_det rfl ?_ -- branch false -> nop
          -- Step 5: rl->val += gain;
          refine WP.of_det rfl ?_ -- stmts: rl->val += gain
          refine WP.of_det rfl ?_ -- expr
          refine WP.of_det rfl ?_ -- assign addEq
          refine WP.of_det rfl ?_ -- arrow val lval
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookRl, hreadRlC, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_exprPure (by
            change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
              (readPlace prog.tags mC [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
                some (ExprState.ret r _, mC, [])) = _
            rw [hflV']; dsimp only [Option.bind]; rw [hadd16]; rfl) ?_
          refine WP.of_det rfl ?_ -- assignLhsF addEq
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookG, hreadGC, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
              Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
          let val1 : BitVec 64 := BitVec.ofInt 64 ((val.toNat : Int) + (gainV.toNat : Int))
          have haddVal : applyBinary cfg prog.tags mC .add (.int .u64 val) u64Td (.int .u64 gainV) u64Td.decay =
              some (.int .u64 val1, .int .u64) := by
            change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (val.toNat : Int)).toNat : Int) +
              ((BitVec.ofInt 64 (gainV.toNat : Int)).toNat : Int))), CTy.int .u64) = _
            rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
          obtain ⟨bsV1, hencV1⟩ := encodeTyped?_of_canon (ty := u64Td) (sk := .int .u64) (v := .int .u64 val1) rfl rfl
          have hStCV : PCMSt mC (PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
              (StackSlot prog.tags bG u64Td (.int .u64 gainV) ∗
               PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ∗
               StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
               StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
               StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
               PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate))) F :=
            hStC.conseq (by pcm_cancel)
          obtain ⟨mD, hwrD, hStD⟩ := PCMSt.writePointsToRW hStCV rfl rfl hencV1
          have hcastV1 := castVal_int_self mC u64Td .u64 rfl val1
          have hwpV1 := writePlace_rval (tags := prog.tags) (ty := u64Td) (rty := u64Td) hcastV1 hwrD
          refine WP.of_exprPure (by
            unfold stepExprPure
            simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, assignOpToBin?,
              hreadValC, haddVal, hwpV1, bind, Option.bind_some]; rfl) ?_
          refine WP.of_det rfl ?_ -- discard
          -- Step 6: rl->val = nghttp2_min_uint64(rl->val, rl->burst);
          have hreadRlD : readVal prog.tags mD b1 0 (.ptr ratelimTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
            PCMSt.read_stackSlot (ty := .ptr ratelimTy) (lty := .ptr ratelimTy) rfl (hStD.conseq (by pcm_frame))
          have hreadValD : readVal prog.tags mD b (Int64.ofInt ((o + 16 : Nat) : Int)) u64Td = some (.int .u64 val1) :=
            PCMSt.readPointsToRW rfl (hStD.conseq (by pcm_frame))
          have hreadBurstD : readVal prog.tags mD b (Int64.ofInt (o : Int)) u64Td = some (.int .u64 burst) :=
            PCMSt.readPointsToRW rfl (hStD.conseq (by pcm_frame))
          refine WP.of_det rfl ?_ -- stmts: rl->val = nghttp2_min_uint64(...)
          refine WP.of_det rfl ?_ -- expr
          refine WP.of_det rfl ?_ -- assign
          refine WP.of_det rfl ?_ -- arrow val lval
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookRl, hreadRlD, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_exprPure (by
            change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
              (readPlace prog.tags mD [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
                some (ExprState.ret r _, mD, [])) = _
            rw [hflV']; dsimp only [Option.bind]; rw [hadd16]; rfl) ?_
          refine WP.of_det rfl ?_ -- assignLhsF
          refine WP.of_det rfl ?_ -- call
          refine WP.of_exprPure (by
            unfold stepExprPure
            simp only [hlookMin, hminEnum, hminProto]; rfl) ?_
          refine WP.of_det rfl ?_ -- callFnF
          refine WP.of_det rfl ?_ -- arrow val rval
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookRl, hreadRlD, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_exprPure (by
            change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
              (readPlace prog.tags mD [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
                some (ExprState.ret r _, mD, [])) = _
            rw [hflV']; dsimp only [Option.bind]; rw [hadd16]
            simp only [readPlace, hreadValD, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
              Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_det rfl ?_ -- callArgF next arg
          refine WP.of_det rfl ?_ -- arrow burst rval
          refine WP.of_exprPure (by
            unfold stepExprPure readPlace
            simp only [hlookRl, hreadRlD, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
              guard_true, bind, Option.bind_some]; rfl) ?_
          refine WP.of_exprPure (by
            change ((fieldLayout? prog.tags ratelimTy "burst").bind fun (foff, fty) =>
              (readPlace prog.tags mD [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
                some (ExprState.ret r _, mD, [])) = _
            rw [hflB']; dsimp only [Option.bind]; rw [hadd0]
            simp only [readPlace, hreadBurstD, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
              Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
          have h1c := castVal_int_self mD u64Td .u64 rfl val1
          have h2c := castVal_int_self mD u64Td .u64 rfl burst
          have hcoCall : coerceCallArgs mD [u64Td, u64Td] false
              [(.int .u64 val1, u64Td.decay), (.int .u64 burst, u64Td.decay)] =
              some [.int .u64 val1, .int .u64 burst] := by
            simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
              beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
              List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
          have hStCall : PCMSt mD (minU64Spec.pre (val1, burst) [.int .u64 val1, .int .u64 burst] ∗
              (PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val1) ∗
               StackSlot prog.tags bG u64Td (.int .u64 gainV) ∗
               PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts) ∗
               StackSlot prog.tags bD u64Td (.int .u64 dVal) ∗
               StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
               StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
               PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
               PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate))) F :=
            hStD.intro_pure_left rfl
          refine WP.call (val1, burst) rfl hminValid rfl hcoCall hStCall trivial ?_
          intro rvC mE osE hStE _
          simp only [minU64Spec] at hStE
          obtain ⟨rfl, hStE'⟩ := hStE.elim_pure_left
          let val2 : BitVec 64 := if val1.toNat < burst.toNat then val1 else burst
          obtain ⟨bsV2, hencV2⟩ := encodeTyped?_of_canon (ty := u64Td) (sk := .int .u64) (v := .int .u64 val2) rfl rfl
          obtain ⟨mF, hwrF, hStF⟩ := PCMSt.writePointsToRW hStE' rfl rfl hencV2
          have hcastV2 := castVal_int_self mE u64Td .u64 rfl val2
          refine WP.of_exprPure (stepExprPure_assignEq (writePlace_rval (tags := prog.tags) (ty := u64Td) (rty := u64Td) hcastV2 hwrF)) ?_
          refine WP.of_det rfl ?_ -- discard
          refine WP.of_det rfl ?_ -- stmts []
          refine WP.of_det rfl ?_ -- blockEnd [bG, bD]
          refine WP.of_det rfl ?_ -- callFrame [b2, b1]
          exact hk .void ((mF.freeStack [bG, bD]).freeStack [b2, b1]) osE
            (hfreeAll val2 mF (hStF.conseq (by pcm_cancel))) trivial
    -- Evaluate `if (tstamp > rl->tstamp) { d = tstamp - rl->tstamp; } else { d = 1; }`
    refine WP.of_det rfl ?_ -- ifStmt
    refine WP.of_det rfl ?_ -- gt
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlookTs, hreadTs4, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- binLhsF gt
    refine WP.of_det rfl ?_ -- arrow tstamp
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlookRl, hreadRl4, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags ratelimTy "tstamp").bind fun (foff, fty) =>
        (readPlace prog.tags m4 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
          some (ExprState.ret r _, m4, [])) = _
      rw [hflT']; dsimp only [Option.bind]; rw [hadd24]
      simp only [readPlace, hreadT4, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    have hgtTs : applyBinary cfg prog.tags m4 .gt (.int .u64 ts) u64Td.decay (.int .u64 ts0) u64Td.decay =
        some (.int .i32 (if decide ((ts.toNat : Int) > (ts0.toNat : Int)) then 1#32 else 0#32), .int .i32) := by
      change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (ts.toNat : Int)).toNat : Int) >
        ((BitVec.ofInt 64 (ts0.toNat : Int)).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
      rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hgtTs, Option.map]; rfl) ?_
    by_cases hgt : ts.toNat > ts0.toNat
    · have hc : decide ((ts.toNat : Int) > (ts0.toNat : Int)) = true := by simp; omega
      simp only [hc, ↓reduceIte]
      refine WP.of_det rfl ?_ -- branch true
      refine WP.of_det rfl ?_ -- block
      refine WP.of_det rfl ?_ -- expr
      refine WP.of_det rfl ?_ -- assign
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookD]; rfl) ?_
      refine WP.of_det rfl ?_ -- assignLhsF
      refine WP.of_det rfl ?_ -- sub
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookTs, hreadTs4, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_det rfl ?_ -- binLhsF sub
      refine WP.of_det rfl ?_ -- arrow tstamp
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookRl, hreadRl4, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
          guard_true, bind, Option.bind_some]; rfl) ?_
      refine WP.of_exprPure (by
        change ((fieldLayout? prog.tags ratelimTy "tstamp").bind fun (foff, fty) =>
          (readPlace prog.tags m4 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
            some (ExprState.ret r _, m4, [])) = _
        rw [hflT']; dsimp only [Option.bind]; rw [hadd24]
        simp only [readPlace, hreadT4, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
          Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
      let dVal : BitVec 64 := BitVec.ofInt 64 ((ts.toNat : Int) - (ts0.toNat : Int))
      have hsubTs : applyBinary cfg prog.tags m4 .sub (.int .u64 ts) u64Td.decay (.int .u64 ts0) u64Td.decay =
          some (.int .u64 dVal, .int .u64) := by
        change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (ts.toNat : Int)).toNat : Int) -
          ((BitVec.ofInt 64 (ts0.toNat : Int)).toNat : Int))), CTy.int .u64) = _
        rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
      refine WP.of_exprPure (by unfold stepExprPure; simp only [hsubTs, Option.map]; rfl) ?_
      have hSt4D : PCMSt m4 (StackSlotUninit prog.tags bD u64Td ∗
          (StackSlotUninit prog.tags bG u64Td ∗
           StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
           PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
           PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
           PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
           PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts0))) F :=
        hSt4.conseq (by pcm_cancel)
      have hcastD := castVal_int_self m4 u64Td .u64 rfl dVal
      refine WP.assign_stackSlotUninit (sk := .int .u64) rfl rfl rfl rfl hcastD hSt4D ?_
      intro mA hStA
      refine WP.of_det rfl ?_ -- discard
      simp only [List.isEmpty, ↓reduceIte]
      refine WP.of_det rfl ?_ -- blockEnd []
      rw [freeStack_nil mA]
      have hdNe : dVal.toNat ≠ 0 := by
        have hlt264 : ts.toNat < 2 ^ 64 := ts.isLt
        have hdiff : ((ts.toNat : Int) - (ts0.toNat : Int)) = ((ts.toNat - ts0.toNat : Nat) : Int) := by omega
        have hval : dVal.toNat = ts.toNat - ts0.toNat := by
          dsimp only [dVal]; rw [hdiff, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      exact hTail dVal mA hdNe hStA
    · have hc : decide ((ts.toNat : Int) > (ts0.toNat : Int)) = false := by simp; omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine WP.of_det rfl ?_ -- branch false
      refine WP.of_det rfl ?_ -- block
      refine WP.of_det rfl ?_ -- expr
      refine WP.of_det rfl ?_ -- assign
      refine WP.of_exprPure (by
        unfold stepExprPure readPlace
        simp only [hlookD]; rfl) ?_
      refine WP.of_det rfl ?_ -- assignLhsF
      refine WP.of_det rfl ?_ -- lit 1
      have hlit1 : ofIntCast .i32 1 = .int .i32 1#32 := rfl
      have hSt4D : PCMSt m4 (StackSlotUninit prog.tags bD u64Td ∗
          (StackSlotUninit prog.tags bG u64Td ∗
           StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 u64Td (.int .u64 ts) ∗
           PointsToRW prog.tags b o u64Td (.int .u64 burst) ∗
           PointsToRW prog.tags b (o + 8) u64Td (.int .u64 rate) ∗
           PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
           PointsToRW prog.tags b (o + 24) u64Td (.int .u64 ts0))) F :=
        hSt4.conseq (by pcm_cancel)
      have hcast1 : castVal m4 u64Td (.int .i32 1#32) = some (.int .u64 1#64) := rfl
      rw [hlit1]
      refine WP.assign_stackSlotUninit (sk := .int .u64) rfl rfl rfl rfl hcast1 hSt4D ?_
      intro mA hStA
      refine WP.of_det rfl ?_ -- discard
      simp only [List.isEmpty, ↓reduceIte]
      refine WP.of_det rfl ?_ -- blockEnd []
      rw [freeStack_nil mA]
      exact hTail 1#64 mA (by decide) hStA

private theorem ratelim_update_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {p : Val} {ts : BitVec 64}
    (hpre : StructCell prog.tags (LibGlobals os0.errnoBlk m0) m p "nghttp2_ratelim" ∧
      FieldInit prog.tags m p "nghttp2_ratelim" "burst" ∧
      FieldInit prog.tags m p "nghttp2_ratelim" "rate" ∧
      FieldInit prog.tags m p "nghttp2_ratelim" "val" ∧
      FieldInit prog.tags m p "nghttp2_ratelim" "tstamp") :
    ∃ s, callState prog env m os "nghttp2_ratelim_update" [p, .int .u64 ts] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match rv with
         | .void =>
           FieldEq prog.tags m' p "nghttp2_ratelim" "tstamp" (.int .u64 (UInt64.ofBitVec ts).toBitVec) ∧
           FieldInit prog.tags m' p "nghttp2_ratelim" "val"
         | _ => False) ∧
        FramePreserved m m' (writes [p]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  obtain ⟨⟨htc, hdisj⟩, hB, hR, hV, hT⟩ := hpre
  obtain ⟨b, off, blk, rfl, hb, hrw, hin, _⟩ := htc
  have hszS := ratelim_size
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  rw [hszS] at hhi
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi
  have hlim : o + 32 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  have extractFld : ∀ (fld : String) (foff : Nat),
      fieldLayout? linked.tags (.structTy "nghttp2_ratelim") fld = some (foff, u64Td) →
      FieldInit linked.tags m (.ptr b (Int64.ofInt (o : Int))) "nghttp2_ratelim" fld →
      ∃ v : BitVec 64, readVal linked.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) u64Td = some (.int .u64 v) := by
    intro fld foff hfl hfi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfi
    simp only [readField?, hfl, bind, Option.bind] at hv
    have hadd : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff) = Int64.ofInt ((o + foff : Nat) : Int) := by
      rw [int64_ofNat_toInt (by omega), Int.natCast_add]
    rw [hadd] at hv
    have hcan := readVal_canon (sk := .int .u64) rfl hv
    rcases v with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
    exact ⟨bv, hv⟩
  obtain ⟨burst, hvB⟩ := extractFld "burst" 0 ratelim_field_burst hB
  obtain ⟨rate, hvR⟩ := extractFld "rate" 8 ratelim_field_rate hR
  obtain ⟨val, hvV⟩ := extractFld "val" 16 ratelim_field_val hV
  obtain ⟨ts0, hvT⟩ := extractFld "tstamp" 24 ratelim_field_tstamp hT
  have hpd : rangesPairwiseDisjoint [(o, 8), (o + 8, 8), (o + 16, 8), (o + 24, 8)] := by
    refine ⟨?_, ?_, ?_, (fun _ h => by cases h), trivial⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (unfold rangeDisjoint; omega)
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> (unfold rangeDisjoint; omega)
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; unfold rangeDisjoint; omega
  have hbounds : ∀ q ∈ [(o, 8), (o + 8, 8), (o + 16, 8), (o + 24, 8)], q.1 + q.2 ≤ blk.size := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
    (q := Frac.full) hb (Or.inr hall)
    [(o, 8), (o + 8, 8), (o + 16, 8), (o + 24, 8)] hpd hbounds
  have hszU64 : sizeofTy linked.tags u64Td = 8 := sizeofTy_scalar linked.tags (sk := .int .u64) rfl
  have hpB := raw_pointsToRW_of_readVal_gen (sk := .int .u64) rfl hb hrw (by omega) hvB
  have hpR := raw_pointsToRW_of_readVal_gen (sk := .int .u64) rfl hb hrw (by omega) hvR
  have hpV := raw_pointsToRW_of_readVal_gen (sk := .int .u64) rfl hb hrw (by omega) hvV
  have hpT := raw_pointsToRW_of_readVal_gen (sk := .int .u64) rfl hb hrw (by omega) hvT
  rw [hszU64] at hpB hpR hpV hpT
  have hSt0 : PCMSt m ((ratelimUpdateSpec linked.tags).pre (b, o, burst, rate, val, ts0, ts)
      [.ptr b (Int64.ofInt (o : Int)), .int .u64 ts])
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, ratelimUpdateSpec]
    have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗
        (PointsToRaw b o Frac.full (blkSlice blk o 8) ∗
         PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8) ∗
         PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8) ∗
         PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8) ∗ pemp) ⊢
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.full (blkSlice blk o 8)) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 8) Frac.full (blkSlice blk (o + 8) 8)) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 16) Frac.full (blkSlice blk (o + 16) 8)) ∗
        (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 24) Frac.full (blkSlice blk (o + 24) 8)) := by
      refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))).trans ?_
      refine (psep_mono_left (psep_mono_right (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk))))).trans ?_
      refine (psep_mono_left (psep_mono_right (psep_mono_right (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))))).trans ?_
      pcm_cancel
    exact hdup.trans ((psep_mono hpB (psep_mono hpR (psep_mono hpV hpT))).trans
      (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_ratelim_update" = some ratelimTU_fn_nghttp2_ratelim_update := rfl
  have hproto : linked.fnProtos "nghttp2_ratelim_update" = some (.void, [.ptr ratelimTy, u64Td], false) := rfl
  have hminValid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_min_uint64" minU64Spec :=
    fun n => PCMBodyValid.to_fnValid linked_fn_min_u64 ⟨rfl, rfl, rfl⟩ (fun i => min_u64_body (n := i)) n
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_ratelim_update"
      (ratelimUpdateSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => ratelim_update_body ratelim_field_burst ratelim_field_rate ratelim_field_val
        ratelim_field_tstamp (hminValid i) linked_proto_min_u64 enumConst_min_u64 rfl) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_ratelim_update"
      [.ptr b (Int64.ofInt (o : Int)), .int .u64 ts] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_ratelim_update"
      (.fnPtr .void [.ptr ratelimTy, u64Td] false)
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u64 ts, .void)]
      [] .returnVal versionEnv [] m os (.stop .void)) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr ratelimTy, u64Td] false
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u64 ts, .void)] =
      some [.ptr b (Int64.ofInt (o : Int)), .int .u64 ts] := by
    have h1c : castVal m (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) =
        some (.ptr b (Int64.ofInt (o : Int))) := rfl
    have h2c := castVal_int_self m u64Td .u64 rfl ts
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' ((pexists fun (val' : BitVec 64) => PointsToRW linked.tags b (o + 16) u64Td (.int .u64 val')) ∗
          PointsToRW linked.tags b (o + 24) u64Td (.int .u64 ts))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧ rv = .void) := by
    intro n
    refine wp_of_callState_void hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [ratelimUpdateSpec] at hsPost
    obtain ⟨rfl, hsQ⟩ := hsPost.elim_pure_left
    exact ⟨hsQ.drop_left.drop_left, rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hctMin : CalleeTerminates linked strict Libc.ExtStep "nghttp2_min_uint64" :=
    calleeTerminates_internal (fun _ => false) linked_fn_min_u64 rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun g => g == "nghttp2_min_uint64") hd hfn rfl
      (fun p hp => by simp [ratelimTU_fn_nghttp2_ratelim_update] at hp; rcases hp with rfl | rfl <;> rfl)
      (fun sym hsym => by simp at hsym; subst hsym; rfl)
      (fun g hg => by simp at hg; subst hg; exact enumConst_min_u64)
      (fun g hg => by simp at hg; subst hg; exact hctMin) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsVT0, rfl, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  obtain ⟨val', hStVT⟩ := hsVT0.elim_exists_sep
  have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have htoNat : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
  have hrfT : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_ratelim" "tstamp" =
      some (.int .u64 ts) :=
    readField_of_pointsToRW ratelim_field_tstamp hlo'
      (by rw [htoNat]; exact hStVT.conseq (by pcm_frame) :
        PCMSt m' (PointsToRW linked.tags b ((Int64.ofInt (o : Int)).toInt.toNat + 24) u64Td (.int .u64 ts) ∗ _) _)
  have hrfV : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_ratelim" "val" =
      some (.int .u64 val') :=
    readField_of_pointsToRW ratelim_field_val hlo'
      (by rw [htoNat]; exact hStVT :
        PCMSt m' (PointsToRW linked.tags b ((Int64.ofInt (o : Int)).toInt.toNat + 16) u64Td (.int .u64 val') ∗ _) _)
  exact ⟨rfl, ⟨by simpa [FieldEq] using hrfT, by simp [FieldInit, hrfV]⟩, hfr,
    globalsKept_of_framePreserved_writes kept hdisj hfr⟩

/-! ### 3c. `nghttp2_ratelim_drain` -/

private def ratelimDrainSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr ratelimTy, u64Td]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, val, nArg) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .u64 nArg] ∧ o + 32 < ptrDiffLimit⌝ ∗
    PointsToRW tags b (o + 16) u64Td (.int .u64 val)
  post := fun g _ rv =>
    let (b, o, _, _) := g
    ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 (-1#32)⌝ ∗
    pexists fun (val' : BitVec 64) => PointsToRW tags b (o + 16) u64Td (.int .u64 val')

private theorem ratelim_drain_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflV : fieldLayout? prog.tags (.structTy "nghttp2_ratelim") "val" = some (16, u64Td)) :
    PCMBodyValid prog cfg ext n "nghttp2_ratelim_drain"
      ratelimTU_fn_nghttp2_ratelim_drain (ratelimDrainSpec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "rl", ty := .ptr ratelimTy }, { name := "n", ty := u64Td }]
    (.int .i32)
    ratelimTU_fn_nghttp2_ratelim_drain.body
    (ratelimDrainSpec prog.tags).pre (ratelimDrainSpec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual, u64Td]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try cases hblen
  rcases g with ⟨b, o, val, nArg⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, ratelimDrainSpec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1 ha23; injection ha23 with ha2; subst a1; subst a2
  have hflV' : fieldLayout? prog.tags ratelimTy "val" = some (16, u64Td) := by simpa [fieldLayout?, CTy.unqual] using hflV
  have hlookRl : (("n", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_drain" ++ prog.globalEnv)).lookup "rl" = some (b1, .ptr ratelimTy) := rfl
  have hlookN : (("n", b2, u64Td) :: ("rl", b1, .ptr ratelimTy) ::
      (prog.fnStatics "nghttp2_ratelim_drain" ++ prog.globalEnv)).lookup "n" = some (b2, u64Td) := rfl
  have hreadRl : readVal prog.tags m1 b1 0 (.ptr ratelimTy) = some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr ratelimTy) (lty := .ptr ratelimTy) rfl (hSt.conseq (by pcm_frame))
  have hreadN : readVal prog.tags m1 b2 0 u64Td = some (.int .u64 nArg) :=
    PCMSt.read_stackSlot (ty := u64Td) (lty := u64Td) rfl (hSt.conseq (by pcm_frame))
  have hreadVal : readVal prog.tags m1 b (Int64.ofInt ((o + 16 : Nat) : Int)) u64Td = some (.int .u64 val) :=
    PCMSt.readPointsToRW rfl (hSt.conseq (by pcm_frame))
  have hadd16 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  dsimp only [ratelimTU_fn_nghttp2_ratelim_drain]
  refine WP.of_det rfl ?_ -- block
  refine WP.of_det rfl ?_ -- ifStmt
  refine WP.of_det rfl ?_ -- lt
  refine WP.of_det rfl ?_ -- arrow val
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookRl, hreadRl, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflV']; dsimp only [Option.bind]; rw [hadd16]
    simp only [readPlace, hreadVal, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF lt
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlookN, hreadN, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  have hlt : applyBinary cfg prog.tags m1 .lt (.int .u64 val) u64Td.decay (.int .u64 nArg) u64Td.decay =
      some (.int .i32 (if decide ((val.toNat : Int) < (nArg.toNat : Int)) then 1#32 else 0#32), .int .i32) := by
    change some (Val.int .i32 (if decide (((BitVec.ofInt 64 (val.toNat : Int)).toNat : Int) <
      ((BitVec.ofInt 64 (nArg.toNat : Int)).toNat : Int)) then 1#32 else 0#32), CTy.int .i32) = _
    rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hlt, Option.map]; rfl) ?_
  by_cases h : val.toNat < nArg.toNat
  · have hc : decide ((val.toNat : Int) < (nArg.toNat : Int)) = true := by simp; omega
    simp only [hc, ↓reduceIte]
    refine WP.of_det rfl ?_ -- branch true
    refine WP.of_det rfl ?_ -- block
    refine WP.of_det rfl ?_ -- returnStmt
    refine WP.of_det rfl ?_ -- unary neg
    refine WP.of_det rfl ?_ -- lit 1
    have hneg1 : evalUnary .neg (ofIntCast .i32 1) = some (.int .i32 (-1#32), .int .i32) := rfl
    refine WP.of_exprPure (by unfold stepExprPure; simp only [hneg1, Option.map]; rfl) ?_
    have hcastRet := castVal_int_self m1 (.int .i32) .i32 rfl (-1#32)
    simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det (by
      change ((castVal m1 (.int .i32) (.int .i32 (-1#32))).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks
          (((m1.freeStack []).freeStack []).freeStack [b2, b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m1, freeStack_nil m1]
    have hsFree : PCMSt m1 (StackSlot prog.tags b2 u64Td (.int .u64 nArg) ∗
        StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.int .i32 (-1#32) = .int .i32 0#32 ∨ Val.int .i32 (-1#32) = .int .i32 (-1#32)⌝ ∗
          pexists fun (val' : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val'))) F := by
      refine (hSt.conseq (by pcm_cancel :
        (StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags b2 u64Td (.int .u64 nArg) ∗ pemp) ∗
          PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ⊢
        StackSlot prog.tags b2 u64Td (.int .u64 nArg) ∗
          StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val))).conseq ?_
      refine psep_mono_right (psep_mono_right ?_)
      exact psep_pure_intro_left (Or.inr rfl) (pexists_intro val (Entails.refl _))
    have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
    exact hk (.int .i32 (-1#32)) (m1.freeStack [b2, b1]) os hsPost trivial
  · have hc : decide ((val.toNat : Int) < (nArg.toNat : Int)) = false := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_ -- branch false -> nop
    simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    refine WP.of_det rfl ?_ -- stmts: rl->val -= n
    refine WP.of_det rfl ?_ -- expr
    refine WP.of_det rfl ?_ -- assign subEq
    refine WP.of_det rfl ?_ -- arrow val lval
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlookRl, hreadRl, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
        guard_true, bind, Option.bind_some]; rfl) ?_
    refine WP.of_exprPure (by
      change ((fieldLayout? prog.tags ratelimTy "val").bind fun (foff, fty) =>
        (readPlace prog.tags m1 [] .lval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
          some (ExprState.ret r _, m1, [])) = _
      rw [hflV']; dsimp only [Option.bind]; rw [hadd16]; rfl) ?_
    refine WP.of_det rfl ?_ -- assignLhsF subEq
    refine WP.of_exprPure (by
      unfold stepExprPure readPlace
      simp only [hlookN, hreadN, u64Td, CTy.unqual, ModSet.conflicts, List.any_nil,
        Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
    let val' : BitVec 64 := BitVec.ofInt 64 ((val.toNat : Int) - (nArg.toNat : Int))
    have hsub : applyBinary cfg prog.tags m1 .sub (.int .u64 val) u64Td (.int .u64 nArg) u64Td.decay =
        some (.int .u64 val', .int .u64) := by
      change some (Val.int .u64 (BitVec.ofInt 64 (((BitVec.ofInt 64 (val.toNat : Int)).toNat : Int) -
        ((BitVec.ofInt 64 (nArg.toNat : Int)).toNat : Int))), CTy.int .u64) = _
      rw [bv64_ofInt_toNat, bv64_ofInt_toNat]
    obtain ⟨bsV', hencV'⟩ := encodeTyped?_of_canon (ty := u64Td) (sk := .int .u64) (v := .int .u64 val') rfl rfl
    have hStV : PCMSt m1 (PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val) ∗
        (StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
         StackSlot prog.tags b2 u64Td (.int .u64 nArg))) F :=
      hSt.conseq (by pcm_cancel)
    obtain ⟨m3, hwr3, hSt3⟩ := PCMSt.writePointsToRW hStV rfl rfl hencV'
    have hcastV' := castVal_int_self m1 u64Td .u64 rfl val'
    have hwpV' := writePlace_rval (tags := prog.tags) (ty := u64Td) (rty := u64Td) hcastV' hwr3
    refine WP.of_exprPure (by
      unfold stepExprPure
      simp only [ModSet.conflicts, List.any_nil, Bool.not_false, guard_true, assignOpToBin?,
        hreadVal, hsub, hwpV', bind, Option.bind_some]; rfl) ?_
    refine WP.of_det rfl ?_ -- discard
    refine WP.of_det rfl ?_ -- stmts: return 0
    refine WP.of_det rfl ?_ -- returnStmt
    refine WP.of_det rfl ?_ -- lit 0
    have hlit0 : ofIntCast .i32 0 = .int .i32 0#32 := rfl
    have hcastRet := castVal_int_self m3 (.int .i32) .i32 rfl 0#32
    refine WP.of_det (by
      rw [hlit0]
      change ((castVal m3 (.int .i32) (.int .i32 0#32)).map fun cv => DetStep.next
        (.running (.expr (.ret (.rval cv (.int .i32)) fs) ctx []) env blks (m3.freeStack [] |>.freeStack [b2, b1]) os k)) = _
      rw [hcastRet]; rfl) ?_
    rw [freeStack_nil m3]
    have hsFree : PCMSt m3 (StackSlot prog.tags b2 u64Td (.int .u64 nArg) ∗
        StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
        (⌜Val.int .i32 0#32 = .int .i32 0#32 ∨ Val.int .i32 0#32 = .int .i32 (-1#32)⌝ ∗
          pexists fun (vv : BitVec 64) => PointsToRW prog.tags b (o + 16) u64Td (.int .u64 vv))) F := by
      refine (hSt3.conseq (by pcm_cancel :
        PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val') ∗
          (StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
           StackSlot prog.tags b2 u64Td (.int .u64 nArg)) ⊢
        StackSlot prog.tags b2 u64Td (.int .u64 nArg) ∗
          StackSlot prog.tags b1 (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) ∗
          PointsToRW prog.tags b (o + 16) u64Td (.int .u64 val'))).conseq ?_
      refine psep_mono_right (psep_mono_right ?_)
      exact psep_pure_intro_left (Or.inl rfl) (pexists_intro val' (Entails.refl _))
    have hsPost := PCMSt.freeStack_step_slot hsFree (fun h1 => PCMSt.freeStack_step_slot h1 PCMSt.freeStack_empty)
    exact hk (.int .i32 0#32) (m3.freeStack [b2, b1]) os hsPost trivial

private theorem ratelim_drain_call_ok {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {m : Mem} (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) {p : Val} {nArg : BitVec 64}
    (hpre : StructCell prog.tags (LibGlobals os0.errnoBlk m0) m p "nghttp2_ratelim" ∧
      FieldInit prog.tags m p "nghttp2_ratelim" "val") :
    ∃ s, callState prog env m os "nghttp2_ratelim_drain" [p, .int .u64 nArg] = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧
        (match rv with
         | .int .i32 bv => (Int32.ofBitVec bv = 0 ∨ Int32.ofBitVec bv = -1) ∧ FieldInit prog.tags m' p "nghttp2_ratelim" "val"
         | _ => False) ∧
        FramePreserved m m' (writes [p]) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  obtain ⟨⟨htc, hdisj⟩, hV⟩ := hpre
  obtain ⟨b, off, blk, rfl, hb, hrw, hin, _⟩ := htc
  have hszS := ratelim_size
  obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
  rw [hszS] at hhi
  obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
  rw [← hoEq] at hhi
  have hlim : o + 32 < ptrDiffLimit := Nat.lt_of_le_of_lt hhi blk.sizeLt
  have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hlo).symm
  clear hoEq; subst hoffEq
  obtain ⟨vV, hvV⟩ := Option.isSome_iff_exists.mp hV
  rw [readField?, ratelim_field_val] at hvV
  simp only [bind, Option.bind] at hvV
  have hadd16 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (16 : Nat)) = Int64.ofInt ((o + 16 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  rw [hadd16] at hvV
  obtain ⟨val, rfl⟩ : ∃ x, vV = .int .u64 x := by
    have hcan := readVal_canon (sk := .int .u64) rfl hvV
    rcases vV with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
    exact ⟨bv, rfl⟩
  have hall : writes [.ptr b (Int64.ofInt (o : Int))] b := ⟨.ptr b (Int64.ofInt (o : Int)), List.Mem.head _, rfl⟩
  have hSlices := of_frameHalf_disjoint_slices (allowed := writes [.ptr b (Int64.ofInt (o : Int))])
    (q := Frac.full) hb (Or.inr hall) [(o + 16, 8)] ⟨(fun _ h => by cases h), trivial⟩
    (fun q hq => by simp at hq; subst hq; omega)
  have hszU64 : sizeofTy linked.tags u64Td = 8 := sizeofTy_scalar linked.tags (sk := .int .u64) rfl
  have hpV := raw_pointsToRW_of_readVal_gen (sk := .int .u64) rfl hb hrw (by rw [hszU64]; omega) hvV
  rw [hszU64] at hpV
  have hSt0 : PCMSt m ((ratelimDrainSpec linked.tags).pre (b, o, val, nArg)
      [.ptr b (Int64.ofInt (o : Int)), .int .u64 nArg])
      (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) := by
    refine hSlices.conseq ?_
    simp only [slicesProp, ratelimDrainSpec]
    exact (psep_mono_right (psep_emp_right _).mp).trans (hpV.trans (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
  have hfn : linked.fns "nghttp2_ratelim_drain" = some ratelimTU_fn_nghttp2_ratelim_drain := rfl
  have hproto : linked.fnProtos "nghttp2_ratelim_drain" = some (.int .i32, [.ptr ratelimTy, u64Td], false) := rfl
  have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_ratelim_drain"
      (ratelimDrainSpec linked.tags) :=
    fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
      (fun i => ratelim_drain_body ratelim_field_val (n := i)) n
  have hcall : ∃ s, callState linked versionEnv m os "nghttp2_ratelim_drain"
      [.ptr b (Int64.ofInt (o : Int)), .int .u64 nArg] = some s := by
    unfold callState; rw [hproto]; exact ⟨_, rfl⟩
  obtain ⟨s, hcall⟩ := hcall
  refine ⟨s, hcall, ?_⟩
  have hd : stepDet linked strict s = some (.callFn "nghttp2_ratelim_drain"
      (.fnPtr (.int .i32) [.ptr ratelimTy, u64Td] false)
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u64 nArg, .void)]
      [] .returnVal versionEnv [] m os (.stop (.int .i32))) := by
    unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
  have hco : coerceCallArgs m [.ptr ratelimTy, u64Td] false
      [(.ptr b (Int64.ofInt (o : Int)), .void), (.int .u64 nArg, .void)] =
      some [.ptr b (Int64.ofInt (o : Int)), .int .u64 nArg] := by
    have h1c : castVal m (.ptr ratelimTy) (.ptr b (Int64.ofInt (o : Int))) =
        some (.ptr b (Int64.ofInt (o : Int))) := rfl
    have h2c := castVal_int_self m u64Td .u64 rfl nArg
    simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
      beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
      List.reverse, List.reverseAux, bind, Option.bind_some, h1c, h2c, pure, Pure.pure]
  have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
      PCMSt m' (pexists fun (val' : BitVec 64) => PointsToRW linked.tags b (o + 16) u64Td (.int .u64 val'))
        (frameHalfPCM m (writes [.ptr b (Int64.ofInt (o : Int))])) ∧
      (rv = .int .i32 0#32 ∨ rv = .int .i32 (-1#32))) := by
    intro n
    refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
    intro rv m' os' hsPost _
    simp only [ratelimDrainSpec] at hsPost
    obtain ⟨hrv, hsQ⟩ := hsPost.elim_pure_left
    rcases hrv with rfl | rfl
    · exact ⟨.int .i32 0#32, castVal_int_self m' (.int .i32) .i32 rfl 0#32, hsQ, Or.inl rfl⟩
    · exact ⟨.int .i32 (-1#32), castVal_int_self m' (.int .i32) .i32 rfl (-1#32), hsQ, Or.inr rfl⟩
  obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
  have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
  have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
    terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
  refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hsEx, hrv, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
  obtain ⟨val', hsV⟩ := hsEx.elim_exists
  have hlo' : 0 ≤ (Int64.ofInt (o : Int)).toInt := by rw [int64_ofNat_toInt (by omega)]; omega
  have htoNat : (Int64.ofInt (o : Int)).toInt.toNat = o := by rw [int64_ofNat_toInt (by omega)]; simp
  have hrfV : readField? linked.tags m' (.ptr b (Int64.ofInt (o : Int))) "nghttp2_ratelim" "val" =
      some (.int .u64 val') :=
    readField_of_pointsToRW ratelim_field_val hlo'
      (by rw [htoNat]; exact hsV.conseq (psep_emp_right _).mpr :
        PCMSt m' (PointsToRW linked.tags b ((Int64.ofInt (o : Int)).toInt.toNat + 16) u64Td (.int .u64 val') ∗ pemp) _)
  refine ⟨?_, ?_, hfr, globalsKept_of_framePreserved_writes kept hdisj hfr⟩
  · rcases hrv with rfl | rfl <;> exact valHasCTy_i32_ret _
  · rcases hrv with rfl | rfl
    · exact ⟨Or.inl rfl, by simp [FieldInit, hrfV]⟩
    · exact ⟨Or.inr rfl, by simp [FieldInit, hrfV]⟩

theorem ratelim_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ ratelimTUContracts)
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
  simp only [ratelimTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · dsimp only [nghttp2_ratelim_update_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | ⟨tsV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨ts, rfl⟩ : ∃ bv, tsV = .int .u64 bv := by
      simpa [ValHasCTy, CTy.unqual, u64Td] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨s, hcs, hs, ht, hp⟩ := ratelim_update_call_ok hi kept os hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨fun h => absurd h (by decide), h1, h2, h3, h4⟩⟩
  · dsimp only [nghttp2_ratelim_drain_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨p, _ | ⟨nV, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨nArg, rfl⟩ : ∃ bv, nV = .int .u64 bv := by
      simpa [ValHasCTy, CTy.unqual, u64Td] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨s, hcs, hs, ht, hp⟩ := ratelim_drain_call_ok hi kept os hpre
    exact ⟨s, hcs, hs, ht, fun rv m' os' hst =>
      let ⟨h1, h2, h3, h4⟩ := hp rv m' os' hst
      ⟨fun h => absurd h (by decide), h1, h2, h3, h4⟩⟩

/-! ## 4. `lib/nghttp2_extpri.c`: `nghttp2_extpri_to_uint8` -/

private abbrev extpriFields : List (String × CTy) :=
  [("urgency", u32Td), ("inc", .int .i32)]

private abbrev extpriTy : CTy :=
  .typedef "nghttp2_extpri" (.structTy "nghttp2_extpri")

private theorem linked_tags_extpri :
    linked.tags.lookup "nghttp2_extpri" = some (.structDef extpriFields) := rfl

private theorem extpri_field_urgency :
    fieldLayout? linked.tags (.structTy "nghttp2_extpri") "urgency" = some (0, u32Td) :=
  (fieldLayout_struct_eq_fast linked_tags_extpri rfl "urgency").trans rfl

private theorem extpri_field_inc :
    fieldLayout? linked.tags (.structTy "nghttp2_extpri") "inc" = some (4, .int .i32) :=
  (fieldLayout_struct_eq_fast linked_tags_extpri rfl "inc").trans rfl

private def extpriToU8Spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr (.const_ extpriTy)]
  retTy := u8Td
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    let (b, o, urg, inc) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int))] ∧ o + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags b o Frac.half u32Td (.int .u32 urg) ∗
    PointsTo tags b (o + 4) Frac.half (.int .i32) (.int .i32 inc)
  post := fun g _ rv =>
    let (b, o, urg, inc) := g
    ⌜∃ rv8 : BitVec 8, rv = .int .u8 rv8⌝ ∗
    PointsTo tags b o Frac.half u32Td (.int .u32 urg) ∗
    PointsTo tags b (o + 4) Frac.half (.int .i32) (.int .i32 inc)

private theorem extpri_to_u8_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hflU : fieldLayout? prog.tags (.structTy "nghttp2_extpri") "urgency" = some (0, u32Td))
    (hflI : fieldLayout? prog.tags (.structTy "nghttp2_extpri") "inc" = some (4, .int .i32)) :
    PCMBodyValid prog cfg ext n "nghttp2_extpri_to_uint8"
      extpriTU_fn_nghttp2_extpri_to_uint8 (extpriToU8Spec prog.tags) := by
  refine PCMBodyValid.enter_explicit
    [{ name := "extpri", ty := .ptr (.const_ extpriTy) }]
    u8Td
    extpriTU_fn_nghttp2_extpri_to_uint8.body
    (extpriToU8Spec prog.tags).pre (extpriToU8Spec prog.tags).post
    (fun _ _ _ => True) (fun _ _ _ _ _ => True)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp [paramsAllScalar, scalarKind?, CTy.unqual]) ?_
  intro args g F m1 os env blks newBlks fs ctx k Φ hlen _ _ hSt hk
  rcases args with _ | ⟨a1, _ | _⟩ <;> try cases hlen
  have hblen := PCMSt.paramSlots_length hSt
  simp only [List.zip_cons_cons, List.zip_nil_left, List.length_cons, List.length_nil] at hblen
  rcases newBlks with _ | ⟨b1, _ | _⟩ <;> try cases hblen
  rcases g with ⟨b, o, urg, inc⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, ParamSlots, extpriToU8Spec] at hSt ⊢
  obtain ⟨⟨hargs, hlim⟩, hSt⟩ := hSt.elim_pure_sep_right
  injection hargs with ha1; subst a1
  have hflU' : fieldLayout? prog.tags (.const_ extpriTy) "urgency" = some (0, u32Td) := by
    simpa [fieldLayout?, CTy.unqual] using hflU
  have hflI' : fieldLayout? prog.tags (.const_ extpriTy) "inc" = some (4, .int .i32) := by
    simpa [fieldLayout?, CTy.unqual] using hflI
  have hlook : (("extpri", b1, .ptr (.const_ extpriTy)) ::
      (prog.fnStatics "nghttp2_extpri_to_uint8" ++ prog.globalEnv)).lookup "extpri" =
      some (b1, .ptr (.const_ extpriTy)) := rfl
  have hreadP : readVal prog.tags m1 b1 0 (.ptr (.const_ extpriTy)) =
      some (.ptr b (Int64.ofInt (o : Int))) :=
    PCMSt.read_stackSlot (ty := .ptr (.const_ extpriTy)) (lty := .ptr (.const_ extpriTy)) rfl
      (hSt.conseq (by pcm_frame))
  have hreadU : readVal prog.tags m1 b (Int64.ofInt (o : Int)) u32Td = some (.int .u32 urg) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have hreadI : readVal prog.tags m1 b (Int64.ofInt ((o + 4 : Nat) : Int)) (.int .i32) = some (.int .i32 inc) :=
    PCMSt.readVal (hSt.conseq (by pcm_frame))
  have hadd0 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (0 : Nat)) = Int64.ofInt (o : Int) := by
    rw [int64_ofNat_toInt (by omega)]; simp
  have hadd4 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) = Int64.ofInt ((o + 4 : Nat) : Int) := by
    rw [int64_ofNat_toInt (by omega), Int.natCast_add]
  let incU : BitVec 32 := BitVec.ofInt 32 inc.toInt
  have hcastInc : castVal m1 u32Td (.int .i32 inc) = some (.int .u32 incU) := rfl
  have hlit7 : ofIntCast .i32 7 = .int .i32 7#32 := rfl
  let shlV : BitVec 32 := incU <<< 7
  have hshl : applyBinary cfg prog.tags m1 .shl (.int .u32 incU) u32Td (.int .i32 7#32) (.int .i32) =
      some (.int .u32 shlV, .int .u32) := by
    change some (Val.int .u32 (BitVec.ofInt 32 (incU.toNat : Int) <<< 7), CTy.int .u32) = _
    rw [bv32_ofInt_toNat]
  let orV : BitVec 32 := shlV ||| urg
  have hor : applyBinary cfg prog.tags m1 .bitOr (.int .u32 shlV) (.int .u32) (.int .u32 urg) u32Td.decay =
      some (.int .u32 orV, .int .u32) := by
    change some (Val.int .u32 (BitVec.ofInt 32 (shlV.toNat : Int) ||| BitVec.ofInt 32 (urg.toNat : Int)), CTy.int .u32) = _
    rw [bv32_ofInt_toNat, bv32_ofInt_toNat]
  let rv8 : BitVec 8 := BitVec.ofInt 8 (orV.toNat : Int)
  have hcast8 : castVal m1 u8Td (.int .u32 orV) = some (.int .u8 rv8) := rfl
  have hcastRet := castVal_int_self m1 u8Td .u8 rfl rv8
  dsimp only [extpriTU_fn_nghttp2_extpri_to_uint8]
  refine WP.of_det rfl ?_ -- block
  refine WP.of_det rfl ?_ -- returnStmt
  refine WP.of_det rfl ?_ -- cast u8
  refine WP.of_det rfl ?_ -- paren
  refine WP.of_det rfl ?_ -- bitOr
  refine WP.of_det rfl ?_ -- shl
  refine WP.of_det rfl ?_ -- cast u32
  refine WP.of_det rfl ?_ -- arrow inc
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags (.const_ extpriTy) "inc").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflI']; dsimp only [Option.bind]; rw [hadd4]
    simp only [readPlace, hreadI, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hcastInc, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF shl
  refine WP.of_det rfl ?_ -- lit 7
  refine WP.of_exprPure (by unfold stepExprPure; rw [hlit7]; simp only [hshl, Option.map]; rfl) ?_
  refine WP.of_det rfl ?_ -- binLhsF bitOr
  refine WP.of_det rfl ?_ -- arrow urgency
  refine WP.of_exprPure (by
    unfold stepExprPure readPlace
    simp only [hlook, hreadP, CTy.unqual, ModSet.conflicts, List.any_nil, Bool.not_false,
      guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by
    change ((fieldLayout? prog.tags (.const_ extpriTy) "urgency").bind fun (foff, fty) =>
      (readPlace prog.tags m1 [] .rval b (Int64.ofInt ((Int64.ofInt (o : Int)).toInt + foff)) fty).bind fun r =>
        some (ExprState.ret r _, m1, [])) = _
    rw [hflU']; dsimp only [Option.bind]; rw [hadd0]
    simp only [readPlace, hreadU, u32Td, CTy.unqual, ModSet.conflicts, List.any_nil,
      Bool.not_false, guard_true, bind, Option.bind_some]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hor, Option.map]; rfl) ?_
  refine WP.of_exprPure (by unfold stepExprPure; simp only [hcast8, Option.map]; rfl) ?_
  simp only [List.isEmpty, ↓reduceIte]
  refine WP.of_det (by
    change ((castVal m1 u8Td (.int .u8 rv8)).map fun cv => DetStep.next
      (.running (.expr (.ret (.rval cv u8Td) fs) ctx []) env blks (m1.freeStack [] |>.freeStack [b1]) os k)) = _
    rw [hcastRet]; rfl) ?_
  rw [freeStack_nil m1]
  have hsFree : PCMSt m1 (StackSlot prog.tags b1 (.ptr (.const_ extpriTy)) (.ptr b (Int64.ofInt (o : Int))) ∗
      (⌜∃ r8 : BitVec 8, Val.int .u8 rv8 = .int .u8 r8⌝ ∗
        PointsTo prog.tags b o Frac.half u32Td (.int .u32 urg) ∗
        PointsTo prog.tags b (o + 4) Frac.half (.int .i32) (.int .i32 inc))) F := by
    refine (hSt.conseq (by pcm_cancel :
      (StackSlot prog.tags b1 (.ptr (.const_ extpriTy)) (.ptr b (Int64.ofInt (o : Int))) ∗ pemp) ∗
        PointsTo prog.tags b o Frac.half u32Td (.int .u32 urg) ∗
        PointsTo prog.tags b (o + 4) Frac.half (.int .i32) (.int .i32 inc) ⊢
      StackSlot prog.tags b1 (.ptr (.const_ extpriTy)) (.ptr b (Int64.ofInt (o : Int))) ∗
        (PointsTo prog.tags b o Frac.half u32Td (.int .u32 urg) ∗
         PointsTo prog.tags b (o + 4) Frac.half (.int .i32) (.int .i32 inc)))).conseq ?_
    exact psep_mono_right (psep_pure_intro_left ⟨rv8, rfl⟩ (Entails.refl _))
  have hsPost := PCMSt.freeStack_step_slot hsFree PCMSt.freeStack_empty
  exact hk (.int .u8 rv8) (m1.freeStack [b1]) os hsPost trivial

theorem extpri_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ extpriTUContracts)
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
  simp only [extpriTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only [nghttp2_extpri_to_uint8_contract] at hlen hty hpre ⊢
  rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
  obtain ⟨hU, hI⟩ := hpre
  obtain ⟨vU, hvU⟩ := Option.isSome_iff_exists.mp hU
  obtain ⟨vI, hvI⟩ := Option.isSome_iff_exists.mp hI
  rcases p with _ | _ | _ | ⟨b, off⟩ | _ | _ | _
  · simp [readField?] at hvU
  · simp [readField?] at hvU
  · simp [readField?] at hvU
  · rw [readField?, extpri_field_urgency] at hvU
    rw [readField?, extpri_field_inc] at hvI
    simp only [bind, Option.bind] at hvU hvI
    obtain ⟨blk, bsU, hb, hloU, hhiU, _, _, hencU⟩ := readVal_to_raw (sk := .int .u32) rfl hvU
    obtain ⟨blk', bsI, hb', _, hhiI, _, _, hencI⟩ := readVal_to_raw (sk := .int .i32) rfl hvI
    rw [hb, Option.some.injEq] at hb'; subst hb'
    have hlenU : bsU.length = 4 :=
      (encodeTyped?_length linked.tags hencU).1.trans (sizeofTy_scalar linked.tags (sk := .int .u32) rfl)
    have hlenI : bsI.length = 4 :=
      (encodeTyped?_length linked.tags hencI).1.trans (sizeofTy_scalar linked.tags (sk := .int .i32) rfl)
    have hadd0 : Int64.ofInt (off.toInt + (0 : Nat)) = off := by simp
    rw [hadd0] at hloU hhiU hvU
    obtain ⟨o, hoEq⟩ : ∃ o : Nat, o = off.toInt.toNat := ⟨_, rfl⟩
    rw [← hoEq, hlenU] at hhiU
    have hoffEq : off = Int64.ofInt (o : Int) := by rw [hoEq]; exact (int64_ofInt_toInt_toNat hloU).symm
    clear hoEq; subst hoffEq
    have hlim4 : o + 4 < ptrDiffLimit := Nat.lt_of_le_of_lt (by omega) blk.sizeLt
    have hadd4 : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (4 : Nat)) = Int64.ofInt ((o + 4 : Nat) : Int) := by
      rw [int64_ofNat_toInt (by omega), Int.natCast_add]
    rw [hadd4] at hhiI hvI
    have ho4 : (Int64.ofInt ((o + 4 : Nat) : Int)).toInt = ((o + 4 : Nat) : Int) :=
      int64_ofNat_toInt hlim4
    rw [ho4, Int.toNat_natCast, hlenI] at hhiI
    have hlim : o + 8 < ptrDiffLimit := Nat.lt_of_le_of_lt hhiI blk.sizeLt
    obtain ⟨urg, rfl⟩ : ∃ x, vU = .int .u32 x := by
      have hcan := readVal_canon (sk := .int .u32) rfl hvU
      rcases vU with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
      exact ⟨bv, rfl⟩
    obtain ⟨inc, rfl⟩ : ∃ x, vI = .int .i32 x := by
      have hcan := readVal_canon (sk := .int .i32) rfl hvI
      rcases vI with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _ <;> try cases hcan
      exact ⟨bv, rfl⟩
    have hpd : rangesPairwiseDisjoint [(o, 4), (o + 4, 4)] := by
      refine ⟨?_, (fun _ h => by cases h), trivial⟩
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; unfold rangeDisjoint; omega
    have hbounds : ∀ q ∈ [(o, 4), (o + 4, 4)], q.1 + q.2 ≤ blk.size := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> omega
    have hSlices := of_frameHalf_disjoint_slices (allowed := writes []) (q := Frac.half) hb (Or.inl rfl)
      [(o, 4), (o + 4, 4)] hpd hbounds
    have hszU32 : sizeofTy linked.tags u32Td = 4 := sizeofTy_scalar linked.tags (sk := .int .u32) rfl
    have hszI32 : sizeofTy linked.tags (.int .i32) = 4 := sizeofTy_scalar linked.tags (sk := .int .i32) rfl
    have hpU := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .u32) rfl hb (by rw [hszU32]; omega) hvU
    have hpI := raw_pointsTo_of_readVal_gen (q := Frac.half) (sk := .int .i32) rfl hb (by rw [hszI32]; omega) hvI
    rw [hszU32] at hpU; rw [hszI32] at hpI
    have hSt0 : PCMSt m ((extpriToU8Spec linked.tags).pre (b, o, urg, inc) [.ptr b (Int64.ofInt (o : Int))])
        (frameHalfPCM m (writes [])) := by
      refine hSlices.conseq ?_
      simp only [slicesProp, extpriToU8Spec]
      have hdup : BlockInfo b (BlockMeta.ofBlock blk) ∗
          (PointsToRaw b o Frac.half (blkSlice blk o 4) ∗
           PointsToRaw b (o + 4) Frac.half (blkSlice blk (o + 4) 4) ∗ pemp) ⊢
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b o Frac.half (blkSlice blk o 4)) ∗
          (BlockInfo b (BlockMeta.ofBlock blk) ∗ PointsToRaw b (o + 4) Frac.half (blkSlice blk (o + 4) 4)) := by
        refine (psep_mono_left (duplicable_dup (BlockInfo b (BlockMeta.ofBlock blk)))).trans ?_
        pcm_cancel
      exact hdup.trans ((psep_mono hpU hpI).trans (psep_pure_intro_left ⟨trivial, hlim⟩ (Entails.refl _)))
    have hfn : linked.fns "nghttp2_extpri_to_uint8" = some extpriTU_fn_nghttp2_extpri_to_uint8 := rfl
    have hproto : linked.fnProtos "nghttp2_extpri_to_uint8" = some (u8Td, [.ptr (.const_ extpriTy)], false) := rfl
    have hvalid : ∀ n, PCMFnValid linked strict ng2ExtNoAlloc n "nghttp2_extpri_to_uint8"
        (extpriToU8Spec linked.tags) :=
      fun n => PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩
        (fun i => extpri_to_u8_body extpri_field_urgency extpri_field_inc (n := i)) n
    have hcall : ∃ s, callState linked versionEnv m os "nghttp2_extpri_to_uint8"
        [.ptr b (Int64.ofInt (o : Int))] = some s := by
      unfold callState; rw [hproto]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hd : stepDet linked strict s = some (.callFn "nghttp2_extpri_to_uint8"
        (.fnPtr u8Td [.ptr (.const_ extpriTy)] false) [(.ptr b (Int64.ofInt (o : Int)), .void)]
        [] .returnVal versionEnv [] m os (.stop u8Td)) := by
      unfold callState at hcall; rw [hproto] at hcall; injection hcall with hs; subst hs; rfl
    have hco : coerceCallArgs m [.ptr (.const_ extpriTy)] false [(.ptr b (Int64.ofInt (o : Int)), .void)] =
        some [.ptr b (Int64.ofInt (o : Int))] := by
      have h1c : castVal m (.ptr (.const_ extpriTy)) (.ptr b (Int64.ofInt (o : Int))) =
          some (.ptr b (Int64.ofInt (o : Int))) := rfl
      simp only [coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        beq_self_eq_true, guard_true, List.zip, List.zipWith, List.mapM, List.mapM.loop,
        List.reverse, List.reverseAux, bind, Option.bind_some, h1c, pure, Pure.pure]
    have hwp : ∀ n, WP linked strict ng2ExtNoAlloc n s (fun rv m' _ =>
        PCMSt m' pemp (frameHalfPCM m (writes [])) ∧ ∃ rv8 : BitVec 8, rv = .int .u8 rv8) := by
      intro n
      refine wp_of_callState_val hd (hvalid n) rfl hco hSt0 trivial rfl ?_
      intro rv m' os' hsPost _
      simp only [extpriToU8Spec] at hsPost
      obtain ⟨⟨rv8, rfl⟩, hRest⟩ := hsPost.elim_pure_left
      exact ⟨.int .u8 rv8, castVal_int_self m' u8Td .u8 rfl rv8, hRest.pemp_of_any, rv8, rfl⟩
    obtain ⟨hsafeR, hpostR⟩ := adequacy_frameHalf_call hd ng2ExtNoAlloc_oob (ng2ExtNoAlloc_newBlocksOk _) hwp
    have hsafe : Safe linked strict Libc.ExtStep s := PCM.safe_of_safe_restrict hsafeR
    have hterm : TerminatesSafely linked strict Libc.ExtStep s :=
      terminatesSafely_of_safe_call (fun _ => false) hd hfn rfl
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hsafe
    refine ⟨hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨_, ⟨rv8, rfl⟩, hfr⟩ := hpostR rv m' os' (star_restrict_of_star hsafeR hstar)
    exact ⟨fun h => absurd h (by decide), valHasCTy_u8_ret rv8, trivial,
      framePreserved_false_of_writes_nil hfr, globalsKept_of_framePreserved_empty kept hfr⟩
  · simp [readField?] at hvU
  · simp [readField?] at hvU
  · simp [readField?] at hvU

end Nghttp2.Proof.Simple