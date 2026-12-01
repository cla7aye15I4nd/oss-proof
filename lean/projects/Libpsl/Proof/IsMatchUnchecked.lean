import Libpsl.Proof.Spec

/-!
# `IsMatchUnchecked` (`Libpsl.Proof.IsMatchUnchecked`)

`*key` is inside the key (`j < KL`); `multibyte_start` is only compared, never dereferenced.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem imu_vcFn {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) :
    vcFn prog strictPointerConfig specs lookupTU_fn_IsMatchUnchecked
      (annotateCStmt {} lookupTU_fn_IsMatchUnchecked.body)
      (fun m _ args => imuPre bt m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  intro m os args _ _ hpre
  obtain ⟨htab, c, kb, k0, KL, j, mb, rfl, hk, hj, hmb⟩ := hpre
  have hstat := hP.statics "IsMatchUnchecked"
  obtain ⟨sp, hsp, hsym, hpty, hrty, hva, hpre_eq, hpost_eq⟩ := hspec
  dsimp only [lookupTU_fn_IsMatchUnchecked, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  have hmbu : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hmbu, ?_⟩
  rcases hmb with rfl | ⟨b, o, rfl⟩
  · vc_unfold
    have hen := hP.enum_none_of_mem (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)
    have hno := hP.noFunctionShadow "GetMultibyteLength"
      (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)
    have hpr : prog.fnProtos "GetMultibyteLength" =
        some (lookupTU_fn_GetMultibyteLength.retTy,
          lookupTU_fn_GetMultibyteLength.params.map (·.ty), false) := by
      rw [hP.proto_of_mem (by simp [lookupFunctionNames] : "GetMultibyteLength" ∈ lookupFunctionNames)]; rfl
    simp only [hen, hpr, hsp, hno, Option.map_some]
    refine ⟨hsym, by rw [hrty], by rw [hpty], by rw [hva]; rfl, ?_⟩
    simp only [bp]
    vc_unfold
    obtain ⟨bv, hbv⟩ := hk.readByte (tags := prog.tags) (el := (CTy.int IntKind.i8).const_) hj rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hk; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv]
    vc_unfold
    have hco : Sem.coerceCallArgs m sp.paramTys sp.variadic
        [(Val.int IntKind.i8 bv, CTy.int IntKind.i8)] = some [.int .i8 bv] := by
      rw [hpty, hva]
      simp [lookupTU_fn_GetMultibyteLength, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    rw [hco, hpre_eq, hpost_eq]
    refine ⟨⟨htab, bv, rfl⟩, fun rv m' os' hpost => ?_⟩
    obtain ⟨rfl, hmu, r, rfl⟩ := hpost
    vc_unfold
    refine ⟨fun _ => ⟨hmu, _, rfl⟩, fun _ => ?_⟩
    have hk' := Region.of_blocks_eq (hmu.2 kb) hk
    obtain ⟨bv', hbv'⟩ := hk'.readByte (tags := prog.tags) (el := (CTy.int IntKind.i8).const_) hj rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hk'; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv']
    vc_unfold
    exact ⟨hmu, _, rfl⟩
  · vc_unfold
    simp only [bp]
    rw [vcBinary_ptr_ptr_eq]
    refine ⟨⟨by simp, ?_⟩, fun h => absurd trivial h⟩
    have ht : ((CTy.int IntKind.i8).const_.ptr.isPtr) = true := rfl
    simp only [ht, Bool.true_or, ↓reduceIte]
    obtain ⟨bv, hbv⟩ := hk.readByte (tags := prog.tags) (el := (CTy.int IntKind.i8).const_) hj rfl rfl rfl
    have hkb : ∃ blk, m.blocks kb = some blk := by obtain ⟨blk, hb, _⟩ := hk; exact ⟨blk, hb⟩
    vc_unfold
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · vc_unfold
      vc_unfold
      refine ⟨hkb, ?_⟩
      rw [hbv]
      vc_unfold
      exact ⟨MemUnchanged.refl m, _, rfl⟩
    · vc_unfold
      vc_unfold
      refine ⟨hkb, ?_⟩
      rw [hbv]
      vc_unfold
      exact ⟨MemUnchanged.refl m, _, rfl⟩

/-- The `CallSpec` of `IsMatchUnchecked`. -/
def imuSpec {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) :
    CallSpec prog strictPointerConfig libcExt :=
  mkPureSpec (specs := specs) lookupTU_fn_IsMatchUnchecked _ (imuPre bt)
    (fun _ rv => ∃ r, rv = .int .i32 r)
    (by rw [hP.fn_of_mem (by change "IsMatchUnchecked" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_IsMatchUnchecked, List.mem_cons, List.not_mem_nil,
      or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl) rfl
    (fun _ _ _ _ hslot ⟨ht, c, kb, k0, KL, j, mb, h1, hk, hj, hmb⟩ =>
      ⟨Region.of_slot hslot ht, c, kb, k0, KL, j, mb, h1, Region.of_slot hslot hk, hj, hmb⟩)
    (imu_vcFn hP hspec)

theorem imuSpec_is {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "GetMultibyteLength" = some sp ∧
      SpecIs sp lookupTU_fn_GetMultibyteLength (gmlPre bt)
        (fun m _ rv m' => MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) :
    SpecIs (imuSpec hP hspec) lookupTU_fn_IsMatchUnchecked (imuPre bt)
      (fun m _ rv m' => PureIntPost m rv m') :=
  mkPureSpec_is

end Libpsl.Proof
