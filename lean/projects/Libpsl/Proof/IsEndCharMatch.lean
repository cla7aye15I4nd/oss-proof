import Libpsl.Proof.Spec

/-!
# `IsEndCharMatch` (`Libpsl.Proof.IsEndCharMatch`)

`*offset` is read only after `offset >= end` failed; the callee gets `*offset ^ 0x80` as a byte.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem isEndCharMatch_vcFn {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "IsMatchUnchecked" = some sp ∧
      SpecIs sp lookupTU_fn_IsMatchUnchecked (imuPre bt) (fun m _ rv m' => PureIntPost m rv m')) :
    vcFn prog strictPointerConfig specs lookupTU_fn_IsEndCharMatch
      (annotateCStmt {} lookupTU_fn_IsEndCharMatch.body)
      (fun m _ args => matchPre bt m args) (fun m os args rv m' os' => os' = os ∧ matchPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨htab, gb, g0, L, i, kb, k0, KL, j, mb, rfl, hg, hi, hk, hj, hmb⟩ := hpre
  have hstat := hP.statics "IsEndCharMatch"
  obtain ⟨sp, hsp, hsym, hpty, hrty, hva, hpre_eq, hpost_eq⟩ := hspec
  dsimp only [lookupTU_fn_IsEndCharMatch, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  refine ⟨by simp [bp], by simp [bp], ?_⟩
  have hcmp := hg.ptrCmp (op := .ge) hi (Nat.le_refl L) (by simp)
  by_cases hge : L ≤ i
  · have hc : cmpOrd .ge (i : Int) (L : Int) = true := by simp [cmpOrd]; omega
    rw [hc] at hcmp
    rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
    vc_unfold
    exact ⟨fun _ => ⟨MemUnchanged.refl m, _, rfl, fun h => absurd rfl h⟩, fun h => absurd (by decide) h⟩
  have hiL : i < L := by omega
  have hc : cmpOrd .ge (i : Int) (L : Int) = false := by simp [cmpOrd]; omega
  rw [hc] at hcmp
  rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
  vc_unfold
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  have hen := hP.enum_none_of_mem (by simp [lookupFunctionNames] : "IsMatchUnchecked" ∈ lookupFunctionNames)
  have hno := hP.noFunctionShadow "IsMatchUnchecked"
    (by simp [lookupFunctionNames] : "IsMatchUnchecked" ∈ lookupFunctionNames)
  have hpr : prog.fnProtos "IsMatchUnchecked" =
      some (lookupTU_fn_IsMatchUnchecked.retTy, lookupTU_fn_IsMatchUnchecked.params.map (·.ty), false) := by
    rw [hP.proto_of_mem (by simp [lookupFunctionNames] : "IsMatchUnchecked" ∈ lookupFunctionNames)]; rfl
  simp only [hen, hpr, hsp, hno, Option.map_some]
  refine ⟨hsym, by rw [hrty], by rw [hpty], by rw [hva]; rfl, ?_⟩
  vc_unfold
  simp only [bp]
  vc_unfold
  obtain ⟨bv, hbv⟩ := hg.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hiL rfl rfl rfl
  refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
  rw [hbv]
  vc_unfold
  have hmbu : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hmbu, ?_⟩
  generalize BitVec.ofInt IntKind.i32.bits ↑bv.toNat ^^^ BitVec.ofInt IntKind.i32.bits 128 = x
  have hco : ∃ u, Sem.coerceCallArgs m sp.paramTys sp.variadic
      [(Val.int IntKind.i32 x, CTy.int IntKind.i32),
        (Val.ptr kb (Int64.ofInt (k0.toInt + ↑j)), (CTy.int IntKind.i8).const_.ptr),
        (mb, (CTy.int IntKind.i8).const_.ptr)] =
      some [.int .u8 u, .ptr kb (Int64.ofInt (k0.toInt + ↑j)), mb] := by
    rw [hpty, hva]
    rcases hmb with rfl | ⟨b, o, rfl⟩ <;>
      simp [lookupTU_fn_IsMatchUnchecked, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed]
  obtain ⟨u, hco⟩ := hco
  rw [hco, hpre_eq, hpost_eq]
  refine ⟨⟨htab, u, kb, k0, KL, j, mb, rfl, hk, hj, hmb⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨rfl, hmu, r, rfl⟩ := hpost
  vc_unfold
  refine ⟨hmu, r, rfl, fun _ => ⟨gb, _, _, _, rfl, ?_⟩⟩
  rw [hg.toInt (Nat.le_of_lt hiL), hg.toInt (Nat.le_refl L)]
  omega

/-- The `CallSpec` of `IsEndCharMatch`. -/
def isEndCharMatchSpec {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt)
    {specs : SpecEnv prog strictPointerConfig libcExt}
    (hspec : ∃ sp, specs "IsMatchUnchecked" = some sp ∧
      SpecIs sp lookupTU_fn_IsMatchUnchecked (imuPre bt) (fun m _ rv m' => PureIntPost m rv m')) :
    CallSpec prog strictPointerConfig libcExt :=
  mkSpec (specs := specs) lookupTU_fn_IsEndCharMatch _ (matchPre bt) matchPost (fun _ => [])
    (by rw [hP.fn_of_mem (by change "IsEndCharMatch" ∈ lookupFunctionNames; simp [lookupFunctionNames])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_IsEndCharMatch, List.mem_cons, List.not_mem_nil,
      or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl) (Or.inl rfl)
    (fun _ _ _ _ _ hle hblks hq => ⟨⟨Nat.le_trans hq.1.1 hle, fun b => (hblks b).trans (hq.1.2 b)⟩, hq.2⟩)
    (fun _ _ _ _ hslot ⟨ht, gb, g0, L, i, kb, k0, KL, j, mb, h1, hg, hi, hk, hj, hmb⟩ =>
      ⟨Region.of_slot hslot ht, gb, g0, L, i, kb, k0, KL, j, mb, h1, Region.of_slot hslot hg, hi,
        Region.of_slot hslot hk, hj, hmb⟩)
    (fun _ _ _ _ _ _ hslot _ hq =>
      ⟨MemUnchanged.post_drop hslot.next_le hslot.abs_clean hslot.agree hq.1, hq.2⟩)
    (fun _ _ _ _ _ hq => Frame.of_memUnchanged _ hq.1)
    (fun _ _ _ _ h => by cases h)
    (isEndCharMatch_vcFn hP hspec)

end Libpsl.Proof
