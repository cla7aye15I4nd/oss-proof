import Libpsl.Proof.Spec

/-!
# `GetNextOffset` (`Libpsl.Proof.GetNextOffset`)
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem sizeT_size (tags : TypeEnv) :
    sizeofTy tags (CTy.typedef "size_t" (CTy.int IntKind.u64)) = 8 := by
  unfold sizeofTy; simp [sizeofAux_typedef, sizeofAux_int, IntKind.bytes, IntKind.bits]

theorem sizeT_align (tags : TypeEnv) :
    alignofTy tags (CTy.typedef "size_t" (CTy.int IntKind.u64)) = 8 := by
  unfold alignofTy; simp [alignofAux_typedef, alignofAux_int, IntKind.align, IntKind.bytes, IntKind.bits]

theorem Region.len_lt {m : Mem} {b : BlockId} {o0 : Int64} {len : Nat} (h : Region m b o0 len) :
    (len : Int) < 2 ^ 63 := by
  obtain ⟨blk, _, h0, hle, _⟩ := h
  have := blk.sizeLt
  rw [ptrDiffLimit_val] at this
  omega

theorem bv64_toInt_ofInt {x : Int} (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) :
    (BitVec.ofInt IntKind.i64.bits x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> simp only [IntKind.bits] <;> omega

theorem vcSwitchCont_of {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost} {s1 : SymState}
    {iv : Int} {body tgt : AnnStmt} (h : AnnStmt.findSwitchAnnTarget iv body = some tgt)
    (hk : vcStmtGen strict prog cfg contracts baseEnv retTy { k with onBreak := k.normal } s1 tgt) :
    vcSwitchCont strict prog cfg contracts baseEnv retTy k s1 iv body
      (AnnStmt.findSwitchAnnTarget iv body) := by
  rw [h]
  exact ⟨by rw [AnnStmt.findSwitchAnnTarget_erase, h]; rfl, hk⟩

/-- Returning `0` without writing. -/
theorem gnoPost_zero (m : Mem) (args : List Val) : gnoPost m args (.int .i32 0) m :=
  ⟨0, rfl, fun _ _ _ _ => ⟨Frame.refl _ _, fun _ _ _ p o _ h =>
    ⟨p, o, h.2.2.2.2.1, Nat.le_refl o, h.2.2.2.2.2.1, fun h0 => absurd rfl h0, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩⟩⟩

theorem gno_vcFn {prog : Prog} {bt : BlockId} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetNextOffset
      (annotateCStmt {} lookupTU_fn_GetNextOffset.body)
      (fun m _ args => gnoPre m args) (fun m os args rv m' os' => os' = os ∧ gnoPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨pB, oB, gb, g0, L, p, o, rfl, hsh⟩ := hpre
  obtain ⟨hpo, hpg, hog, hg, hp, ho, hcp, hco⟩ := id hsh
  obtain ⟨blkP, hbP, hpermP, hinP, halP, hrdP⟩ := id hcp
  obtain ⟨blkO, hbO, hpermO, hinO, halO, hrdO⟩ := id hco
  obtain ⟨eb, henv⟩ := hP.env
  dsimp only [lookupTU_fn_GetNextOffset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [henv]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [sizeT_size, sizeT_align]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, by rw [ptrDiffLimit_val]; decide, by decide,
    ⟨blkP, hbP⟩, ?_⟩
  rw [hrdP]
  simp only [bp]
  vc_unfold
  rw [hg.bp_beq hp (Nat.le_refl L)]
  by_cases hpL : p = L
  · subst hpL
    simp only [decide_true, ↓reduceIte]
    exact ⟨fun _ => gnoPost_zero _ _, fun h => absurd (by decide) h⟩
  simp only [hpL, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  have hrdP' := hrdP prog.tags
  simp only [bp] at hrdP'
  vc_unfold
  refine ⟨⟨blkP, hbP⟩, ?_⟩
  rw [hrdP']
  dsimp only
  have hd : evalPtrDiff strictPointerConfig prog.tags m (bp gb g0 L) (bp gb g0 p) (CTy.int IntKind.u8).const_ =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((L : Int) - p))) :=
    hg.ptrDiff (sizeofTy_const_byte _ _ rfl) (Nat.le_refl L) hp
  simp only [bp] at hd
  rw [vcBinary_ptrDiff rfl rfl hd ⟨_, _, rfl⟩]
  vc_unfold
  have hLlt := hg.len_lt
  have h3 : (BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 3).toInt).toInt = 3 := by decide
  rw [bv64_toInt_ofInt (by omega) (by omega), h3]
  by_cases hL3 : (L : Int) - p < 3
  · simp only [hL3, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [SymState.exitFn_of_stack_nil]
    exact gnoPost_zero _ _
  simp only [hL3, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  vc_unfold
  refine ⟨⟨blkP, hbP⟩, ?_⟩
  rw [hrdP']
  dsimp only
  vc_unfold
  have hp3 : p + 3 ≤ L := by omega
  obtain ⟨bv0, hbv0⟩ := hg.readByte (tags := prog.tags) (i := p) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
  obtain ⟨blkG, hbG, _⟩ := id hg
  refine ⟨⟨blkG, hbG⟩, ?_⟩
  rw [hbv0]
  vc_unfold
  have hadd0 := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := 0)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  have hadd1 := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := 1)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  have hadd2 := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := 2)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  simp only [bp, Nat.add_zero, Nat.cast_ofNat, Int.natCast_zero, Nat.cast_one] at hadd0 hadd1 hadd2
  obtain ⟨bv1, hbv1⟩ := hg.readByte (tags := prog.tags) (i := p + 1) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
  obtain ⟨bv2, hbv2⟩ := hg.readByte (tags := prog.tags) (i := p + 2) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
  refine ⟨_, _, rfl, ?_⟩
  generalize (BitVec.ofInt IntKind.i32.bits ↑bv0.toNat &&& BitVec.ofInt IntKind.i32.bits 96).toInt = iv
  rcases (show iv = 96 ∨ iv = 64 ∨ (iv ≠ 96 ∧ iv ≠ 64) by omega) with rfl | rfl | ⟨h96, h64⟩
  · refine vcSwitchCont_of rfl ?_
    vc_unfold
    vc_unfold
    vc_unfold
    refine ⟨⟨blkP, hbP⟩, ?_⟩
    rw [hrdP']
    dsimp only
    rw [hadd0]
    dsimp only
    refine ⟨⟨blkG, hbG⟩, ?_⟩
    rw [hbv0]
    vc_unfold
    done
  · refine vcSwitchCont_of rfl ?_
    vc_unfold
    done
  · have e1 : ((96 : Int) == iv) = false := beq_eq_false_iff_ne.mpr (Ne.symm h96)
    have e2 : ((64 : Int) == iv) = false := beq_eq_false_iff_ne.mpr (Ne.symm h64)
    refine vcSwitchCont_of ?_ ?_
    · dsimp only [AnnStmt.findSwitchAnnTarget, AnnStmt.findSwitchAnn, AnnStmt.findSwitchAnnList,
        Option.orElse, Option.map, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
      rw [e1, e2]
      rfl
    vc_unfold
    done

end Libpsl.Proof
