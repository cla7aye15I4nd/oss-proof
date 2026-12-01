import Libpsl.Proof.NextPos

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

/-- The signed C left shift is defined for every possible input byte. -/
private def validShift (v : Int) (shift : Nat) : Prop :=
  0 ≤ (BitVec.ofInt 32 shift).toInt ∧ (BitVec.ofInt 32 shift).toInt < 32 ∧
  0 ≤ v ∧ decide (IntKind.i32.minVal ≤ v * 2 ^ (BitVec.ofInt 32 shift).toInt.toNat) = true ∧
    decide (v * 2 ^ (BitVec.ofInt 32 shift).toInt.toNat ≤ IntKind.i32.maxVal) = true

private theorem shiftMasked16 :
    ∀ b : BitVec 8, validShift (BitVec.ofInt 32 b.toNat &&& BitVec.ofInt 32 31).toInt 16 := by
  unfold validShift
  decide

private theorem shiftMasked8 :
    ∀ b : BitVec 8, validShift (BitVec.ofInt 32 b.toNat &&& BitVec.ofInt 32 31).toInt 8 := by
  unfold validShift
  decide

private theorem shiftByte8 : ∀ b : BitVec 8, validShift b.toNat 8 := by
  unfold validShift
  decide

/-- Rebasing a valid region preserves its distance to the same end pointer. -/
private theorem remaining_eq {m : Mem} {b b' : BlockId} {g g' : Int64} {L L' i i' : Nat}
    (h : Region m b g L) (h' : Region m b' g' L') (hi : i ≤ L) (hi' : i' ≤ L')
    (he : bp b g L = bp b' g' L') (hc : bp b g i = bp b' g' i') : L - i = L' - i' := by
  simp only [bp, Val.ptr.injEq] at he hc
  have h1 := congrArg Int64.toInt he.2
  have h2 := congrArg Int64.toInt hc.2
  rw [h.toInt (Nat.le_refl L), h'.toInt (Nat.le_refl L')] at h1
  rw [h.toInt hi, h'.toInt hi'] at h2
  omega

/-- The updated cells meet the postcondition for every valid description of the caller's graph. -/
private theorem gnoPost_advance {m m' : Mem} {pB oB gb : BlockId} {g0 : Int64}
    {L p o dp d : Nat} (h : GNOShape m pB oB gb g0 L p o) (hpos : 0 < dp)
    (hp' : p + dp ≤ L) (ho' : o + d ≤ L) (hfr : Frame m m' [pB, oB])
    (hcP : Cell m' pB u8p (bp gb g0 (p + dp))) (hcO : Cell m' oB u8p (bp gb g0 (o + d))) :
    gnoPost m [.ptr pB 0, bp gb g0 L, .ptr oB 0] (.int .i32 1) m' := by
  refine ⟨1, rfl, fun pB' oB' e he => ?_⟩
  simp only [List.cons.injEq, Val.ptr.injEq] at he
  obtain ⟨⟨rfl, -⟩, rfl, ⟨rfl, -⟩, -⟩ := he
  refine ⟨hfr, fun gb' g0' L' p' o' he h' => ?_⟩
  obtain ⟨-, -, -, hg, hp, ho, hP, hO⟩ := h
  obtain ⟨-, -, -, hg', hp1, ho1, hP1, hO1⟩ := h'
  have ep := hP.val_eq hP1
  have eo := hO.val_eq hO1
  have rp := remaining_eq hg hg' hp hp1 he ep
  have ro := remaining_eq hg hg' ho ho1 he eo
  refine ⟨p' + dp, o' + d, by omega, by omega, by omega, fun _ => by omega, ?_, ?_⟩
  · exact bp_eq_shift hg hg' hp hp1 ep dp ▸ hcP
  · exact bp_eq_shift hg hg' ho ho1 eo d ▸ hcO

/-- The common suffix starts immediately after the offset-width switch. -/
private def afterDecode : List AnnStmt :=
  match annotateCStmt {} lookupTU_fn_GetNextOffset.body with
  | .block stmts => stmts.drop 5
  | _ => []

private def gnoReturn (m : Mem) (os : OSState) (args : List Val) : ContPost :=
  { normal := fun s => (s.exitBlock 3 0).os = os ∧ gnoPost m args .undef (s.exitBlock 3 0).exitFn
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun rv m' os' => os' = os ∧ gnoPost m args rv m' }

private theorem gnoFinish {prog : Prog} {baseEnv : Env} {ext : ExtHandler} {pB oB gb : BlockId} {g0 : Int64}
    {m : Mem} {os : OSState} {L p o : Nat} (step bytes : BitVec IntKind.u64.bits)
    (hsh : GNOShape m pB oB gb g0 L p o) (hpos : 0 < bytes.toNat) (hn : p + bytes.toNat ≤ L)
    (k : ContPost) (hret : ∀ r m', gnoPost m [.ptr pB 0, bp gb g0 L, .ptr oB 0] (.int .i32 r) m' →
      k.onReturn (.int .i32 r) m' os) :
    vcStmtListGen true prog strictPointerConfig (noSpecs (ext := ext) prog).toContracts
      baseEnv (.int .i32) k
      {regs := [("step", .int .u64 step, .typedef "size_t" (.int .u64)),
        ("bytes_consumed", .int .u64 bytes, .typedef "size_t" (.int .u64)),
        ("offset", .ptr oB 0, u8p.ptr), ("end", bp gb g0 L, u8p), ("pos", .ptr pB 0, u8p.ptr)],
       mem := m, os := os} afterDecode := by
  obtain ⟨hpo, hpg, hog, hg, hp, ho, hcP, hcO⟩ := id hsh
  obtain ⟨blkO, hbO, _, _, _, hrdO⟩ := id hcO
  dsimp only [afterDecode, lookupTU_fn_GetNextOffset, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop_succ_cons, List.drop_zero]
  simp only [u8p, bp]
  iterate 8 vc_unfold
  refine ⟨⟨blkO, hbO⟩, ?_⟩
  rw [hrdO prog.tags]
  dsimp only
  have hd : evalPtrDiff strictPointerConfig prog.tags m (bp gb g0 L) (bp gb g0 o)
      (CTy.int IntKind.u8).const_ = some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((L : Int) - o))) :=
    hg.ptrDiff (cfg := strictPointerConfig) (tags := prog.tags) (i := L) (j := o)
      (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (Nat.le_refl L) ho
  simp only [bp] at hd ⊢
  rw [vcBinary_ptrDiff rfl rfl hd ⟨_, _, rfl⟩]
  have cast (v : BitVec IntKind.i64.bits) (K : Val → CTy → Prop) :
      vcCast m (.typedef "size_t" (.int .u64)) (.int .i64 v) K =
        K (.int .u64 (BitVec.ofInt IntKind.u64.bits v.toInt)) (.typedef "size_t" (.int .u64)) := rfl
  rw [cast]
  have hL := hg.len_lt
  have hcast : (BitVec.ofInt IntKind.i64.bits ((L : Int) - o)).toInt = (L : Int) - o :=
    bv64_toInt_ofInt (by omega) (by omega)
  rw [hcast]
  have hrem : (BitVec.ofInt IntKind.u64.bits ((L : Int) - o)).toNat = L - o := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by simp only [IntKind.bits]; omega)]
    omega
  vc_unfold
  rw [hrem]
  refine ⟨fun _ => hret 0 m (gnoPost_zero _ _), fun hsmall => ?_⟩
  have hs : o + step.toNat ≤ L := by
    by_cases hgt : (step.toNat : Int) > ((L - o : Nat) : Int)
    · exact False.elim (hsmall (by rw [ite_eq_left (decide_eq_true hgt)]; decide))
    · omega
  refine ⟨⟨blkO, hbO⟩, ?_⟩
  have hadd := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := o) (d := step.toNat)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) hs
  simp only [bp] at hadd
  rw [applyBinary_add_u64 rfl, hadd]
  dsimp only [Option.map]
  vc_unfold
  obtain ⟨m1, hw1, hco1, hn1, hne1, hm1⟩ := hcO.write (pb := gb)
    (po := Int64.ofInt (g0.toInt + ((o + step.toNat : Nat) : Int))) rfl rfl
  refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
  rw [hw1]
  dsimp only
  have hfr1 : Frame m m1 [pB, oB] := Frame.of_write (by simp) hn1 hne1 hm1
  have hcp1 := Cell.of_blocks_eq (hne1 pB hpo) hcP
  have hg1 := hg.of_blocks_eq (hne1 gb (Ne.symm hog))
  obtain ⟨blkP, hbP, _, _, _, hrdP⟩ := id hcp1
  refine ⟨⟨blkP, hbP⟩, ?_⟩
  rw [hrdP prog.tags]
  simp only [bp]
  iterate 3 vc_unfold
  obtain ⟨bv, hbv⟩ := hg1.readByte (tags := prog.tags) (i := p) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
  refine ⟨by obtain ⟨blk, hb, _⟩ := hg1; exact ⟨blk, hb⟩, ?_⟩
  rw [hbv]
  iterate 3 vc_unfold
  have storePos (d : Nat) (hd : 0 < d) (hpd : p + d ≤ L) :
      ∃ m2, writeVal m1 pB 0 u8p (bp gb g0 (p + d)) = some m2 ∧ k.onReturn (.int .i32 1) m2 os := by
    obtain ⟨m2, hw2, hcp2, hn2, hne2, hm2⟩ := hcp1.write (pb := gb)
      (po := Int64.ofInt (g0.toInt + ((p + d : Nat) : Int))) rfl rfl
    exact ⟨m2, hw2, hret 1 m2 (gnoPost_advance hsh hd hpd hs
      (hfr1.trans (Frame.of_write (by simp) hn2 hne2 hm2)) hcp2
      (Cell.of_blocks_eq (hne2 oB (Ne.symm hpo)) hco1))⟩
  constructor
  · intro _
    obtain ⟨m2, hw2, hr⟩ := storePos (L - p) (by omega) (by omega)
    rw [show p + (L - p) = L by omega] at hw2
    refine ⟨⟨blkP, hbP⟩, Or.inr ⟨_, _, rfl⟩, ?_⟩
    simp only [u8p, bp] at hw2
    rw [hw2]
    exact hr
  · intro _
    refine ⟨⟨blkP, hbP⟩, ?_⟩
    rw [hrdP prog.tags]
    dsimp only
    have ha := hg1.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := bytes.toNat)
      (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) hn
    simp only [bp] at ha ⊢
    rw [vcBinary_ptr_add_int, applyBinary_add_u64 rfl, ha]
    dsimp only [Option.map]
    vc_unfold
    obtain ⟨m2, hw2, hr⟩ := storePos bytes.toNat hpos hn
    refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
    simp only [u8p, bp] at hw2
    rw [hw2]
    exact hr

private def decodeBody : AnnStmt :=
  match annotateCStmt {} lookupTU_fn_GetNextOffset.body with
  | .block (_ :: _ :: _ :: _ :: .switchStmt _ body :: _) => body
  | _ => .nop

private theorem gnoDecode {prog : Prog} {baseEnv : Env} {ext : ExtHandler} {pB oB gb : BlockId} {g0 : Int64}
    {m : Mem} {os : OSState} {L p : Nat} (hp3 : p + 3 ≤ L)
    (hg : Region m gb g0 L) (hcP : Cell m pB u8p (bp gb g0 p)) (iv : Int)
    (k : ContPost) (finish : ∀ step bytes : BitVec IntKind.u64.bits,
      0 < bytes.toNat → bytes.toNat ≤ 3 → k.normal
        {regs := [("step", .int .u64 step, .typedef "size_t" (.int .u64)),
          ("bytes_consumed", .int .u64 bytes, .typedef "size_t" (.int .u64)),
          ("offset", .ptr oB 0, u8p.ptr), ("end", bp gb g0 L, u8p), ("pos", .ptr pB 0, u8p.ptr)],
         mem := m, os := os}) :
    vcSwitchCont true prog strictPointerConfig (noSpecs (ext := ext) prog).toContracts
      baseEnv (.int .i32) k
      {regs := [("step", .undef, .typedef "size_t" (.int .u64)),
        ("bytes_consumed", .undef, .typedef "size_t" (.int .u64)),
        ("offset", .ptr oB 0, u8p.ptr), ("end", bp gb g0 L, u8p), ("pos", .ptr pB 0, u8p.ptr)],
       mem := m, os := os} iv decodeBody (AnnStmt.findSwitchAnnTarget iv decodeBody) := by
  obtain ⟨blkP, hbP, _, _, _, hrdP⟩ := hcP
  have hrdP' := hrdP prog.tags
  simp only [bp] at hrdP'
  obtain ⟨blkG, hbG, _⟩ := id hg
  obtain ⟨bv0, hbv0⟩ := hg.readByte (tags := prog.tags) (i := p) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
  dsimp only [decodeBody, lookupTU_fn_GetNextOffset, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, bp, u8p]
  have hadd0 := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := 0)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  have hadd1 := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := 1)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  have hadd2 := hg.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := p) (d := 2)
    (el := (CTy.int IntKind.u8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  simp only [bp, Nat.add_zero, Int.natCast_zero] at hadd0 hadd1 hadd2
  obtain ⟨bv1, hbv1⟩ := hg.readByte (tags := prog.tags) (i := p + 1) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
  obtain ⟨bv2, hbv2⟩ := hg.readByte (tags := prog.tags) (i := p + 2) (el := (CTy.int IntKind.u8).const_)
    (by omega) rfl rfl rfl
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
    refine ⟨shiftMasked16 bv0, ⟨blkP, hbP⟩, ?_⟩
    rw [hrdP']
    dsimp only
    rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = ((1 : Nat) : Int) by decide, hadd1]
    dsimp only
    refine ⟨⟨blkG, hbG⟩, ?_⟩
    rw [hbv1]
    vc_unfold
    refine ⟨shiftByte8 bv1, ?_⟩
    vc_unfold
    refine ⟨⟨blkP, hbP⟩, ?_⟩
    rw [hrdP']
    dsimp only
    rw [show (BitVec.ofInt IntKind.i32.bits 2).toInt = ((2 : Nat) : Int) by decide, hadd2]
    dsimp only
    refine ⟨⟨blkG, hbG⟩, ?_⟩
    rw [hbv2]
    vc_unfold
    vc_unfold
    refine ⟨⟨_, rfl⟩, fun step _ => ?_⟩
    vc_unfold
    vc_unfold
    refine ⟨⟨_, rfl⟩, fun bytes hbytes => ?_⟩
    iterate 4 vc_unfold
    exact finish step bytes (by subst bytes; decide) (by subst bytes; decide)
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
    refine ⟨shiftMasked8 bv0, ⟨blkP, hbP⟩, ?_⟩
    rw [hrdP']
    dsimp only
    rw [show (BitVec.ofInt IntKind.i32.bits 1).toInt = ((1 : Nat) : Int) by decide, hadd1]
    dsimp only
    refine ⟨⟨blkG, hbG⟩, ?_⟩
    rw [hbv1]
    vc_unfold
    vc_unfold
    refine ⟨⟨_, rfl⟩, fun step _ => ?_⟩
    vc_unfold
    vc_unfold
    refine ⟨⟨_, rfl⟩, fun bytes hbytes => ?_⟩
    iterate 4 vc_unfold
    exact finish step bytes (by subst bytes; decide) (by subst bytes; decide)
  · have e1 : ((96 : Int) == iv) = false := beq_eq_false_iff_ne.mpr (Ne.symm h96)
    have e2 : ((64 : Int) == iv) = false := beq_eq_false_iff_ne.mpr (Ne.symm h64)
    refine vcSwitchCont_of (tgt := (AnnStmt.findSwitchAnnTarget 0 decodeBody).getD .nop) ?_ ?_
    · dsimp only [AnnStmt.findSwitchAnnTarget, AnnStmt.findSwitchAnn, AnnStmt.findSwitchAnnList,
        Option.orElse, Option.map, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
      rw [e1, e2]
      rfl
    dsimp only [decodeBody, lookupTU_fn_GetNextOffset, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, AnnStmt.findSwitchAnnTarget, AnnStmt.findSwitchAnn, AnnStmt.findSwitchAnnList,
      Option.orElse, Option.map, Option.getD]
    simp only [show ((96 : Int) == 0) = false by decide, show ((64 : Int) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    iterate 4 vc_unfold
    refine ⟨⟨blkP, hbP⟩, ?_⟩
    rw [hrdP']
    dsimp only
    rw [hadd0]
    dsimp only
    refine ⟨⟨blkG, hbG⟩, ?_⟩
    rw [hbv0]
    iterate 3 vc_unfold
    refine ⟨⟨_, rfl⟩, fun step _ => ?_⟩
    iterate 3 vc_unfold
    refine ⟨⟨_, rfl⟩, fun bytes hbytes => ?_⟩
    iterate 4 vc_unfold
    exact finish step bytes (by subst bytes; decide) (by subst bytes; decide)

set_option maxHeartbeats 800000 in
theorem gno_vcFn {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs (ext := ext) prog) lookupTU_fn_GetNextOffset
      (annotateCStmt {} lookupTU_fn_GetNextOffset.body)
      (fun m _ args => gnoPre m args) (fun m os args rv m' os' => os' = os ∧ gnoPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨pB, oB, gb, g0, L, p, o, rfl, hsh⟩ := hpre
  obtain ⟨hpo, hpg, hog, hg, hp, ho, hcp, hco⟩ := id hsh
  obtain ⟨blkP, hbP, hpermP, hinP, halP, hrdP⟩ := id hcp
  obtain ⟨blkO, hbO, hpermO, hinO, halO, hrdO⟩ := id hco
  have hstat := hP.statics "GetNextOffset"
  dsimp only [lookupTU_fn_GetNextOffset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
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
  rw [bv64_toInt_ofInt (by omega) (by omega)]
  have hrem : ((BitVec.ofInt IntKind.u64.bits ((L : Int) - p)).toNat : Int) = (L : Int) - p := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by simp only [IntKind.bits]; omega)]
    omega
  have h3 : ((BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 3).toInt).toNat : Int) = 3 := by decide
  rw [hrem, h3]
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
  refine ⟨_, _, rfl, ?_⟩
  apply gnoDecode (prog := prog) (ext := ext) (baseEnv := prog.globalEnv) (oB := oB) hp3 hg hcp
  intro step bytes hpos hb
  have hf := gnoFinish (prog := prog) (ext := ext) (baseEnv := prog.globalEnv) (os := os) step bytes hsh
    hpos (by omega) (gnoReturn m os [.ptr pB 0, bp gb g0 L, .ptr oB 0]) (fun _ _ h => ⟨rfl, h⟩)
  exact hf

private def gnoCells : List Val → List BlockId
  | [.ptr pB _, _, .ptr oB _] => [pB, oB]
  | _ => []

private theorem GNOShape.of_slot {bs : List BlockId} {m0 m : Mem} {pB oB gb : BlockId} {g0 : Int64}
    {L p o : Nat} (hs : StackSlotExt bs m0 m) (h : GNOShape m0 pB oB gb g0 L p o) :
    GNOShape m pB oB gb g0 L p o := by
  obtain ⟨hpo, hpg, hog, hg, hp, ho, hcP, hcO⟩ := h
  exact ⟨hpo, hpg, hog, Region.of_slot hs hg, hp, ho, Cell.of_slot hs hcP, Cell.of_slot hs hcO⟩

private theorem GNOShape.cells_live {m : Mem} {pB oB gb : BlockId} {g0 : Int64}
    {L p o : Nat} (h : GNOShape m pB oB gb g0 L p o) :
    ∀ b ∈ [pB, oB], (m.blocks b).isSome = true := by
  obtain ⟨-, -, -, -, -, -, hcP, hcO⟩ := h
  simpa using And.intro hcP.isSome hcO.isSome

private theorem gnoPost_ext {m m1 m2 : Mem} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : gnoPost m args rv m1) : gnoPost m args rv m2 := by
  obtain ⟨r, rfl, h⟩ := h
  refine ⟨r, rfl, fun pB oB e he => ?_⟩
  obtain ⟨hfr, hres⟩ := h pB oB e he
  refine ⟨hfr.trans (Frame.of_memUnchanged _ ⟨hle, hblks⟩), fun gb g0 L p o he hsh => ?_⟩
  obtain ⟨p', o', hp', ho, ho', hlt, hcP, hcO⟩ := hres gb g0 L p o he hsh
  exact ⟨p', o', hp', ho, ho', hlt, Cell.of_blocks_eq (hblks pB) hcP, Cell.of_blocks_eq (hblks oB) hcO⟩

private theorem gnoPost_drop {bs : List BlockId} {m0 m after : Mem} {args : List Val} {rv : Val}
    (hs : StackSlotExt bs m0 m) (hp : gnoPre m0 args) (hq : gnoPost m args rv after) :
    gnoPost m0 args rv (dropBlks after bs) := by
  obtain ⟨pB, oB, gb, g0, L, p, o, rfl, hs0⟩ := hp
  obtain ⟨r, rfl, hq⟩ := hq
  refine ⟨r, rfl, fun pB' oB' e he => ?_⟩
  simp only [List.cons.injEq, Val.ptr.injEq] at he
  obtain ⟨⟨rfl, -⟩, rfl, ⟨rfl, -⟩, -⟩ := he
  obtain ⟨hfr, hres⟩ := hq pB oB _ rfl
  refine ⟨Frame.drop hs hs0.cells_live hfr, fun gb' g0' L' p' o' he hsh => ?_⟩
  obtain ⟨p2, o2, hp2, ho1, ho2, hlt, hcP, hcO⟩ := hres gb' g0' L' p' o' he (hsh.of_slot hs)
  exact ⟨p2, o2, hp2, ho1, ho2, hlt,
    Cell.of_blocks_eq (dropBlks_blocks_of_isSome hs (hs0.cells_live pB (by simp))) hcP,
    Cell.of_blocks_eq (dropBlks_blocks_of_isSome hs (hs0.cells_live oB (by simp))) hcO⟩

/-- Callable contract of the checked offset decoder. -/
def gnoSpec {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    CallSpec prog strictPointerConfig ext :=
  mkSpec (specs := noSpecs (ext := ext) prog) lookupTU_fn_GetNextOffset _ gnoPre gnoPost gnoCells
    (by rw [hP.fn_of_mem (by simp [lookupFunctionNames, lookupTU_fn_GetNextOffset])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_GetNextOffset, List.mem_cons, List.not_mem_nil,
      or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl) (Or.inl rfl)
    (fun _ _ _ _ _ hle hblks hq => gnoPost_ext hle hblks hq)
    (fun _ _ _ _ hs ⟨pB, oB, gb, g0, L, p, o, he, h⟩ =>
      ⟨pB, oB, gb, g0, L, p, o, he, h.of_slot hs⟩)
    (fun _ _ _ _ _ _ hs hp hq => gnoPost_drop hs hp hq)
    (fun _ _ _ _ ⟨pB, oB, _, _, _, _, _, he, _⟩ ⟨_, _, h⟩ => by
      subst he; exact (h pB oB _ rfl).1)
    (fun _ _ ⟨_, _, _, _, _, _, _, he, h⟩ => by subst he; exact h.cells_live)
    (gno_vcFn (ext := ext) hP)

theorem gnoSpec_is {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    SpecIs (gnoSpec (ext := ext) hP) lookupTU_fn_GetNextOffset gnoPre gnoPost := mkSpec_is

end Libpsl.Proof
