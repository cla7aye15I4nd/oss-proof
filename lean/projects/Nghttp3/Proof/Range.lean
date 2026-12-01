import Nghttp3.Proof.Init
import VCGen.AutoCore

namespace Nghttp3.Proof.Range

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Range

private theorem readVal_u64_block_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {v : Val} (h : readVal tags m b off u64Ty = some v) :
    ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hmb : m.blocks b with
  | none => simp [CTy.unqual, CTy.intKind?, hmb, bind, Option.bind] at h
  | some blk => exact ⟨blk, rfl⟩

private theorem readVal_eq_of_block_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (h : m2.blocks b = m1.blocks b) :
    readVal tags m2 b off ty = readVal tags m1 b off ty := by
  unfold readVal
  cases ty.unqual <;> simp only [bind, Option.bind, Mem.readBytes, h]

private theorem vcCast_u64 (m : Mem) (v : BitVec IntKind.u64.bits) (K : Val → CTy → Prop) :
    vcCast m u64Ty (.int .u64 v) K ↔ K (.int .u64 v) u64Ty := by
  unfold vcCast vcPureCast?
  simp only [u64Ty, CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte,
    ofIntCast, valIntNum, IntKind.signed, bitVec_ofInt_toNat]

private theorem structCell_of_block_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {st : String} {w : Bool} (h : m2.blocks b = m1.blocks b)
    (hs : StructCell tags m1 b off st w) : StructCell tags m2 b off st w := by
  rcases hs with ⟨blk, hb, hw, hin, hal⟩
  exact ⟨blk, h.trans hb, hw, hin, hal⟩

/-! ## 1. `nghttp3_range_init` -/

theorem init_body (prog : Prog) (b : BlockId) (off : Int64)
    (bval eval : BitVec IntKind.u64.bits)
    (hsz : sizeofTy prog.tags (.structTy "nghttp3_range") = 16)
    (hal : alignofTy prog.tags (.structTy "nghttp3_range") = 8)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_range") "begin" = some (0, u64Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, u64Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) rangeTU_fn_nghttp3_range_init
      (annotateCStmt {} rangeTU_fn_nghttp3_range_init.body)
      (fun m _ args => args = [.ptr b off, .int .u64 bval, .int .u64 eval] ∧
        StructCell prog.tags m b off "nghttp3_range" true)
      (fun m _ _ rv m' _ => rv = .void ∧
        readField? prog.tags m' (.ptr b off) "nghttp3_range" "begin" = some (.int .u64 bval) ∧
        readField? prog.tags m' (.ptr b off) "nghttp3_range" "end" = some (.int .u64 eval) ∧
        FramePreserved m m' (writes [.ptr b off])) := by
  intro m os args _ _ ⟨hargs, hs0⟩
  subst args
  have hblk0 : ∃ blk0, m.blocks b = some blk0 := ⟨hs0.choose, hs0.choose_spec.1⟩
  have hB' : fieldLayout? prog.tags rangeTy "begin" = some (0, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hB
  have hE' : fieldLayout? prog.tags rangeTy "end" = some (8, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hE
  have hsz_u64 : sizeofTy prog.tags u64Ty = 8 := by
    simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have hal_u64 : alignofTy prog.tags u64Ty = 8 := by
    simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
  have hvb : ValScalarTyped u64Ty (.int .u64 bval) := ⟨bval, rfl⟩
  have hve : ValScalarTyped u64Ty (.int .u64 eval) := ⟨eval, rfl⟩
  obtain ⟨m1, hw1, hs1, hf1B, bs1, hbs1, hwb1⟩ :=
    StructCell.writeField_some hs0 hB rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_zero 8) hvb
  obtain ⟨m2, hw2, hs2, hf2E, bs2, hbs2, hwb2⟩ :=
    StructCell.writeField_some hs1 hE rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_refl 8) hve
  have hblk1 : ∃ blk1, m1.blocks b = some blk1 := ⟨hs1.choose, hs1.choose_spec.1⟩
  have hr1B : readVal prog.tags m1 b (Int64.ofInt (off.toInt + (0 : Nat))) u64Ty = some (.int .u64 bval) := by
    rcases hf1B with ⟨f, t, hfl, hr⟩; rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2B : readVal prog.tags m2 b (Int64.ofInt (off.toInt + (0 : Nat))) u64Ty = some (.int .u64 bval) := by
    let ⟨blk1, hb1, _, hin1, hsal1⟩ := hs1
    have ⟨f, t, hfl, hr⟩ := HasField.of_writeField_disjoint
      ⟨blk1, hb1, (fun h => by cases h), hin1, hsal1⟩ hwb2 (hbs2.trans hsz_u64)
      (by rw [hsz]; decide) hB (by rw [hsz, hsz_u64]; decide) hr1B (by rw [hsz_u64]; exact Or.inr (by decide))
    rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2E : readVal prog.tags m2 b (Int64.ofInt (off.toInt + (8 : Nat))) u64Ty = some (.int .u64 eval) := by
    rcases hf2E with ⟨f, t, hfl, hr⟩; rw [hE] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hne : ∀ x, x ≠ b → m2.blocks x = m.blocks x := fun x hx =>
    (writeBytes_blocks_ne hwb2 hx).trans (writeBytes_blocks_ne hwb1 hx)
  have hframe : FramePreserved m m2 (writes [.ptr b off]) := by
    constructor
    · intro x _ hnot
      exact hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
      cases hpres
  dsimp only [rangeTU_fn_nghttp3_range_init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hB']; dsimp only
  iterate 2 vc_unfold
  refine ⟨hblk0, hvb, ?_⟩
  rw [hw1]; dsimp only
  rw [hE']; dsimp only
  iterate 2 vc_unfold
  refine ⟨hblk1, hve, ?_⟩
  rw [hw2]; dsimp only
  refine ⟨?_, ?_, hframe⟩
  all_goals simp only [readField?, hB, hE, bind, Option.bind]
  · exact hr2B
  · exact hr2E

/-! ## 2. `nghttp3_range_len` -/

theorem len_body (prog : Prog) (b : BlockId) (off : Int64)
    (bval eval : BitVec IntKind.u64.bits)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_range") "begin" = some (0, u64Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, u64Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) rangeTU_fn_nghttp3_range_len
      (annotateCStmt {} rangeTU_fn_nghttp3_range_len.body)
      (fun m _ args => args = [.ptr b off] ∧
        readField? prog.tags m (.ptr b off) "nghttp3_range" "begin" = some (.int .u64 bval) ∧
        readField? prog.tags m (.ptr b off) "nghttp3_range" "end" = some (.int .u64 eval))
      (fun m _ _ rv m' _ => rv = .int .u64 (eval - bval) ∧ ∀ x, m'.blocks x = m.blocks x) := by
  intro m os args _ _ ⟨hargs, hrB, hrE⟩
  subst args
  unfold readField? at hrB hrE
  simp only [hB, hE, bind, Option.bind] at hrB hrE
  have hblk : ∃ blk, m.blocks b = some blk := readVal_u64_block_some hrE
  have hBC : fieldLayout? prog.tags (.const_ rangeTy) "begin" = some (0, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hB
  have hEC : fieldLayout? prog.tags (.const_ rangeTy) "end" = some (8, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hE
  dsimp only [rangeTU_fn_nghttp3_range_len, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  iterate 6 vc_unfold
  rw [hEC, hBC]; dsimp only
  refine ⟨rfl, hblk, ?_⟩
  rw [hrE]; dsimp only
  refine ⟨rfl, hblk, ?_⟩
  rw [hrB]; dsimp only
  unfold vcBinary
  simp only [CTy.intKind?, CTy.unqual, CTy.decay]
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat,
    vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual, ofIntCast]
  exact ⟨False.elim, trivial⟩

/-! ## 3. `nghttp3_range_eq` -/

theorem eq_body (prog : Prog) (ba bb : BlockId) (oa ob : Int64)
    (ab ae bbv bev : BitVec IntKind.u64.bits)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_range") "begin" = some (0, u64Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, u64Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) rangeTU_fn_nghttp3_range_eq
      (annotateCStmt {} rangeTU_fn_nghttp3_range_eq.body)
      (fun m _ args => args = [.ptr ba oa, .ptr bb ob] ∧
        readField? prog.tags m (.ptr ba oa) "nghttp3_range" "begin" = some (.int .u64 ab) ∧
        readField? prog.tags m (.ptr ba oa) "nghttp3_range" "end" = some (.int .u64 ae) ∧
        readField? prog.tags m (.ptr bb ob) "nghttp3_range" "begin" = some (.int .u64 bbv) ∧
        readField? prog.tags m (.ptr bb ob) "nghttp3_range" "end" = some (.int .u64 bev))
      (fun m _ _ rv m' _ =>
        rv = .int .i32 (if ab == bbv && ae == bev then 1 else 0) ∧
        ∀ x, m'.blocks x = m.blocks x) := by
  intro m os args _ _ ⟨hargs, hrAB, hrAE, hrBB, hrBE⟩
  subst args
  unfold readField? at hrAB hrAE hrBB hrBE
  simp only [hB, hE, bind, Option.bind] at hrAB hrAE hrBB hrBE
  have hba : ∃ blk, m.blocks ba = some blk := readVal_u64_block_some hrAB
  have hbb : ∃ blk, m.blocks bb = some blk := readVal_u64_block_some hrBB
  have hBC : fieldLayout? prog.tags (.const_ rangeTy) "begin" = some (0, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hB
  have hEC : fieldLayout? prog.tags (.const_ rangeTy) "end" = some (8, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hE
  dsimp only [rangeTU_fn_nghttp3_range_eq, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  iterate 6 vc_unfold
  rw [hBC]; dsimp only
  refine ⟨rfl, hba, ?_⟩
  rw [hrAB]; dsimp only
  refine ⟨rfl, hbb, ?_⟩
  rw [hrBB]; dsimp only
  unfold vcBinary
  simp only [CTy.intKind?, CTy.unqual, CTy.decay]
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat, Sem.cmpOrd]
  refine ⟨trivial, ?_⟩
  by_cases h1 : ab = bbv
  · subst h1
    simp only [beq_self_eq_true, ↓reduceIte]
    iterate 4 vc_unfold
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    rw [hEC]; dsimp only
    refine ⟨rfl, hba, ?_⟩
    rw [hrAE]; dsimp only
    refine ⟨rfl, hbb, ?_⟩
    rw [hrBE]; dsimp only
    simp only [CTy.decay, CTy.unqual]
    rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat]
    by_cases h2 : ae = bev
    · subst h2
      simp only [beq_self_eq_true, decide_true, ↓reduceIte]
      exact ⟨fun _ => trivial, fun h => absurd (by decide) h⟩
    · have h2ne : ((ae.toNat : Int) == (bev.toNat : Int)) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact h2 (BitVec.eq_of_toNat_eq (Int.ofNat.inj heq))
      have h2b : (ae == bev) = false := beq_false_of_ne h2
      simp only [h2ne, h2b, Bool.false_eq_true, decide_false, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun _ => trivial⟩
  · have h1ne : ((ab.toNat : Int) == (bbv.toNat : Int)) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      exact h1 (BitVec.eq_of_toNat_eq (Int.ofNat.inj heq))
    have h1b : (ab == bbv) = false := beq_false_of_ne h1
    simp only [h1ne, h1b, Bool.false_eq_true]
    iterate 4 vc_unfold
    exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩

/-! ## 4. `nghttp3_range_cut` -/

theorem cut_body (prog : Prog) (bl br ba bb : BlockId) (ol or_ oa ob : Int64)
    (ab ae bbv bev : BitVec IntKind.u64.bits)
    (hsz : sizeofTy prog.tags (.structTy "nghttp3_range") = 16)
    (hal : alignofTy prog.tags (.structTy "nghttp3_range") = 8)
    (hB : fieldLayout? prog.tags (.structTy "nghttp3_range") "begin" = some (0, u64Ty))
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, u64Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) rangeTU_fn_nghttp3_range_cut
      (annotateCStmt {} rangeTU_fn_nghttp3_range_cut.body)
      (fun m _ args => args = [.ptr bl ol, .ptr br or_, .ptr ba oa, .ptr bb ob] ∧
        StructCell prog.tags m bl ol "nghttp3_range" true ∧
        StructCell prog.tags m br or_ "nghttp3_range" true ∧
        readField? prog.tags m (.ptr ba oa) "nghttp3_range" "begin" = some (.int .u64 ab) ∧
        readField? prog.tags m (.ptr ba oa) "nghttp3_range" "end" = some (.int .u64 ae) ∧
        readField? prog.tags m (.ptr bb ob) "nghttp3_range" "begin" = some (.int .u64 bbv) ∧
        readField? prog.tags m (.ptr bb ob) "nghttp3_range" "end" = some (.int .u64 bev) ∧
        bl ≠ br ∧ bl ≠ ba ∧ bl ≠ bb)
      (fun m _ _ rv m' _ => rv = .void ∧
        readField? prog.tags m' (.ptr bl ol) "nghttp3_range" "begin" = some (.int .u64 ab) ∧
        readField? prog.tags m' (.ptr bl ol) "nghttp3_range" "end" = some (.int .u64 bbv) ∧
        readField? prog.tags m' (.ptr br or_) "nghttp3_range" "begin" = some (.int .u64 bev) ∧
        readField? prog.tags m' (.ptr br or_) "nghttp3_range" "end" = some (.int .u64 ae) ∧
        FramePreserved m m' (writes [.ptr bl ol, .ptr br or_])) := by
  intro m os args _ _ ⟨hargs, hsl0, hsr0, hrAB, hrAE, hrBB, hrBE, hlr, hla, hlb⟩
  subst args
  unfold readField? at hrAB hrAE hrBB hrBE
  simp only [hB, hE, bind, Option.bind] at hrAB hrAE hrBB hrBE
  have hba0 : ∃ blk, m.blocks ba = some blk := readVal_u64_block_some hrAB
  have hbb0 : ∃ blk, m.blocks bb = some blk := readVal_u64_block_some hrBB
  have hbl0 : ∃ blk, m.blocks bl = some blk := ⟨hsl0.choose, hsl0.choose_spec.1⟩
  have hB' : fieldLayout? prog.tags rangeTy "begin" = some (0, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hB
  have hE' : fieldLayout? prog.tags rangeTy "end" = some (8, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hE
  have hBC : fieldLayout? prog.tags (.const_ rangeTy) "begin" = some (0, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hB
  have hEC : fieldLayout? prog.tags (.const_ rangeTy) "end" = some (8, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hE
  have hsz_u64 : sizeofTy prog.tags u64Ty = 8 := by
    simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  have hal_u64 : alignofTy prog.tags u64Ty = 8 := by
    simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
  -- First two writes: left->begin = ab, left->end = bbv
  obtain ⟨m1, hw1, hsl1, hf1B, bs1, hbs1, hwb1⟩ :=
    StructCell.writeField_some hsl0 hB rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_zero 8) ⟨ab, rfl⟩
  obtain ⟨m2, hw2, hsl2, hf2E, bs2, hbs2, hwb2⟩ :=
    StructCell.writeField_some hsl1 hE rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_refl 8) ⟨bbv, rfl⟩
  have hbl1 : ∃ blk, m1.blocks bl = some blk := ⟨hsl1.choose, hsl1.choose_spec.1⟩
  have hm2_ne : ∀ x, x ≠ bl → m2.blocks x = m.blocks x := fun x hx =>
    (writeBytes_blocks_ne hwb2 hx).trans (writeBytes_blocks_ne hwb1 hx)
  have hsr2 : StructCell prog.tags m2 br or_ "nghttp3_range" true :=
    structCell_of_block_eq (hm2_ne br (Ne.symm hlr)) hsr0
  have hbr2 : ∃ blk, m2.blocks br = some blk := ⟨hsr2.choose, hsr2.choose_spec.1⟩
  have hba2 : ∃ blk, m2.blocks ba = some blk := by
    rw [hm2_ne ba (Ne.symm hla)]; exact hba0
  have hbb2 : ∃ blk, m2.blocks bb = some blk := by
    rw [hm2_ne bb (Ne.symm hlb)]; exact hbb0
  have hr2BE : readVal prog.tags m2 bb (Int64.ofInt (ob.toInt + (8 : Nat))) u64Ty = some (.int .u64 bev) := by
    rw [readVal_eq_of_block_eq (hm2_ne bb (Ne.symm hlb))]; exact hrBE
  have hr2AE : readVal prog.tags m2 ba (Int64.ofInt (oa.toInt + (8 : Nat))) u64Ty = some (.int .u64 ae) := by
    rw [readVal_eq_of_block_eq (hm2_ne ba (Ne.symm hla))]; exact hrAE
  -- Next two writes: right->begin = bev, right->end = ae
  obtain ⟨m3, hw3, hsr3, hf3B, bs3, hbs3, hwb3⟩ :=
    StructCell.writeField_some hsr2 hB rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_zero 8) ⟨bev, rfl⟩
  obtain ⟨m4, hw4, hsr4, hf4E, bs4, hbs4, hwb4⟩ :=
    StructCell.writeField_some hsr3 hE rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_refl 8) ⟨ae, rfl⟩
  have hbr3 : ∃ blk, m3.blocks br = some blk := ⟨hsr3.choose, hsr3.choose_spec.1⟩
  have hm4_ne_r : ∀ x, x ≠ br → m4.blocks x = m2.blocks x := fun x hx =>
    (writeBytes_blocks_ne hwb4 hx).trans (writeBytes_blocks_ne hwb3 hx)
  -- Read back left fields in m2 (hence m4 since bl ≠ br)
  have hr1LB : readVal prog.tags m1 bl (Int64.ofInt (ol.toInt + (0 : Nat))) u64Ty = some (.int .u64 ab) := by
    rcases hf1B with ⟨f, t, hfl, hr⟩; rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2LB : readVal prog.tags m2 bl (Int64.ofInt (ol.toInt + (0 : Nat))) u64Ty = some (.int .u64 ab) := by
    let ⟨blk1, hb1, _, hin1, hsal1⟩ := hsl1
    have ⟨f, t, hfl, hr⟩ := HasField.of_writeField_disjoint
      ⟨blk1, hb1, (fun h => by cases h), hin1, hsal1⟩ hwb2 (hbs2.trans hsz_u64)
      (by rw [hsz]; decide) hB (by rw [hsz, hsz_u64]; decide) hr1LB (by rw [hsz_u64]; exact Or.inr (by decide))
    rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr2LE : readVal prog.tags m2 bl (Int64.ofInt (ol.toInt + (8 : Nat))) u64Ty = some (.int .u64 bbv) := by
    rcases hf2E with ⟨f, t, hfl, hr⟩; rw [hE] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4LB : readVal prog.tags m4 bl (Int64.ofInt (ol.toInt + (0 : Nat))) u64Ty = some (.int .u64 ab) := by
    rw [readVal_eq_of_block_eq (hm4_ne_r bl hlr)]; exact hr2LB
  have hr4LE : readVal prog.tags m4 bl (Int64.ofInt (ol.toInt + (8 : Nat))) u64Ty = some (.int .u64 bbv) := by
    rw [readVal_eq_of_block_eq (hm4_ne_r bl hlr)]; exact hr2LE
  -- Read back right fields in m4
  have hr3RB : readVal prog.tags m3 br (Int64.ofInt (or_.toInt + (0 : Nat))) u64Ty = some (.int .u64 bev) := by
    rcases hf3B with ⟨f, t, hfl, hr⟩; rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4RB : readVal prog.tags m4 br (Int64.ofInt (or_.toInt + (0 : Nat))) u64Ty = some (.int .u64 bev) := by
    let ⟨blk3, hb3, _, hin3, hsal3⟩ := hsr3
    have ⟨f, t, hfl, hr⟩ := HasField.of_writeField_disjoint
      ⟨blk3, hb3, (fun h => by cases h), hin3, hsal3⟩ hwb4 (hbs4.trans hsz_u64)
      (by rw [hsz]; decide) hB (by rw [hsz, hsz_u64]; decide) hr3RB (by rw [hsz_u64]; exact Or.inr (by decide))
    rw [hB] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hr4RE : readVal prog.tags m4 br (Int64.ofInt (or_.toInt + (8 : Nat))) u64Ty = some (.int .u64 ae) := by
    rcases hf4E with ⟨f, t, hfl, hr⟩; rw [hE] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hm4_ne : ∀ x, x ≠ bl → x ≠ br → m4.blocks x = m.blocks x := fun x hxl hxr =>
    (hm4_ne_r x hxr).trans (hm2_ne x hxl)
  have hframe : FramePreserved m m4 (writes [.ptr bl ol, .ptr br or_]) := by
    constructor
    · intro x _ hnot
      exact hm4_ne x
        (fun h => hnot ⟨.ptr bl ol, List.Mem.head _, by subst h; rfl⟩)
        (fun h => hnot ⟨.ptr br or_, List.Mem.tail _ (List.Mem.head _), by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hm4_ne x
        (fun h => hnot ⟨.ptr bl ol, List.Mem.head _, by subst h; rfl⟩)
        (fun h => hnot ⟨.ptr br or_, List.Mem.tail _ (List.Mem.head _), by subst h; rfl⟩),
        habs] at hpres
      cases hpres
  have hsz_lt : max 1 (sizeofTy prog.tags u64Ty) < ptrDiffLimit := by
    rw [hsz_u64]; simp [ptrDiffLimit]
  have hal_pos : 0 < max 1 (alignofTy prog.tags u64Ty) := by
    rw [hal_u64]; decide
  dsimp only [rangeTU_fn_nghttp3_range_cut, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  dsimp only
  -- 1. uint64_t l_begin = a->begin;
  iterate 5 vc_unfold
  rw [hBC]; dsimp only
  refine ⟨rfl, hba0, ?_⟩
  rw [hrAB]; dsimp only
  rw [vcCast_u64]; dsimp only [vcBindVal]
  refine ⟨hsz_lt, hal_pos, ⟨ab, rfl⟩, ?_⟩
  intro bv1 hbv1; rw [hbv1]
  -- 2. uint64_t l_end = b->begin;
  refine ⟨rfl, hbb0, ?_⟩
  rw [hrBB]; dsimp only
  rw [vcCast_u64]; dsimp only [vcBindVal]
  refine ⟨hsz_lt, hal_pos, ⟨bbv, rfl⟩, ?_⟩
  intro bv2 hbv2; rw [hbv2]
  -- 3-4. uint64_t r_begin; uint64_t r_end; + 5. left->begin = l_begin;
  refine ⟨hsz_lt, hal_pos, hsz_lt, hal_pos, ?_⟩
  rw [hB']; dsimp only
  refine ⟨Val.noConfusion, hbl0, ?_⟩
  rw [vcCast_u64]
  refine ⟨⟨ab, rfl⟩, ?_⟩
  rw [hw1]; dsimp only
  -- 6. left->end = l_end;
  vc_unfold
  rw [hE']; dsimp only
  iterate 2 vc_unfold
  refine ⟨hbl1, ⟨bbv, rfl⟩, ?_⟩
  rw [hw2]; dsimp only
  -- 7. r_begin = b->end;
  iterate 3 vc_unfold
  rw [hEC]; dsimp only
  refine ⟨rfl, hbb2, ?_⟩
  rw [hr2BE]; dsimp only
  rw [vcCast_u64]; dsimp only [vcBindVal]
  refine ⟨⟨bev, rfl⟩, ?_⟩
  intro bv3 hbv3; rw [hbv3]
  -- 8. r_end = a->end;
  iterate 4 vc_unfold
  rw [hEC]; dsimp only
  refine ⟨rfl, hba2, ?_⟩
  rw [hr2AE]; dsimp only
  rw [vcCast_u64]; dsimp only [vcBindVal]
  refine ⟨⟨ae, rfl⟩, ?_⟩
  intro bv4 hbv4; rw [hbv4]
  -- 9. right->begin = r_begin;
  iterate 4 vc_unfold
  rw [hB']; dsimp only
  iterate 2 vc_unfold
  refine ⟨hbr2, ⟨bev, rfl⟩, ?_⟩
  rw [hw3]; dsimp only
  -- 10. right->end = r_end;
  vc_unfold
  rw [hE']; dsimp only
  iterate 2 vc_unfold
  refine ⟨hbr3, ⟨ae, rfl⟩, ?_⟩
  rw [hw4]; dsimp only
  refine ⟨?_, ?_, ?_, ?_, hframe⟩
  all_goals simp only [readField?, hB, hE, bind, Option.bind]
  · exact hr4LB
  · exact hr4LE
  · exact hr4RB
  · exact hr4RE

/-! ## 5. `nghttp3_range_not_after` -/

theorem not_after_body (prog : Prog) (ba bb : BlockId) (oa ob : Int64)
    (ae bev : BitVec IntKind.u64.bits)
    (hE : fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, u64Ty)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) rangeTU_fn_nghttp3_range_not_after
      (annotateCStmt {} rangeTU_fn_nghttp3_range_not_after.body)
      (fun m _ args => args = [.ptr ba oa, .ptr bb ob] ∧
        readField? prog.tags m (.ptr ba oa) "nghttp3_range" "end" = some (.int .u64 ae) ∧
        readField? prog.tags m (.ptr bb ob) "nghttp3_range" "end" = some (.int .u64 bev))
      (fun m _ _ rv m' _ =>
        rv = .int .i32 (if ae.toNat ≤ bev.toNat then 1 else 0) ∧
        ∀ x, m'.blocks x = m.blocks x) := by
  intro m os args _ _ ⟨hargs, hrAE, hrBE⟩
  subst args
  unfold readField? at hrAE hrBE
  simp only [hE, bind, Option.bind] at hrAE hrBE
  have hba : ∃ blk, m.blocks ba = some blk := readVal_u64_block_some hrAE
  have hbb : ∃ blk, m.blocks bb = some blk := readVal_u64_block_some hrBE
  have hEC : fieldLayout? prog.tags (.const_ rangeTy) "end" = some (8, u64Ty) := by
    simpa [fieldLayout?, CTy.unqual, rangeTy] using hE
  dsimp only [rangeTU_fn_nghttp3_range_not_after, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  dsimp only
  iterate 6 vc_unfold
  rw [hEC]; dsimp only
  refine ⟨rfl, hba, ?_⟩
  rw [hrAE]; dsimp only
  refine ⟨rfl, hbb, ?_⟩
  rw [hrBE]; dsimp only
  unfold vcBinary
  simp only [CTy.intKind?, CTy.unqual, CTy.decay]
  unfold vcIntBinOp
  rw [show IntKind.usualArith .u64 .u64 = .u64 from rfl]
  simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, bitVec_ofInt_toNat, Sem.cmpOrd,
    Int.ofNat_le, vcCast, vcPureCast?, CTy.isVoid, CTy.intKind?, CTy.unqual, ofIntCast]
  by_cases h : ae.toNat ≤ bev.toNat <;> simp [h]

end Nghttp3.Proof.Range
