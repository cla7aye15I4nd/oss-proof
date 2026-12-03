import Nghttp3.Proof.Init
import VCGen.AutoCore

namespace Nghttp3.Proof.Range

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Spec Nghttp3.Range Nghttp3.Proof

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

private theorem structCell_of_writeBytes {tags : TypeEnv} {m1 m2 : Mem} {bw b : BlockId} {ow off : Int64}
    {bs : List MemByte} {st : String} {w : Bool}
    (hwb : m1.writeBytes bw ow bs = some m2)
    (hs : StructCell tags m1 b off st w) : StructCell tags m2 b off st w := by
  by_cases hbe : b = bw
  · subst hbe
    rcases hs with ⟨blk, hb, hw, hin, hal⟩
    unfold Mem.writeBytes at hwb
    split at hwb
    · cases hwb
    · next blk' hblk' =>
      rw [hb] at hblk'; injection hblk' with hblk'; subst hblk'
      split at hwb
      · cases hwb
        let blk1 : Block := { blk with bytes := fun i =>
          if ow.toInt.toNat ≤ i ∧ i < ow.toInt.toNat + bs.length then bs[i - ow.toInt.toNat]?.getD .undef else blk.bytes i }
        exact ⟨blk1, by simp [blk1], hw, hin, hal⟩
      · cases hwb
  · exact structCell_of_block_eq (writeBytes_blocks_ne hwb hbe) hs

private theorem block_some_of_writeBytes {m1 m2 : Mem} {bw b : BlockId} {ow : Int64} {bs : List MemByte}
    (hwb : m1.writeBytes bw ow bs = some m2) (hb : ∃ blk, m1.blocks b = some blk) :
    ∃ blk, m2.blocks b = some blk := by
  by_cases hbe : b = bw
  · subst hbe
    unfold Mem.writeBytes at hwb
    split at hwb
    · cases hwb
    · next blk _ =>
      split at hwb
      · cases hwb
        let blk1 : Block := { blk with bytes := fun i =>
          if ow.toInt.toNat ≤ i ∧ i < ow.toInt.toNat + bs.length then bs[i - ow.toInt.toNat]?.getD .undef else blk.bytes i }
        exact ⟨blk1, by simp [blk1]⟩
      · cases hwb
  · rw [writeBytes_blocks_ne hwb hbe]; exact hb

private theorem readVal_u64_of_writeBytes_sep {tags : TypeEnv} {m1 m2 : Mem} {bw br : BlockId}
    {ow or_ : Int64} {bs : List MemByte}
    (hwb : m1.writeBytes bw ow bs = some m2)
    (hsep : SeparatedSlices (.ptr bw ow) bs.length (.ptr br or_) 8) :
    readVal tags m2 br or_ u64Ty = readVal tags m1 br or_ u64Ty := by
  by_cases hbe : br = bw
  · subst hbe
    unfold Mem.writeBytes at hwb
    split at hwb
    · cases hwb
    · next blk hb =>
      split at hwb
      · next hcond =>
        cases hwb
        simp only [Bool.and_eq_true] at hcond
        have hloW := (inBounds_iff.mp hcond.2).1
        let blk1 : Block := { blk with bytes := fun i =>
          if ow.toInt.toNat ≤ i ∧ i < ow.toInt.toNat + bs.length then bs[i - ow.toInt.toNat]?.getD .undef else blk.bytes i }
        have halEq : Mem.isAligned blk1 or_ 8 = Mem.isAligned blk or_ 8 := rfl
        have hinEq : Mem.inBounds blk1 or_ 8 = Mem.inBounds blk or_ 8 := rfl
        unfold readVal
        simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hb, beq_self_eq_true, ↓reduceIte,
          show IntKind.u64.align = 8 from rfl, show IntKind.u64.bytes = 8 from rfl]
        change (guard (f := Option) (Mem.isAligned blk1 or_ 8 = true) >>= _) = _
        rw [halEq]
        cases hal : Mem.isAligned blk or_ 8 with
        | false => rfl
        | true =>
          simp only [guard_true]
          unfold Mem.readBytes
          simp only [hb, beq_self_eq_true, ↓reduceIte]
          change ((guard (f := Option) (Mem.inBounds blk1 or_ 8 = true) >>= _) >>= _) = _
          rw [hinEq]
          cases hinR : Mem.inBounds blk or_ 8 with
          | false => simp [hinR, guard, Alternative.failure]
          | true =>
            have hloR := (inBounds_iff.mp hinR).1
            simp only [hinR, guard_true, bind, Option.bind, pure, Pure.pure]
            have hmapEq : List.map (fun i => blk1.bytes (or_.toInt.toNat + i)) (List.range 8) =
                List.map (fun i => blk.bytes (or_.toInt.toNat + i)) (List.range 8) := by
              apply List.map_congr_left
              intro i hi
              rw [List.mem_range] at hi
              have hnot : ¬ (ow.toInt.toNat ≤ or_.toInt.toNat + i ∧ or_.toInt.toNat + i < ow.toInt.toNat + bs.length) := by
                dsimp only [SeparatedSlices] at hsep
                rcases hsep with h0 | h0 | hne | hle1 | hle2
                · omega
                · omega
                · exact absurd rfl hne
                · omega
                · omega
              dsimp only [blk1]; simp only [hnot, ↓reduceIte]
            rw [hmapEq]
      · cases hwb
  · exact readVal_eq_of_block_eq (writeBytes_blocks_ne hwb hbe)

private theorem readVal_u64_offset_bounds_single {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {v : Val}
    (hr : readVal tags m b o u64Ty = some v) :
    0 ≤ o.toInt ∧ o.toInt + 8 < 2 ^ 63 := by
  unfold readVal at hr
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind,
    show IntKind.u64.align = 8 from rfl, show IntKind.u64.bytes = 8 from rfl] at hr
  cases hb : m.blocks b with
  | none => rw [hb] at hr; cases hr
  | some blk =>
    rw [hb] at hr
    cases hal : Mem.isAligned blk o 8 with
    | false => simp [hal, guard, Alternative.failure] at hr
    | true =>
      simp only [hal, guard_true] at hr
      unfold Mem.readBytes at hr; simp only [hb] at hr
      cases hin : Mem.inBounds blk o 8 with
      | false => simp [hin, guard, Alternative.failure] at hr
      | true =>
        obtain ⟨hlo, hhi⟩ := inBounds_iff.mp hin
        have hlt := blk.sizeLt; rw [ptrDiffLimit_val] at hlt
        have h1 : (o.toInt.toNat : Int) = o.toInt := Int.toNat_of_nonneg hlo
        omega

private theorem readVal_u64_offset_bounds {tags : TypeEnv} {m : Mem} {b : BlockId} {o : Int64} {v0 v8 : Val}
    (hr0 : readVal tags m b (Int64.ofInt (o.toInt + (0 : Nat))) u64Ty = some v0)
    (hr8 : readVal tags m b (Int64.ofInt (o.toInt + (8 : Nat))) u64Ty = some v8) :
    0 ≤ o.toInt ∧ o.toInt + 16 < 2 ^ 63 := by
  have hadd0 : Int64.ofInt (o.toInt + ((0 : Nat) : Int)) = o := by
    simp only [Int.ofNat_zero, Int.add_zero]
    rcases o with ⟨⟨bv⟩⟩; change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = _; congr 2; exact BitVec.ofInt_toInt
  rw [hadd0] at hr0
  obtain ⟨hlo0, hhi0⟩ := readVal_u64_offset_bounds_single hr0
  obtain ⟨_, hhi8⟩ := readVal_u64_offset_bounds_single hr8
  have h8eq : (Int64.ofInt (o.toInt + ((8 : Nat) : Int))).toInt = o.toInt + 8 :=
    C99.Proof.int64_ofInt_toInt (by omega) (by omega)
  omega

private theorem sep_subslice {b1 b2 : BlockId} {o1 o2 : Int64} {k1 k2 : Nat}
    (h1 : 0 ≤ o1.toInt) (h2 : 0 ≤ o2.toInt)
    (h1Lim : o1.toInt + 16 < 2 ^ 63) (h2Lim : o2.toInt + 16 < 2 ^ 63)
    (hk1 : k1 + 8 ≤ 16) (hk2 : k2 + 8 ≤ 16)
    (hsep : SeparatedSlices (.ptr b1 o1) 16 (.ptr b2 o2) 16) :
    SeparatedSlices (.ptr b1 (Int64.ofInt (o1.toInt + (k1 : Nat)))) 8
      (.ptr b2 (Int64.ofInt (o2.toInt + (k2 : Nat)))) 8 := by
  have he1 : (Int64.ofInt (o1.toInt + (k1 : Nat))).toInt = o1.toInt + (k1 : Int) :=
    C99.Proof.int64_ofInt_toInt (by omega) (by omega)
  have he2 : (Int64.ofInt (o2.toInt + (k2 : Nat))).toInt = o2.toInt + (k2 : Int) :=
    C99.Proof.int64_ofInt_toInt (by omega) (by omega)
  dsimp only [SeparatedSlices] at hsep ⊢
  rw [he1, he2]
  rcases hsep with h | h | h | h | h
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private theorem sep_symm {p q : Val} {n k : Nat} (h : SeparatedSlices p n q k) :
    SeparatedSlices q k p n := by
  cases p <;> cases q <;> dsimp only [SeparatedSlices] at h ⊢ <;> try trivial
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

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
        SeparatedSlices (.ptr bl ol) 16 (.ptr br or_) 16 ∧
        SeparatedSlices (.ptr bl ol) 16 (.ptr ba oa) 16 ∧
        SeparatedSlices (.ptr bl ol) 16 (.ptr bb ob) 16)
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
  have hloL : 0 ≤ ol.toInt ∧ ol.toInt + 16 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := hsl0; rw [hsz] at hin
    obtain ⟨h1, h2⟩ := inBounds_iff.mp hin; have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hloR : 0 ≤ or_.toInt ∧ or_.toInt + 16 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := hsr0; rw [hsz] at hin
    obtain ⟨h1, h2⟩ := inBounds_iff.mp hin; have := blk.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hloA : 0 ≤ oa.toInt ∧ oa.toInt + 16 < 2 ^ 63 := readVal_u64_offset_bounds hrAB hrAE
  have hloB : 0 ≤ ob.toInt ∧ ob.toInt + 16 < 2 ^ 63 := readVal_u64_offset_bounds hrBB hrBE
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
  have hbs1L : bs1.length = 8 := hbs1.trans hsz_u64
  have hbs2L : bs2.length = 8 := hbs2.trans hsz_u64
  have hbl1 : ∃ blk, m1.blocks bl = some blk := ⟨hsl1.choose, hsl1.choose_spec.1⟩
  have hm2_ne : ∀ x, x ≠ bl → m2.blocks x = m.blocks x := fun x hx =>
    (writeBytes_blocks_ne hwb2 hx).trans (writeBytes_blocks_ne hwb1 hx)
  have hsr2 : StructCell prog.tags m2 br or_ "nghttp3_range" true :=
    structCell_of_writeBytes hwb2 (structCell_of_writeBytes hwb1 hsr0)
  have hbr2 : ∃ blk, m2.blocks br = some blk := ⟨hsr2.choose, hsr2.choose_spec.1⟩
  have hba2 : ∃ blk, m2.blocks ba = some blk :=
    block_some_of_writeBytes hwb2 (block_some_of_writeBytes hwb1 hba0)
  have hbb2 : ∃ blk, m2.blocks bb = some blk :=
    block_some_of_writeBytes hwb2 (block_some_of_writeBytes hwb1 hbb0)
  have hr2BE : readVal prog.tags m2 bb (Int64.ofInt (ob.toInt + (8 : Nat))) u64Ty = some (.int .u64 bev) := by
    rw [readVal_u64_of_writeBytes_sep hwb2 (by rw [hbs2L]; exact sep_subslice hloL.1 hloB.1 hloL.2 hloB.2 (by decide) (by decide) hlb),
        readVal_u64_of_writeBytes_sep hwb1 (by rw [hbs1L]; exact sep_subslice hloL.1 hloB.1 hloL.2 hloB.2 (by decide) (by decide) hlb)]
    exact hrBE
  have hr2AE : readVal prog.tags m2 ba (Int64.ofInt (oa.toInt + (8 : Nat))) u64Ty = some (.int .u64 ae) := by
    rw [readVal_u64_of_writeBytes_sep hwb2 (by rw [hbs2L]; exact sep_subslice hloL.1 hloA.1 hloL.2 hloA.2 (by decide) (by decide) hla),
        readVal_u64_of_writeBytes_sep hwb1 (by rw [hbs1L]; exact sep_subslice hloL.1 hloA.1 hloL.2 hloA.2 (by decide) (by decide) hla)]
    exact hrAE
  -- Next two writes: right->begin = bev, right->end = ae
  obtain ⟨m3, hw3, hsr3, hf3B, bs3, hbs3, hwb3⟩ :=
    StructCell.writeField_some hsr2 hB rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_zero 8) ⟨bev, rfl⟩
  obtain ⟨m4, hw4, hsr4, hf4E, bs4, hbs4, hwb4⟩ :=
    StructCell.writeField_some hsr3 hE rfl (by rw [hsz, hsz_u64]; decide)
      (by rw [hal, hal_u64]; exact Nat.dvd_refl 8) (by rw [hal_u64]; exact Nat.dvd_refl 8) ⟨ae, rfl⟩
  have hbs3L : bs3.length = 8 := hbs3.trans hsz_u64
  have hbs4L : bs4.length = 8 := hbs4.trans hsz_u64
  have hbr3 : ∃ blk, m3.blocks br = some blk := ⟨hsr3.choose, hsr3.choose_spec.1⟩
  have hm4_ne_r : ∀ x, x ≠ br → m4.blocks x = m2.blocks x := fun x hx =>
    (writeBytes_blocks_ne hwb4 hx).trans (writeBytes_blocks_ne hwb3 hx)
  -- Read back left fields in m2 (hence m4 since SeparatedSlices left right)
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
  have hrl := sep_symm hlr
  have hr4LB : readVal prog.tags m4 bl (Int64.ofInt (ol.toInt + (0 : Nat))) u64Ty = some (.int .u64 ab) := by
    rw [readVal_u64_of_writeBytes_sep hwb4 (by rw [hbs4L]; exact sep_subslice hloR.1 hloL.1 hloR.2 hloL.2 (by decide) (by decide) hrl),
        readVal_u64_of_writeBytes_sep hwb3 (by rw [hbs3L]; exact sep_subslice hloR.1 hloL.1 hloR.2 hloL.2 (by decide) (by decide) hrl)]
    exact hr2LB
  have hr4LE : readVal prog.tags m4 bl (Int64.ofInt (ol.toInt + (8 : Nat))) u64Ty = some (.int .u64 bbv) := by
    rw [readVal_u64_of_writeBytes_sep hwb4 (by rw [hbs4L]; exact sep_subslice hloR.1 hloL.1 hloR.2 hloL.2 (by decide) (by decide) hrl),
        readVal_u64_of_writeBytes_sep hwb3 (by rw [hbs3L]; exact sep_subslice hloR.1 hloL.1 hloR.2 hloL.2 (by decide) (by decide) hrl)]
    exact hr2LE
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

/-! ## 6. `Goal.safety` Bridge (`range_calls`) -/

private theorem readField_u64_of_readNatField {tags : TypeEnv} {m : Mem} {p : Val} {fld : String}
    {foff : Nat} {v : Nat}
    (hfl : fieldLayout? tags (.structTy "nghttp3_range") fld = some (foff, u64Ty))
    (hr : readNatField? tags m p "nghttp3_range" fld = some v) :
    ∃ b off, ∃ bv : BitVec IntKind.u64.bits, p = .ptr b off ∧
      readField? tags m p "nghttp3_range" fld = some (.int .u64 bv) ∧ bv.toNat = v := by
  unfold readNatField? at hr
  cases hrf : readField? tags m p "nghttp3_range" fld with
  | none => simp [hrf] at hr
  | some val =>
    rw [hrf] at hr; dsimp only [bind, Option.bind] at hr
    cases p with
    | ptr b off =>
      unfold readField? at hrf; simp only [hfl, bind, Option.bind] at hrf
      cases val with
      | «int» k bv =>
        have hk : k = .u64 := by
          unfold readVal at hrf
          simp only [CTy.unqual, CTy.intKind?, bind, Option.bind_eq_some_iff, pure, Pure.pure,
            Option.some.injEq] at hrf
          rcases hrf with ⟨_, h1, _, _, _, _, _, _, _, _, heq⟩
          cases h1; cases heq; rfl
        subst hk
        simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
        refine ⟨b, off, bv, rfl, ?_, hr⟩
        rfl
      | _ => simp at hr
    | _ => unfold readField? at hrf; cases hrf

private theorem readField_eq_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val} {st fld : String}
    (heq : ∀ b, m2.blocks b = m1.blocks b) :
    readField? tags m2 p st fld = readField? tags m1 p st fld := by
  unfold readField?
  cases p with
  | ptr b off =>
    simp only [bind, Option.bind]
    cases fieldLayout? tags (.structTy st) fld with
    | none => rfl
    | some fl =>
      dsimp only; unfold readVal
      cases fl.2.unqual <;> simp only [bind, Option.bind, Mem.readBytes, heq]
  | _ => rfl

theorem range_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Nghttp3.Range.rangeTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧ TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp3_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧
          rv = .ptr b 0) ∧ ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨⟨hfInit, _, hfLen, hfEq, hfCut, hfNA⟩, ⟨hsz, hal, hB, hE⟩⟩ := range_link hi
  obtain ⟨⟨hpInit, hpLen, hpEq, hpNA, _, _, _, _, _, _, _⟩, _, _⟩ := wave6_protos hi
  obtain ⟨⟨hpCut, _, _, _, _, _, _, _, _⟩, _, _⟩ := wave7_protos hi
  change c ∈ [nghttp3_range_init_contract, nghttp3_range_len_contract,
    nghttp3_range_eq_contract, nghttp3_range_cut_contract, nghttp3_range_not_after_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- 1. `nghttp3_range_init`
    rcases args with _ | ⟨rArg, _ | ⟨bArg, _ | ⟨eArg, _ | _⟩⟩⟩ <;> try cases hlen
    obtain ⟨bv, rfl⟩ := hty u64Ty bArg (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨ev, rfl⟩ := hty u64Ty eArg (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hsal⟩, hdisj⟩ := hpre
    have hcall : ∃ s, callState prog env m os "nghttp3_range_init" [.ptr b off, .int .u64 bv, .int .u64 ev] = some s := by
      unfold callState; rw [hpInit]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rangeTU_fn_nghttp3_range_init)
      hfInit hpInit rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"r", .ptr rangeTy⟩, ⟨"begin", u64Ty⟩, ⟨"end", u64Ty⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        ⟨h.1, by rw [readField_eq_of_blocks_eq heq]; exact h.2.1,
         by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.1,
         FramePreserved.of_blocks_eq heq h.2.2.2⟩)
      (init_body prog b off bv ev hsz hal hB hE) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"r", .ptr rangeTy⟩, .ptr b off), (⟨"begin", u64Ty⟩, .int .u64 bv), (⟨"end", u64Ty⟩, .int .u64 ev)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl | rfl
        · exact Or.inr ⟨b, off, rfl⟩
        · exact ⟨bv, rfl⟩
        · exact ⟨ev, rfl⟩)
      ⟨rfl, ⟨blk, hb, fun _ => hrw, hin, hsal⟩⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hrB, hrE, hfr⟩ := hwt.post hstar
    have hrBn : readNatField? prog.tags m' (.ptr b off) "nghttp3_range" "begin" = some bv.toNat := by
      simp [readNatField?, hrB, IntKind.signed]
    have hrEn : readNatField? prog.tags m' (.ptr b off) "nghttp3_range" "end" = some ev.toNat := by
      simp [readNatField?, hrE, IntKind.signed]
    have kept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr b off] x := by
        rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
        exact hdisj x hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept x blkx hb0 hne hgk
      exact (hfr.1 x (by simp [hpres]) hnot).trans hpres
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, kept'⟩
    dsimp only [nghttp3_range_init_contract]
    exact ⟨⟨bv.toNat, hrBn⟩, fun v hv => by rw [hrBn] at hv; cases hv; rfl,
      ⟨ev.toNat, hrEn⟩, fun v hv => by rw [hrEn] at hv; cases hv; rfl⟩
  · -- 2. `nghttp3_range_len`
    rcases args with _ | ⟨rArg, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨vb, hrb⟩, ⟨ve, hre⟩⟩ := hpre
    obtain ⟨b, off, bv, rfl, hrB, hbv⟩ := readField_u64_of_readNatField hB hrb
    obtain ⟨b', off', ev, heq, hrE, hev⟩ := readField_u64_of_readNatField hE hre
    injection heq with hbEq hoEq; subst hbEq hoEq
    have hcall : ∃ s, callState prog env m os "nghttp3_range_len" [.ptr b off] = some s := by
      unfold callState; rw [hpLen]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rangeTU_fn_nghttp3_range_len)
      hfLen hpLen rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"r", .ptr (.const_ rangeTy)⟩] at hq; rw [List.mem_singleton] at hq; subst hq; rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨ev - bv, h.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun x => (heq x).trans (h.2 x)⟩)
      (len_body prog b off bv ev hB hE) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"r", .ptr (.const_ rangeTy)⟩, .ptr b off)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv; exact Or.inr ⟨b, off, rfl⟩)
      ⟨rfl, hrB, hrE⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hunch⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), ⟨ev - bv, rfl⟩, ?_,
      FramePreserved.of_unchanged (fun x _ => hunch x),
      fun x blkx hb0 hne hgk => (hunch x).trans (kept x blkx hb0 hne hgk)⟩
    dsimp only [nghttp3_range_len_contract]
    have hrb' : readNatField? prog.tags m' (.ptr b off) "nghttp3_range" "begin" = some bv.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hrB, IntKind.signed, bind, Option.bind]; rfl
    have hre' : readNatField? prog.tags m' (.ptr b off) "nghttp3_range" "end" = some ev.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hrE, IntKind.signed, bind, Option.bind]; rfl
    by_cases hlt : ev.toNat < bv.toNat
    · left; intro v1 hv1 v2 hv2
      rw [hrb'] at hv1; rw [hre'] at hv2
      injection hv1 with hv1; injection hv2 with hv2; subst hv1 hv2
      exact hlt
    · right; intro v1 hv1 v2 hv2
      rw [hre'] at hv1; rw [hrb'] at hv2
      injection hv1 with hv1; injection hv2 with hv2; subst hv1 hv2
      change (ev - bv).toNat = ev.toNat - bv.toNat
      rw [BitVec.toNat_sub]
      have h1 : bv.toNat < 2 ^ IntKind.u64.bits := bv.isLt
      have h2 : ev.toNat < 2 ^ IntKind.u64.bits := ev.isLt
      change (2 ^ 64 - bv.toNat + ev.toNat) % 2 ^ 64 = ev.toNat - bv.toNat
      change bv.toNat < 2 ^ 64 at h1; change ev.toNat < 2 ^ 64 at h2
      omega
  · -- 3. `nghttp3_range_eq`
    rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨⟨_, hrab⟩, ⟨_, hrae⟩, ⟨_, hrbb⟩, ⟨_, hrbe⟩⟩ := hpre
    obtain ⟨ba, oa, ab, rfl, hAB, _⟩ := readField_u64_of_readNatField hB hrab
    obtain ⟨ba', oa', ae, hqa, hAE, _⟩ := readField_u64_of_readNatField hE hrae
    injection hqa with h1 h2; subst h1 h2
    obtain ⟨bb, ob, bbv, rfl, hBB, _⟩ := readField_u64_of_readNatField hB hrbb
    obtain ⟨bb', ob', bev, hqb, hBE, _⟩ := readField_u64_of_readNatField hE hrbe
    injection hqb with h1 h2; subst h1 h2
    have hcall : ∃ s, callState prog env m os "nghttp3_range_eq" [.ptr ba oa, .ptr bb ob] = some s := by
      unfold callState; rw [hpEq]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rangeTU_fn_nghttp3_range_eq)
      hfEq hpEq rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"a", .ptr (.const_ rangeTy)⟩, ⟨"b", .ptr (.const_ rangeTy)⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨_, h.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun x => (heq x).trans (h.2 x)⟩)
      (eq_body prog ba bb oa ob ab ae bbv bev hB hE) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"a", .ptr (.const_ rangeTy)⟩, .ptr ba oa), (⟨"b", .ptr (.const_ rangeTy)⟩, .ptr bb ob)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · exact Or.inr ⟨ba, oa, rfl⟩
        · exact Or.inr ⟨bb, ob, rfl⟩)
      ⟨rfl, hAB, hAE, hBB, hBE⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hunch⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, ?_,
      FramePreserved.of_unchanged (fun x _ => hunch x),
      fun x blkx hb0 hne hgk => (hunch x).trans (kept x blkx hb0 hne hgk)⟩
    dsimp only [nghttp3_range_eq_contract]
    intro v1 hv1 v2 hv2 v3 hv3 v4 hv4
    have h1' : readNatField? prog.tags m' (.ptr ba oa) "nghttp3_range" "begin" = some ab.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hAB, IntKind.signed, bind, Option.bind]; rfl
    have h2' : readNatField? prog.tags m' (.ptr bb ob) "nghttp3_range" "begin" = some bbv.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hBB, IntKind.signed, bind, Option.bind]; rfl
    have h3' : readNatField? prog.tags m' (.ptr ba oa) "nghttp3_range" "end" = some ae.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hAE, IntKind.signed, bind, Option.bind]; rfl
    have h4' : readNatField? prog.tags m' (.ptr bb ob) "nghttp3_range" "end" = some bev.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hBE, IntKind.signed, bind, Option.bind]; rfl
    rw [h1'] at hv1; rw [h2'] at hv2; rw [h3'] at hv3; rw [h4'] at hv4
    injection hv1 with hv1; injection hv2 with hv2; injection hv3 with hv3; injection hv4 with hv4
    subst hv1 hv2 hv3 hv4
    by_cases h1 : ab = bbv <;> by_cases h2 : ae = bev
    · subst h1 h2
      have hL : (ab == ab && ae == ae) = true := by simp
      have hR : (ab.toNat == ab.toNat && ae.toNat == ae.toNat) = true := by simp
      rw [hL, hR]; rfl
    · subst h1
      have hne : ae.toNat ≠ bev.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      have hL : (ab == ab && ae == bev) = false := by simp [beq_false_of_ne h2]
      have hR : (ab.toNat == ab.toNat && ae.toNat == bev.toNat) = false := by simp [beq_false_of_ne hne]
      rw [hL, hR]; rfl
    · have hne : ab.toNat ≠ bbv.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have hL : (ab == bbv && ae == bev) = false := by simp [beq_false_of_ne h1]
      have hR : (ab.toNat == bbv.toNat && ae.toNat == bev.toNat) = false := by simp [beq_false_of_ne hne]
      rw [hL, hR]; rfl
    · have hne : ab.toNat ≠ bbv.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have hL : (ab == bbv && ae == bev) = false := by simp [beq_false_of_ne h1]
      have hR : (ab.toNat == bbv.toNat && ae.toNat == bev.toNat) = false := by simp [beq_false_of_ne hne]
      rw [hL, hR]; rfl
  · -- 4. `nghttp3_range_cut`
    rcases args with _ | ⟨lArg, _ | ⟨rArg, _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩⟩⟩ <;> try cases hlen
    obtain ⟨⟨⟨bl, ol, blkL, rfl, hbL, hrwL, hinL, halL⟩, ⟨br, or_, blkR, rfl, hbR, hrwR, hinR, halR⟩,
      ⟨hdisjL, hdisjR⟩⟩, ⟨⟨_, hrab⟩, ⟨_, hrae⟩, ⟨_, hrbb⟩, ⟨_, hrbe⟩⟩, ⟨hlr, hla, hlb⟩⟩ := hpre
    obtain ⟨ba, oa, ab, rfl, hAB, _⟩ := readField_u64_of_readNatField hB hrab
    obtain ⟨_, _, ae, hqa, hAE, _⟩ := readField_u64_of_readNatField hE hrae
    injection hqa with h1 h2; subst h1 h2
    obtain ⟨bb, ob, bbv, rfl, hBB, _⟩ := readField_u64_of_readNatField hB hrbb
    obtain ⟨_, _, bev, hqb, hBE, _⟩ := readField_u64_of_readNatField hE hrbe
    injection hqb with h1 h2; subst h1 h2
    have hcall : ∃ s, callState prog env m os "nghttp3_range_cut"
        [.ptr bl ol, .ptr br or_, .ptr ba oa, .ptr bb ob] = some s := by
      unfold callState; rw [hpCut]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rangeTU_fn_nghttp3_range_cut)
      hfCut hpCut rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"left", .ptr rangeTy⟩, ⟨"right", .ptr rangeTy⟩,
          ⟨"a", .ptr (.const_ rangeTy)⟩, ⟨"b", .ptr (.const_ rangeTy)⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        ⟨h.1, by rw [readField_eq_of_blocks_eq heq]; exact h.2.1,
         by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.1,
         by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.2.1,
         by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.2.2.1,
         FramePreserved.of_blocks_eq heq h.2.2.2.2.2⟩)
      (cut_body prog bl br ba bb ol or_ oa ob ab ae bbv bev hsz hal hB hE) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"left", .ptr rangeTy⟩, .ptr bl ol), (⟨"right", .ptr rangeTy⟩, .ptr br or_),
          (⟨"a", .ptr (.const_ rangeTy)⟩, .ptr ba oa), (⟨"b", .ptr (.const_ rangeTy)⟩, .ptr bb ob)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨bl, ol, rfl⟩
        · exact Or.inr ⟨br, or_, rfl⟩
        · exact Or.inr ⟨ba, oa, rfl⟩
        · exact Or.inr ⟨bb, ob, rfl⟩)
      ⟨rfl, ⟨blkL, hbL, fun _ => hrwL, hinL, halL⟩, ⟨blkR, hbR, fun _ => hrwR, hinR, halR⟩,
        hAB, hAE, hBB, hBE, hlr, hla, hlb⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hrLB', hrLE', hrRB', hrRE', hfr⟩ := hwt.post hstar
    have kept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr bl ol, .ptr br or_] x := by
        rintro ⟨q, hq, hqb⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hdisjL x hqb ⟨blkx, hb0, hne, hgk⟩
        · exact hdisjR x hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept x blkx hb0 hne hgk
      exact (hfr.1 x (by simp [hpres]) hnot).trans hpres
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, kept'⟩
    dsimp only [nghttp3_range_cut_contract]
    rw [hrLB', hAB, hrLE', hBB, hrRB', hBE, hrRE', hAE]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · -- 5. `nghttp3_range_not_after`
    rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨⟨_, hrae⟩, ⟨_, hrbe⟩⟩ := hpre
    obtain ⟨ba, oa, ae, rfl, hAE, _⟩ := readField_u64_of_readNatField hE hrae
    obtain ⟨bb, ob, bev, rfl, hBE, _⟩ := readField_u64_of_readNatField hE hrbe
    have hcall : ∃ s, callState prog env m os "nghttp3_range_not_after" [.ptr ba oa, .ptr bb ob] = some s := by
      unfold callState; rw [hpNA]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := rangeTU_fn_nghttp3_range_not_after)
      hfNA hpNA rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"a", .ptr (.const_ rangeTy)⟩, ⟨"b", .ptr (.const_ rangeTy)⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)
      (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => ⟨_, h.1⟩⟩)
      (fun _ _ _ _ _ _ _ _ heq h => ⟨h.1, fun x => (heq x).trans (h.2 x)⟩)
      (not_after_body prog ba bb oa ob ae bev hE) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"a", .ptr (.const_ rangeTy)⟩, .ptr ba oa), (⟨"b", .ptr (.const_ rangeTy)⟩, .ptr bb ob)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · exact Or.inr ⟨ba, oa, rfl⟩
        · exact Or.inr ⟨bb, ob, rfl⟩)
      ⟨rfl, hAE, hBE⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hunch⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), ⟨_, rfl⟩, ?_,
      FramePreserved.of_unchanged (fun x _ => hunch x),
      fun x blkx hb0 hne hgk => (hunch x).trans (kept x blkx hb0 hne hgk)⟩
    dsimp only [nghttp3_range_not_after_contract]
    intro v1 hv1 v2 hv2
    have h1' : readNatField? prog.tags m' (.ptr ba oa) "nghttp3_range" "end" = some ae.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hAE, IntKind.signed, bind, Option.bind]; rfl
    have h2' : readNatField? prog.tags m' (.ptr bb ob) "nghttp3_range" "end" = some bev.toNat := by
      simp only [readNatField?, readField_eq_of_blocks_eq hunch, hBE, IntKind.signed, bind, Option.bind]; rfl
    rw [h1'] at hv1; rw [h2'] at hv2
    injection hv1 with hv1; injection hv2 with hv2; subst hv1 hv2
    by_cases hle : ae.toNat ≤ bev.toNat
    · have h1 : (if ae.toNat ≤ bev.toNat then (1 : BitVec IntKind.i32.bits) else 0) = 1 := by simp [hle]
      rw [h1]; simp [hle]; rfl
    · have h0 : (if ae.toNat ≤ bev.toNat then (1 : BitVec IntKind.i32.bits) else 0) = 0 := by simp [hle]
      rw [h0]; simp [hle]; rfl

end Nghttp3.Proof.Range
