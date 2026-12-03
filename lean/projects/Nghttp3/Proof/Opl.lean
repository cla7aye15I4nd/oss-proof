import Nghttp3.Proof.Init
import VCGen.AutoCore

namespace Nghttp3.Proof.Opl

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call
open Nghttp3.Spec Nghttp3.Opl Nghttp3.Proof

private theorem readVal_ptr_block_some {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val} (h : readVal tags m b off (.ptr el) = some v) :
    ∃ blk, m.blocks b = some blk := by
  unfold readVal at h
  cases hmb : m.blocks b with
  | none => simp [CTy.unqual, hmb, bind, Option.bind] at h
  | some blk => exact ⟨blk, rfl⟩

private theorem valScalarTyped_of_readVal_ptr {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {el : CTy} {v : Val} (hr : readVal tags m b off (.ptr el) = some v) :
    ValScalarTyped (.ptr el) v := by
  unfold readVal at hr
  simp only [CTy.unqual, bind, Option.bind] at hr
  cases hmb : m.blocks b with
  | none => simp [hmb] at hr
  | some blk =>
    simp only [hmb] at hr
    cases hal : Mem.isAligned blk off 8 with
    | false => simp [hal, guard] at hr
    | true =>
      simp only [hal, guard_true] at hr
      cases hrb : m.readBytes b off 8 with
      | none => simp [hrb] at hr
      | some bs =>
        simp only [hrb] at hr
        cases hd : Mem.decodePtr bs with
        | none => simp [hd] at hr
        | some pv =>
          simp only [hd] at hr
          cases pv with
          | null => simp at hr; subst hr; exact Or.inl rfl
          | ptr pb po => simp at hr; subst hr; exact Or.inr ⟨pb, po, rfl⟩
          | fnPtr _ => simp at hr

private theorem readVal_eq_of_block_eq {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} (h : m2.blocks b = m1.blocks b) :
    readVal tags m2 b off ty = readVal tags m1 b off ty := by
  unfold readVal
  cases ty.unqual <;> simp only [bind, Option.bind, Mem.readBytes, h]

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

private theorem readVal_ptr_of_writeBytes_sep {tags : TypeEnv} {m1 m2 : Mem} {bw br : BlockId}
    {ow or_ : Int64} {bs : List MemByte} {el : CTy}
    (hwb : m1.writeBytes bw ow bs = some m2)
    (hsep : SeparatedSlices (.ptr bw ow) bs.length (.ptr br or_) 8) :
    readVal tags m2 br or_ (.ptr el) = readVal tags m1 br or_ (.ptr el) := by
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
        simp only [CTy.unqual, bind, Option.bind, hb, beq_self_eq_true, ↓reduceIte]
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

private theorem vcCast_ptr (m : Mem) (el : CTy) (v : Val) (hv : ValScalarTyped (.ptr el) v)
    (K : Val → CTy → Prop) :
    vcCast m (.ptr el) v K ↔ K v (.ptr el) := by
  unfold vcCast vcPureCast?
  rcases hv with rfl | ⟨b, off, rfl⟩ <;>
    simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte]

/-! ## 1. `nghttp3_opl_init` -/

theorem init_body (prog : Prog) (b : BlockId) (off : Int64)
    (hsz : sizeofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (hal : alignofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (hH : fieldLayout? prog.tags (.structTy "nghttp3_opl") "head" = some (0, .ptr oplEntryTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) oplTU_fn_nghttp3_opl_init
      (annotateCStmt {} oplTU_fn_nghttp3_opl_init.body)
      (fun m _ args => args = [.ptr b off] ∧ StructCell prog.tags m b off "nghttp3_opl" true)
      (fun m _ _ rv m' _ => rv = .void ∧
        readField? prog.tags m' (.ptr b off) "nghttp3_opl" "head" = some .null ∧
        FramePreserved m m' (writes [.ptr b off])) := by
  intro m os args _ _ ⟨hargs, hs0⟩
  subst args
  have hblk0 : ∃ blk, m.blocks b = some blk := ⟨hs0.choose, hs0.choose_spec.1⟩
  have hH' : fieldLayout? prog.tags oplTy "head" = some (0, .ptr oplEntryTy) := by
    simpa [fieldLayout?, CTy.unqual, oplTy] using hH
  have hsz_ptr : sizeofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal_ptr : alignofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold alignofTy alignofAux; rfl
  obtain ⟨m1, hw1, _, hf1, _, _, hwb1⟩ :=
    StructCell.writeField_some hs0 hH rfl (by rw [hsz, hsz_ptr]; decide)
      (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_zero 8)
      (Or.inl rfl)
  have hr1 : readVal prog.tags m1 b (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr oplEntryTy) = some .null := by
    rcases hf1 with ⟨f, t, hfl, hr⟩; rw [hH] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hne : ∀ x, x ≠ b → m1.blocks x = m.blocks x := fun x hx => writeBytes_blocks_ne hwb1 hx
  have hframe : FramePreserved m m1 (writes [.ptr b off]) := by
    constructor
    · intro x _ hnot
      exact hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
      cases hpres
  dsimp only [oplTU_fn_nghttp3_opl_init, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hH']; dsimp only
  iterate 3 vc_unfold
  refine ⟨hblk0, Or.inl rfl, ?_⟩
  rw [hw1]; dsimp only
  refine ⟨?_, hframe⟩
  simp only [readField?, hH, bind, Option.bind]
  exact hr1

/-! ## 2. `nghttp3_opl_clear` -/

theorem clear_body (prog : Prog) (b : BlockId) (off : Int64)
    (hsz : sizeofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (hal : alignofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (hH : fieldLayout? prog.tags (.structTy "nghttp3_opl") "head" = some (0, .ptr oplEntryTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) oplTU_fn_nghttp3_opl_clear
      (annotateCStmt {} oplTU_fn_nghttp3_opl_clear.body)
      (fun m _ args => args = [.ptr b off] ∧ StructCell prog.tags m b off "nghttp3_opl" true)
      (fun m _ _ rv m' _ => rv = .void ∧
        readField? prog.tags m' (.ptr b off) "nghttp3_opl" "head" = some .null ∧
        FramePreserved m m' (writes [.ptr b off])) := by
  intro m os args _ _ ⟨hargs, hs0⟩
  subst args
  have hblk0 : ∃ blk, m.blocks b = some blk := ⟨hs0.choose, hs0.choose_spec.1⟩
  have hH' : fieldLayout? prog.tags oplTy "head" = some (0, .ptr oplEntryTy) := by
    simpa [fieldLayout?, CTy.unqual, oplTy] using hH
  have hsz_ptr : sizeofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal_ptr : alignofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold alignofTy alignofAux; rfl
  obtain ⟨m1, hw1, _, hf1, _, _, hwb1⟩ :=
    StructCell.writeField_some hs0 hH rfl (by rw [hsz, hsz_ptr]; decide)
      (by rw [hal, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_zero 8)
      (Or.inl rfl)
  have hr1 : readVal prog.tags m1 b (Int64.ofInt (off.toInt + (0 : Nat))) (.ptr oplEntryTy) = some .null := by
    rcases hf1 with ⟨f, t, hfl, hr⟩; rw [hH] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hne : ∀ x, x ≠ b → m1.blocks x = m.blocks x := fun x hx => writeBytes_blocks_ne hwb1 hx
  have hframe : FramePreserved m m1 (writes [.ptr b off]) := by
    constructor
    · intro x _ hnot
      exact hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hne x (fun h => hnot ⟨.ptr b off, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
      cases hpres
  dsimp only [oplTU_fn_nghttp3_opl_clear, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hH']; dsimp only
  iterate 3 vc_unfold
  refine ⟨hblk0, Or.inl rfl, ?_⟩
  rw [hw1]; dsimp only
  refine ⟨?_, hframe⟩
  simp only [readField?, hH, bind, Option.bind]
  exact hr1

/-! ## 3. `nghttp3_opl_push` -/

theorem push_body (prog : Prog) (bo be : BlockId) (oo oe : Int64) (oldHead : Val)
    (hszO : sizeofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (halO : alignofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (hH : fieldLayout? prog.tags (.structTy "nghttp3_opl") "head" = some (0, .ptr oplEntryTy))
    (hszE : sizeofTy prog.tags (.structTy "nghttp3_opl_entry") = 8)
    (halE : alignofTy prog.tags (.structTy "nghttp3_opl_entry") = 8)
    (hN : fieldLayout? prog.tags (.structTy "nghttp3_opl_entry") "next" = some (0, .ptr oplEntryTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) oplTU_fn_nghttp3_opl_push
      (annotateCStmt {} oplTU_fn_nghttp3_opl_push.body)
      (fun m _ args => args = [.ptr bo oo, .ptr be oe] ∧
        StructCell prog.tags m bo oo "nghttp3_opl" true ∧
        StructCell prog.tags m be oe "nghttp3_opl_entry" true ∧
        readField? prog.tags m (.ptr bo oo) "nghttp3_opl" "head" = some oldHead ∧
        SeparatedSlices (.ptr bo oo) 8 (.ptr be oe) 8)
      (fun m _ _ rv m' _ => rv = .void ∧
        readField? prog.tags m' (.ptr be oe) "nghttp3_opl_entry" "next" = some oldHead ∧
        readField? prog.tags m' (.ptr bo oo) "nghttp3_opl" "head" = some (.ptr be oe) ∧
        FramePreserved m m' (writes [.ptr bo oo, .ptr be oe])) := by
  intro m os args _ _ ⟨hargs, hso0, hse0, hrH, hsep⟩
  subst args
  unfold readField? at hrH
  simp only [hH, bind, Option.bind] at hrH
  have hold_ty : ValScalarTyped (.ptr oplEntryTy) oldHead := valScalarTyped_of_readVal_ptr hrH
  have hbo0 : ∃ blk, m.blocks bo = some blk := ⟨hso0.choose, hso0.choose_spec.1⟩
  have hbe0 : ∃ blk, m.blocks be = some blk := ⟨hse0.choose, hse0.choose_spec.1⟩
  have hH' : fieldLayout? prog.tags oplTy "head" = some (0, .ptr oplEntryTy) := by
    simpa [fieldLayout?, CTy.unqual, oplTy] using hH
  have hN' : fieldLayout? prog.tags oplEntryTy "next" = some (0, .ptr oplEntryTy) := by
    simpa [fieldLayout?, CTy.unqual, oplEntryTy] using hN
  have hsz_ptr : sizeofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal_ptr : alignofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold alignofTy alignofAux; rfl
  -- Write 1: ent->next = oldHead
  obtain ⟨m1, hw1, _, hf1N, _, _, hwb1⟩ :=
    StructCell.writeField_some hse0 hN rfl (by rw [hszE, hsz_ptr]; decide)
      (by rw [halE, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_zero 8) hold_ty
  have hso1 : StructCell prog.tags m1 bo oo "nghttp3_opl" true :=
    structCell_of_writeBytes hwb1 hso0
  have hbo1 : ∃ blk, m1.blocks bo = some blk := ⟨hso1.choose, hso1.choose_spec.1⟩
  -- Write 2: opl->head = ent
  obtain ⟨m2, hw2, _, hf2H, bs2, hbs2, hwb2⟩ :=
    StructCell.writeField_some hso1 hH rfl (by rw [hszO, hsz_ptr]; decide)
      (by rw [halO, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_zero 8)
      (Or.inr ⟨be, oe, rfl⟩)
  have hr1N : readVal prog.tags m1 be (Int64.ofInt (oe.toInt + (0 : Nat))) (.ptr oplEntryTy) = some oldHead := by
    rcases hf1N with ⟨f, t, hfl, hr⟩; rw [hN] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hadd0 : ∀ x : Int64, Int64.ofInt (x.toInt + ((0 : Nat) : Int)) = x := fun x => by
    simp only [Int.ofNat_zero, Int.add_zero]
    rcases x with ⟨⟨bv⟩⟩; change Int64.ofUInt64 ⟨BitVec.ofInt 64 bv.toInt⟩ = _; congr 2; exact BitVec.ofInt_toInt
  have hr2N : readVal prog.tags m2 be (Int64.ofInt (oe.toInt + (0 : Nat))) (.ptr oplEntryTy) = some oldHead := by
    have hbs2Len : bs2.length = 8 := hbs2.trans hsz_ptr
    rw [readVal_ptr_of_writeBytes_sep hwb2 (by rw [hadd0, hadd0, hbs2Len]; exact hsep)]
    exact hr1N
  have hr2H : readVal prog.tags m2 bo (Int64.ofInt (oo.toInt + (0 : Nat))) (.ptr oplEntryTy) = some (.ptr be oe) := by
    rcases hf2H with ⟨f, t, hfl, hr⟩; rw [hH] at hfl; injection hfl with hfl; cases hfl; exact hr
  have hm2_ne : ∀ x, x ≠ bo → x ≠ be → m2.blocks x = m.blocks x := fun x hxo hxe =>
    (writeBytes_blocks_ne hwb2 hxo).trans (writeBytes_blocks_ne hwb1 hxe)
  have hframe : FramePreserved m m2 (writes [.ptr bo oo, .ptr be oe]) := by
    constructor
    · intro x _ hnot
      exact hm2_ne x
        (fun h => hnot ⟨.ptr bo oo, List.Mem.head _, by subst h; rfl⟩)
        (fun h => hnot ⟨.ptr be oe, List.Mem.tail _ (List.Mem.head _), by subst h; rfl⟩)
    · intro x blkx habs hpres hnot
      rw [hm2_ne x
        (fun h => hnot ⟨.ptr bo oo, List.Mem.head _, by subst h; rfl⟩)
        (fun h => hnot ⟨.ptr be oe, List.Mem.tail _ (List.Mem.head _), by subst h; rfl⟩),
        habs] at hpres
      cases hpres
  dsimp only [oplTU_fn_nghttp3_opl_push, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hN']; dsimp only
  iterate 4 vc_unfold
  rw [hH']; dsimp only
  refine ⟨rfl, hbo0, ?_⟩
  rw [hrH]; dsimp only
  refine ⟨hbe0, ?_⟩
  rw [vcCast_ptr m oplEntryTy oldHead hold_ty]
  refine ⟨hold_ty, ?_⟩
  rw [hw1]; dsimp only
  vc_unfold
  refine ⟨hbo1, Or.inr ⟨be, oe, rfl⟩, ?_⟩
  rw [hw2]; dsimp only
  refine ⟨?_, ?_, hframe⟩
  all_goals simp only [readField?, hN, hH, bind, Option.bind]
  · exact hr2N
  · exact hr2H

/-! ## 4. `nghttp3_opl_pop` -/

theorem pop_body (prog : Prog) (bo : BlockId) (oo : Int64) (headVal : Val)
    (hszO : sizeofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (halO : alignofTy prog.tags (.structTy "nghttp3_opl") = 8)
    (hH : fieldLayout? prog.tags (.structTy "nghttp3_opl") "head" = some (0, .ptr oplEntryTy))
    (hN : fieldLayout? prog.tags (.structTy "nghttp3_opl_entry") "next" = some (0, .ptr oplEntryTy)) :
    vcFn prog strict (SpecEnv.empty prog strict Libc.ExtStep) oplTU_fn_nghttp3_opl_pop
      (annotateCStmt {} oplTU_fn_nghttp3_opl_pop.body)
      (fun m _ args => args = [.ptr bo oo] ∧
        StructCell prog.tags m bo oo "nghttp3_opl" true ∧
        readField? prog.tags m (.ptr bo oo) "nghttp3_opl" "head" = some headVal ∧
        (∀ be oe, headVal = .ptr be oe →
          ∃ nextVal, readField? prog.tags m (.ptr be oe) "nghttp3_opl_entry" "next" = some nextVal))
      (fun m _ _ rv m' _ =>
        rv = headVal ∧
        (headVal = .null → ∀ x, m'.blocks x = m.blocks x) ∧
        (∀ be oe nextVal, headVal = .ptr be oe →
          readField? prog.tags m (.ptr be oe) "nghttp3_opl_entry" "next" = some nextVal →
          readField? prog.tags m' (.ptr bo oo) "nghttp3_opl" "head" = some nextVal ∧
          FramePreserved m m' (writes [.ptr bo oo]))) := by
  intro m os args _ _ ⟨hargs, hso0, hrH, hnext⟩
  subst args
  unfold readField? at hrH
  simp only [hH, bind, Option.bind] at hrH
  have hhead_ty : ValScalarTyped (.ptr oplEntryTy) headVal := valScalarTyped_of_readVal_ptr hrH
  have hbo0 : ∃ blk, m.blocks bo = some blk := ⟨hso0.choose, hso0.choose_spec.1⟩
  have hH' : fieldLayout? prog.tags oplTy "head" = some (0, .ptr oplEntryTy) := by
    simpa [fieldLayout?, CTy.unqual, oplTy] using hH
  have hN' : fieldLayout? prog.tags oplEntryTy "next" = some (0, .ptr oplEntryTy) := by
    simpa [fieldLayout?, CTy.unqual, oplEntryTy] using hN
  have hsz_ptr : sizeofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold sizeofTy sizeofAux; rfl
  have hal_ptr : alignofTy prog.tags (.ptr oplEntryTy) = 8 := by unfold alignofTy alignofAux; rfl
  have hsz_lt : max 1 (sizeofTy prog.tags (.ptr oplEntryTy)) < ptrDiffLimit := by
    rw [hsz_ptr]; simp [ptrDiffLimit]
  have hal_pos : 0 < max 1 (alignofTy prog.tags (.ptr oplEntryTy)) := by
    rw [hal_ptr]; decide
  dsimp only [oplTU_fn_nghttp3_opl_pop, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  dsimp only
  iterate 5 vc_unfold
  rw [hH']; dsimp only
  refine ⟨rfl, hbo0, ?_⟩
  rw [hrH]; dsimp only
  rw [vcCast_ptr m oplEntryTy headVal hhead_ty]
  dsimp only [vcBindVal]
  refine ⟨hsz_lt, hal_pos, hhead_ty, ?_⟩
  rcases hhead_ty with rfl | ⟨be, oe, rfl⟩
  · -- Empty freelist: ent == NULL
    iterate 7 vc_unfold
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    iterate 3 vc_unfold
    exact fun _ _ _ h => by cases h
  · -- Non-empty freelist: ent == .ptr be oe
    obtain ⟨nextVal, hrN_orig⟩ := hnext be oe rfl
    have hrN := hrN_orig
    unfold readField? at hrN
    simp only [hN, bind, Option.bind] at hrN
    have hnext_ty : ValScalarTyped (.ptr oplEntryTy) nextVal := valScalarTyped_of_readVal_ptr hrN
    have hbe0 : ∃ blk, m.blocks be = some blk := readVal_ptr_block_some hrN
    obtain ⟨m1, hw1, _, hf1H, _, _, hwb1⟩ :=
      StructCell.writeField_some hso0 hH rfl (by rw [hszO, hsz_ptr]; decide)
        (by rw [halO, hal_ptr]; exact Nat.dvd_refl 8) (by rw [hal_ptr]; exact Nat.dvd_zero 8)
        hnext_ty
    have hr1H : readVal prog.tags m1 bo (Int64.ofInt (oo.toInt + (0 : Nat))) (.ptr oplEntryTy) = some nextVal := by
      rcases hf1H with ⟨f, t, hfl, hr⟩; rw [hH] at hfl; injection hfl with hfl; cases hfl; exact hr
    have hne : ∀ x, x ≠ bo → m1.blocks x = m.blocks x := fun x hx => writeBytes_blocks_ne hwb1 hx
    have hframe : FramePreserved m m1 (writes [.ptr bo oo]) := by
      constructor
      · intro x _ hnot
        exact hne x (fun h => hnot ⟨.ptr bo oo, List.Mem.head _, by subst h; rfl⟩)
      · intro x blkx habs hpres hnot
        rw [hne x (fun h => hnot ⟨.ptr bo oo, List.Mem.head _, by subst h; rfl⟩), habs] at hpres
        cases hpres
    iterate 7 vc_unfold
    intro off' hoff'; rw [hoff']
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hN']; dsimp only
    refine ⟨rfl, hbe0, ?_⟩
    rw [hrN]; dsimp only
    refine ⟨hbo0, ?_⟩
    rw [vcCast_ptr m oplEntryTy nextVal hnext_ty]
    refine ⟨hnext_ty, ?_⟩
    rw [hw1]; dsimp only
    refine ⟨rfl, (fun h => by cases h), fun be' oe' nv heq hrf => ?_⟩
    injection heq with h1 h2; subst h1 h2
    rw [hrN_orig] at hrf; injection hrf with hnv; subst hnv
    refine ⟨?_, hframe⟩
    simp only [readField?, hH, bind, Option.bind]
    exact hr1H

/-! ## 5. `Goal.safety` Bridge (`opl_calls`) -/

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

theorem opl_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    {c} (hc : c ∈ Nghttp3.Opl.oplTUContracts)
    {m} (kept : GlobalsKept os0.errnoBlk m0 m) {os args}
    (hlen : args.length = c.paramTys.length)
    (_hty : ∀ ty v, (ty, v) ∈ c.paramTys.zip args → ValHasCTy ty v)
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
  obtain ⟨⟨hfInit, hfPush, hfPop, hfClear⟩, ⟨hszO, halO, hH, hszE, halE, hN⟩⟩ := opl_link hi
  obtain ⟨⟨_, _, _, _, hpInit, hpClear, hpPop, hpPush, _, _, _⟩, _, _⟩ := wave6_protos hi
  have kept_of_frame : ∀ {m' : Mem} {p : Val},
      DisjointFrom p (LibGlobals os0.errnoBlk m0) →
      FramePreserved m m' (writes [p]) → GlobalsKept os0.errnoBlk m0 m' := by
    intro m' p hdisj hfr b blk hb0 hne hgk
    have hnot : ¬ writes [p] b := by
      rintro ⟨q, hq, hqb⟩; rw [List.mem_singleton] at hq; subst hq
      exact hdisj b hqb ⟨blk, hb0, hne, hgk⟩
    have hpres := kept b blk hb0 hne hgk
    exact (hfr.1 b (by simp [hpres]) hnot).trans hpres
  change c ∈ [nghttp3_opl_init_contract, nghttp3_opl_push_contract, nghttp3_opl_pop_contract,
    nghttp3_opl_clear_contract] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · -- 1. `nghttp3_opl_init`
    rcases args with _ | ⟨pArg, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hsal⟩, hdisj⟩ := hpre
    have hcall : ∃ s, callState prog env m os "nghttp3_opl_init" [.ptr b off] = some s := by
      unfold callState; rw [hpInit]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := oplTU_fn_nghttp3_opl_init)
      hfInit hpInit rfl (erase_annotateCStmt {} _)
      (fun q hq => by change q ∈ [⟨"opl", .ptr oplTy⟩] at hq; rw [List.mem_singleton] at hq; subst hq; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        ⟨h.1, by rw [readField_eq_of_blocks_eq heq]; exact h.2.1, FramePreserved.of_blocks_eq heq h.2.2⟩)
      (init_body prog b off hszO halO hH) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"opl", .ptr oplTy⟩, .ptr b off)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv; exact Or.inr ⟨b, off, rfl⟩)
      ⟨rfl, ⟨blk, hb, fun _ => hrw, hin, hsal⟩⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hrH, hfr⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, kept_of_frame hdisj hfr⟩
    dsimp only [nghttp3_opl_init_contract]
    exact ⟨⟨.null, hrH⟩, fun v hv => by rw [hrH] at hv; cases hv; rfl⟩
  · -- 2. `nghttp3_opl_push`
    rcases args with _ | ⟨oArg, _ | ⟨eArg, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨⟨⟨bo, oo, blkO, rfl, hbO, hrwO, hinO, halO_⟩, ⟨be, oe, blkE, rfl, hbE, hrwE, hinE, halE_⟩,
      ⟨hdisjO, hdisjE⟩, ⟨oldHead, hrH⟩⟩, hsep⟩ := hpre
    have hcall : ∃ s, callState prog env m os "nghttp3_opl_push" [.ptr bo oo, .ptr be oe] = some s := by
      unfold callState; rw [hpPush]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := oplTU_fn_nghttp3_opl_push)
      hfPush hpPush rfl (erase_annotateCStmt {} _)
      (fun q hq => by
        change q ∈ [⟨"opl", .ptr oplTy⟩, ⟨"ent", .ptr oplEntryTy⟩] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        ⟨h.1, by rw [readField_eq_of_blocks_eq heq]; exact h.2.1,
         by rw [readField_eq_of_blocks_eq heq]; exact h.2.2.1,
         FramePreserved.of_blocks_eq heq h.2.2.2⟩)
      (push_body prog bo be oo oe oldHead hszO halO hH hszE halE hN) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"opl", .ptr oplTy⟩, .ptr bo oo), (⟨"ent", .ptr oplEntryTy⟩, .ptr be oe)] at hpv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpv
        rcases hpv with rfl | rfl
        · exact Or.inr ⟨bo, oo, rfl⟩
        · exact Or.inr ⟨be, oe, rfl⟩)
      ⟨rfl, ⟨blkO, hbO, fun _ => hrwO, hinO, halO_⟩, ⟨blkE, hbE, fun _ => hrwE, hinE, halE_⟩, hrH, hsep⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hrN', hrH', hfr⟩ := hwt.post hstar
    have kept' : GlobalsKept os0.errnoBlk m0 m' := fun x blkx hb0 hne hgk => by
      have hnot : ¬ writes [.ptr bo oo, .ptr be oe] x := by
        rintro ⟨q, hq, hqb⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hdisjO x hqb ⟨blkx, hb0, hne, hgk⟩
        · exact hdisjE x hqb ⟨blkx, hb0, hne, hgk⟩
      have hpres := kept x blkx hb0 hne hgk
      exact (hfr.1 x (by simp [hpres]) hnot).trans hpres
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, kept'⟩
    dsimp only [nghttp3_opl_push_contract]
    refine ⟨fun v hv => by rw [hrH'] at hv; cases hv; rfl, ?_⟩
    rw [hrN', hrH]
  · -- 3. `nghttp3_opl_pop`
    rcases args with _ | ⟨pArg, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨bo, oo, blk, rfl, hb, hrw, hin, hsal⟩, hdisj, headVal, hrH, hnext⟩ := hpre
    have hhead_raw : readVal prog.tags m bo (Int64.ofInt (oo.toInt + (0 : Nat))) (.ptr oplEntryTy) = some headVal := by
      simpa [readField?, hH, bind, Option.bind] using hrH
    have hhead_cty : ValHasCTy (.ptr oplEntryTy) headVal := by
      rcases valScalarTyped_of_readVal_ptr hhead_raw with h | ⟨be, oe, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨be, oe, h⟩
    have hcall : ∃ s, callState prog env m os "nghttp3_opl_pop" [.ptr bo oo] = some s := by
      unfold callState; rw [hpPop]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := oplTU_fn_nghttp3_opl_pop)
      hfPop hpPop rfl (erase_annotateCStmt {} _)
      (fun q hq => by change q ∈ [⟨"opl", .ptr oplTy⟩] at hq; rw [List.mem_singleton] at hq; subst hq; rfl)
      (Or.inr ⟨rfl, fun _ _ _ rv _ _ h => by rw [h.1]; exact valScalarTyped_of_readVal_ptr hhead_raw⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        ⟨h.1, fun h0 x => (heq x).trans (h.2.1 h0 x),
         fun be oe nv heqH hrN =>
           let ⟨hr', hfr⟩ := h.2.2 be oe nv heqH hrN
           ⟨by rw [readField_eq_of_blocks_eq heq]; exact hr', FramePreserved.of_blocks_eq heq hfr⟩⟩)
      (pop_body prog bo oo headVal hszO halO hH hN) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"opl", .ptr oplTy⟩, .ptr bo oo)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv; exact Or.inr ⟨bo, oo, rfl⟩)
      ⟨rfl, ⟨blk, hb, fun _ => hrw, hin, hsal⟩, hrH, fun be oe heq => by
        rcases hnext with h0 | hsome
        · rw [h0] at heq; cases heq
        · rw [heq] at hsome; exact Option.isSome_iff_exists.mp hsome⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hnull, hnonnull⟩ := hwt.post hstar
    have hfr : FramePreserved m m' (writes [.ptr bo oo]) := by
      rcases hhead_cty with rfl | ⟨be, oe, rfl⟩
      · exact FramePreserved.of_unchanged (fun x _ => hnull rfl x)
      · rcases hnext with h0 | hsome
        · cases h0
        · obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hsome
          exact (hnonnull be oe nv rfl hnv).2
    refine ⟨fun h => absurd h (by decide), hhead_cty, ?_, hfr, kept_of_frame hdisj hfr⟩
    refine ⟨hrH, hnull, fun hne => ?_⟩
    rcases hhead_cty with rfl | ⟨be, oe, rfl⟩
    · exact (hne rfl).elim
    · rcases hnext with h0 | hsome
      · cases h0
      · obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hsome
        rw [hnv]; exact (hnonnull be oe nv rfl hnv).1
  · -- 3. `nghttp3_opl_clear`
    rcases args with _ | ⟨pArg, _ | _⟩ <;> try cases hlen
    obtain ⟨⟨b, off, blk, rfl, hb, hrw, hin, hsal⟩, hdisj⟩ := hpre
    have hcall : ∃ s, callState prog env m os "nghttp3_opl_clear" [.ptr b off] = some s := by
      unfold callState; rw [hpClear]; exact ⟨_, rfl⟩
    obtain ⟨s, hcall⟩ := hcall
    refine ⟨s, hcall, ?_⟩
    have hwt := WPTerm.callState_of_vcFn (fn := oplTU_fn_nghttp3_opl_clear)
      hfClear hpClear rfl (erase_annotateCStmt {} _)
      (fun q hq => by change q ∈ [⟨"opl", .ptr oplTy⟩] at hq; rw [List.mem_singleton] at hq; subst hq; rfl)
      (Or.inl ⟨rfl, fun _ _ _ _ _ _ h => h.1⟩)
      (fun _ _ _ _ _ _ _ _ heq h =>
        ⟨h.1, by rw [readField_eq_of_blocks_eq heq]; exact h.2.1, FramePreserved.of_blocks_eq heq h.2.2⟩)
      (clear_body prog b off hszO halO hH) rfl
      (fun pv hpv => by
        change pv ∈ [(⟨"opl", .ptr oplTy⟩, .ptr b off)] at hpv
        rw [List.mem_singleton] at hpv; subst hpv; exact Or.inr ⟨b, off, rfl⟩)
      ⟨rfl, ⟨blk, hb, fun _ => hrw, hin, hsal⟩⟩ hcall
    refine ⟨hwt.safe, hwt.terminatesSafely, fun rv m' os' hstar => ?_⟩
    obtain ⟨rfl, hrH, hfr⟩ := hwt.post hstar
    refine ⟨fun h => absurd h (by decide), rfl, ?_, hfr, kept_of_frame hdisj hfr⟩
    dsimp only [nghttp3_opl_clear_contract]
    exact ⟨⟨.null, hrH⟩, fun v hv => by rw [hrH] at hv; cases hv; rfl⟩

end Nghttp3.Proof.Opl
