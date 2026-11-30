import Zlib.Proof.Deflate.Blocks.Slow.S2P
import Zlib.Proof.Deflate.Blocks.Slow.ElseMem

/-!
# `deflate_slow` prev-match arm: the changed fields at the arm's exit memory (`Zlib.Proof.DeflateBlocksSlowS2V`)

`dbS2_prevVals`: from the statement-level facts of the arm (the tally at `m7`, `lookahead` at `m8`, the
insert loop's exit `m9'`, the three final writes), the values at `m12` of `match_length` (2),
`match_available` (0), `prev_length` (0), `strstart`, `lookahead`, `sym_next`, `match_start`, `prev_match`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

theorem dbS2_w2_sub {ml : Nat} (h3 : 3 ≤ ml) (h258 : ml ≤ 258) :
    BitVec.ofNat 32 ml - dbH2_w2 = BitVec.ofNat 32 (ml - 2) := by
  have e : dbH2_w2 = BitVec.ofNat 32 2 := by decide
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem dbS2_w1_sub {ml look : Nat} (h1 : 1 ≤ ml) (h258 : ml ≤ 258) (hle : ml - 1 ≤ look) (hl : look < 2 ^ 32) :
    BitVec.ofNat 32 look - dbG4_w1 ml = BitVec.ofNat 32 (look - (ml - 1)) := by
  have e : (dbG4_w1 ml).toNat = ml - 1 := by
    unfold dbG4_w1
    rw [show valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 from by decide]
    show (BitVec.ofInt 32 ((BitVec.ofNat 32 ml).toNat : Int) - BitVec.ofInt 32 1).toNat = ml - 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ml < 2 ^ 32), BitVec.ofInt_natCast, BitVec.toNat_sub,
      BitVec.toNat_ofNat, show (BitVec.ofInt 32 1).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : ml < 2 ^ 32)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem dbS2_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} (hok : StructLayoutOK tags internalStateSchema)
    {fld : String} {off n : Nat} (hf : internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩)
    (hrv : Sem.readVal tags m b (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hn : n < 2 ^ 32) : readNatField? tags m (.ptr b 0) "internal_state" fld = some n :=
  readNatField?_of_readVal_u32_bl hok (fd := ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩) hf rfl hrv hn

theorem dbS2_pm_untouched {P : Nat → Prop} (hP : ∀ i, P i → ¬ (164 ≤ i ∧ i < 168)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = "prev_match" → ∀ j < fd.sz, ¬ P (fd.off + j) := by
  have hall : internalStateSchema.fields.all (fun f => decide (f.name ≠ "prev_match") ||
      (decide (164 ≤ f.off) && decide (f.off + f.sz ≤ 168))) = true := by decide
  intro fd hmem hname j hj hp
  have := List.all_eq_true.mp hall fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with h | ⟨h1, h2⟩
  · exact h hname
  · exact hP _ hp ⟨by omega, by omega⟩

set_option maxHeartbeats 4000000 in
theorem dbS2_prevVals {tags : TypeEnv} {m6 m7 m8 m9 m9' m10 m11 m12 : Mem} {stBid hb pb pbuf : BlockId}
    {s6 : Block} {lc dc : Nat} {P2 : Nat → Prop}
    (hok : StructLayoutOK tags internalStateSchema) (hcs : StructSchemaComplete tags internalStateSchema)
    (hs6 : m6.blocks stBid = some s6)
    (htbm : TwoBlkMut m6 m7 stBid pbuf
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
        (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) P2)
    (hbm78 : BlkMut m7 m8 stBid (fun i => 180 ≤ i ∧ i < 180 + 4))
    (hbm89 : BlkMut m8 m9 stBid (fun i => 184 ≤ i ∧ i < 184 + 4))
    (hF : dbH2_Frame stBid hb pb m9 m9')
    (hbm10 : BlkMut m9' m10 stBid (fun i => 168 ≤ i ∧ i < 168 + 4))
    (hbm11 : BlkMut m10 m11 stBid (fun i => 160 ≤ i ∧ i < 160 + 4))
    (hbm12 : BlkMut m11 m12 stBid (fun i => 172 ≤ i ∧ i < 172 + 4))
    {look ml sn c1 pmv ms6 : Nat}
    (hms6 : Sem.readVal tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)))
    (hpm6 : readField? tags m6 (.ptr stBid 0) "internal_state" "prev_match" = some (.int .u32 (BitVec.ofNat 32 pmv)))
    (hsn7 : Sem.readVal tags m7 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))))
    (hrd8 : Sem.readVal tags m8 stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look - dbG4_w1 ml)))
    (hpl9 : readNatField? tags m9' (.ptr stBid 0) "internal_state" "prev_length" = some 0)
    (hrd10 : Sem.readVal tags m10 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0))
    (hrd11 : Sem.readVal tags m11 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)))
    (hrd12 : Sem.readVal tags m12 stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits c1 + BitVec.ofNat IntKind.u32.bits 1)))
    (hml1 : 1 ≤ ml) (hml258 : ml ≤ 258) (hmlk : ml - 1 ≤ look) (hlk32 : look < 2 ^ 32) (hsn32 : sn + 3 < 2 ^ 32)
    (hc32 : c1 + 1 < 2 ^ 32) (hms32 : ms6 < 2 ^ 32) (hpm32 : pmv < 2 ^ 32)
    (hlc : 212 + 4 * lc + 2 ≤ 2748) (hdc : 2504 + 4 * dc + 2 ≤ 2748) :
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "match_length" = some 2 ∧
    readIntField? tags m12 (.ptr stBid 0) "internal_state" "match_available" = some 0 ∧
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "prev_length" = some 0 ∧
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "strstart" = some (c1 + 1) ∧
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "lookahead" = some (look - (ml - 1)) ∧
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3) ∧
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "match_start" = some ms6 ∧
    readNatField? tags m12 (.ptr stBid 0) "internal_state" "prev_match" = some pmv := by
  obtain ⟨s7, hs7, _, _⟩ := htbm.blk1Rel s6 hs6
  obtain ⟨s8, hs8, _, _⟩ := hbm78.blkRel s7 hs7
  obtain ⟨s9, hs9, _, _⟩ := hbm89.blkRel s8 hs8
  obtain ⟨s9', hs9', _, _⟩ := hF.2.2 s9 hs9
  obtain ⟨s10, hs10, _, _⟩ := hbm10.blkRel s9' hs9'
  obtain ⟨s11, hs11, _, _⟩ := hbm11.blkRel s10 hs10
  obtain ⟨mV, hV, hVb⟩ := dbS2_k_frame_virt hF hs9
  -- reads at `m12` from `m9'` (the three final writes)
  have T9 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy tags ty, ¬ (160 ≤ off + j ∧ off + j < 164) ∧ ¬ (168 ≤ off + j ∧ off + j < 176)) →
      Sem.readVal tags m12 stBid (Int64.ofNat off) ty = Sem.readVal tags m9' stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [hbm12.readVal_nat_unchanged hs11 hlt (fun j hj hP => (hd j hj).2 ⟨by omega, by omega⟩),
      hbm11.readVal_nat_unchanged hs10 hlt (fun j hj hP => (hd j hj).1 hP),
      hbm10.readVal_nat_unchanged hs9' hlt (fun j hj hP => (hd j hj).2 ⟨by omega, by omega⟩)]
  -- reads at `m9'` from `m7` (lookahead, prev_length writes; the insert loop)
  have T7 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy tags ty, ¬ (180 ≤ off + j ∧ off + j < 188) ∧ ¬ dbH2_LoopMod (off + j)) →
      Sem.readVal tags m9' stBid (Int64.ofNat off) ty = Sem.readVal tags m7 stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [← readVal_eq_of_blocks_eq tags hVb, hV.readVal_nat_unchanged hs9 hlt (fun j hj hP => (hd j hj).2 hP),
      hbm89.readVal_nat_unchanged hs8 hlt (fun j hj hP => (hd j hj).1 ⟨by omega, by omega⟩),
      hbm78.readVal_nat_unchanged hs7 hlt (fun j hj hP => (hd j hj).1 ⟨by omega, by omega⟩)]
  have hsz : sizeofTy tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  have hszi : sizeofTy tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  rw [show (5900 : Int64) = Int64.ofNat 5900 from rfl] at hsn7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine dbS2_u32 hok (by deflate_schema_field_tac) ?_ (by decide)
    rw [hbm12.readVal_nat_unchanged hs11 (by omega) (fun j hj hP => by rw [hsz] at hj; omega)]
    exact hrd11
  · have h12 : Sem.readVal tags m12 stBid (Int64.ofNat 168) (.int .i32) = some (.int .i32 0) := by
      rw [hbm12.readVal_nat_unchanged hs11 (by omega) (fun j hj hP => by rw [hszi] at hj; omega),
        hbm11.readVal_nat_unchanged hs10 (by omega) (fun j hj hP => by rw [hszi] at hj; omega)]
      exact hrd10
    unfold readIntField?; rw [dbG3_ma_field hok h12]; rfl
  · obtain ⟨_, hpl_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hpl9
    refine dbS2_u32 hok (by deflate_schema_field_tac) ?_ (by decide)
    rw [T9 184 _ (by omega) (fun j hj => by rw [hsz] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hpl_t
  · refine dbS2_u32 hok (by deflate_schema_field_tac) ?_ hc32
    rw [hrd12, BitVec.ofNat_add_ofNat]; rfl
  · refine dbS2_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [T9 180 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      ← readVal_eq_of_blocks_eq tags hVb, hV.readVal_nat_unchanged hs9 (by omega) (fun j hj hP => by
        rw [hsz] at hj; unfold dbH2_LoopMod at hP; omega),
      hbm89.readVal_nat_unchanged hs8 (by omega) (fun j hj hP => by rw [hsz] at hj; omega), hrd8,
      dbS2_w1_sub hml1 hml258 hmlk hlk32]
  · refine dbS2_u32 hok (by deflate_schema_field_tac) ?_ hsn32
    rw [T9 5900 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      T7 5900 _ (by omega) (fun j hj => by rw [hsz] at hj; unfold dbH2_LoopMod; omega)]
    exact hsn7
  · refine dbS2_u32 hok (by deflate_schema_field_tac) ?_ hms32
    rw [T9 176 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      T7 176 _ (by omega) (fun j hj => by rw [hsz] at hj; unfold dbH2_LoopMod; omega),
      htbm.readVal1_nat_unchanged hs6 (by omega) (fun j hj hP => by rw [hsz] at hj; omega)]
    exact hms6
  · have u := fun (P : Nat → Prop) (hP : ∀ i, P i → ¬ (164 ≤ i ∧ i < 168)) => dbS2_pm_untouched hP
    have e : readField? tags m12 (.ptr stBid 0) "internal_state" "prev_match" =
        readField? tags m6 (.ptr stBid 0) "internal_state" "prev_match" := by
      rw [hbm12.readField?_unchanged hok hcs hs11 (u (fun i => 172 ≤ i ∧ i < 172 + 4) (fun i h => by omega)),
        hbm11.readField?_unchanged hok hcs hs10 (u (fun i => 160 ≤ i ∧ i < 160 + 4) (fun i h => by omega)),
        hbm10.readField?_unchanged hok hcs hs9' (u (fun i => 168 ≤ i ∧ i < 168 + 4) (fun i h => by omega)),
        dbS2_k_frame_readField hok hcs hF hs9 (by decide),
        hbm89.readField?_unchanged hok hcs hs8 (u (fun i => 184 ≤ i ∧ i < 184 + 4) (fun i h => by omega)),
        hbm78.readField?_unchanged hok hcs hs7 (u (fun i => 180 ≤ i ∧ i < 180 + 4) (fun i h => by omega)),
        htbm.readField?1_unchanged hok hcs hs6 (u (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨ (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)) (fun i h => by omega))]
    unfold readNatField?
    rw [e, hpm6]
    simp [IntKind.signed, Nat.mod_eq_of_lt hpm32]

end Zlib.Proof
