import Libpsl.Proof.Spec

/-!
# `GetMultibyteLength` (`Libpsl.Proof.GetMultibyteLength`)

The table read `multibyte_length_table[(unsigned char)c >> 4]` is in bounds: the index is below 16.
-/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem tbl_idx (u : BitVec IntKind.u8.bits) :
    0 ≤ ((BitVec.ofInt IntKind.i32.bits ((u.toNat : Nat) : Int)).sshiftRight
      (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat).toInt ∧
    ((BitVec.ofInt IntKind.i32.bits ((u.toNat : Nat) : Int)).sshiftRight
      (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat).toInt < 16 := by
  have hu : u.toNat < 256 := u.isLt
  have h4 : (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat = 4 := rfl
  have h1 : (BitVec.ofInt IntKind.i32.bits ((u.toNat : Nat) : Int)).toInt = u.toNat := by
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> simp only [IntKind.bits] <;> omega
  rw [h4, BitVec.toInt_sshiftRight, h1, Int.shiftRight_eq_div_pow]
  constructor <;> omega

theorem gml_vcFn {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    vcFn prog strictPointerConfig (noSpecs (ext := ext) prog) lookupTU_fn_GetMultibyteLength
      (annotateCStmt {} lookupTU_fn_GetMultibyteLength.body)
      (fun m _ args => gmlPre bt m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  intro m os args _ _ hpre
  obtain ⟨htab, c, rfl⟩ := hpre
  have hstat := hP.statics "GetMultibyteLength"
  dsimp only [lookupTU_fn_GetMultibyteLength, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hstat]
  simp only [List.nil_append]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  rw [hP.table]
  simp only [tblTy]
  vc_unfold
  refine ⟨by decide, ?_⟩
  obtain ⟨hlo, hhi⟩ := tbl_idx (BitVec.ofInt IntKind.u8.bits c.toInt)
  generalize ((BitVec.ofInt IntKind.i32.bits ↑(BitVec.ofInt IntKind.u8.bits c.toInt).toNat).sshiftRight
      (BitVec.ofInt IntKind.i32.bits 4).toInt.toNat).toInt = idx at hlo hhi ⊢
  obtain ⟨n, rfl⟩ : ∃ n : Nat, idx = n := ⟨idx.toNat, by omega⟩
  have hadd := htab.ptrAdd (cfg := strictPointerConfig) (tags := prog.tags) (i := 0) (d := n)
    (el := (CTy.int IntKind.i8).const_) (sizeofTy_const_byte _ _ rfl) (by omega)
  have hb0 : bp bt 0 0 = .ptr bt 0 := rfl
  rw [hb0, Nat.zero_add] at hadd
  rw [hadd]
  obtain ⟨bv, hbv⟩ := htab.readByte (tags := prog.tags) (i := n) (el := (CTy.int IntKind.i8).const_)
    (by omega) rfl rfl rfl
  obtain ⟨blk, hblk, _⟩ := htab
  refine ⟨⟨blk, hblk⟩, ?_⟩
  rw [hbv]
  vc_unfold
  exact ⟨MemUnchanged.refl m, _, rfl⟩

/-- The `CallSpec` of `GetMultibyteLength`. -/
def gmlSpec {prog : Prog} {bt : BlockId} {ext : ExtHandler} (hP : ProgFacts prog bt) :
    CallSpec prog strictPointerConfig ext :=
  mkPureSpec lookupTU_fn_GetMultibyteLength _ (gmlPre bt) (fun _ rv => ∃ r, rv = .int .i32 r)
    (by rw [hP.fn_of_mem (by
      change "GetMultibyteLength" ∈ lookupFunctionNames
      simp [lookupFunctionNames])]; rfl)
    (erase_annotateCStmt _ _)
    (fun p hp => by simp only [lookupTU_fn_GetMultibyteLength, List.mem_cons, List.not_mem_nil,
      or_false] at hp; subst hp; rfl) rfl
    (fun _ _ _ _ hslot ⟨ht, hc⟩ => ⟨Region.of_slot hslot ht, hc⟩)
    (gml_vcFn (ext := ext) hP)

end Libpsl.Proof
