import Libpsl.Proof.GetMultibyteLength
import Libpsl.Proof.LinkedLookup

/-! The existing `GetMultibyteLength` body proof under the linked program's global environment. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

/-- `GetMultibyteLength` needs only its own empty static environment and the table binding. -/
theorem gml_vcFn_of_linked_env {prog : Prog} {bt : BlockId}
    (hStats : prog.fnStatics "GetMultibyteLength" = [])
    (hTable : prog.globalEnv.lookup "multibyte_length_table" = some (bt, tblTy)) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetMultibyteLength
      (annotateCStmt {} lookupTU_fn_GetMultibyteLength.body)
      (fun m _ args => gmlPre bt m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  intro m os args _ _ hpre
  obtain ⟨htab, c, rfl⟩ := hpre
  dsimp only [lookupTU_fn_GetMultibyteLength, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hStats]
  vc_unfold
  vc_unfold
  rw [hTable]
  vc_unfold
  vc_unfold
  vc_unfold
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

/-- A body VC for the program produced by the actual linked initializer. -/
theorem gml_vcFn_linked {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    ∃ bt, vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetMultibyteLength
      (annotateCStmt {} lookupTU_fn_GetMultibyteLength.body)
      (fun m _ args => gmlPre bt m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  obtain ⟨bt, hP⟩ := linkedProgFacts_of_init h
  have hstat := initialized_static_env_empty (name := "GetMultibyteLength") h
  exact ⟨bt, gml_vcFn_of_linked_env hstat hP.table⟩

end Libpsl.Proof
