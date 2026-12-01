import Libpsl.Proof.GetMultibyteLength
import Libpsl.Proof.LinkedLookup
import Libpsl.Proof.GetReturnValue

/-! Lookup body proofs under the actual linked program's environment. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

theorem grv_vcFn_of_linked_env {prog : Prog}
    (hStats : prog.fnStatics "GetReturnValue" = []) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetReturnValue
      (annotateCStmt {} lookupTU_fn_GetReturnValue.body)
      (fun m _ args => grvPre m args)
      (fun m os args rv m' os' => os' = os ∧ grvPost m args rv m') := by
  intro m os args _ _ hpre
  obtain ⟨gb, g0, L, i, mb, rb, rfl, hg, hi, hmb, hrb⟩ := hpre
  dsimp only [lookupTU_fn_GetReturnValue, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hStats]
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
    exact ⟨fun _ => grvPost_zero m _, fun h => absurd (by decide) h⟩
  have hiL : i < L := by omega
  have hc : cmpOrd .ge (i : Int) (L : Int) = false := by simp [cmpOrd]; omega
  rw [hc] at hcmp
  rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
  vc_unfold
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  have hmbu : mb ≠ .undef := by rcases hmb with rfl | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hmbu, ?_⟩
  rcases hmb with rfl | ⟨b, o, rfl⟩
  · rw [vcUnary_null_logNot]
    vc_unfold
    refine ⟨fun _ => ⟨by simp [bp], ?_⟩, fun h => absurd (by decide) h⟩
    simp only [bp]
    vc_unfold
    obtain ⟨bv, hbv⟩ := hg.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hiL rfl rfl rfl
    refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
    rw [hbv]
    vc_unfold
    refine ⟨fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩,
      fun _ => ⟨fun h => absurd rfl h, fun _ => ?_⟩⟩
    · vc_unfold
      refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
      rw [hbv]
      vc_unfold
      obtain ⟨m', hw, hc', hrd, hnext, hne, hmeta⟩ := ICell.write
        (bv := BitVec.ofInt IntKind.i32.bits ↑bv.toNat &&& BitVec.ofInt IntKind.i32.bits 15) hrb
      refine ⟨by obtain ⟨blk, hb, _⟩ := hrb; exact ⟨blk, hb⟩, ⟨_, rfl⟩, ?_⟩
      rw [hw]
      refine ⟨_, rfl, fun _ _ _ rb' heq => ?_⟩
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at heq
      obtain ⟨-, -, -, rfl⟩ := heq
      exact ⟨Frame.of_write (List.mem_singleton_self _) hnext hne hmeta, fun _ => hc',
        fun _ => ⟨_, hrd⟩⟩
    · exact grvPost_zero m _
  · rw [vcUnary_ptr_logNot]
    vc_unfold
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    vc_unfold
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    vc_unfold
    exact grvPost_zero m _

/-- The linked `IsEOL` body needs no globals: its parameter bindings shadow the linked
environment, and its function-local static environment is empty. -/
theorem isEOL_vcFn_of_linked_env {prog : Prog}
    (hStats : prog.fnStatics "IsEOL" = []) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_IsEOL
      (annotateCStmt {} lookupTU_fn_IsEOL.body)
      (fun m _ args => isEOLPre m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  intro m os args _ _ hpre
  obtain ⟨gb, g0, L, i, hg, hi, rfl⟩ := hpre
  dsimp only [lookupTU_fn_IsEOL, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [hStats]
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
    exact ⟨fun _ => ⟨MemUnchanged.refl m, _, rfl⟩, fun h => absurd (by decide) h⟩
  have hiL : i < L := by omega
  have hc : cmpOrd .ge (i : Int) (L : Int) = false := by simp [cmpOrd]; omega
  rw [hc] at hcmp
  rw [vcBinary_ptrCmp rfl (by simp) hcmp ⟨_, _, rfl⟩]
  vc_unfold
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  simp only [bp]
  vc_unfold
  obtain ⟨bv, hbv⟩ := hg.readByte (tags := prog.tags) (el := (CTy.int IntKind.u8).const_) hiL rfl rfl rfl
  refine ⟨by obtain ⟨blk, hb, _⟩ := hg; exact ⟨blk, hb⟩, ?_⟩
  rw [hbv]
  vc_unfold
  exact ⟨MemUnchanged.refl m, _, rfl⟩

/-- A body VC for `IsEOL` under the actual linked initializer. -/
theorem isEOL_vcFn_linked {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_IsEOL
      (annotateCStmt {} lookupTU_fn_IsEOL.body)
      (fun m _ args => isEOLPre m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  have hstat := initialized_static_env_empty (name := "IsEOL") h
  exact isEOL_vcFn_of_linked_env hstat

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
    ∃ bt, TableReady m0 bt ∧
      vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetMultibyteLength
      (annotateCStmt {} lookupTU_fn_GetMultibyteLength.body)
      (fun m _ args => gmlPre bt m args)
      (fun m os _ rv m' os' => os' = os ∧ (MemUnchanged m m' ∧ ∃ r, rv = .int .i32 r)) := by
  obtain ⟨bt, hP, hready⟩ := linkedProgFacts_of_init h
  have hstat := initialized_static_env_empty (name := "GetMultibyteLength") h
  exact ⟨bt, hready, gml_vcFn_of_linked_env hstat hP.table⟩
/-- A body VC for `GetReturnValue` under the actual linked initializer. -/
theorem grv_vcFn_linked {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : initProg Libpsl.allFiles globBase staticBase strBase errnoBase =
      some (prog, gEnv, m0, os0)) :
    vcFn prog strictPointerConfig (noSpecs prog) lookupTU_fn_GetReturnValue
      (annotateCStmt {} lookupTU_fn_GetReturnValue.body)
      (fun m _ args => grvPre m args)
      (fun m os args rv m' os' => os' = os ∧ grvPost m args rv m') := by
  have hstat := initialized_static_env_empty (name := "GetReturnValue") h
  exact grv_vcFn_of_linked_env hstat

end Libpsl.Proof
