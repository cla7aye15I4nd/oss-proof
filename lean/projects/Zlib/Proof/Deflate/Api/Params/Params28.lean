import Zlib.Proof.Deflate.Api.Params.Params27

/-!
# `deflateParams`: the `requires` half of the `ZlibInv` bridge (`Zlib.Proof.DeflateApiParams28`)

`dap_preImp`: public `requires` + `ZlibInv` ⇒ `DeflateParamsPre`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dap_status_nat {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {b : BlockId} {z : Int}
    (hr : readIntField? prog.tags m (.ptr b 0) "internal_state" "status" = some z) (hz : 0 ≤ z) :
    readNatField? prog.tags m (.ptr b 0) "internal_state" "status" = some z.toNat := by
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hlo, hhi, _⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hr
  have rf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hr
  have hI : (BitVec.ofInt IntKind.i32.bits z).toInt = z := by
    dsimp only [IntKind.bits]; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold readNatField?; rw [rf]
  simp [IntKind.signed, hI, hz]

theorem dap_stream_ne_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {sb : BlockId} {dw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw) : sb ≠ os.errnoBlk := by
  intro heq; subst heq
  have hst_f := hdw.1.2.2.1
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state, ← hInv.2.1.prog_tags_eq] at hst_f
  unfold Sem.readVal Mem.readBytes at hst_f
  have hbad : Mem.inBounds eblk 56 8 = false := by simp [Mem.inBounds, hesz]
  cases ha : Mem.isAligned eblk 56 8 <;>
    simp [ha, CTy.unqual, heb, hbad, guard, failure, Alternative.failure, bind, Option.bind] at hst_f

theorem dap_preImp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (v : ClientView) (owned : BlockSet) (m : Mem)
    (os : OSState) (args : List Val)
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hcp : deflateParams_contract.pre prog.tags owned v m args)
    (hawt : Zlib.Spec.ArgsWellTyped prog deflateParams_contract.paramTys false args) :
    DeflateParamsPre prog gEnv m0 os0 m os args := by
  have h := hInv.2.1
  obtain ⟨strm, a1, a2, rfl, _, ⟨b1, rfl⟩, ⟨b2, rfl⟩⟩ := argsWellTyped_3 hawt
  dsimp only [deflateParams_contract] at hcp
  rcases hcp with ⟨hsr, hhdr⟩
  refine ⟨hInv.toLibGlobalsOk, strm, b1, b2, rfl, ?_⟩
  rcases hsr with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, hdisj, hti, hto, nI, aI, nO, aO, hni, hai, hno, hao,
    hrd, hwr, hsep⟩
  · exact Or.inl rfl
  simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
  cases sw with
  | inflate _ | inflateBack _ => cases hk
  | deflate dw =>
  obtain ⟨hdw, hdt, hslk⟩ := hsw_inv
  obtain ⟨hd, rhd, _⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.1
  have hown : ∀ b ∈ dw.ownedList, owned b := fun b hb => hsw_own b (by simpa [StreamWit.ownedList] using hb)
  have hfr' : HeapBlocksFreshFromLib m0 os0 dw.ownedList := fun b hb => hfr b (by simpa [StreamWit.ownedList] using hb)
  have hne : sb ≠ os.errnoBlk := dap_stream_ne_errno hInv hdw
  have hne0 : sb ≠ os0.errnoBlk := by rw [← hInv.toBaseInv.errnoBlkEq]; exact hne
  have hm0 : (m0.blocks sb).isNone = true := by
    obtain ⟨_, _, sblk, hpt, hsb, hrw, _⟩ := htc; cases hpt
    cases h0 : m0.blocks sb with
    | none => rfl
    | some _ =>
      exact absurd rfl (hInv.m0_blocks_disjoint_of_writable hsb hrw sb (by simp [h0]) hne0)
  have hhead := (hhdr.resolve_left Val.noConfusion) _ hdw.1.2.2.1 hd rhd
  obtain ⟨_, _, _, _, _, _, _, _, ⟨status0, hstatus, hstatuses⟩, _⟩ := hdw.1
  have hstatus0 : 0 ≤ status0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hstatuses
    omega
  have hstatusN := dap_status_nat h hstatus hstatus0
  refine Or.inr ⟨sb, 0, dw, nI, nO, aI, aO, owned, hd, rfl, htc, hdw, hti, hto, hdt, hown, rhd, ?_,
    fun hm => hnot_sb (hown sb hm), hfr', hm0, hne0, hni, hai, hno, hao, ?_, ?_, hsep, hslk⟩
  · rcases hhead with (hbusy | hfinish) | ⟨hready, hhd⟩
    · have hval := hbusy _ hstatusN
      left
      exact ⟨status0, hstatus, Or.inl (by omega)⟩
    · have hval := hfinish _ hstatusN
      left
      exact ⟨status0, hstatus, Or.inr (by omega)⟩
    · right
      refine ⟨hready, ?_⟩
      · rcases hhd with rfl | ⟨hdj1, hdj2, h69, h73, h91⟩
        · exact Or.inl rfl
        refine Or.inr ⟨hdj1, ?_, fun status gzidx rst rgz => ⟨fun e69 elen rel => ?_, fun e73 np nb noff nlen rnp enp hl => ?_,
          fun e91 cp cb coff clen rcp ecp hl => ?_, fun e69 hex => ?_, fun e73 hnm => ?_⟩⟩
        · rcases hdj2 with h0 | h1
          · exact Or.inl (h0 aO hao)
          · exact Or.inr (h1 nO hno)
        · subst e69
          have rs := dap_status_nat h rst (by decide)
          rcases hready with rfl | ⟨_, _, _, _, _, _, ⟨ep, elen', rep, rel', _⟩, _⟩
          · simp [readNatField?, readField?] at rel
          by_cases hep : ep = .null
          · have := (h69 _ rs rfl).1 ep rep hep gzidx rgz; omega
          · exact (h69 _ rs rfl).2 ep rep hep gzidx rgz elen rel
        · subst e73
          have rs := dap_status_nat h rst (by decide)
          by_cases hnp : np = .null
          · subst hnp; cases enp
          · exact (h73 _ rs rfl).2 np rnp hnp gzidx rgz nb noff nlen enp hl
        · subst e91
          have rs := dap_status_nat h rst (by decide)
          by_cases hcp' : cp = .null
          · subst hcp'; cases ecp
          · exact h91 _ rs rfl cp rcp hcp' gzidx rgz cb coff clen ecp hl
        · subst e69
          exact (h69 _ (dap_status_nat h rst (by decide)) rfl).1 .null hex rfl gzidx rgz
        · subst e73
          exact (h73 _ (dap_status_nat h rst (by decide)) rfl).1 .null hnm rfl gzidx rgz
  · rcases hrd with h0 | ⟨hr1, hr2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hr1, fun b hb hm => hr2 b hb (by rcases hm with hm | rfl; exact Or.inl (hown b hm); exact Or.inr rfl)⟩
  · rcases hwr with h0 | ⟨hr1, hr2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hr1, fun b hb hm => hr2 b hb (by rcases hm with hm | rfl; exact Or.inl (hown b hm); exact Or.inr rfl)⟩

end Zlib.Proof.DeflateApiParams
