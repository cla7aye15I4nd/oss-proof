import Zlib.Proof.Deflate.Main.SafeW

/-!
# `deflate()` — the `ZlibInv` pre bridge (`Zlib.Proof.DeflateMainPreImp`)
-/

namespace Zlib.Proof.DeflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dm_nat_of_int {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {z : Int}
    (hz : readIntField? tags m p st fld = some z) (h0 : 0 ≤ z) : readNatField? tags m p st fld = some z.toNat := by
  unfold readIntField? at hz; unfold readNatField?
  cases hr : readField? tags m p st fld with
  | none => simp [hr] at hz
  | some v =>
    rw [hr] at hz
    match v, hz with
    | .int k bv, hz =>
      simp only [bind, Option.bind] at hz ⊢
      injection hz with hz; subst hz
      cases hs : k.signed
      · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq]
        have hl := bv.isLt
        have e := BitVec.toInt_eq_toNat_cond bv
        generalize (2 : Nat) ^ k.bits = P at hl e
        split at e <;> omega
      · simp [h0]
    | .undef, hz => simp [bind, Option.bind] at hz
    | .void, hz => simp [bind, Option.bind] at hz
    | .ptr _ _, hz => simp [bind, Option.bind] at hz
    | .null, hz => simp [bind, Option.bind] at hz
    | .fnPtr _, hz => simp [bind, Option.bind] at hz
    | .vaList _, hz => simp [bind, Option.bind] at hz

private theorem dmp_dj {p : Val} {A B : BlockSet} (h : DisjointFrom p A) (hBA : ∀ b, B b → A b) :
    DisjointFrom p B := fun b hb hB => h b hb (hBA b hB)

/-- `DeflatePre` at a call of `deflate()` satisfying the contract (the `preImp` field of `DeflateSafeObl`). -/
theorem dm_preImp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {args : List Val}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hcp : Zlib.Deflate.deflate_contract.pre prog.tags owned v m args) :
    DeflatePre prog gEnv m0 os0 m os args := by
  dsimp only [Zlib.Deflate.deflate_contract] at hcp
  split at hcp
  case h_2 => exact hcp.elim
  rename_i strm bv
  obtain ⟨hsr, hrest⟩ := hcp
  rcases hsr with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, hdisj, hti, hto, nIn, avIn, nOut, avOut,
    hni, hai, hno, hao, hinb, houtb, hio⟩
  · exact ⟨hInv.toLibGlobalsOk, _, bv, rfl, Or.inl rfl⟩
  simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
  obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hkind, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
  cases sw with
  | inflate _ | inflateBack _ => cases hkind
  | deflate dw =>
  obtain ⟨hdw, hdt, hsl⟩ := hsw_inv
  obtain ⟨hm0, hne_e⟩ := Zlib.Proof.InflateSyncCopy.zStream_cell_fresh_m0 h hInv htc
  obtain ⟨_, _, r_state, _, _, _, _, _, ⟨status0, hstatus, hstatuses⟩, _, ⟨gzhd, r_gzhd, _⟩, _⟩ := hdw.1
  have hstatus0 : 0 ≤ status0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hstatuses
    omega
  have hstatusN := dm_nat_of_int hstatus hstatus0
  have hown : ∀ b, (b ∈ dw.ownedList ∨ b = sb) → owned b ∨ PtrBlock (Val.ptr sb 0) = some b := by
    rintro b (hb | rfl)
    · exact Or.inl (hsw_own b hb)
    · exact Or.inr rfl
  rcases hrest with hnull | hrest
  · cases hnull
  have hhead := hrest _ r_state gzhd r_gzhd
  refine ⟨hInv.toLibGlobalsOk, _, bv, rfl, Or.inr ⟨sb, 0, dw, nIn, nOut, avIn, avOut, owned, gzhd, rfl, htc, hdw, hti,
    hto, hdt, hsw_own, r_gzhd, ?_, fun hm => hnot_sb (hsw_own sb hm), hfr, hm0, hne_e, hni, hai, hno, hao, ?_,
    ?_, hio, hsl⟩⟩
  · rcases hhead with (hbusy | hfinish) | ⟨hready, hcl⟩
    · have hval := hbusy _ hstatusN
      left
      exact ⟨status0, hstatus, Or.inl (by omega)⟩
    · have hval := hfinish _ hstatusN
      left
      exact ⟨status0, hstatus, Or.inr (by omega)⟩
    · right
      refine ⟨hready, ?_⟩
      · rcases hcl with hn | ⟨hdS, hO, h69, h73, h91⟩
        · exact Or.inl hn
        refine Or.inr ⟨hdS, ?_, fun status gzidx hs hg => ⟨fun e elen hel => ?_, fun e np nb noff nlen hnp hnpe hlen => ?_,
          fun e cp cb coff clen hcp' hcpe hlen => ?_, fun e hnull => ?_, fun e hnull => ?_⟩⟩
        · rcases hO with hA | hB
          · exact Or.inl (hA avOut hao)
          · exact Or.inr (hB nOut hno)
        · subst e
          have hsN := dm_nat_of_int hs (by decide)
          obtain ⟨h69a, h69b⟩ := h69 _ hsN rfl
          rcases hready with rfl | ⟨_, _, _, _, _, _, ⟨ep, elen0, hep, _, _⟩, _, _⟩
          · simp [readNatField?, readField?] at hel
          · by_cases hep0 : ep = .null
            · have := h69a ep hep hep0 gzidx hg; omega
            · exact h69b ep hep hep0 gzidx hg elen hel
        · subst e
          have hsN := dm_nat_of_int hs (by decide)
          exact (h73 _ hsN rfl).2 np hnp (by rw [hnpe]; exact fun h => Val.noConfusion h) gzidx hg nb noff nlen hnpe hlen
        · subst e
          have hsN := dm_nat_of_int hs (by decide)
          exact h91 _ hsN rfl cp hcp' (by rw [hcpe]; exact fun h => Val.noConfusion h) gzidx hg cb coff clen hcpe hlen
        · subst e
          have hsN := dm_nat_of_int hs (by decide)
          exact (h69 _ hsN rfl).1 .null hnull rfl gzidx hg
        · subst e
          have hsN := dm_nat_of_int hs (by decide)
          exact (h73 _ hsN rfl).1 .null hnull rfl gzidx hg
  · rcases hinb with h0 | ⟨hr, hd⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hr, dmp_dj hd hown⟩
  · rcases houtb with h0 | ⟨hw, hd⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hw, dmp_dj hd hown⟩

end Zlib.Proof.DeflateMain
