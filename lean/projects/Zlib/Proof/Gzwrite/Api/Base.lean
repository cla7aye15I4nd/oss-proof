import Zlib.Proof.Gzwrite.Wr.Base

/-! # Public `gzwrite.c` functions: `gzclose_w` (`Zlib.Proof.GzwriteApiBase`)

`gzwa_gzclose_w_safe`: the `gzclose_w_safe` field of `FrozenGzwriteSpecs`, from the `gzclose_w` field
(`FrozenCallSpec … GzCloseWPre FrozenGzCloseWPost`), whose post already carries the updated `ZlibInv`, the frame and
the leak clause.  (`Gzclose.lean` only dispatches `gzclose` to that field; it does not prove `gzclose_w_safe`.) -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof

private theorem gzwa_close_w_post_ret {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file ret : Val}
    (hp : gzclose_w_contract.post tags owned v m [file] ret m' v') :
    ∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r := by
  simp only [gzclose_w_contract] at hp
  cases ret with
  | «int» k bv =>
    cases k with
    | i32 => exact ⟨bv, rfl⟩
    | i8 | u8 | i16 | u16 | u32 | i64 | u64 => cases hp
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases hp

/-- **`gzclose_w_safe`** from the `gzclose_w` body spec. -/
theorem gzwa_gzclose_w_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_w_contract := by
  have hwp : CallWPTermSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0) := by
    refine hCW.toCallWPTermSpec h.prog_fns_gzclose_w rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
    simp only [gzwriteTU_fn_gzclose_w, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  have hcs : CallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0) := by
    refine CallWPTermSpec.to_callSafeSpec hwp (by intro hf; simp [gzwriteTU_fn_gzclose_w, CTy.isVoid, CTy.unqual] at hf) ?_ ?_
    · intro m os args ret m' os' hpre hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, hcp, _⟩ := hpo.1 v owned file rfl hInv hrdy
      obtain ⟨r, rfl⟩ := gzwa_close_w_post_ret hcp
      simpa [gzwriteTU_fn_gzclose_w, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .i32 r
    · intro m os args ret m' os' hpre hbud hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hos_b⟩ := hpo.1 v owned file rfl hInv hrdy
      rw [hos_b]; exact hbud
  refine CallSafeSpec.to_contractSafe h.prog_fns_gzclose_w rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzclose_w
    (by simp [gzwriteTU_fn_gzclose_w, gzclose_w_contract])
    (fun p hp => by
      simp only [gzwriteTU_fn_gzclose_w, List.mem_singleton] at hp
      subst hp; simp [IsSimpleParamTy, CTy.unqual])
    hcs
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      exact ⟨v, owned, file, rfl, hInv, hpre⟩)
    (fun v owned m os args ret m' os' hInv hpre hawt _ hmodStream hpo => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      obtain ⟨owned', v', hcp, hInv', hownf, hoss, hfr, hnhl, hempty, _⟩ := hpo.1 v owned file rfl hInv hpre
      obtain ⟨r, rfl⟩ := gzwa_close_w_post_ret hcp
      have hnt : ∀ key k, (key, k) ∈ v.streams →
          ([file][0]? ≠ some (.ptr key.1 key.2) ∨
            (match gzclose_w_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
        intro key k hmem _
        have hsome := hInv.stream_blk_some hmem
        have hnot_own : ¬ owned key.1 := by
          rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
          rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
        have hnot_own' : ¬ owned' key.1 := fun ho' =>
          (hownf.1 key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
        have hnot_mod : ¬ gzclose_w_contract.modSet prog.tags owned v m [file] key.1 := fun hm => by
          have hbad := (hmodStream key k hmem hm).1
          dsimp only [gzclose_w_contract, Option.map, CTy.unqual] at hbad
          injection hbad with hs
        have hne_err : key.1 ≠ os.errnoBlk := hInv.stream_ne_errno hmem
        have hne_str : os.strerrorBlk ≠ some key.1 := hInv.strerrorApart key k hmem
        have hne_str' : os'.strerrorBlk ≠ some key.1 := fun hs' =>
          (hoss.2.2 key.1 hs').elim hne_str (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
        have hbeq : m'.blocks key.1 = m.blocks key.1 := hfr.1 key.1 hsome (by
          rintro (h1 | h2 | h3 | h4 | h5 | h6)
          · exact hnot_own h1
          · exact hnot_own' h2
          · exact hnot_mod h3
          · exact hne_err h4
          · exact hne_str h5
          · exact hne_str' h6)
        unfold Mem.readBytes; rw [hbeq]
      refine ⟨.int .i32 r, ?_, owned', v', hcp, hnt, hInv', hownf, hoss, ?_, hnhl, hempty⟩
      · simpa [gzwriteTU_fn_gzclose_w, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
          C99.Proof.castVal_int_self m' .i32 r
      · refine ⟨fun b hs hna => hfr.1 b hs (fun hb => hna ?_), fun b blk hn hs hna => hfr.2 b blk hn hs (fun hb => hna ?_)⟩ <;>
        · rcases hb with h1 | h2 | h3 | h4 | h5 | h6
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))

end Zlib.Proof.GzwriteApi
