import Zlib.Proof.Gzread.Pub.Close.R1

/-! # `gzclose_r`: `gzclose_r_safe` from the spec; the frame obligations `hspec`, `hext`, `hmono` of
`gzraCloseRSpec` (`Zlib.Proof.GzreadPubCloseR2`) -/

namespace Zlib.Proof.GzreadPub
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrp_close_r_post_ret {tags : TypeEnv} {owned : BlockSet}
    {v v' : ClientView} {m m' : Mem} {file ret : Val}
    (hp : gzclose_r_contract.post tags owned v m [file] ret m' v') :
    ∃ r : BitVec IntKind.i32.bits, ret = .int .i32 r := by
  simp only [gzclose_r_contract] at hp
  cases ret with
  | «int» k bv =>
    cases k with
    | i32 => exact ⟨bv, rfl⟩
    | i8 | u8 | i16 | u16 | u32 | i64 | u64 => cases hp
  | undef | «void» | ptr _ _ | null | fnPtr _ | vaList _ => cases hp

/-- **`gzclose_r_safe`** from the `gzclose_r` spec. -/
theorem gzrp_gzclose_r_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hCR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPostWeak prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract := by
  have hwp : CallWPTermSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPostWeak prog gEnv m0 os0) := by
    refine hCR.toCallWPTermSpec h.prog_fns_gzclose_r rfl fun m os args hpre _ pv hpv => ?_
    rcases hpre with ⟨v, owned, file, rfl, _, hrdy⟩
    simp only [gzreadTU_fn_gzclose_r, List.zip, List.zipWith, List.mem_singleton] at hpv
    subst hpv
    rcases hrdy with rfl | ⟨⟨b, rfl⟩, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, 0, rfl⟩
  have hcs : CallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPostWeak prog gEnv m0 os0) := by
    refine CallWPTermSpec.to_callSafeSpec hwp (by intro hf; simp [gzreadTU_fn_gzclose_r, CTy.isVoid, CTy.unqual] at hf) ?_ ?_
    · intro m os args ret m' os' hpre hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, hcp, _⟩ := hpo.1 v owned file rfl hInv hrdy
      obtain ⟨r, rfl⟩ := gzrp_close_r_post_ret hcp
      simpa [gzreadTU_fn_gzclose_r, CTy.isVoid, castVal_unqual, CTy.unqual] using
        C99.Proof.castVal_int_self m' .i32 r
    · intro m os args ret m' os' hpre hbud hpo
      rcases hpre with ⟨v, owned, file, rfl, hInv, hrdy⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hos_b⟩ := hpo.1 v owned file rfl hInv hrdy
      rw [hos_b]; exact hbud
  refine CallSafeSpec.to_contractSafe h.prog_fns_gzclose_r rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzclose_r
    (by simp [gzreadTU_fn_gzclose_r, gzclose_r_contract])
    (fun p hp => by
      simp only [gzreadTU_fn_gzclose_r, List.mem_singleton] at hp
      subst hp; simp [IsSimpleParamTy, CTy.unqual])
    hcs
    (fun v owned m os args hInv hpre hawt _ _ => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      exact ⟨v, owned, file, rfl, hInv, hpre⟩)
    (fun v owned m os args ret m' os' hInv hpre hawt _ hmodStream hpo => by
      obtain ⟨file, rfl, _⟩ := argsWellTyped_1 hawt
      obtain ⟨owned', v', hcp, hInv', hownf, hoss, hfr, hnhl, hempty, _⟩ := hpo.1 v owned file rfl hInv hpre
      obtain ⟨r, rfl⟩ := gzrp_close_r_post_ret hcp
      have hnt : ∀ key k, (key, k) ∈ v.streams →
          ([file][0]? ≠ some (.ptr key.1 key.2) ∨
            (match gzclose_r_contract.paramTys[0]?.map CTy.unqual with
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
        have hnot_mod : ¬ gzclose_r_contract.modSet prog.tags owned v m [file] key.1 := fun hm => by
          have hbad := (hmodStream key k hmem hm).1
          dsimp only [gzclose_r_contract, Option.map, CTy.unqual] at hbad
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
      · simpa [gzreadTU_fn_gzclose_r, fnDefSig, CTy.isVoid, castVal_unqual, CTy.unqual] using
          C99.Proof.castVal_int_self m' .i32 r
      · refine ⟨fun b hs hna => hfr.1 b hs (fun hb => hna ?_), fun b blk hn hs hna => hfr.2 b blk hn hs (fun hb => hna ?_)⟩ <;>
        · rcases hb with h1 | h2 | h3 | h4 | h5 | h6
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))


theorem gzrp_closeR_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCloseRPre prog gEnv m0 os0 m_clean os args) :
    GzCloseRPre prog gEnv m0 os0 m os args := by
  obtain ⟨v, owned, file, hargs, hInv, hrdy⟩ := hp
  exact ⟨v, owned, file, hargs, gzrp_zlibInv_slot hInv hslot, hrdy⟩

theorem gzrp_closeGz_congr {v : ClientView} {p : Val} {m1 m2 : Mem} (hblks : ∀ b, m2.blocks b = m1.blocks b) :
    v.closeGz p m2 = v.closeGz p m1 := by
  unfold ClientView.closeGz; simp only [hblks]

theorem gzrp_closeR_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzCloseRPostWeak prog gEnv m0 os0 m0' os0' args rv m1 os') :
    FrozenGzCloseRPostWeak prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  have hslot0 : StackSlotExt [] m1 m2 :=
    ⟨hle, fun _ h => absurd h (List.not_mem_nil), fun b _ => hblks b, fun _ h => absurd h (List.not_mem_nil),
      fun _ h => absurd h (List.not_mem_nil)⟩
  refine ⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩
  · obtain ⟨owned', v', hcp, hInv', hof, hosp, hfr, hnhl, hemp, hspp, hbud⟩ := hpo.1 v owned file hargs hInv hrdy
    refine ⟨owned', v', ?_, gzrp_zlibInv_slot hInv' hslot0,
      ⟨hof.1, fun b hb => (hof.2 b hb).imp_left ((hblks b).trans ·)⟩, hosp,
      ⟨fun b hs hna => (hblks b).trans (hfr.1 b hs hna),
        fun b blk hn hs hna => hfr.2 b blk hn ((hblks b).symm.trans hs) hna⟩,
      fun b blk hs hk => hnhl b blk ((hblks b).symm.trans hs) hk, hemp,
      ⟨Nat.le_trans hspp.1 hle, fun b blk hb hk =>
        let ⟨a, blk', hb', hk'⟩ := hspp.2 b blk hb hk
        ⟨fun hn => (hblks b).trans (a hn), blk', (hblks b).trans hb', hk'⟩⟩, hbud⟩
    simpa only [gzclose_r_contract, gzrp_closeGz_congr hblks, ReleasedOnLastClose, hblks] using hcp
  · obtain ⟨mr, mb, al, fr, heff, hb, hm, ha⟩ := hpo.2 v owned file hargs hInv hrdy
    exact ⟨mr, mb, al, fr, heff.post_ext hle hblks, hb, hm, ha⟩

theorem gzrp_closeR_spec_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzCloseRPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzCloseRPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack → ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨v, owned, file, hargs, hInv, hrdy⟩ := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, hspp, _⟩ := hpo v owned file hargs (gzrp_zlibInv_slot hInv hslot) hrdy
  exact ⟨hspp.1, fun b _ blk hbm hk => (hspp.2 b blk hbm hk).1 id, fun b blk hbm hk => (hspp.2 b blk hbm hk).2⟩

end Zlib.Proof.GzreadPub
