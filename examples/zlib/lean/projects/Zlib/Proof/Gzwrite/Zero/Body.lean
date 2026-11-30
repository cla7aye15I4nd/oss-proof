import Zlib.Proof.Gzwrite.Zero.B5
import Zlib.Proof.Gzwrite.Zero.Close
import Zlib.Proof.Gzwrite.Zero.Iter

/-! # `gz_zero` loop body, part 5 and assembly: `if (ret == -1) { … return -1; }` (`Zlib.Proof.GzwriteZeroBody`)

Discharges `GzwZeroBodyHyp`, closing `gz_zero` against the callee specs only. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_skip_exists {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∃ s, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some s := by
  obtain ⟨_, _, _, _, mode, fd, size_, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _⟩ := hinv
  exact ⟨skip, f10⟩

theorem gzw_ofIntCast_u32_zero : Sem.ofIntCast .u32 (valIntNum .i32 (BitVec.ofInt 32 0)) = .int .u32 0 := rfl

theorem gzw_zero_H6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {Q : Prop} {mE : Mem} {osE : OSState} {gwE : GzWitness} {gz : BlockId} {mm : Mem} {osm : OSState} {gwM0 : GzWitness}
    (hgE : gwE.gzBid = gz) (hgM : gwM0.gzBid = gz)
    (Pe : FrozenGzWriteStepPostCore true prog gEnv m0 os0 mE osE gwE mm osm gwM0)
    (hPE : GzWriteStepPre prog gEnv m0 os0 mE osE gwE)
    (hfE : ∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
      readField? prog.tags mm (.ptr gz 0) "gz_state" fld = readField? prog.tags mE (.ptr gz 0) "gz_state" fld)
    (hszE : ∀ s, readNatField? prog.tags mE (.ptr gz 0) "gz_state" "size" = some s → s > 0 →
      readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some s)
    {sz : Nat} {ib : BlockId} {s0 : Int} {mH : Mem} {osH : OSState}
    (hsH : readIntField? prog.tags mH (.ptr gz 0) "gz_state" "skip" = some s0)
    {kk : ContPost}
    (hkk : kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_zero (GzwZeroPostCQ Q prog gEnv m0 os0) mE osE [.ptr gz 0]).onReturn)
    (K : ∀ m'' os'' nv' rv' (f' : BitVec 32) (vals : FieldVals) (sk : BitVec 64),
        GzZeroSkipDec prog.tags gz mH osH m'' os'' sk → GzwZeroLI prog gEnv m0 os0 gz mm osm m'' os'' f' →
        StructAt prog.tags m'' gz 0 gzStateSchema true vals → vals "skip" = some (.int .i64 sk) →
        kk.normal { regs := gzZeroRegsV gz nv' rv' (.int .i32 f'), stack := [], mem := m'', os := os'' })
    {m : Mem} {os : OSState} {n r : BitVec 32}
    (Z : GzwZ5 prog gEnv m0 os0 gz mm osm sz ib s0 m os n r) :
    ∃ (vals vz : FieldVals) (ib' : BlockId),
      StructAt prog.tags m gz 0 gzStateSchema true vals ∧ vals "in" = some (.ptr ib' 0) ∧
      StructAt prog.tags m gz 136 zStreamSchema true vz ∧
      (r ≠ BitVec.ofInt 32 (-1) →
        kk.normal { regs := (gzZeroRegsV gz (.int .u32 n) (.int .i32 r) (.int .i32 0)), stack := [], mem := m, os := os }) ∧
      (r = BitVec.ofInt 32 (-1) → ∀ m1 v m2, StructAt prog.tags m1 gz 136 zStreamSchema true (vz.set "avail_in" v) →
        v = Sem.ofIntCast .u32 (valIntNum .i32 (BitVec.ofInt 32 0)) → MemMutRange m m1 gz 144 148 →
        StructAt prog.tags m2 gz 136 zStreamSchema true ((vz.set "avail_in" v).set "next_in" (.ptr ib' 0)) →
        MemMutRange m1 m2 gz 136 144 → kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os) := by
  obtain ⟨B, hsk, hnle, hII, hr, hr0, hr1⟩ := Z
  obtain ⟨hS, hZ, hne⟩ := gzw_zb_structs h B
  refine ⟨_, _, ib, hS, by simp [FieldVals.set], hZ, fun hrn => ?_, fun hre m1 v m2 hs1 hv hmut1 _ hmut2 => ?_⟩
  · -- the loop continues
    have hr0' : r.toInt = 0 := by
      rcases hr with e | e
      · exact e
      · exact absurd (BitVec.eq_of_toInt_eq (e.trans (by decide))) hrn
    obtain ⟨hn0, hav0, hni0⟩ := hr0 hr0'
    have B0 := B
    obtain ⟨⟨hsz, h8, hszM, hin, hfl⟩, W⟩ := B0
    obtain ⟨gw, hg, _, hpre⟩ := gzw_wit_pre W
    have inv := hpre.2.1
    obtain ⟨_, _, _, hpath⟩ := inv.2.2.1
    rw [hg] at hpath
    obtain ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := inv.2.1
    rw [hg] at hgzb
    have hS0 := gzState_to_structAt_empty h ⟨gzb, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ hpath
    obtain ⟨hlo, hhi, hrk⟩ := readVal_i64_of_readIntField?_schema (gzStateLayoutOK_of_init h) rfl
      (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) rfl hsk
    have hSk := hS0.withField (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hrk
    refine K m os (.int .u32 n) (.int .i32 r) 0 _ (BitVec.ofInt 64 (s0 - n.toNat))
      ⟨s0, s0 - n.toNat, hsH, hsk, fun hsk0 => ?_⟩
      ⟨sz, ib, B.1, B.2, hav0, ⟨_, hni0, Or.inr ⟨min sz s0.toNat, by omega, rfl⟩,
        fun _ => Or.inr ⟨min sz s0.toNat, by omega, rfl⟩⟩,
        fun _ blk hb s hs j hj1 hj2 => ?_⟩ hSk (by simp [FieldVals.set]; try rfl)
    · have hne0 : s0 - n.toNat ≠ 0 := fun e => hsk0 (by rw [e]; rfl)
      have h0 : 0 ≤ s0 := by omega
      have : (s0.toNat : Int) = s0 := Int.toNat_of_nonneg h0
      constructor
      · omega
      · have : 1 ≤ min sz s0.toNat := by omega
        omega
    · rw [hsk] at hs; cases hs
      exact hII blk hb j (by omega)
  · -- `strm->avail_in = 0; strm->next_in = state->in; return -1;`
    obtain ⟨B1, hG1, _, hZ1, _⟩ := gzw_zb_strm_step h B hmut1 (by decide) (by decide)
    obtain ⟨B2, hG2, _, hZ2, _⟩ := gzw_zb_strm_step h B1 hmut2 (by decide) (by decide)
    have hav1 : readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some (.int .u32 0) := by
      rw [← gzw_ofIntCast_u32_zero, ← hv]
      exact structAt_readField?_eq_i hs1 rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
    have hav2 : readNatField? prog.tags m2 (.ptr gz 136) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField?; rw [hZ2 "avail_in" _ (by gz_schema_field_tac) (Or.inr (by decide)), hav1]; rfl
    have hni2 : readField? prog.tags m2 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib 0) :=
      structAt_readField?_eq_i (by assumption) rfl (by gz_schema_field_tac) (by simp [FieldVals.set])
    obtain ⟨⟨hsz2, h82, hszM2, hin2, hfl2⟩, W2⟩ := B2
    obtain ⟨gw, hg, _, F⟩ := W2.2 gwM0 hgM (gzw_pre_of_post Pe.1)
    have T := gzw_frozenStepPost_trans Pe F
    rw [← hg] at hsz2 hin2 hav2 hni2
    have T' := gzw_frozen_upgrade_clause T (sz := sz) (ib := ib) hsz2 (by omega) hin2
      (fun _ _ => ⟨_, 0, hni2, hav2, Or.inl ⟨rfl, Or.inr ⟨0, by omega, rfl⟩⟩⟩)
    have hr1' : r.toInt = -1 := by rw [hre]; decide
    obtain ⟨e, he, hne0⟩ := hr1 hr1'
    have hRm2 : GzWriteRest prog.tags m2 gw.gzBid := gzw_rest_of_tight hsz2 hin2 hni2 hav2 (Or.inr ⟨0, by omega, rfl⟩)
    rw [hkk]
    show GzwZeroPostCQ Q prog gEnv m0 os0 mE osE [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m2 os
    refine ⟨?_, fun _ gz' ha _ => ?_⟩
    rotate_left
    · have e : gz' = gz := by simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
      subst e; rw [← hg]; exact hRm2
    subst hgE
    refine gzw_zeroPostC_mk rfl hPE ⟨⟨gwE, BitVec.ofInt 32 (-1), gw, rfl, rfl, Or.inr (by decide), T'.1, fun fld hf => ?_,
      fun s hs hp => ?_, fun _ => ⟨e, ?_, hne0⟩, fun h => absurd h (by decide)⟩, gwE, gw, rfl, T'⟩ T'
      (fun h => absurd h gzw_val_m1_ne_0)
    · rw [hg, hfl2 fld hf, hfE fld hf]
    · have := hszE s hs hp; rw [hszM2] at this; cases this; exact hsz2
    · unfold readIntField? at he ⊢
      rw [hg, hG2 "err" _ (by gz_schema_field_tac) (by decide), hG1 "err" _ (by gz_schema_field_tac) (by decide)]
      exact he

/-- **`GzwZeroBodyHyp` holds**: one iteration of the `gz_zero` loop. -/
theorem gzw_zero_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) (Q : Prop) :
    GzwZeroBodyHyp prog gEnv m0 os0 Q (gzwZeroCfg prog gEnv m0 os0) (gzZeroSpecs h userExt I C).toContracts := by
  intro m os gwE gz mm osm gwM0 hgE hgM Pe hPE hfE hszE m' os' nv rv f hli kk hkk K
  obtain ⟨sz, ib, hmem, W, hav0, hnI, hby⟩ := hli
  obtain ⟨gw, hg, _, hpre⟩ := gzw_wit_pre W
  obtain ⟨s0, hs0⟩ := gzw_skip_exists hpre.2.1
  rw [hg] at hs0
  exact gzZero_iter h (fun _ => rfl) (fun _ => rfl) (A := gzZeroLoopAnn _ _) rfl C rfl rfl rfl rfl rfl rfl rfl rfl
    (Z1 := fun m1 os1 => m1 = m' ∧ os1 = os')
    (Z2 := GzwZ2 prog gEnv m0 os0 gz mm osm sz ib s0) (Z3 := GzwZ3 prog gEnv m0 os0 gz mm osm sz ib s0)
    (Z4 := GzwZ4 prog gEnv m0 os0 gz mm osm sz ib s0) (Z5 := GzwZ5 prog gEnv m0 os0 gz mm osm sz ib s0)
    (fun m1 os1 hz => by obtain ⟨rfl, rfl⟩ := hz; exact gzw_zero_H1 h ⟨hmem, W⟩ hs0 hby)
    (fun _ _ _ hz => gzw_zero_H3 h hz) (fun _ _ _ hz => gzw_zero_H4 h hz) (fun _ _ _ _ hz => gzw_zero_H5 h hz)
    (fun _ _ _ _ hz => gzw_zero_H6 h hgE hgM Pe hPE hfE hszE hs0 hkk K hz) m' os' nv rv ⟨rfl, rfl⟩

/-- **`gz_zero`, closed, coherent post** against the coherent `gz_init` and `gz_comp` specs. -/
noncomputable def gzZeroSpecC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC0 prog gEnv m0 os0))
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostC prog gEnv m0 os0) :=
  (gzZeroSpecB h userExt I (fun _ _ _ _ _ _ hp => hp) False (fun hf => hf.elim) C
    (gzw_zero_body h userExt I C False)).weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_zeroPostC_drop ⟨h1, h2, h3, h4, h5⟩
      (gzw_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo.1).2.1 hp hpo)

/-- **`gz_zero`, closed, with the rest-point clause**, against a `gz_init` spec whose post gives the rest point. -/
noncomputable def gzZeroSpecCQ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init (GzInitPre prog gEnv m0 os0) PI)
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m1 os1)
    (hIR : ∀ m os gz rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 → GzWriteRest prog.tags m1 gz)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostCQ True prog gEnv m0 os0) :=
  gzZeroSpecB h userExt I hPI True (fun _ => hIR) C (gzw_zero_body h userExt I C True)

/-- **`gz_zero`, closed** (frozen post), against the coherent `gz_init` and `gz_comp` specs. -/
noncomputable def gzZeroSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPostC0 prog gEnv m0 os0))
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (FrozenGzZeroPost prog gEnv m0 os0) :=
  (gzZeroSpecC h userExt I C).weakenPost (fun _ _ _ _ _ _ _ hpo => hpo.1)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo)
    (fun _ h1 h2 h3 h4 h5 hp hpo => gzw_frozenZeroPost_drop ⟨h1, h2, h3, h4, h5⟩
      (gzw_frozenZeroPost_stack ⟨h1, h2, h3, h4, h5⟩ hp hpo).2.1 hp hpo)

end Zlib.Proof
