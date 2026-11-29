import Zlib.Proof.GzreadLookVC28
import Zlib.Proof.GzreadLookMainA

/-! # `gz_look`, `direct == -1 || junk == 0` block: the `gz_avail` returns discharged
(`Zlib.Proof.GzreadLookDJA`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLook_dj_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {k : ContPost} {J : SymState → Prop}
    {m : Mem} {os : OSState} {gz : BlockId} {sz : Nat}
    (hc : contracts "gz_avail" = some c) (hsym : c.sym = "gz_avail") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)) (hva : c.variadic = false)
    (hpre_c : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0] → c.pre m os [.ptr gz 0])
    (hpost_c : ∀ m os args rv m' os', c.post m os args rv m' os' → FrozenGzAvailPostE prog gEnv m0 os0 m os args rv m' os')
    (hk : k.onReturn = fun rv m' os' => FrozenGzLookPost prog gEnv m0 os0 m os [.ptr gz 0] rv m' os')
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hs0 : sz ≠ 0)
    (HR2 : ∀ r m' os' a', FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' → a' ≠ 0 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK { gzLoadKBlk k 1 with normal := J })
        (({ regs := gzLookRegs gz, stack := [], mem := m', os := os' } : SymState).exitBlock 2 0) (gzLookDJList.drop 1))
    (HTAIL : ∀ j a, readIntField? prog.tags m (.ptr gz 0) "gz_state" "junk" = some j →
      readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a → (j ≠ 0 ∨ a ≠ 0) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLookBlkK { gzLoadKBlk k 1 with normal := J })
        { regs := gzLookRegs gz, stack := [], mem := m, os := os } (gzLookDJList.drop 1)) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLoadKBlk k 1 with normal := J }
      { regs := gzLookRegs gz, stack := [], mem := m, os := os } gzLookDJBlock := by
  have hspos : 0 < sz := Nat.pos_of_ne_zero hs0
  have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
  have hp0 := hp
  obtain ⟨gwL, hargsL, hstepL, _, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  subst hargsL
  obtain ⟨_, hgzblk, ⟨_, _, _, hpath⟩, _⟩ := id hstepL.2.1
  rcases hstepL.2.1 with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _, _, hread, _⟩
  rw [hsz] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hstepL.2.2.1] at f1; cases f1; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, a, _, hai, _⟩, _⟩ := hread ⟨hspos, hm7⟩
  obtain ⟨junk, _, _, _, j1, _, _, _, _, _, _, _, _, _⟩ := hmr hm7
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hj1, hj2, hjv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl j1
  have hsat := (gzState_to_structAt_empty h hgzblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) hjv
  have ha32 : a < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai
  refine gzLook_djHT h hc hsym hret hpt hva hsat (by simp [FieldVals.set]; rfl) hj1 hj2
    (by rw [h136]; exact gzL_readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai)
    ha32 (fun _ _ => hpre_c (gzLook_availPre hp0 hsz hs0))
    (fun rv m' os' hpo => by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpost_c _ _ _ _ _ _ hpo
      exact ⟨r, hrv⟩)
    (fun m' os' hpo => by
      show k.onReturn _ m' os'
      rw [hk]; exact frozenGzLookPost_of_avail hp0 hsz hspos (hpost_c _ _ _ _ _ _ hpo).1 (fun h0 => absurd h0 (by decide)))
    (fun r m' os' hpo hr => ?_) (HTAIL junk a j1 hai)
  have hpoF := hpost_c _ _ _ _ _ _ hpo
  have hpoF0 := hpoF
  obtain ⟨⟨⟨gw, r1, gw', hargs, hrv, hr01, _, _, _, _, hf1, _, _, _, hr0, _, _, hstep⟩, _⟩, _⟩ := hpoF
  cases hrv
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have hbid' : gw'.gzBid = gwL.gzBid := hstep.2.2.1.trans hargs.symm
  have hr0' : r.toInt = 0 := by rcases hr01 with h1 | h1; exact h1; exact absurd h1 hr
  have hrz : r = BitVec.ofInt 32 0 := BitVec.eq_of_toInt_eq (by rw [hr0']; decide)
  subst hrz
  have hinv' := hstep.2.2.2.2.1
  have hmode' := hstep.2.2.2.2.2.1
  have hsz' : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz := by
    have e := hf1 "size" (by simp); rw [hbid'] at e ⊢; rw [← hargs] at e
    exact readNatField?_of_field_eq e hsz
  rcases hinv' with ⟨_, _, _, _, mode', _, size', _, _, _, _, _, _, _, _, _, _,
    g1, _, g3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread', _⟩
  rw [hsz'] at g3; cases g3
  have hm7' : mode' = 7247 := by rw [hmode'] at g1; cases g1; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, a', _, hai', _⟩, _⟩ := hread' ⟨hspos, hm7'⟩
  rw [hbid'] at hai'
  have ha32' : a' < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai'
  refine ⟨a', by rw [h136]; exact gzL_readField?_u32_of_readNat (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hai',
    ha32', fun ha0 => ?_, fun hne => HR2 _ m' os' a' hpoF0 hr hai' hne⟩
  show k.onReturn _ m' os'
  rw [hk]
  exact frozenGzLookPost_of_avail hp0 hsz hspos hpoF0.1 (fun _ => ⟨a, a', hai, hai', Or.inl ha0⟩)

end Zlib.Proof
