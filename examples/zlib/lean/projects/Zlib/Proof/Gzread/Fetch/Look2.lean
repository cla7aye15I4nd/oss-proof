import Zlib.Proof.Gzread.Fetch.Look1
import Zlib.Proof.Gzread.Fetch.Back
import Zlib.Proof.Gzread.Look.AvailThen

/-! # `gz_fetch`, `LOOK` arm: discharged against the pre-tied `gz_look` post (`Zlib.Proof.GzreadFetchLook2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_zstate_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    {iw : InflateWitness} {hw : Int}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hh : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some hw) (hw0 : hw ≠ 0)
    (hst : gw.stream? = some (.inl iw)) :
    readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "state" = some (.ptr iw.stBid 0) := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _, _, hread, _⟩
  rw [hmd] at f1; cases f1
  obtain ⟨_, how, _, _, _, hh', _, _, _, _, j0, _⟩ := hmr rfl
  rw [hh] at hh'; cases hh'
  rcases Nat.eq_zero_or_pos size with h0 | h0
  · exact absurd (j0 h0) hw0
  · obtain ⟨_, _, _, iw0, _, _, _, _, hst0, _, _, _, _, _, _, _, _, _, _, _, _, hisi, _⟩ := hread ⟨h0, rfl⟩
    rw [hst] at hst0; injection hst0 with e; injection e with e; subst e
    exact hisi.2.2.1

theorem gzr_phase_look {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (hh : readIntField? tags m (.ptr gz 0) "gz_state" "how" = some 0) : gzrFetchPhase tags m gz = 1 := by
  unfold gzrFetchPhase; rw [hh]; rfl

theorem gzr_phase_copy {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (hh : readIntField? tags m (.ptr gz 0) "gz_state" "how" = some 1) : gzrFetchPhase tags m gz = 0 := by
  unfold gzrFetchPhase; rw [hh]; rfl

theorem gzr_phase_gzip0 {tags : TypeEnv} {m : Mem} {gz st : BlockId}
    (hh : readIntField? tags m (.ptr gz 0) "gz_state" "how" = some 2)
    (hs : readField? tags m (.ptr gz 136) "z_stream_s" "state" = some (.ptr st 0))
    (hmd : readNatField? tags m (.ptr st 0) "inflate_state" "mode" = some 16180)
    (hbt : readNatField? tags m (.ptr st 0) "inflate_state" "bits" = some 0) : gzrFetchPhase tags m gz = 0 := by
  unfold gzrFetchPhase; rw [hh]; simp only [hs, hmd, hbt, and_self, ↓reduceIte]

end Zlib.Proof.Gzread

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

theorem gzr_fetchGz_regs (gz : BlockId) (room : Val) (m : Mem) (os : OSState) :
    gzrFetchGz { regs := gzrFetchRegs gz room, stack := [], mem := m, os := os } = gz := rfl

/-- The `LOOK` arm (`how == 0` at the head of the iteration). -/
theorem gzr_fetchArm_look {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness} {n : Nat} {room : Val} {m1 : Mem} {os1 : OSState} {gwE gw1 : GzWitness}
    (hsL : ∃ c, contracts "gz_look" = some c)
    (hcL : ∀ c, contracts "gz_look" = some c → c.sym = "gz_look" ∧ c.retTy = .int .i32 ∧
      c.paramTys = gzreadTU_fn_gz_look.params.map (·.ty) ∧ c.variadic = false ∧
      (∀ mm args, GzLookPre prog gEnv m0 os0 mm os1 args → c.pre mm os1 args) ∧
      (∀ mm oo args rv m' os', c.post mm oo args rv m' os' → GzrLookAt prog gEnv m0 os0 mm oo args rv m' os'))
    (hX : ∀ S : SymState,
      gzrFetchInvS prog gEnv m0 os0 { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 S →
      (strict = true → gzrFetchMeasS prog.tags S < n) →
      if strict then gzrFetchMeasS prog.tags S < n ∧
          inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } (gzrFetchMeasS prog.tags S) S
        else inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 S)
    (hn : strict = true →
      gzrFetchMeasS prog.tags { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 } ≤ n ∧
      os1.readBudget.isSome = true)
    (hgE : gwE.gzBid = gw.gzBid) (hstE : GzReadStepPre prog gEnv m0 os0 m os gwE)
    (hhaveE : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (I : GzrFetchInv prog gEnv m0 os0 m os gwE m1 os1 gw1) (hg1 : gw1.gzBid = gw.gzBid)
    (hhave1 : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hhow : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "how" = some 0) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      { gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
          (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
          { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3 with
        onBreak := (gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
          (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
          { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3).normal }
      { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 }
      (.block (.nop :: (gzrFetchCaseList inv (gzrFetchMeasS prog.tags)).drop 1)) := by
  obtain ⟨c, hc⟩ := hsL
  obtain ⟨hsym, hret, hpt, hva, hpre, hpost⟩ := hcL c hc
  have hI := hstE.1.1
  have S1 := I.1
  have hpos1 := I.2.2.1
  rw [hg1, hgE] at hpos1
  have hinvT : ∀ (W2 : GzWitness) (m2 : Mem), (GzStateInv prog.tags gEnv m1 gw1 → GzStateInv prog.tags gEnv m2 W2) →
      ∀ xPos, readIntField? prog.tags m (.ptr gwE.gzBid 0) "gzFile_s" "pos" = some xPos → xPos < 2 ^ 63 - 1 →
        GzStateInv prog.tags gEnv m2 W2 := by
    intro W2 m2 hT xPos hx hlt
    rw [hgE] at hx
    refine hT (gzr_inv_tight_of_bound S1.2.1 (by rw [hg1, hpos1]; exact hx) (by rw [hg1]; exact hhave1) (by omega))
  have hpre' : c.pre m1 os1 [.ptr gw.gzBid 0] :=
    hpre _ _ ⟨gw1, by rw [hg1], S1, by rw [hg1]; exact hhow, by rw [hg1]; exact hhave1⟩
  have hcomp : ∀ rv m2 os2, c.post m1 os1 [.ptr gw.gzBid 0] rv m2 os2 →
      ∃ r gw2, rv = .int .i32 r ∧ GzLookPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 ∧
        GzrFetchInv prog gEnv m0 os0 m os gwE m2 os2 gw2 := fun rv m2 os2 hpo => by
    have At := hpost _ _ _ _ _ _ hpo
    rw [← hg1] at At
    exact gzr_fetchInv_look hstE I (gzr_lookCoh_of_at At) (fun _ _ W => gzr_stepPre_of_post W.2.2.2.2.2.2.2.2.1.1)
  refine gzr_fetch_lookArm h hc hsym hret hpt hva hpre' (fun rv m' os' hpo => ?_) (fun m' os' hpo => ?_)
    (fun r m' os' hpo hr => ?_)
  · obtain ⟨r, _, hrv, _⟩ := hcomp rv m' os' hpo; exact ⟨r, hrv⟩
  · obtain ⟨r, gw2, hrv, W, I2⟩ := hcomp _ m' os' hpo
    cases hrv
    show FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] _ m' os'
    rw [← hgE]
    exact gzr_fetchPostCoh_of_inv hstE I2 (Or.inr (by decide)) (hinvT gw2 m' W.2.1) (fun _ hr0 => absurd hr0 (by decide))
  · obtain ⟨r', gw2, hrv, W, I2⟩ := hcomp _ m' os' hpo
    injection hrv with _ hrv'
    subst hrv'
    obtain ⟨w1, w2, _, _, _, w6, w7, _, _, w10, _⟩ := W
    have hr0 : r.toInt = 0 := by rcases w1 with h1 | h1; exact h1; exact absurd h1 hr
    have S2 := I2.1
    have hg2 : gw2.gzBid = gw.gzBid := I2.2.1.1.2.2.1.trans hgE
    obtain ⟨hw2, hhw2⟩ := gzr_how_of_inv S2.2.1 S2.2.2.1
    have hrange := gzr_how_range_of_inv S2.2.1 S2.2.2.1 hhw2
    obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S2.2.1.2.1
    obtain ⟨plen, _, _, hpath⟩ := S2.2.1.2.2.1
    obtain ⟨hw1, hw2', hrd⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init hI) rfl
      (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) rfl hhw2
    have hsat := (gzState_to_structAt_empty hI ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ hpath).withField
      (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) hrd
    have hhw2' := hhw2
    rw [hg2] at hsat hhw2'
    refine ⟨_, hw2, hsat, by simp [FieldVals.set]; rfl, hw1, hw2', fun h0 => ?_, fun h0 => ?_⟩
    · -- `how` stays `LOOK`: return 0
      subst h0
      show FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] _ m' os'
      rw [← hgE]
      refine gzr_fetchPostCoh_of_inv hstE I2 (Or.inl (by decide)) (hinvT gw2 m' w2) (fun _ _ h2 => ?_)
      obtain ⟨_, x⟩ := w6 (by rw [hg1]; exact hhave1) hr0 hhw2
      refine x.imp id (fun hb rb hrb => ?_)
      obtain ⟨rb1, e1, e2⟩ := I.2.2.2.2.1 rb hrb
      obtain ⟨rb2, e3, e4⟩ := hb rb1 e1
      exact ⟨rb2, e3, by omega⟩
    · -- `how` became `COPY` or `GZIP`: fall out of the `switch`, loop condition
      show (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
          (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
          { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n).normal
        { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m', os := os' }
      rw [← hgE]
      refine gzr_fetch_backedge h hstE I2 (hg2.trans hgE.symm) (hinvT gw2 m' w2) (fun hhv => ?_)
      rw [hgE] at hhv ⊢
      refine hX _ ⟨gwE, gw2, room, by rw [hgE], rfl, by rw [hgE], rfl, hg2.trans hgE.symm, hstE,
        by rw [hgE]; exact hhaveE, I2, by rw [hgE]; exact hhv⟩ (fun hs => ?_)
      obtain ⟨hle, hbs⟩ := hn hs
      refine Nat.lt_of_lt_of_le ?_ hle
      obtain ⟨rb1, hrb1⟩ := Option.isSome_iff_exists.mp hbs
      obtain ⟨_, _, ⟨a1, ha1⟩⟩ := gzr_fetch_m2facts S1.2.1 S1.2.2.1
      rw [hg1] at ha1
      obtain ⟨_, _, ⟨a2, ha2⟩⟩ := gzr_fetch_m2facts S2.2.1 S2.2.2.1
      rw [hg2] at ha2
      have ha232 : a2 < 2 ^ 32 :=
        readNatField?_u32_lt (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl ha2
      obtain ⟨sz2, how', _, _, hhow', _, c5, c6⟩ := w10 hr0
      rw [hhw2] at hhow'; cases hhow'
      unfold gzrFetchMeasS
      rw [gzr_fetchGz_regs, gzr_fetchGz_regs, gzr_phase_look hhow, ha1, ha2, hrb1]
      dsimp only [Option.getD]
      rcases hrange with rfl | rfl | rfl
      · exact absurd rfl h0
      · rw [gzr_phase_copy hhw2']
        have hz := c6 rfl
        rw [hg2] at hz; rw [hz] at ha2; cases ha2
        obtain ⟨rb2, e3, e4⟩ := w7 rb1 hrb1
        rw [e3]
        exact gzFetchMeas_look_copy e4
      · obtain ⟨iw', hiw, hmd, hbt, hrb⟩ := c5 rfl
        have hzs := gzr_zstate_of_inv S2.2.1 S2.2.2.1 hhw2 (by decide) hiw
        rw [hg2] at hzs
        rw [gzr_phase_gzip0 hhw2' hzs hmd hbt]
        obtain ⟨rb2, e3, e4⟩ := hrb rb1 hrb1
        rw [e3]
        refine gzFetchMeas_look_gzip ha232 (e4.imp id (fun ⟨f1, f2⟩ => ⟨f1, f2 a1 a2 (by rw [hg1]; exact ha1)
          (by rw [hg2]; exact ha2)⟩))

end Zlib.Proof.Gzread
