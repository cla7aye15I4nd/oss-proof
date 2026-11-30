import Zlib.Proof.Gzwrite.Vacate.VC2

/-! # `gz_vacate`, segment 3: the early `return 0` and the reduction to the main part
(`Zlib.Proof.GzwriteVacateRet`)

`gzVacate_ret0` proves `FrozenGzVacatePost` for the early `return 0` (memory untouched).
`gzVacateBodyVC_of_main` reduces `GzVacateBodyVC` to `GzVacateMainHyp`, the VC from
`(void)gz_comp(state, Z_NO_FLUSH);` on, entered with `next_in = in + o` and `size < o + avail_in`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzVacate_ret0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) (sz : Nat) (nextIn : Val) (availIn : Nat)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hni : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nextIn)
    (hav : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn)
    (hc : (nextIn = .null ∧ availIn = 0) ∨
      (∃ o ib, readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) ∧
        nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ sz)) :
    FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 0) m os := by
  obtain ⟨gw', sz0, hargs, hstep, hsz0, hpos⟩ := hp
  have hbid : gw.gzBid = gw'.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  rw [hbid] at hsz hni hav hc
  rw [hsz] at hsz0; cases hsz0
  have hF := frozenGzWriteStepPost_of_gzOnly hstep (OSLocalEffect.refl_mr m os []) (fun _ hr => by cases hr)
    hstep.2.1 hstep.2.2.1
  have hin_of : ∀ ib, readField? prog.tags m (.ptr gw'.gzBid 0) "gz_state" "in" = some (.ptr ib 0) → gw'.in? = some ib := by
    intro ib hib
    rcases hstep.2.1 with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
      f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
    rw [hsz] at f3; cases f3
    rw [hstep.2.2.1] at f1; cases f1
    obtain ⟨_, _, inBid, _, hinw, _, _, _, _, _, hin_f, _⟩ := hwrite ⟨hpos, rfl⟩
    rw [hib] at hin_f; cases hin_f; exact hinw
  refine ⟨⟨gw', 0, gw', by rw [hbid], rfl, Or.inl (by decide), hF.1, rfl, rfl, rfl, fun _ _ _ => rfl, ?_, ?_⟩,
    gw', gw', by rw [hbid], hF⟩
  · intro _ sz' hsz' _
    rw [hsz] at hsz'; cases hsz'
    refine ⟨nextIn, availIn, hni, hav, ?_⟩
    rcases hc with hnull | ⟨o, ib, hib, rfl, hle⟩
    · exact Or.inl hnull
    · exact Or.inr ⟨o, ib, hin_of ib hib, rfl, hle⟩
  · intro h1; exact absurd h1 (by decide)

/-- The VC of `gz_vacate` from `(void)gz_comp(state, Z_NO_FLUSH);` on, for every pre-state that reaches it. -/
def GzVacateMainHyp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt)) : Prop :=
  ∀ m os (gw : GzWitness), GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ sz ib o availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      sz < o + availIn → o + availIn ≤ 2 * sz →
      GzVacateMainVC prog specs.toContracts gEnv
        (fnEntryPost gzwriteTU_fn_gz_vacate (FrozenGzVacatePost prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        m os gw.gzBid

theorem gzVacateBodyVC_of_main {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (M : GzVacateMainHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs) :
    GzVacateBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs :=
  fun m os gw hp => gzVacate_if1 h hp
    (fun sz nextIn availIn hs hn ha hc => gzVacate_ret0 hp sz nextIn availIn hs hn ha hc)
    (M m os gw hp)

/-- `gz_vacate` as the `gz_vacate` field of `FrozenGzwriteSpecs`, from the VC of its main part. -/
noncomputable def gzVacateSpecOfMain {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (M : GzVacateMainHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzVacateSpecs h userExt C)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpec h userExt C (gzVacateBodyVC_of_main h _ M)

end Zlib.Proof
