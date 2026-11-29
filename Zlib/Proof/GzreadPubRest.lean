import Zlib.Proof.GzreadPubUngetc8

/-! # The pending-skip rest clause `skip ≠ 0 → x.have = 0` at the exits of `gzungetc` / `gzgets`
(`Zlib.Proof.GzreadPubRest`)

Building blocks for the read-side rest predicate (`GzReadRest`, phase 2 of the gz-side spec pass): the clause
holds with `x.have = 0`, with `skip = 0`, with `size = 0` (no buffers), after either return of `gz_skip`
(`FrozenGzSkipPostCohSz`: `ret = -1 → have' = 0`, `ret = 0 → skip' = 0`), and it transfers along equal
`skip` / `have` reads. -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The pending-skip rest clause at a state. -/
def GzrpRestOK (tags : TypeEnv) (m : Mem) (gz : BlockId) : Prop :=
  ∀ s, readIntField? tags m (.ptr gz 0) "gz_state" "skip" = some s → s ≠ 0 →
    readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some 0

theorem gzrp_rest_of_have0 {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (h : readNatField? tags m (.ptr gz 0) "gzFile_s" "have" = some 0) : GzrpRestOK tags m gz :=
  fun _ _ _ => h

theorem gzrp_rest_of_skip0 {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (h : readIntField? tags m (.ptr gz 0) "gz_state" "skip" = some 0) : GzrpRestOK tags m gz :=
  fun s hs hne => by rw [h] at hs; cases hs; exact absurd rfl hne

/-- A read handle without buffers (`size = 0`) has `x.have = 0`. -/
theorem gzrp_rest_of_size0 {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0) : GzrpRestOK tags m gw.gzBid :=
  gzrp_rest_of_have0 (gzrp_inv_size0 hinv hmode hsz).2.1

/-- Transfer along equal `skip` and `have` reads. -/
theorem gzrp_rest_congr {tags : TypeEnv} {m m' : Mem} {gz : BlockId}
    (hs : readField? tags m' (.ptr gz 0) "gz_state" "skip" = readField? tags m (.ptr gz 0) "gz_state" "skip")
    (hh : readField? tags m' (.ptr gz 0) "gzFile_s" "have" = readField? tags m (.ptr gz 0) "gzFile_s" "have")
    (h : GzrpRestOK tags m gz) : GzrpRestOK tags m' gz := fun s hs' hne => by
  have e1 : readIntField? tags m' (.ptr gz 0) "gz_state" "skip" = readIntField? tags m (.ptr gz 0) "gz_state" "skip" := by
    unfold readIntField?; rw [hs]
  have e2 : readNatField? tags m' (.ptr gz 0) "gzFile_s" "have" = readNatField? tags m (.ptr gz 0) "gzFile_s" "have" :=
    gzr_natField_eq hh
  rw [e2]; exact h s (e1 ▸ hs') hne

/-- After `gz_skip` (either return), the rest clause holds at the post state of the handle. -/
theorem gzrp_rest_after_skip {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {rv : Val} {m' : Mem} {os' : OSState}
    (hst : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hpo : FrozenGzSkipPostCohSz prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os') :
    GzrpRestOK prog.tags m' gw.gzBid := by
  obtain ⟨r, gw', hrv, hr, _, hsk0, _, _, F⟩ := hpo.1 gw rfl hst
  have hg : gw'.gzBid = gw.gzBid := F.1.2.2.1
  rcases hr with h0 | h1
  · have := hsk0 h0; rw [hg] at this; exact gzrp_rest_of_skip0 this
  · exact gzrp_rest_of_have0 ((hpo.2 gw.gzBid rfl).2 r hrv h1)

end Zlib.Proof.GzreadPub
