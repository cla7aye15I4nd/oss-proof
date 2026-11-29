import Zlib.Proof.GzreadDcClosed
import Zlib.Proof.GzreadSpecs0
import Zlib.Proof.GzreadAvailOkInv

/-! # `gz_decomp` / `gz_fetch` glue (`Zlib.Proof.GzreadDcGlue`)

`gz_decomp` and `gz_fetch` as functions of `h`, `userExt`, `hi`, the `inflate` spec `Inf` and `hErr` only
(`gz_avail` from `gzAvailSpecClosed`).

## Hand-off (round 3, newest file)

Closed: `gzdDecompSpecCoh h userExt A Inf hErr : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt)
gzreadTU_fn_gz_decomp (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)` (`GzreadDcClosed`),
`#print axioms`: `[propext, Classical.choice, Quot.sound]`; frozen corollary `gzdDecompSpecCoh_frozen`. The `junk == 1`
trailer is `gzd_restK` (`GzreadDcTrail*`, `GzreadDcClosed`). The old iteration-obligation form is `gzdDecompSpecCohI`.
Glue: `gzdDecompSpecG h userExt Inf hErr`, `gzdFetchSpecG h userExt Inf hi hErr` (type-checks against
`gzFetchSpecCoh0`, no mismatch). Only `hErr` (D3, list in `GzreadDcFin`) and `Inf` remain.

## D5: when `GzrInflatePostL` follows from `FrozenInflatePost`
Premise (`GzdInflMsgReadable`): the first argument is a pointer `.ptr sb soff` whose `z_stream_s.msg` is readable
in the pre-state, `∃ msg0, readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" = some msg0`. Under it
`InflateMsgFresh` gives the freshness clause (`gzd_inflatePostL_of_frozen`). At the `gz_decomp` call
(`inflate(strm, Z_NO_FLUSH)`, `strm = &state->strm = .ptr gz 136`) the premise comes from the gz invariant:
`GzStateInvBase`'s `0 < size ∧ mode = GZ_READ` clause has `∃ smsg, readField? m strmPtr "z_stream_s" "msg" =
some smsg` (`gzd_inflMsgReadable_call`, from `GzReadStepPre` and `size > 0`, both part of the loop state at the
call). So the spec pass can either add this premise to the freshness clause of `GzrInflatePostL` or add `msg`
readability to `InflatePre`; with either, `Inf` is obtained from the frozen `inflate` spec. -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread

/-- D5 premise: `strm` is a pointer whose `msg` field is readable before the call. -/
def GzdInflMsgReadable (prog : Prog) (m : Mem) (args : List Val) : Prop :=
  ∀ strmPtr rest, args = strmPtr :: rest →
    ∃ sb soff msg0, strmPtr = .ptr sb soff ∧ readField? prog.tags m strmPtr "z_stream_s" "msg" = some msg0

theorem gzd_inflatePostL_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hr : GzdInflMsgReadable prog m args) (hq : FrozenInflatePost prog gEnv m0 os0 m os args ret m' os') :
    GzrInflatePostL prog gEnv m0 os0 m os args ret m' os' := by
  refine ⟨hq, fun strmPtr rest mb hargs hm' => ?_⟩
  obtain ⟨sb, soff, msg0, rfl, hm0⟩ := hr strmPtr rest hargs
  obtain ⟨msg', h1, h2⟩ := hq.2 sb soff msg0 (by rw [hargs]; rfl) hm0
  rw [hm'] at h1; cases h1
  rcases h2 with e | ⟨b, e, hb⟩
  · exact Or.inr (e ▸ hm0)
  · cases e; exact Or.inl hb

/-- The D5 premise at the `gz_decomp` call `inflate(&state->strm, Z_NO_FLUSH)`, from the gz invariant. -/
theorem gzd_inflMsgReadable_call {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {sz : Nat} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    GzdInflMsgReadable prog m [.ptr gw.gzBid 136, .int .i32 (BitVec.ofInt 32 0)] := by
  intro strmPtr rest hargs
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, _⟩ := hargs
  obtain ⟨_, hinv, hmode, _⟩ := hstep
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsmsg, _, _⟩ := c14 ⟨hpos, rfl⟩
  obtain ⟨smsg, hsm, _⟩ := hsmsg
  exact ⟨gw.gzBid, 136, smsg, rfl, hsm⟩

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- `gz_decomp` with `gz_avail` closed. -/
noncomputable def gzdDecompSpecG (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCoh h userExt (gzAvailSpecClosed h userExt) Inf hErr

/-- `gz_fetch` (lower agent's `gzFetchSpecCoh0`) instantiated with `gzdDecompSpecG`. -/
noncomputable def gzdFetchSpecG {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzFetchSpecCoh0 h userExt hi (gzdDecompSpecG h userExt Inf hErr)

end

end Zlib.Proof.GzreadDc
