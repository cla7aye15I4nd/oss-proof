import Zlib.Proof.Gzread.Dc.Final

/-! # `gz_decomp` (4): the `Z_STREAM_END` read-budget clause of the coherent post (`Zlib.Proof.GzreadDcFin`)

## Hand-off (round 2; superseded for the closed spec and remaining hypothesis by `GzreadDcMsg`)

Closed spec: `gzdDecompSpecCohN h userExt A Inf hErr RS RT :
  FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
    (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)`
(exactly the type of `D` in `GzreadFetchClosed` / `GzreadRdReadSpec`), with
`hErr : GzdErrRange prog gEnv m0 os0`, `RS : GzdRestN h userExt A Inf false`, `RT : GzdRestN h userExt A Inf true`.
Proved: loop entry/invariant, `gz_avail` transfer (`gzd_state_avail`, `gzd_exitSt_avail`), `inflate` transfer
(`gzd_stepPre_after_inflate`, `gzd_stepPost_after_inflate`, `gzd_state_inflate`, `gzd_exitSt_inflate`, both
output-block cases), `junk` store, back edge with the measure (`gzd_oblJ_back`), the tail and the coherent post
(`gzd_post_of`, `gzd_tailObl_exit`), the exits `gz_avail` failure (uses `hErr`), `eof` without `gz_error`,
`avail_out == 0`, and `Z_STREAM_END` (`gzd_fin_of`).
Remaining (`GzdRestN`): `eofErr` (post of `gz_error(Z_BUF_ERROR, "unexpected end of file")`), and in `infl` the
fields `err` / `msg` (posts of the three `gz_error` breaks after `inflate`) and `junk` (the `junk == 1` trailer
stores `avail_in = 0; eof = 1; how = LOOK`). All four need the `GZ_READ` state across a `gz_error` call (resp. the
three stores) as an exit state `GzdExitSt`; the tail then follows from `gzd_tailObl_exit`.

## D3 resolution: stores to `gz_state.err` (patched sources)
`Zlib/Code/gzlib.c.lean`: `state->err = Z_OK` (gz_reset, l.51); `state->err = err` in `gz_error` (l.439) with argument
from callers; `state->err = Z_MEM_ERROR` (l.447). `gz_error` calls, all with literal codes:
Gzlib l.32, 286, 429 `Z_OK`. Gzread l.42, 370 `Z_ERRNO`; l.93, 107, 176 `Z_MEM_ERROR`; l.145, 187, 293, 482, 543
`Z_DATA_ERROR`; l.164, 259, 308 `Z_BUF_ERROR`; l.172, 234, 360, 402 `Z_STREAM_ERROR`; l.356, 397, 426, 463, 523, 601
`Z_OK`. Gzwrite l.22, 30, 42 `Z_MEM_ERROR`; l.75, 104 `Z_ERRNO`; l.119, 274, 337 `Z_STREAM_ERROR`; l.181, 249, 401
`Z_DATA_ERROR`; l.385, 413 `Z_BUF_ERROR`; l.246, 270, 297, 333, 374, 447, 474, 518 `Z_OK`. Gzclose: none.
No call passes a variable (Gzread l.600 `err = state->err == Z_BUF_ERROR ? …` is a local). Hence
`err ∈ {0, -1, -2, -3, -4, -5}` holds; `GzdErrRange` states `-5 ≤ err ∧ err ≤ 0` for every `GzReadStepPre` state
(only `err ≠ 1` is used).

## D5 (merge): `GzrInflatePostL` is not implied by the frozen `FrozenInflatePost` in general: `InflateMsgFresh`
needs `readField? m strm "msg" = some msg0` at the call, `InflatePre` does not provide it. Stating
`GzrInflatePostL`'s freshness clause under that premise would make it implied (and true at every `gz_decomp`
call, where the message is readable). -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_stream_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {iw : InflateWitness} {sz : Nat}
    (hinv : GzStateInvBase false true true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hst : gw.stream? = some (.inl iw)) : InflateStateInv tags gEnv m (.ptr gw.gzBid 136) iw := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, iw0, _, _, _, _, hst0, _, _, _, _, _, _, _, _, _, _, _, _, hiw0, _⟩ := c14 ⟨hpos, rfl⟩
  rw [hst] at hst0; cases hst0
  exact hiw0

theorem gzd_fin_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gwE : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    (hE : GzdEntry prog gEnv m0 os0 m os gwE had ob ooff)
    {mC : Mem} {osC : OSState} {gwC : GzWitness} {aoutC ainC : Nat}
    (hSC : GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC)
    (hainC : readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC)
    {r : BitVec 32} {m' : Mem} {os' : OSState}
    (hL : GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gwE.gzBid 136, .int .i32 (BitVec.ofInt 32 0)] (.int .i32 r) m' os')
    {mD : Mem} {gwD : GzWitness} {aoutD : Nat}
    (hmD : mD = m' ∨ (MemMutRange m' mD gwE.gzBid 68 72 ∧
      readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0))
    (hXD : GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff mD osC gwD aoutD) :
    r.toInt = 1 → had - aoutD = 0 → GzdBudCl prog.tags m os gwE mD osC := by
  intro hr1 hk
  obtain ⟨ao', hao', hle', _⟩ := gzd_inflate_aout hSC.2.2.1 hainC hL
  obtain ⟨hos, gwJ, hXJ, _⟩ := gzd_exitSt_inflate h hE hSC hainC hL hao'
  have hgJ : gwJ.gzBid = gwE.gzBid := hXJ.2.1.1.2.2.1
  obtain ⟨gzb, hgzb, _⟩ := hXJ.1.2.1.2.1
  have hne : gwJ.gzBid ≠ osC.errnoBlk := by
    rw [hXJ.1.1.2.2.errnoBlkEq]; exact (hXJ.1.2.2.2.1 _ (by simp [GzWitness.ownedList])).2
  rw [hgJ] at hgzb hne
  have hZ : ∀ fld, readField? prog.tags mD (.ptr gwE.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m' (.ptr gwE.gzBid 136) "z_stream_s" fld := by
    rcases hmD with rfl | ⟨hmut, _⟩
    · exact fun _ => rfl
    · exact gzd_mut_zs (os := osC) h hmut hgzb hne (by decide)
  have haoD := hXD.2.2.1
  rw [gzd_readNat_congr (hZ "avail_out"), hao'] at haoD; cases haoD
  obtain ⟨S, F, haoC, _, hleC, _, _, _, _, _, hszC, _, _, _, _, _, _, hb1, _, hhead⟩ := hSC
  obtain ⟨⟨⟨hpost, _⟩, _⟩, _⟩ := hL
  obtain ⟨_, _, sP, fl, r', hargs, hret, hcase⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, _⟩ := hargs
  subst hsP
  cases hret
  rcases hcase with ⟨hnull, _⟩ | ⟨sb, soff, iwA, iwB, nI, nI', nO, nO', aI, aI', aO, aO', hsp, hisiA, _, _, _,
    _, _, _, _, _, hai, _, _, _, hai', _, _, hle_in, _, _, _, _, _, _, _, hHB, _, _, _, _, _⟩
  · cases hnull
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  rw [hainC] at hai; cases hai
  intro rb hrb
  obtain ⟨rb1, hrb1, hle1⟩ := hb1 rb hrb
  refine ⟨rb1, hrb1, ?_⟩
  rcases Nat.lt_or_ge rb1 rb with hlt | hge
  · exact Or.inl hlt
  refine Or.inr ⟨by omega, fun a0 a' h0 h' => ?_⟩
  have heq : rb1 = rb := by omega
  subst heq
  rw [gzd_readNat_congr (hZ "avail_in"), hai'] at h'; cases h'
  obtain ⟨c1, c2⟩ := hhead rb1 a0 ainC hrb hrb1 h0 hainC
  refine ⟨by omega, fun hH => ?_⟩
  have haoC' : aoutC = had := Nat.le_antisymm hleC (Nat.le_trans (Nat.le_of_sub_eq_zero hk) hle')
  rcases c2 haoC' with c | c
  · omega
  · subst c
    obtain ⟨iw, hst, hmd, hbt⟩ := hH
    obtain ⟨sz, hsz0, _⟩ := hE.2.1
    have hiw := gzd_stream_inv hE.1.2.1 hE.1.2.2.1 hsz0 (by omega) hst
    have e := InflateStateInv.gzr_witness_unique hisiA hiw
    subst e
    have := hHB hmd hbt hr1
    rw [hainC] at h0; cases h0
    omega


section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- The remaining obligations: `GzdRest` with the `Z_STREAM_END` clause (`fin`) proved (it is a premise of `infl`). -/
structure GzdRestN (strict : Bool) : Prop where
  eofErr : ∀ m os (gwE : GzWitness) had ob ooff n m1 os1 gw1 aout,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff m1 os1 gw1 aout →
    ∀ r gw2 m2 os2, GzrAvailPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2 →
      FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2 → r.toInt ≠ -1 →
      readNatField? prog.tags m2 (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some 0 →
      readIntField? prog.tags m2 (.ptr gwE.gzBid 0) "gz_state" "again" = some 0 →
        ∀ (hsz : gzdEofStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m2.nextBlock ≤ sb) (base : UInt64)
          rv m'' os'', GzErrorCorePost prog gEnv m0 os0 (allocAt m2 sb hle (gzdEofStr.utf8ByteSize + 1) 1 .ro .global
            base (fun i => .byte ((gzdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os2
            [.ptr gwE.gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] rv m'' os'' →
          GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
            ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 0) m'' os'')
  infl : ∀ m os (gwE : GzWitness) had ob ooff n mC osC gwC aoutC ainC,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC →
    readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC → 0 < ainC →
    (strict = true → osC.readBudget.isSome = true) →
    ∀ r m' os', GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gwE.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
        (.int .i32 r) m' os' →
      ∀ mD gwD aoutD, (mD = m' ∨ (MemMutRange m' mD gwE.gzBid 68 72 ∧
          readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0)) →
        GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff mD osC gwD aoutD →
        readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 →
        (r.toInt = 1 → had - aoutD = 0 → GzdBudCl prog.tags m os gwE mD osC) →
        GzdInflExits h userExt A Inf strict m os gwE had ob ooff n mD osC gwD aoutD r

theorem gzd_rest_of {strict : Bool} (R : GzdRestN h userExt A Inf strict) : GzdRest h userExt A Inf strict where
  eofErr := R.eofErr
  infl := fun m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow =>
    R.infl m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow
      (gzd_fin_of h hE hS hai hL hmD hX)

/-- `gz_decomp` against the coherent post: the closed spec modulo `hErrRange` and `GzdRestN` (the `gz_error`
breaks and the `junk == 1` trailer). -/
noncomputable def gzdDecompSpecCohN (hErr : GzdErrRange prog gEnv m0 os0)
    (RS : GzdRestN h userExt A Inf false) (RT : GzdRestN h userExt A Inf true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohR h userExt A Inf hErr (gzd_rest_of h userExt A Inf RS) (gzd_rest_of h userExt A Inf RT)

end

end Zlib.Proof.GzreadDc
