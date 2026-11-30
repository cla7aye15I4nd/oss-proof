import Zlib.Proof.Gzread.Dc.ErrExit

/-! # `gz_decomp` (4): the data-error break `gz_error(state, Z_DATA_ERROR, strm->msg)` (`Zlib.Proof.GzreadDcMsg`)

## Hand-off (round 2; superseded by `GzreadDcGlue`: `GzdRestK.junk` is now proved, `gzd_restK`)

Closed spec: `gzdDecompSpecCohK h userExt A Inf hErr RS RT :
  FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
    (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)`
(the type of `D` in `GzreadFetchClosed` / `GzreadRdReadSpec`), with `hErr : GzdErrRange prog gEnv m0 os0`,
`RS : GzdRestK h userExt A Inf false`, `RT : GzdRestK h userExt A Inf true`.
Discharged since `gzdDecompSpecCohN`: all four `gz_error` breaks (`eofErr`; `err` for codes 2/4/3 with literal
strings; `msg`, the `Z_DATA_ERROR` break with `strm->msg`, whose pre uses that the message is a read-only global
string, `gzd_msg_shape`), via `gzd_gzError_step` (`GzreadDcErrStep`, a generalized copy of `gzrd_gzError_step`)
and `gzd_tail_after_err` (`GzreadDcErrExit`).
Remaining (`GzdRestK.junk`): the `junk == 1` trailer of the `Z_DATA_ERROR` test, i.e. the stores
`strm->avail_in = 0; state->eof = 1; state->how = LOOK` followed by the tail (`GzdJunkK … GzdTail`). The pattern
is `gzd_tail_after_err`: build `GzdExitSt` at the post-store state from `gzd_mut_gs/gz/zs` (`GzreadDcTailX`) and
apply `gzd_tailObl_exit` with how = LOOK and the `eof = 1` clause. -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- `gz_error`'s precondition with a read-only global message string (an `inflate` literal). -/
theorem gzd_errPre_msg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    {mb : BlockId} {mblk : Block} (hmb : m.blocks mb = some mblk) (hk : mblk.kind = .global) (hp : mblk.perm = .ro)
    {mlen : Nat} (hlen : m.strlenAt mb 0 = some mlen) (ev : BitVec 32) :
    GzErrorCorePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 ev, .ptr mb 0] := by
  have P := gzErrorCorePre_of_inv ev hstep.1 hstep.2.1 hstep.2.2.2.1
  obtain ⟨hlib, st, ev', ma, gzB, pB, mb?, hargs, hst, hgz, hfr, hpf, hpb, hce, h1, h2, _, _⟩ := P
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hev, rfl⟩ := hargs
  cases hev
  obtain ⟨eblk, heblk, _, _, heperm, _⟩ := hlib.2.2.errnoValid
  refine ⟨hlib, _, ev, .ptr mb 0, gzB, pB, mb?, rfl, hst, hgz, hfr, hpf, hpb, hce, h1, h2,
    Or.inr ⟨mb, 0, mlen, rfl, hlen⟩, fun b hb hbad => ?_⟩
  simp only [PtrBlock, Option.some.injEq] at hb
  subst hb
  rcases hbad with e | e | e | e
  · subst e; obtain ⟨gb, hgb, hgk, _⟩ := hgz; rw [hgb] at hmb; cases hmb; rw [hgk] at hk; cases hk
  · subst e; obtain ⟨pblk, hpb', hpk, _⟩ := hpb; rw [hpb'] at hmb; cases hmb; rw [hpk] at hk; cases hk
  · rcases mb? with _ | x
    · cases e
    · cases e
      obtain ⟨_, _, _, _, mblk', hmb', hmk, _⟩ := hce
      rw [hmb'] at hmb; cases hmb; rw [hmk] at hk; cases hk
  · subst e; rw [heblk] at hmb; cases hmb; rw [heperm] at hp; cases hp

theorem gzd_msg_shape {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase false true true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) {mb : BlockId}
    (hm : readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "msg" = some (.ptr mb 0)) :
    ∃ mblk, m.blocks mb = some mblk ∧ mblk.kind = .global ∧ mblk.perm = .ro ∧ ∃ mlen, m.strlenAt mb 0 = some mlen := by
  rcases hinv with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsmsg, _, _⟩ := c14 ⟨hpos, rfl⟩
  obtain ⟨smsg, hsm, hsh⟩ := hsmsg
  rw [hm] at hsm; cases hsm
  rcases hsh with h0 | ⟨mb', mblk, he, hb, hk, hp, hl⟩
  · cases h0
  · cases he; exact ⟨mblk, hb, hk, hp, hl⟩

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- The last remaining obligation: the `junk == 1` trailer of the `Z_DATA_ERROR` test. -/
structure GzdRestK (strict : Bool) : Prop where
  junk : ∀ m os (gwE : GzWitness) had ob ooff n mC osC gwC aoutC ainC,
    GzdEntry prog gEnv m0 os0 m os gwE had ob ooff → GzdState prog gEnv m0 os0 m os gwE had ob ooff mC osC gwC aoutC →
    readNatField? prog.tags mC (.ptr gwE.gzBid 136) "z_stream_s" "avail_in" = some ainC → 0 < ainC →
    (strict = true → osC.readBudget.isSome = true) →
    ∀ r m' os', GzrInflatePostL prog gEnv m0 os0 mC osC [.ptr gwE.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
        (.int .i32 r) m' os' →
      ∀ mD gwD aoutD, (mD = m' ∨ (MemMutRange m' mD gwE.gzBid 68 72 ∧
          readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "junk" = some 0)) →
        GzdExitSt prog gEnv m0 os0 m os gwE had ob ooff mD osC gwD aoutD →
        readIntField? prog.tags mD (.ptr gwE.gzBid 0) "gz_state" "how" = some 2 →
        r.toInt = -3 → ∀ zvals, StructAt prog.tags mD gwE.gzBid gzdZ zStreamSchema true zvals →
          GzdJunkK prog mD gwE.gzBid zvals fun m3 =>
            GzdTail (gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n)
              ((gzdCtxOf h userExt A Inf strict m os gwE.gzBid had n).st (.int .i32 (BitVec.ofInt 32 0)) m3 osC)

theorem gzd_restJ_of {strict : Bool} (R : GzdRestK h userExt A Inf strict) : GzdRestJ h userExt A Inf strict where
  infl := fun m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow =>
    ⟨fun hr3 mb hmsg => by
      have hg : gwD.gzBid = gwE.gzBid := hX.2.1.1.2.2.1
      obtain ⟨sz, hsz0, _⟩ := hE.2.1
      have hszD : readNatField? prog.tags mD (.ptr gwD.gzBid 0) "gz_state" "size" = some sz := by
        rw [hg, hX.2.2.2.2.2.2.2.2.1]; exact hsz0
      have hm136 : readField? prog.tags mD (.ptr gwD.gzBid 136) "z_stream_s" "msg" = some (.ptr mb 0) := by
        rw [hg]; rw [gzdZ, gzd_h136] at hmsg; exact hmsg
      obtain ⟨mblk, hmb, hk, hp, mlen, hl⟩ := gzd_msg_shape hX.1.2.1 hX.1.2.2.1 hszD (by omega) hm136
      have hpre := gzd_errPre_msg hX.1 hmb hk hp hl (BitVec.ofInt 32 (-3))
      rw [hg] at hpre
      refine ⟨gzd_ctx_errPre h userExt A Inf hb hpre, fun rv m'' os'' hpo => ?_⟩
      have hpo' := gzd_ctx_errPost h userExt A Inf hpo
      rw [← hg] at hpo'
      exact gzd_tail_after_err h userExt A Inf hE hX hhow (ROExt.refl _) (by decide) (by decide) hpo'
        (fun h0 => by have e : (-3 : Int) = 0 := hr3.symm.trans h0; cases e)
        (fun h1 => by have e : (-3 : Int) = 1 := hr3.symm.trans h1; cases e),
     R.junk m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL mD gwD aoutD hmD hX hhow⟩

/-- `gz_decomp` against the coherent post, modulo `hErrRange` and the `junk == 1` trailer (`GzdRestK`). -/
noncomputable def gzdDecompSpecCohK (hErr : GzdErrRange prog gEnv m0 os0)
    (RS : GzdRestK h userExt A Inf false) (RT : GzdRestK h userExt A Inf true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohJ h userExt A Inf hErr (gzd_restJ_of h userExt A Inf RS) (gzd_restJ_of h userExt A Inf RT)

end

end Zlib.Proof.GzreadDc
