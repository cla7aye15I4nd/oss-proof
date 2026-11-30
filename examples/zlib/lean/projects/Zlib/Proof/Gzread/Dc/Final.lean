import Zlib.Proof.Gzread.Dc.Exit4
import Zlib.Proof.Gzread.Dc.Spec3

/-! # `gz_decomp`: the closed spec modulo the `gz_error` / trailer / `Z_STREAM_END` exit obligations
(`Zlib.Proof.GzreadDcFinal`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

/-- The remaining obligations in one mode (all at states reached by the loop). -/
structure GzdRest (strict : Bool) : Prop where
  /-- `if (!state->again) gz_error(state, Z_BUF_ERROR, "unexpected end of file"); break;` after `gz_avail`. -/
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
  /-- The post-`inflate` exits other than the `Z_OK` back edge and the `avail_out == 0` exit. -/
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
        GzdInflExits h userExt A Inf strict m os gwE had ob ooff n mD osC gwD aoutD r

theorem gzd_exits_of (hErr : GzdErrRange prog gEnv m0 os0) {strict : Bool} (R : GzdRest h userExt A Inf strict) :
    GzdExits h userExt A Inf strict where
  fail := fun _ _ _ _ _ _ _ _ _ _ _ hE hS _ _ _ _ W F hr _ he => gzd_exit_fail h userExt A Inf hErr hE hS W F hr he
  eof := fun m os gwE had ob ooff n m1 os1 gw1 aout hE hS r gw2 m2 os2 W F hr ha =>
    ⟨fun _ _ _ => gzd_exit_eofAgain h userExt A Inf hE hS W F hr ha,
     fun hag => R.eofErr m os gwE had ob ooff n m1 os1 gw1 aout hE hS r gw2 m2 os2 W F hr ha hag⟩
  infl := fun m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL =>
    gzd_exit_infl h userExt A Inf hE hS hai hpos hb hL
      (R.infl m os gwE had ob ooff n mC osC gwC aoutC ainC hE hS hai hpos hb r m' os' hL)

/-- `gz_decomp` against the coherent post, from `hErrRange` and the remaining exit obligations. -/
noncomputable def gzdDecompSpecCohR (hErr : GzdErrRange prog gEnv m0 os0)
    (RS : GzdRest h userExt A Inf false) (RT : GzdRest h userExt A Inf true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohE h userExt A Inf (gzd_exits_of h userExt A Inf hErr RS) (gzd_exits_of h userExt A Inf hErr RT)

end

end Zlib.Proof.GzreadDc
