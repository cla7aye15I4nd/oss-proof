import Zlib.Proof.DeflateMainEntry2
import Zlib.Proof.DeflateMainSafe
import Zlib.Proof.DeflateMainFrame
import Zlib.Proof.DeflateMainXLem
import Zlib.Proof.DeflateMainErrBody
import Zlib.Proof.DeflateMainLastFlush2
import Zlib.Proof.DeflateMainLeadThen
import Zlib.Proof.DeflateMainLeadElse
import Zlib.Proof.DeflateMainRebase
import Zlib.Proof.DeflateMainRankErr
import Zlib.Proof.DeflateMainRetPost
import Zlib.Proof.DeflateMainFinish
import Zlib.Proof.DeflateMainFinFlushed
import Zlib.Proof.DeflateMainInitIf
import Zlib.Proof.DeflateMainInitHdr
import Zlib.Proof.DeflateMainInitPsm
import Zlib.Proof.DeflateMainPsmPre
import Zlib.Proof.DeflateMainMid
import Zlib.Proof.DeflateMainDispatch
import Zlib.Proof.DeflateMainMid5

/-!
# `deflate()` — top-level packaging (`Zlib.Proof.DeflateMainTop`)

## Hand-off (newest state, read this first)

Spec at the top: `DeflatePreW` / `DeflatePostW` (`DeflateMainSpec`). `DeflatePostW` = frozen
`FrozenDeflatePost` ∧ `DeflateX` = `DeflateNoFlushDrains` ∧ `DeflateProgressG` (`deflateFlushMeasure`
decrease under "entered with `last_flush = -1` ⇒ `avail_out ≥ 8`") ∧ `DeflateRepeatIdle`. Every return path
proved so far proves its `DeflateX` part (`DeflateMainXLem`: `dmX_noOut`, `dmXC_noOut`, `dmXCL_noOut`,
`dmX_null`; output-producing paths in `DeflateMainRetPost` / `DeflateMainFinPost`).

Continuations: `dmKB` (`DeflatePostW`) up to the entry checks; `dmKBC` (`DeflatePostWC`: corrected frozen
part + `DeflateXC`) after them (`dm_kbc_le`, `DeflateMainEntry2`); `dmKBCL … lf` (`DeflatePostWCL`, entry
`last_flush` value `lf` as parameter of the idle clause) after the `last_flush` write (`dm3Tail'_of_rebase`,
`dmXC_lift_lf`). `DM4St … flush lf` records, when nothing was pending, that the `Z_BUF_ERROR` test failed
(needed by every later path's `DeflateRepeatIdleL`).

Proved (0 sorry / 0 axiom), newest first:
* first `putShortMSB(s, header)` call (`dmInitRest_of`, `DeflateMainInitPsm`; spec lookup `dm_ctr_psm`);
* INIT_STATE header word (`dmInitBlk_of`, `DeflateMainInitHdr`): `(Z_DEFLATED + ((w_bits-8)<<4))<<8`,
  `level_flags` chain, `header |= level_flags << 6`, `PRESET_DICT`, `header += 31 - header % 31`
  (`dm_hdr_tail`; u32 op lemmas `dm_u32_shl/or/or_i/mod_i/add`, `dm_i_sub_u32`, `dm_gei`, `dm_lti`);
* consumer clauses threaded through all proved returns; frame for `DeflatePostW` (`dm_frameW`);
* INIT split, BUSY write, FINISH check (both cases), leading block, entry checks, packaging.

Top-level theorems: `deflateSpecW_of_tail11` / `deflate_safe_of_tail11` (older `…_tail3…10` kept).

Remaining named hypotheses (exact):
* `DMPsmPre prog gEnv m0 os0` — pure: `PutShortMSBPre2` at the INIT_STATE entry memory `m5` for the
  header word;
* `DMInitRest2 h userExt B` — INIT block after the first `putShortMSB` (`dmInitStmts.drop 7`: dictionary
  pair, `adler32`, `status = BUSY_STATE`, `flush_pending`, `pending != 0` return), given its frozen post;
* `DM7Tail h userExt B` — `dmStmts.drop 12` (gzip states, dispatch, trailer), continuation `dmKBCL`;
* `DeflateSafeOblW` — `preImp`, `postImp` (from `FrozenDeflatePost`), `extra : … → DMExtraRest`.

Corrections: 8, 9 (`ZErrmsgReady`, from `ZlibInv`), 10 (`bi_valid < 8`), 11 (`last_flush ∈ [-2,5]`),
12 withdrawn, 13 (`pending = 0 → pending_out = pending_buf`), 14 (`DeflateRepeatIdle` needs `pending = 0`:
`deflatePrime` leaves pending bytes without touching `last_flush`).

Next: `DMPsmPre`: `PutShortMSBPre2` at `m5` — `pending = 0` (from `DM4St`: case 1 directly, case 2 because
`avail_out ≠ 0` after `flush_pending`), `pending_out` (`DMExtra.pendOut` / FFP), `bi_valid < 8`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate` against `DeflatePreW`; remaining: `DM3Tail'`. -/
noncomputable def deflateSpecW_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht3 : DM3Tail' h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateMainSpecW h userExt B (dm_frameW prog gEnv m0 os0) dm_mono dm_xmono
    (deflateMainVC_of_tail1 h userExt B
      (dm1Tail_of h userExt B (dmErr_of_zErrmsg h userExt B)
        (dm2Tail_of h userExt B (dm3Tail_of h userExt B ht3))))

/-- `DMExtra` without `zerr` (which `ZlibInv` already carries): the at-rest stream-state facts. -/
def DMExtraRest (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) : Prop :=
  (∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ sn se ss bs lvl bv,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      sn + 3 ≤ se ∧ (ss : Int) - bs + 86 * ((se : Int) - sn) ≤ 2 ^ 30 ∧ (lvl = 0 → sn = 0) ∧ bv < 8) ∧
  (∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5) ∧
  (∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)) ∧
  (∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw)

theorem DMExtra.ofRest {prog : Prog} {gEnv : Env} {m0 m : Mem} {args : List Val}
    (hz : ZErrmsgReady prog.tags gEnv m0) (hr : DMExtraRest prog gEnv m args) : DMExtra prog gEnv m0 m args :=
  ⟨hz, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩

/-- Named hypothesis: the `ZlibInv` bridge, with the strengthened precondition. -/
structure DeflateSafeOblW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop extends DeflateSafeObl prog gEnv m0 os0 userWrite where
  extra : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    DMExtraRest prog gEnv m args

/-- The `deflate_safe` field; remaining: `DM3Tail'`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht3 : DM3Tail' h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  (deflateSpecW_of_tail3 h userExt B ht3).to_contractSafe_inv rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflate rfl
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hi hc hw => ⟨hobl.preImp v owned m os args hi hc hw, DMExtra.ofRest hi.2.2.2.1 (hobl.extra v owned m os args hi hc hw)⟩)
    (fun v owned m os args ret m' os' hi hc hw hpo => hobl.postImp v owned m os args ret m' os' hi hc hw hpo.1)

/-- `deflate` against `DeflatePreW`; remaining: `DMLeadRet`, `DMLeadRank`, `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hret : DMLeadRet h userExt B)
    (hrank : DMLeadRank h userExt B) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail3 h userExt B
    (dm3Tail'_of_rebase h userExt B
      (dm3Tail'_of h userExt B (dmLeadThen_of h userExt B hret) (dmLeadElse_of h userExt B hrank) ht4))

/-- The `deflate_safe` field; remaining: `DMLeadRet`, `DMLeadRank`, `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hret : DMLeadRet h userExt B) (hrank : DMLeadRank h userExt B) (ht4 : DM4Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail3 h B
    (dm3Tail'_of_rebase h userExt B
      (dm3Tail'_of h userExt B (dmLeadThen_of h userExt B hret) (dmLeadElse_of h userExt B hrank) ht4)) hobl

/-- `deflate` against `DeflatePreW`; remaining: `DMLeadRet`, `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hret : DMLeadRet h userExt B) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail4 h userExt B hret (dmLeadRank_of h userExt B (dmRankErr_of h userExt B)) ht4

/-- The `deflate_safe` field; remaining: `DMLeadRet`, `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hret : DMLeadRet h userExt B) (ht4 : DM4Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail4 h B hret (dmLeadRank_of h userExt B (dmRankErr_of h userExt B)) ht4 hobl

/-- `deflate` against `DeflatePreW`; the leading block is closed; remaining: `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail5 h userExt B (dmLeadRet_of h userExt B (dmRetPost_of h)) ht4

/-- The `deflate_safe` field; remaining: `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht4 : DM4Tail h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail5 h B (dmLeadRet_of h userExt B (dmRetPost_of h)) ht4 hobl

/-- `deflate` against `DeflatePreW`; remaining: `DMFinishErr` (correction 12), `DM5Tail`. -/
noncomputable def deflateSpecW_of_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfe : DMFinishErr h userExt B) (ht5 : DM5Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail6 h userExt B (dm4Tail_of h userExt B hfe ht5)

/-- The `deflate_safe` field; remaining: `DMFinishErr` (correction 12), `DM5Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hfe : DMFinishErr h userExt B) (ht5 : DM5Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail6 h B (dm4Tail_of h userExt B hfe ht5) hobl

/-- `deflate` against `DeflatePreW` / the corrected post; remaining: `DM5Tail`. -/
noncomputable def deflateSpecW_of_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht5 : DM5Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail7 h userExt B (dmFinishErr_of h userExt B (dmFinErrFlushed_of h userExt B)) ht5

/-- The `deflate_safe` field; remaining: `DM5Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht5 : DM5Tail h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail7 h B (dmFinishErr_of h userExt B (dmFinErrFlushed_of h userExt B)) ht5 hobl

/-- `deflate` against `DeflatePreW` / the corrected post; remaining: `DMInitBlk`, `DM7Tail`. -/
noncomputable def deflateSpecW_of_tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hib : DMInitBlk h userExt B)
    (ht7 : DM7Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail8 h userExt B (dm5Tail_of h userExt B (dm6Tail_of h userExt B hm5 hib ht7))

/-- The `deflate_safe` field; remaining: `DMInitBlk`, `DM7Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hib : DMInitBlk h userExt B) (ht7 : DM7Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail8 h B (dm5Tail_of h userExt B (dm6Tail_of h userExt B hm5 hib ht7)) hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitRest`, `DM7Tail`. -/
noncomputable def deflateSpecW_of_tail10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hir : DMInitRest h userExt B)
    (ht7 : DM7Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail9 h userExt B hm5 (dmInitBlk_of h userExt B hir) ht7

/-- The `deflate_safe` field; remaining: `DMInitRest`, `DM7Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hir : DMInitRest h userExt B) (ht7 : DM7Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail9 h B hm5 (dmInitBlk_of h userExt B hir) ht7 hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMPsmPre`, `DMInitRest2`, `DM7Tail`. -/
noncomputable def deflateSpecW_of_tail11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hpp : DMPsmPre prog gEnv m0 os0)
    (hr2 : DMInitRest2 h userExt B) (ht7 : DM7Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail10 h userExt B hm5 (dmInitRest_of h userExt B hpp hr2) ht7

/-- The `deflate_safe` field; remaining: `DMPsmPre`, `DMInitRest2`, `DM7Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hpp : DMPsmPre prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B)
    (ht7 : DM7Tail h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail10 h B hm5 (dmInitRest_of h userExt B hpp hr2) ht7 hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitRest2`, `DMMidOf7St`, `DMGzStates`,
`DMDispatch`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr2 : DMInitRest2 h userExt B)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hdisp : DMDispatch h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail11 h userExt B hm5 (dmPsmPre_of h) hr2 (dm7Tail_of_parts h userExt B hgz hdisp htrl)

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail12`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hr2 : DMInitRest2 h userExt B) (hm5 : DMMidOf5 prog gEnv m0 os0) (hgz : DMGzStates h userExt B)
    (hdisp : DMDispatch h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail11 h B hm5 (dmPsmPre_of h) hr2 (dm7Tail_of_parts h userExt B hgz hdisp htrl) hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMMidOf5`, `DMInitRest2`, `DMGzStates`,
`DMDispBody`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail13 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B)
    (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail12 h userExt B hr2 hm5 hgz (dmDispatch_of h userExt B hdb) htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail13`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail13 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B)
    (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail12 h B hr2 hm5 hgz (dmDispatch_of h userExt B hdb) htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMMidOf5Fl`, `DMInitRest2`, `DMGzStates`,
`DMDispBody`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfl : DMMidOf5Fl prog gEnv m0 os0)
    (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0) :=
  deflateSpecW_of_tail13 h userExt B (dmMidOf5_of h hfl) hr2 hgz hdb htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail14`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hfl : DMMidOf5Fl prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B)
    (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail13 h B (dmMidOf5_of h hfl) hr2 hgz hdb htrl hobl

end Zlib.Proof
