import Zlib.Proof.DeflateBlocksFastTail3
import Zlib.Proof.DeflateBlocksFastInsGlue2
import Zlib.Proof.DeflateBlocksSlowS1

/-!
# `deflate_fast` against the M11-strengthened pre/post (`Zlib.Proof.DeflateBlocksK3Top`)

The `for (;;)` invariant `blockLoopInvS fastScratch` carries the ghost conjunct `dbK3_G`: under the
two callee facts `dbK3_Ante` (`fill_window` keeps M11, `_tr_flush_block` keeps the hash fields), M11 at
the function entry gives M11 at the loop head. The loop body is the closed body of the frozen chain;
the tail is `fastTailVCS3_of`. Hypotheses: `hPL` (M17), `hLmEff` (M18), `hTfbHash` (M21) and the
`fill_window` M11 fact `hfwM11`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dbK3_fillM11_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : FillWindowM11 prog gEnv m0 os0) : dbK3_FillM11 prog gEnv m0 os0 := h

theorem dbK3_m11At_iff {tags : TypeEnv} {m : Mem} {stBid : BlockId} :
    dbK3_M11At tags m stBid ↔ FastM11At tags m stBid := Iff.rfl

def dbK3_DeflateFastVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_fast
    (deflateFastAnnS prog gEnv m0 os0 insInv insMeas) (DeflateFastPre3 prog gEnv m0 os0)
    (FastBlockPost3 prog gEnv m0 os0)

/-- M11 at a `break` state from the ghost conjunct. -/
theorem dbK3_brk_m11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s2 : SymState}
    {stBid : BlockId}
    (hl1 : s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hb : HuffBreakStateS fastScratch prog gEnv m0 os0 s0 s2) (hA : dbK3_Ante prog gEnv m0 os0)
    (hM0 : dbK3_M11At prog.tags s0.mem stBid) : FastM11At prog.tags s2.mem stBid := by
  obtain ⟨_, _, _, stB, fl, sbB, soffB, hlS, _, _, _, _, _, _, _, hgB⟩ := hb
  rw [hl1] at hlS
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hlS
  subst hlS
  exact hgB rfl hA hM0

theorem dbK3_deflateFastVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hA : dbK3_Ante prog gEnv m0 os0)
    (hbody : FastBodyVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (htail : FastTailVCS3 prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas) :
    dbK3_DeflateFastVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  unfold dbK3_DeflateFastVCS
  rw [vcFn_nonVoid rfl rfl rfl, deflateFastAnn_shapeS]
  rintro m os args _ _ hp
  obtain ⟨stBid, flush, hargs, _⟩ := hp.1.2
  subst hargs
  dsimp only [deflateTU_fn_deflate_fast, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by simp [sizeofTy, IntKind.bytes, IntKind.bits, ptrDiffLimit_val],
    by simp [alignofTy, IntKind.align, IntKind.bytes, IntKind.bits], rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  try dsimp only
  rw [vcStmtListGen_cons_mk]
  have hM0 : FastM11At prog.tags m stBid := hp.2 stBid flush rfl
  apply vcStmtGen_forLoop_intro
  · exact ⟨rfl, rfl, fun _ _ => rfl, ⟨_, rfl⟩, stBid, flush, rfl, rfl, hp.1, blockPostComposes_refl, rfl,
      (fun x hx => by simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨_, _, _, rfl, rfl⟩),
      fun _ _ h => h⟩
  · intro n s1 hinv
    exact hbody _ _ s1 n stBid flush rfl rfl rfl rfl hinv (fun s2 h1 h2 => ⟨h1, h2⟩) (fun s2 h1 h2 => ⟨h1, h2⟩)
      (fun s2 hb => htail _ _ s2 stBid flush rfl rfl rfl rfl hb (dbK3_brk_m11 rfl hb hA hM0) (fun rv m' os' h => h))
      (fun rv m' os' hpo hg => post3_of hpo (hg hA hM0))

/-- The closed emission obligation of the frozen chain (`dbTop_deflateFastSpec` / `dbE1_deflateFastSpec`). -/
theorem dbK3_fastEmit_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0) :
    FastEmitVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbQ4_insInv prog) (dbP3_insMeas prog.tags) :=
  fastEmitVC_of_afterNil (fastEmitAfterNil_of_look3 h userExt _ _ _ _
    (fastEmitLook3_of_afterIns h userExt _ _ _ _
      (fastAfterIns_of h userExt _ _ _ _
        (fastAfterInsNZ_of h userExt _ _ _ _
          (dbQ3_fastLmPath_of h userExt _ _ _ _ hPL (dbE1_lmByteFrame hLmEff) (dbB1_lmPre_holds h)
            (fastMatchArm_of2 h userExt _ _ _ _
              (dbB3_fastInsLoop_of h userExt _ _ _ _ (dbC2_entry_holds h dbE1_midHW dbE1_midHor)
                (dbE2_insLoopGlue_holds h))
              (dbP2_fastNoInsWin h dbE1_midHW) (fastNoInsGlue_holds h))
            (dbC1_fastLitAfterLm_holds h userExt _ _ _ _ (dbE1_lmByteFrame hLmEff))))
        (fastLitIns_holds h userExt _ _ _ _))))

/-- `deflate_fast` against `DeflateFastPre3` / `FastBlockPost3` (M11 required at entry and re-established
at every return). Hypotheses: M17 (`hPL`), M18 (`hLmEff`), M21 (`hTfbHash`: `_tr_flush_block` keeps the
hash fields) and the `fill_window` M11 fact (`hfwM11 : FillWindowM11`, the slow side's premise). -/
noncomputable def dbK3_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hTfbHash : dbK3_TfbHash prog gEnv m0 os0)
    (hfwM11 : FillWindowM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre3 prog gEnv m0 os0) (FastBlockPost3 prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local
    (deflateBlocksSpecEnv (fillWindowSpec2_closed h userExt) (trFlushBlockSpecF_closed0 h userExt)
      (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)) deflateTU_fn_deflate_fast
    (deflateFastAnnS prog gEnv m0 os0 (dbQ4_insInv prog) (dbP3_insMeas prog.tags))
    (DeflateFastPre3 prog gEnv m0 os0) (FastBlockPost3 prog gEnv m0 os0)
    h.prog_fns_deflate_fast (deflateFastAnnS_erase prog gEnv m0 os0 (dbQ4_insInv prog) (dbP3_insMeas prog.tags))
    (by intro p hp; simp [deflateTU_fn_deflate_fast] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) fastBlockPost3_ext (deflateFastPre3_mono h) fastBlockPost3_stack
    fastBlockPost3_drop
    (dbK3_deflateFastVC h userExt _ _ _ _ _ _ ⟨dbK3_fillM11_of hfwM11, hTfbHash⟩
      (fastBodyVC_ofS (fastS1VC_holdsS h userExt _ _ _ _ _ _)
        (fastRestVC_ofS (dbK3_fastEmit_closed h userExt hPL hLmEff)
          (fastFlushBlockVC_of_glueS h userExt _ _ _ _ (fastFlushGlue_holdsS h))))
      (fastTailVCS3_of h userExt _ _ _ _ _ _))

/-- (A2) M21 discharged: the merged `_tr_flush_block` post keeps the hash fields. -/
theorem dbA2_tfbHash_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbK3_TfbHash prog gEnv m0 os0 := by
  intro m os args ret m' os' hpost stBid hhd fld hfld
  rcases hpost with ⟨⟨_, _, _, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, _, _, _, _, _, hint1, _⟩, _⟩
  subst hargs1 hsp1
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hhd
  subst hhd
  exact hint1 fld (dbA2_mem_sub hfld)

/-- (A2) M17 (`prev_length < 3` at every fast loop state) discharged: `DeflateFastPre2` has
`match_available = 0` and the loop extra carries RestSlack I8. -/
theorem dbA2_fastPrevLen_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbQ3_FastPrevLenClause prog gEnv m0 os0 := by
  intro m os stBid flush hp pl hpl
  rcases hp with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatus, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have e1 := (List.cons.inj hargs).1
  injection e1 with e1a
  subst e1a
  have e2 := (List.cons.inj hargs2).1
  subst e2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a
  subst e3a
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lfS, _, _, _, _, _, r3, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, snP, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, rP7, _⟩
  obtain ⟨st, rst, _⟩ := hstatus
  exact (hx.2.2.2.2 snP ssS bsS 0 pl st lfS rP7 q5 q1 hma hpl rst r3).2.2.2.2.2.1 rfl

/-- (A2) `deflate_fast` with `hPL` (M17), `hTfbHash` (M21) and `hfwM11` (M11 through `fill_window`) discharged. -/
noncomputable def dbA2_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre3 prog gEnv m0 os0) (FastBlockPost3 prog gEnv m0 os0) :=
  dbK3_deflateFastSpec h userExt dbA2_fastPrevLen_holds hLmEff dbA2_tfbHash_holds dbA2_fillWindowM11_holds

end Zlib.Proof
