import Zlib.Proof.Trees.Flush.Block.Dt

/-!
# `_tr_flush_block` stage (ii), `level > 0`: block entry and the `data_type` statement
(`Zlib.Proof.TreesFlushBlockProPos`)

`tfb_proPos_of_rest`: `TfbProPosObl` from `TfbProPosRestObl` (the remaining six statements:
two `build_tree`, `build_bl_tree`, `opt_lenb`, `static_lenb`, the `min` choice).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

def tfbPosRest : List AnnStmt := tfbPos.drop 1

theorem tfbThen0_eq : tfbThen0 = .block (tfbPosDt :: tfbPosRest) := rfl

theorem tfbPosRest_eq : ∃ a b l, tfbPosRest = a :: b :: l := ⟨_, _, _, rfl⟩

/-- Continuation inside the `level > 0` block (block exit into the join). -/
def tfbBlkK (J : SymState → Prop) : ContPost :=
  { normal := fun s' => J (s'.exitBlock 7 0)
    onBreak := fun _ => False
    onContinue := fun _ => False
    onReturn := fun _ _ _ => False
    onGoto := fun _ _ => False }

/-- Remaining stage (ii) obligation: statements 2-7 of the `level > 0` block. -/
def TfbProPosRestObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last m1,
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) →
    (∃ sb soff dwI, dwI.stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dwI ∧
      TfbDtEff prog.tags m m1 sb soff) →
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbBlkK (J0pos m os dw bufPtr storedLen last))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m1, os := os } tfbPosRest

theorem tfb_proPos_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (hrest : TfbProPosRestObl h userExt J0pos) : TfbProPosObl h userExt J0pos := by
  intro m os dw bufPtr storedLen last hpre hpos
  have hpre' := hpre
  rcases hpre' with ⟨hlib, sPtr, bufPtr', storedLen', last', strmPtr, sb, soff, dw', lvl, _, _, _,
    hargs, _, hsp, hstrm, hinv, htc, _, hlvl, hdt, _⟩
  subst hsp hstrm
  have hst' : dw'.stBid = dw.stBid := tfb_args_head hargs.symm
  obtain ⟨lv, hlv, hlv0⟩ := hpos
  have hlvE : lvl = lv := Option.some.inj (hlvl.symm.trans (hst' ▸ hlv))
  subst hlvE
  obtain ⟨dt, hdt⟩ := hdt.resolve_left (by omega)
  obtain ⟨a, b, l, hrl⟩ := tfbPosRest_eq
  rw [tfbThen0_eq, vcStmtGen_block_cons_mk, hrl, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => hs)) ?_
  rw [← hst']
  refine tfb_dt_vc h userExt _ (tfb_strm_of_inv hinv) htc hdt
    (TreesTallyDetect.DetectDataTypePre.of_deflateStateInv hlib hinv) (fun m1 heff => ?_)
  have := hrest m os dw bufPtr storedLen last m1 hpre ⟨lvl, hlv, hlv0⟩ ⟨sb, soff, dw', hst', hinv, heff⟩
  rw [hrl, ← hst'] at this
  exact this

end Zlib.Proof.TreesFlushBlock
