import Zlib.Proof.Deflate.Main.Trl.Basic
import Zlib.Proof.Deflate.Main.Init.Dict

/-!
# `deflate()` trailer — the `if (s->wrap == 2) { 8 × put_byte } else { 2 × putShortMSB }` statement
(`Zlib.Proof.DeflateMainTrlW`)

`dmt_ifw`: the condition and the `putShortMSB` (zlib) branch, against an arbitrary normal continuation; the
gzip branch (8 `put_byte`s) is the named hypothesis `DMTrlGz8`. `dmTrlWrite_of`: `DMTrlWrite` from
`DMTrlGz8` and `DMTrlRest` (`flush_pending(strm); if (s->wrap > 0) s->wrap = -s->wrap; return …;`).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def dmtIfW : AnnStmt := (dmTrlStmts.drop 2).headD (.block [])
def dmtCondW : CExpr := match dmtIfW with | .ifStmt c _ _ => c | _ => .lit 0
def dmtThenW : AnnStmt := match dmtIfW with | .ifStmt _ t _ => t | x => x
def dmtElseW : AnnStmt := match dmtIfW with | .ifStmt _ _ (some f) => f | x => x

theorem dmt_ifw_eq : dmtIfW = .ifStmt dmtCondW dmtThenW (some dmtElseW) := rfl

theorem dmt_split3 : dmTrlStmts.drop 2 = [dmtIfW] ++ dmTrlStmts.drop 3 := rfl

/-- What the gzip branch leaves: 8 bytes appended to `pending_buf` (`pending: 0 → 8`), nothing else changed
outside the state block and `pending_buf`. -/
def DMTrlGzOut (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mm m7 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m7 os ∧
  DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw ∧
  readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "pending" = some 8 ∧
  (∀ fld, fld ≠ "pending" → readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
    readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld) ∧
  LocalEffect mm m7 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False) ∧
  FramePreserved mm m7 (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
  StackPostPreserved mm m7 (fun _ => False) ∧ NoHeapLeak mm m7 (fun _ => False)

/-- What the trailer `if`/`else` leaves. -/
def DMTrlEmit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mm m7 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (w : Int) : Prop :=
  (w ≠ 2 ∧ ∃ a b m6, FrozenPutShortMSBPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .u32 a] .void m6 os ∧
    FrozenPutShortMSBPost prog gEnv m0 os0 m6 os [.ptr dw.stBid 0, .int .u32 b] .void m7 os) ∨
  (w = 2 ∧ DMTrlGzOut prog gEnv m0 os0 mm m7 os sb soff dw)

theorem dmt_ifw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {J : SymState → Prop} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {w : Int} {ad : Nat}
    (hw : readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some w) (hwr : -2 ≤ w ∧ w ≤ 2)
    (had : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "adler" = some ad)
    (hthen : w = 2 → vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := J }
      (dmS sb soff flush st lf mm os) dmtThenW)
    (hpre1 : ∀ v, PutShortMSBPre prog gEnv m0 os0 mm os [.ptr st 0, .int .u32 v])
    (hmid : ∀ v m6', FrozenPutShortMSBPost prog gEnv m0 os0 mm os [.ptr st 0, .int .u32 v] .void m6' os →
      (∀ v', PutShortMSBPre prog gEnv m0 os0 m6' os [.ptr st 0, .int .u32 v']) ∧
      readNatField? prog.tags m6' (.ptr sb soff) "z_stream_s" "adler" = some ad)
    (hK1 : w ≠ 2 → ∀ a b m6' m7,
      FrozenPutShortMSBPost prog gEnv m0 os0 mm os [.ptr st 0, .int .u32 a] .void m6' os →
      FrozenPutShortMSBPost prog gEnv m0 os0 m6' os [.ptr st 0, .int .u32 b] .void m7 os →
      J (dmS sb soff flush st lf m7 os)) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := J }
      (dmS sb soff flush st lf mm os) [dmtIfW] := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  rw [dmt_ifw_eq]
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]
  dsimp only [dmtCondW, dmtElseW, dmtIfW, dmTrlStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  have rW : readField? prog.tags mm (.ptr st 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits w)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hw
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "wrap")
    (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rW
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  have hwt : (BitVec.ofInt IntKind.i32.bits w).toInt = w := by
    obtain ⟨h1, h2⟩ := hwr
    obtain rfl | rfl | rfl | rfl | rfl : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 := by omega
    all_goals decide
  have h2 : (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 := by decide
  simp only [vcBranch, vcTruthy, hwt, h2]
  refine ⟨fun hc => hthen (Classical.byContradiction fun e => hc (by simp [e])), fun hc => ?_⟩
  have hw2 : w ≠ 2 := fun e => hc (by simp [e, IntKind.bits])
  vc_steps
  let ps := putShortMSBSpec h userExt
  have rAD : readField? prog.tags mm (.ptr sb soff) "z_stream_s" "adler" =
      some (.int .u64 (BitVec.ofNat 64 ad)) := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl had
  rw [h.base.gEnv_lookup_none "putShortMSB" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "putShortMSB" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_putShortMSB]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "putShortMSB" with
    | none => False | some spec => _
  rw [dm_ctr_psm h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨ps.sym_eq, ps.retTy_eq.symm, by rw [ps.paramTys_eq]; rfl, ps.variadic_eq.symm, ?_⟩
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "adler") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAD
  rw [vcExprR_lit_mk]
  vc_steps
  refine dm_u64_shr16 (fun r => ?_)
  refine vcCast_of_pure (dm_cast_u64_uInt _) ?_
  have hco : ∀ mm : Mem, coerceCallArgs mm ps.spec.paramTys ps.spec.variadic
      [(.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .u32 (dmCastU r), CTy.typedef "uInt" (CTy.int IntKind.u32))] =
      some [.ptr st 0, .int .u32 (dmCastU r)] := by
    intro mm
    rw [ps.paramTys_eq, ps.variadic_eq]
    simp [deflateTU_fn_putShortMSB, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
      Sem.ofIntCast, IntKind.signed, guard]
    try simp only [dmCastU]
    try (congr 1; exact BitVec.eq_of_toNat_eq (by simp))
  rw [hco]; dsimp only; rw [ps.pre_eq]
  refine ⟨hpre1 _, fun rv m6' os7 hpo => ?_⟩
  rw [ps.post_eq] at hpo
  have hpo1 := hpo
  obtain ⟨⟨hrv, hos7, _⟩, _⟩ := hpo
  subst hrv; subst hos7
  vc_steps
  have hm := hmid _ _ hpo1
  have rAD' : readField? prog.tags m6' (.ptr sb soff) "z_stream_s" "adler" =
      some (.int .u64 (BitVec.ofNat 64 ad)) := dm_rf_u64 hok_s rfl (by deflate_schema_field_tac) rfl hm.2
  rw [h.base.gEnv_lookup_none "putShortMSB" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "putShortMSB" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_putShortMSB]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "putShortMSB" with
    | none => False | some spec => _
  rw [dm_ctr_psm h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨ps.sym_eq, ps.retTy_eq.symm, by rw [ps.paramTys_eq]; rfl, ps.variadic_eq.symm, ?_⟩
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "adler") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAD'
  rw [vcExprR_lit_mk]
  vc_steps
  refine dm_u64_and_i rfl (fun r => ?_)
  refine vcCast_of_pure (dm_cast_u64_uInt _) ?_
  clear hco
  have hco : ∀ mm : Mem, coerceCallArgs mm ps.spec.paramTys ps.spec.variadic
      [(.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (.int .u32 (dmCastU r), CTy.typedef "uInt" (CTy.int IntKind.u32))] =
      some [.ptr st 0, .int .u32 (dmCastU r)] := by
    intro mm
    rw [ps.paramTys_eq, ps.variadic_eq]
    simp [deflateTU_fn_putShortMSB, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid,
      Sem.ofIntCast, IntKind.signed, guard]
    try simp only [dmCastU]
    try (congr 1; exact BitVec.eq_of_toNat_eq (by simp))
  rw [hco]; dsimp only; rw [ps.pre_eq]
  refine ⟨hm.1 _, fun rv m7 os7 hpo => ?_⟩
  rw [ps.post_eq] at hpo
  have hpo2 := hpo
  obtain ⟨⟨hrv, hos7, _⟩, _⟩ := hpo
  subst hrv; subst hos7
  vc_steps
  first
    | exact hK1 hw2 _ _ _ _ hpo1 hpo2
    | (simp only [SymState.exitBlock, freeStack_nil, dmRegs3]; exact hK1 hw2 _ _ _ _ hpo1 hpo2)

end Zlib.Proof.DeflateMainTrl
