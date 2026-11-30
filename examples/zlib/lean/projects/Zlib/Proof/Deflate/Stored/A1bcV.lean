import Zlib.Proof.Deflate.Stored.A1bc

/-!
# `deflate_stored` A1 sub-segments b and c: the statements (`Zlib.Proof.DeflateStoredA1bcV`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Effect of `if (s->matches < 2) s->matches++;` (`mtN`: the old value). -/
def DsMtStep (tags : TypeEnv) (stBid : BlockId) (mtN : Nat) (m m1 : Mem) : Prop :=
  (mtN < 2 ∧ MemMutRange m m1 stBid 5928 5932 ∧
    Sem.readVal tags m1 stBid (Int64.ofNat 5928) (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits mtN + BitVec.ofNat IntKind.u32.bits 1))) ∨
  (2 ≤ mtN ∧ m1 = m)

/-- `if (s->matches < 2) s->matches++;` -/
theorem ds_mt_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {mtN : Nat}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hmtm : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "matches" = some mtN)
    (hst : HeapRwBlock m stBid 5968 8)
    (htcSm : TypedCell prog.tags m (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ m1, DsMtStep prog.tags stBid mtN m m1 → Kc.normal (SymState.mk r [] m1 os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os) dsSlMt := by
  obtain ⟨sblk, hsbm, _, hperm, hsz, _⟩ := hst
  have hba := Zlib.Proof.TreesBuild.baseAddr_mod8_of_typedCell_internalState h hsbm htcSm
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hmt32, hmt_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hmtm
  have hmT := ds_toNat_ofNat32 mtN hmt32
  unfold dsSlMt
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .lt) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hmt_rf)
      (dsEval_lit (n := 2)) rfl rfl trivial (ds_v_lt_lit _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    rw [hmT] at hx
    have hrdmt : Sem.readVal prog.tags m stBid (Int64.ofNat 5928) (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits mtN)) := by
      have e := hmt_rf
      unfold readField? at e
      simp only [ds_fl_state' h (fld := "matches") (fd := ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩) rfl, bind,
        Option.bind, ds_i64_zero_add] at e
      simpa [Sem.readVal, CTy.unqual] using e
    rw [vcStmtGen_expr_mk]
    refine ds_stField_postInc_u32 (fld := "matches") (off := 5928) (oldV := BitVec.ofNat IntKind.u32.bits mtN) hsr
      (ds_fl_state h (fd := ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
      hsbm hperm hsz hba hrdmt (fun m1 hbm hrd1 => ?_)
    dsimp only
    have hmm1 : MemMutRange m m1 stBid 5928 5932 := ⟨hbm.nextLe, hbm.otherEq, fun blk hb => by
      obtain ⟨s1, h1, h2, h3⟩ := hbm.blkRel blk hb
      exact ⟨s1, h1, h2, fun i hi => h3 i (by omega)⟩⟩
    exact hk m1 (Or.inl ⟨hx, hmm1, hrd1⟩)
  · have hx := ds_ite_eq' hb
    rw [hmT] at hx
    exact hk m (Or.inr ⟨by omega, rfl⟩)

/-- `zmemcpy(window + strstart, next_in - used, used); strstart += used; insert += MIN(...)`. -/
theorem ds_bc_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {mB : Mem} {os : OSState} {stBid winBid sb ib : BlockId} {soff : Int64}
    {ssB insB wsz io : Nat} {u : BitVec IntKind.u32.bits} {wblk iblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hregmc : r.lookup "memcpy" = none)
    (hU : r.lookup "used" = some (.int .u32 u, .int .u32))
    (hwin : readField? prog.tags mB (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags mB (.ptr stBid 0) "internal_state" "strstart" = some ssB)
    (hins : readNatField? prog.tags mB (.ptr stBid 0) "internal_state" "insert" = some insB)
    (hws : readNatField? prog.tags mB (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hstrm : readField? prog.tags mB (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hni : readField? prog.tags mB (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat io)))
    (hwb : mB.blocks winBid = some wblk) (hperm : wblk.perm = .rw) (hwsz : ssB + u.toNat ≤ wblk.size)
    (hib : mB.blocks ib = some iblk) (hio : u.toNat ≤ io) (hiosz : io ≤ iblk.size)
    (hrd : Readable mB (.ptr ib (Int64.ofNat (io - u.toNat))) u.toNat) (hne : ib ≠ winBid)
    (hsbS : sb ≠ stBid) (hsbW : sb ≠ winBid) (hSW : stBid ≠ winBid)
    (htcz : TypedCell prog.tags mB (.ptr sb soff) (.structTy "z_stream_s"))
    (htcs : TypedCell prog.tags mB (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ mC m2 m3 (d : BitVec IntKind.u32.bits),
      MemcpyPost mB os [.ptr winBid (Int64.ofNat ssB), .ptr ib (Int64.ofNat (io - u.toNat)),
        .int .u64 (BitVec.ofNat 64 u.toNat)] (.ptr winBid (Int64.ofNat ssB)) mC os →
      MemMutRange mC m2 stBid 172 176 → MemMutRange m2 m3 stBid 5932 5936 →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "strstart" = some ((ssB + u.toNat) % 2 ^ 32) →
      d.toNat = min u.toNat (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insB).toNat →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "insert" = some ((insB + d.toNat) % 2 ^ 32) →
      (∀ fld, fld ≠ "strstart" → fld ≠ "insert" → readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags mC (.ptr stBid 0) "internal_state" fld) →
      Kc.normal (SymState.mk r [] m3 os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] mB os) [dsBcCpy, dsBcSs, dsBcIns] := by
  rw [vcStmtListGen_cons_mk]
  refine ds_bc_cpy_stmt h userExt hsr hregmc hU hwin hss hstrm hni hwb hperm hwsz hib hio hiosz hrd hne
    (fun mC hpost => ?_)
  dsimp only
  have hpost' := hpost
  obtain ⟨bd, bs_, od, os_, nn, hargs_mc, _, _, _, hother, _⟩ := hpost'
  injection hargs_mc with e0 _; injection e0 with e_bd _
  subst e_bd
  have hS : mC.blocks stBid = mB.blocks stBid := hother _ hSW
  have hZ : mC.blocks sb = mB.blocks sb := hother _ hsbW
  have hN : ∀ fld, readNatField? prog.tags mC (.ptr stBid 0) "internal_state" fld =
      readNatField? prog.tags mB (.ptr stBid 0) "internal_state" fld := fun _ => readNatField?_congr_block _ hS
  exact ds_ssIns_stmts (x := "used") h userExt hsr hU ((hN _).trans hss) ((hN _).trans hins) ((hN _).trans hws)
    hsbS (ds_typedCell_congr hZ htcz) (ds_typedCell_congr hS htcs)
    (fun m2 m3 d h1 h2 h3 h4 h5 h6 => hk mC m2 m3 d hpost h1 h2 h3 h4 h5 h6)

/-- The A1 slide body `strstart -= w_size; zmemcpy(...); if (matches < 2) matches++; if (insert > strstart) ...`. -/
theorem ds_bc_slide_list {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid winBid sb : BlockId} {soff : Int64}
    {ss0 wsz mtN ins0 : Nat} {wblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hregmc : r.lookup "memcpy" = none)
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss0)
    (hws : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hmt : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "matches" = some mtN)
    (hins : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "insert" = some ins0)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hle : wsz ≤ ss0) (hle2 : ss0 - wsz ≤ wsz)
    (hwb : m.blocks winBid = some wblk) (hperm : wblk.perm = .rw) (hsz : ss0 ≤ wblk.size)
    (hbytes : ∀ j < ss0 - wsz, ∃ u, wblk.bytes (wsz + j) = .byte u)
    (hst : HeapRwBlock m stBid 5968 8)
    (hsbS : sb ≠ stBid) (hsbW : sb ≠ winBid) (hSW : stBid ≠ winBid)
    (htcz : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (htcs : TypedCell prog.tags m (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ mS mC m1 mB, MemMutRange m mS stBid 172 176 →
      readNatField? prog.tags mS (.ptr stBid 0) "internal_state" "strstart" = some (ss0 - wsz) →
      (∀ fld, fld ≠ "strstart" → readField? prog.tags mS (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      MemcpyPost mS os [.ptr winBid (Int64.ofNat 0), .ptr winBid (Int64.ofNat wsz),
        .int .u64 (BitVec.ofNat 64 (ss0 - wsz))] (.ptr winBid (Int64.ofNat 0)) mC os →
      DsMtStep prog.tags stBid mtN mC m1 →
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "insert" = some ins0 →
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some (ss0 - wsz) →
      DsInsClamp prog.tags stBid ins0 (ss0 - wsz) m1 mB →
      Kc.normal (SymState.mk r [] mB os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os) [dsSlSs, dsSlCpy, dsSlMt, dsSlIns] := by
  rw [vcStmtListGen_cons_mk]
  refine ds_bcSs_stmt h userExt hsr hss hws hle hsbS htcz htcs (fun mS hmS hssS hfS htcS => ?_)
  dsimp only
  have hN : ∀ fld, fld ≠ "strstart" → readNatField? prog.tags mS (.ptr stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hfS fld hf]
  have hwbS : mS.blocks winBid = some wblk := (hmS.2.1 _ (fun e => hSW e.symm)).trans hwb
  rw [vcStmtListGen_cons_mk]
  refine ds_slide_cpy_stmt h userExt hsr hregmc ((hfS _ (by decide)).trans hwin) ((hN _ (by decide)).trans hws) hssS
    hwbS hperm (by omega) hle2 hbytes (fun mC hpost => ?_)
  dsimp only
  have hpost' := hpost
  obtain ⟨bd, bs_, od, os_, nn, hargs_mc, _, _, _, hother, _⟩ := hpost'
  injection hargs_mc with e0 _; injection e0 with e_bd _
  subst e_bd
  have hS : mC.blocks stBid = mS.blocks stBid := hother _ hSW
  have hZ : mC.blocks sb = m.blocks sb := (hother _ hsbW).trans (hmS.2.1 _ hsbS)
  have hNC : ∀ fld, fld ≠ "strstart" → readNatField? prog.tags mC (.ptr stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" fld := fun fld hf =>
    (readNatField?_congr_block _ hS).trans (hN fld hf)
  have htcC : TypedCell prog.tags mC (.ptr stBid 0) (.structTy "internal_state") := ds_typedCell_congr hS htcS
  have hstC : HeapRwBlock mC stBid 5968 8 := ds_heapRw_eq hS (ds_heapRw_mm hmS hst)
  rw [vcStmtListGen_cons_mk]
  refine ds_mt_stmt h userExt hsr ((hNC _ (by decide)).trans hmt) hstC htcC (fun m1 hmt1 => ?_)
  dsimp only
  have hmm1 : MemMutRange mC m1 stBid 5928 5932 := by
    rcases hmt1 with ⟨_, hmm, _⟩ | ⟨_, rfl⟩
    · exact hmm
    · exact MemMutRange.refl _ _ _ _
  obtain ⟨sblkC, hsbC, _, _, hszC, _⟩ := hstC
  have hrf1 : ∀ fld off, internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩ →
      off + 4 ≤ 5968 → (off + 4 ≤ 5928 ∨ 5932 ≤ off) →
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
        readNatField? prog.tags mC (.ptr stBid 0) "internal_state" fld := fun fld off hf ho hd => by
    unfold readNatField?
    rw [ds_rf_mm32 h hf hmm1 hsbC (by omega) (by omega)]
  have hins1 := (hrf1 "insert" 5932 rfl (by decide) (by decide)).trans ((hNC _ (by decide)).trans hins)
  have hss1 := (hrf1 "strstart" 172 rfl (by decide) (by decide)).trans ((readNatField?_congr_block _ hS).trans hssS)
  rw [vcStmtListGen_singleton_mk]
  refine ds_insClamp_stmt h userExt hsr hins1 hss1 hsbS
    (ds_typedCell_congr ((hmm1.2.1 sb hsbS).trans hZ) htcz) (ds_typedCell_mm hmm1 htcC) (fun mB hcl => ?_)
  exact hk mS mC m1 mB hmS hssS hfS hpost hmt1 hins1 hss1 hcl

end Zlib.Proof
