import Zlib.Proof.Gzread.Look.VC.VC4

/-! # `gz_look`, raw-copy head: `state->x.next = state->out; memcpy(state->x.next, strm->next_in, strm->avail_in);`
(`Zlib.Proof.GzreadLookVC21`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_memcpy_look {m : Mem} (ob ib : BlockId) (io : Int64) (w : BitVec 32) (t1 t2 t3 : CTy) :
    Sem.coerceCallArgs m [.ptr .void, .ptr (.const_ .void), .int .u64] false
      [(.ptr ob 0, t1), (.ptr ib io, t2), (.int .u32 w, t3)] =
      some [.ptr ob 0, .ptr ib io, .int .u64 (BitVec.setWidth IntKind.u64.bits w)] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

theorem gzLook_copyHead {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cm : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz ob : BlockId} {vals fvals : FieldVals}
    (hcm : contracts "memcpy" = some cm) (hsymm : cm.sym = "memcpy") (hretm : cm.retTy = .ptr .void)
    (hptm : cm.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hvam : cm.variadic = false)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvo : vals "out" = some (.ptr ob 0))
    (hfs : StructAt prog.tags m gz 0 gzFileSchema true fvals)
    (H : ∀ m1, StructAt prog.tags m1 gz 0 gzFileSchema true (fvals.set "next" (.ptr ob 0)) →
      MemMutRange m m1 gz 8 16 →
      ∃ (ib : BlockId) (io : Int64) (a : Nat),
        readField? prog.tags m1 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
          "next_in" = some (.ptr ib io) ∧
        readField? prog.tags m1 (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
          "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
        cm.pre m1 os [.ptr ob 0, .ptr ib io, .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a))] ∧
        ∀ rv m2 os2, cm.post m1 os [.ptr ob 0, .ptr ib io,
            .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 a))] rv m2 os2 →
          vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
            { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m2, os := os2 } (gzLookBodyList.drop 8)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 6) := by
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at H ⊢
  simp only [List.drop] at H ⊢
  -- state->x.next = state->out
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) rfl ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
    (by decide) (fun _ hp => by cases hp) hvo ?_
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m, os := os }) hfs
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  rw [vcCast_ptr]
  dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨by simp [ValScalarTyped, CTy.unqual], fun m1 _ hfs1 hmm => ?_⟩
  obtain ⟨ib, io, a, hni, hav, hpre, Hk⟩ := H m1 hfs1 hmm
  try dsimp only
  -- memcpy(state->x.next, strm->next_in, strm->avail_in)
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
  simp only [CTy.unqual]; rw [hcm]
  refine ⟨hsymm, hretm.symm, by rw [hptm], hvam.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hfs1
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) (by decide) (fun _ hp => by cases hp)
    (FieldVals.set_self _ _ _) ?_
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "next_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .ptr ib io)
    (zStreamLayoutOK_of_init h) rfl (hrf := hni) (hk := ?_)
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hptm, hvam]; erw [coerceCallArgs_memcpy_look]
  dsimp only
  refine ⟨hpre, fun rv m2 os2 hpo => ?_⟩
  try dsimp only
  exact Hk rv m2 os2 hpo

end Zlib.Proof
