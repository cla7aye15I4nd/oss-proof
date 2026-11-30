import Zlib.Proof.Gzread.Look.VC.VC4

/-! # `gz_look`, raw copy: `state->x.have = gz_room(state, strm->avail_in);` (`Zlib.Proof.GzreadLookVC22`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_room {m : Mem} (gz : BlockId) (w : BitVec 32) (t1 t2 : CTy) :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_room.params.map (·.ty)) false [(.ptr gz 0, t1), (.int .u32 w, t2)] =
      some [.ptr gz 0, .int .u32 w] := by
  simp [gzreadTU_fn_gz_room, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]
  congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt w.isLt

theorem gzLook_setHave {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {a : Nat}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)))
    (hpre : c.pre m os [.ptr gz 0, .int .u32 (BitVec.ofNat 32 a)])
    (H : ∀ rv m1 os1, c.post m os [.ptr gz 0, .int .u32 (BitVec.ofNat 32 a)] rv m1 os1 →
      ∃ (r : BitVec 32) (fvals : FieldVals), rv = .int .u32 r ∧ StructAt prog.tags m1 gz 0 gzFileSchema true fvals ∧
        ∀ m2, StructAt prog.tags m2 gz 0 gzFileSchema true (fvals.set "have" (.int .u32 r)) →
          MemMutRange m1 m2 gz 0 4 →
          vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
            { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m2, os := os1 } (gzLookBodyList.drop 9)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 8) := by
  dsimp only [gzLookBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look] at H ⊢
  simp only [List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) rfl ?_
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_room ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [coerceCallArgs_gz_room]
  dsimp only
  refine ⟨hpre, fun rv m1 os1 hpo => ?_⟩
  obtain ⟨r, fvals, rfl, hfs, Hk⟩ := H rv m1 os1 hpo
  rw [hret]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m1, os := os1 }) hfs
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_u32 ⟨vst_int _, fun m2 _ hfs2 hmm => ?_⟩
  try dsimp only
  exact Hk m2 hfs2 hmm

end Zlib.Proof
