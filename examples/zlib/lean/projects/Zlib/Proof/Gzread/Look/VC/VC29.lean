import Zlib.Proof.Gzread.Look.VC.VC13

/-! # `gz_look`, setup segment: the `inflateInit2(&state->strm, 15 + 16)` call (`Zlib.Proof.GzreadLookVC29`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_inflateInit2 {m : Mem} (gz vb : BlockId) (off : Int64) (w1 w2 : BitVec 32)
    (t1 t2 t3 t4 : CTy) :
    Sem.coerceCallArgs m (Zlib.Inflate.inflateTU_fn_inflateInit2_.params.map (·.ty)) false
      [(.ptr gz off, t1), (.int .i32 w1, t2), (.ptr vb 0, t3), (.int .i32 w2, t4)] =
      some [.ptr gz off, .int .i32 w1, .ptr vb 0, .int .i32 w2] := by
  simp [Zlib.Inflate.inflateTU_fn_inflateInit2_, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?,
    CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  exact ⟨congrArg _ (BitVec.ofInt_toInt (x := w1)), congrArg _ (BitVec.ofInt_toInt (x := w2))⟩

abbrev gzLookVerStr : String := "1.4.0.1-motley"

/-- The failure block of `if (inflateInit2(...) != Z_OK) {...}`. -/
def gzLookInitFail : AnnStmt :=
  match gzLookSetupList.drop 6 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzLook_inflateInit2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (hc : contracts "inflateInit2_" = some c) (hsym : c.sym = "inflateInit2_") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = Zlib.Inflate.inflateTU_fn_inflateInit2_.params.map (·.ty)) (hva : c.variadic = false)
    (H : ∀ (hsz : gzLookVerStr.utf8ByteSize + 1 < ptrDiffLimit) (vb : BlockId) (hle : m.nextBlock ≤ vb) (base : UInt64),
      c.pre (allocAt m vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))),
          .int .i32 (BitVec.ofInt IntKind.i32.bits 15 + BitVec.ofInt IntKind.i32.bits 16), .ptr vb 0,
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat IntKind.u64.bits
            (sizeofTy prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")))).toNat : Int))] ∧
      ∀ rv m' os', c.post (allocAt m vb hle (gzLookVerStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookVerStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gz (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int))),
          .int .i32 (BitVec.ofInt IntKind.i32.bits 15 + BitVec.ofInt IntKind.i32.bits 16), .ptr vb 0,
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((BitVec.ofNat IntKind.u64.bits
            (sizeofTy prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")))).toNat : Int))] rv m' os' →
        ∃ r : BitVec 32, rv = .int .i32 r ∧
          (r.toInt ≠ 0 → vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
            { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' } gzLookInitFail) ∧
          (r.toInt = 0 → K.normal
            { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
                ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m', os := os' })) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookSetupList.drop 6) := by
  dsimp only [gzLookSetupList, gzLookInitBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look]
  simp only [List.drop]
  rw [vcStmtListGen_singleton_mk]
  change vcStmtGen _ _ _ _ _ _ _ _ (AnnStmt.ifStmt _ gzLookInitFail none)
  generalize gzLookInitFail = FB at H ⊢
  rw [vcStmtGen_ifStmt_none_mk]
  unfold vcExprR; unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateInit2_ ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  vc_unfold_to_loop
  try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, vcVarCont_some]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
  dsimp only
  vc_unfold_to_loop
  refine ⟨⟨by decide, by decide⟩, by decide, fun vb hle base => ?_⟩
  dsimp only
  vc_unfold_to_loop
  rw [hpt, hva]; erw [coerceCallArgs_inflateInit2]
  dsimp only
  obtain ⟨hpre, hpost⟩ := H (by decide) vb hle base
  refine ⟨hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨r, rfl, HT, HE⟩ := hpost rv m' os' hpo
  rw [hret]
  refine vcBinary_i32_ne (a' := r) (ha := ⟨rfl⟩) (b' := 0) (hb := ⟨rfl⟩) ?_
  by_cases hr : r.toInt = 0
  · have : decide (r.toInt ≠ (0 : BitVec 32).toInt) = false := by simp [hr]
    rw [this]
    exact vcBranch_int_eq_zero rfl (HE hr)
  · have : decide (r.toInt ≠ (0 : BitVec 32).toInt) = true := by simp [hr]
    rw [this]
    exact vcBranch_int_ne_zero (by decide) (HT hr)

end Zlib.Proof
