import Zlib.Proof.Gzread.Look.VC.VC2

/-! # `gz_look`, `size != 0`: the `if (state->direct == -1 || state->junk == 0)` test (`Zlib.Proof.GzreadLookVC5`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `then` branch of `if (state->direct == -1 || state->junk == 0)`. -/
def gzLookDJBlock : AnnStmt :=
  match gzLookBodyList.drop 2 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzLook_main_dj {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (HT : ∀ J : SymState → Prop, (∃ d j, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "direct" = some d ∧
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ (d = -1 ∨ j = 0)) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLoadKBlk k 1 with normal := J }
        { regs := [("strm", .ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gw.gzBid 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookDJBlock)
    (HR : (∃ d j, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "direct" = some d ∧
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ d ≠ -1 ∧ j ≠ 0) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
        { regs := [("strm", .ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gw.gzBid 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookBodyList.drop 3)) :
    GzLookMainVC prog strict contracts gEnv k m os gw.gzBid := by
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, direct, _, _, _, _, _, _, _, _,
    f1, _, _, _, f5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _⟩
  have hm7 : mode = 7247 := by rw [hstep.2.2.1] at f1; cases f1; rfl
  obtain ⟨junk, _, _, _, hj, _⟩ := hmr hm7
  rw [← hargs] at hgz_blk hpath_f f5 hj
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hd1, hd2, hdrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f5
  obtain ⟨hj1, hj2, hjrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hj
  have hsat := ((gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) hdrv).withField
    (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) hjrv
  have hdi : (BitVec.ofInt 32 direct).toInt = direct := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hji : (BitVec.ofInt 32 junk).toInt = junk := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold GzLookMainVC
  dsimp only [gzLookBodyList, gzLookDJBlock, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    gzreadTU_fn_gz_look] at HT HR ⊢
  simp only [List.drop] at HT HR ⊢
  refine vcStmtListGen_split1 (fun s' => s' = { regs := [("strm", .ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt +
      ((136 : Nat) : Int))), gzLookStrmTy), ("state", .ptr gw.gzBid 0, gzLookStateTy)], stack := [], mem := m, os := os } ∧
      direct ≠ -1 ∧ junk ≠ 0) (fun _ => rfl) (fun _ => rfl) ?_ (fun s' ⟨hs', hd, hjn⟩ => by
        subst hs'; exact HR ⟨direct, junk, f5, hj, hd, hjn⟩)
  refine vcStmt_if_logOr_pure (P := decide (direct = -1)) (Q := decide (junk = 0))
    (by unfold vcExprR; gz_read h, hsat, "direct"
        refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcBinary_i32_eq ?_)
        rw [hdi, show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]; exact ⟨rfl, rfl⟩)
    (fun _ => by
      unfold vcExprR; gz_read h, hsat, "junk"; unfold vcExprR; refine vcBinary_i32_eq ?_
      rw [hji, show (BitVec.ofInt 32 0).toInt = 0 by decide]; exact ⟨rfl, rfl⟩)
    (fun hPQ => HT _ ⟨direct, junk, f5, hj, by
      rcases hPQ with h1 | h1
      · exact Or.inl (of_decide_eq_true h1)
      · exact Or.inr (of_decide_eq_true h1)⟩)
    (fun hP hQ => ⟨rfl, by simpa using hP, by simpa using hQ⟩)

end Zlib.Proof
