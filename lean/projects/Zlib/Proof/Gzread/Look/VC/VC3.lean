import Zlib.Proof.Gzread.Look.VC.VC2

/-! # `gz_look`, `size == 0`: entering the allocation block (`Zlib.Proof.GzreadLookVC3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The allocation block (`then` branch of `if (state->size == 0)`). -/
def gzLookInitBlock : AnnStmt :=
  match gzLookBodyList.drop 1 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

/-- `size == 0`: the `if` test is discharged; what remains is the allocation block (ending in any
state satisfying `J`) and the rest of the body from such a state. -/
theorem gzLook_size0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {m : Mem} {os : OSState} {gw : GzWitness}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (J : SymState → Prop)
    (HIB : vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) { gzLoadKBlk k 1 with normal := J }
      { regs := [("strm", .ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gw.gzBid 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookInitBlock)
    (HM : ∀ s', J s' → vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1) s'
      (gzLookBodyList.drop 2)) :
    GzLookRestVC prog strict contracts gEnv k m os gw.gzBid := by
  obtain ⟨gw', hargs, hstep, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  rcases hstep.2.1 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩
  rw [← hargs] at hgz_blk hpath_f
  have hok_g := gzStateLayoutOK_of_init h
  have hsz_rv := (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl hs0).2
  have hsat := (gzState_to_structAt_empty h hgz_blk hpath_f).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsz_rv
  unfold GzLookRestVC
  dsimp only [gzLookBodyList, gzLookInitBlock, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    gzreadTU_fn_gz_look] at HIB HM ⊢
  simp only [List.drop] at HIB HM ⊢
  refine vcStmtListGen_split1 J (fun _ => rfl) (fun _ => rfl) ?_ HM
  unfold vcStmtGen; unfold vcExprR; gz_read h, hsat, "size"; rw [vcExprR_lit_mk]
  exact vcBinary_u32_lit0_eq (sz := 0) rfl rfl (fun _ => HIB) (fun h0 => absurd rfl h0)

end Zlib.Proof
