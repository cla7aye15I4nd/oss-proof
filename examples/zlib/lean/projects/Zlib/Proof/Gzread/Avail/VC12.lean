import Zlib.Proof.Gzread.Avail.VC11

/-! # `gz_avail`, `HB`: `strm->next_in = state->in;` and the block exit (`Zlib.Proof.GzreadAvailVC12`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzAvailNextInTy : CTy := (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_.ptr

theorem gzAvail_assign2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gz bid inBid : BlockId} {m4 : Mem}
    {osm : OSState} {g4 : Block} {vals : FieldVals}
    (hgz4 : m4.blocks gz = some g4) (hsat4 : StructAt prog.tags m4 gz 0 gzStateSchema true vals)
    (hvin : vals "in" = some (.ptr inBid 0))
    (Hw2 : ∃ m5, Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5)
    (Hfin : ∀ m5, Sem.writeVal m4 gz gzAvailOffN gzAvailNextInTy (.ptr inBid 0) = some m5 →
      FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 0)) (m5.freeStack [bid]) osm) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzAvailBlockK (gzAvailK0 prog gEnv m0 os0 m os gz bid))
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzAvailStrmTy),
            ("state", .ptr gz 0, gzAvailStateTy)], stack := [("got", bid, .int .u32)], mem := m4, os := osm }
        ((gzAvailInnerList strict).drop 3) := by
  dsimp only [gzAvailInnerList, gzAvailRefillBlock, gzAvailBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzAvailCfg, gzreadTU_fn_gz_avail]
  simp only [List.drop, List.contains, List.elem, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; unfold vcExprL; unfold vcExprR
  try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ↓reduceIte]
  try simp only [↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [gzAvail_fl_strm h (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)]
  dsimp only
  simp only [show isAggTy gzAvailNextInTy = false from rfl, Bool.false_eq_true, ↓reduceIte]
  gz_read h, hsat4, "in"
  dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨g4, hgz4⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzAvailNextInTy (Val.ptr inBid 0) = some (Val.ptr inBid 0) := rfl
  erw [hpc]
  dsimp only
  refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
  obtain ⟨m5, hw5⟩ := Hw2
  erw [hw5]
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  try simp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
  exact Hfin m5 hw5

end Zlib.Proof
