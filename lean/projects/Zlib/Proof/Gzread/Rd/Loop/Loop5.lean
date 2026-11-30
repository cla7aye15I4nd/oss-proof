import Zlib.Proof.Gzread.Rd.Loop.Loop4
import Zlib.Proof.Gzread.Look.VC.VC22
import Zlib.Proof.Gzread.Look.VC.VC19

/-! # `gz_read` loop: `n = gz_room(state, n);` (`Zlib.Proof.GzreadRdLoop5`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_slotOK_congr {m m' : Mem} {bid : BlockId} (h : ∀ b, m'.blocks b = m.blocks b) (hs : GzrdSlotOK m bid) :
    GzrdSlotOK m' bid := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := hs
  exact ⟨blk, (h bid).trans hb, h1, h2, h3, h4⟩

/-- `n = gz_room(state, n);` with `n = v0 ≥ 1`. -/
theorem gzrd_read_s3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost}
    {gw : GzWitness} {buf : Val} {len : BitVec 64} {got err : Val} {bid : BlockId} {m1 : Mem} {os1 : OSState}
    {v0 : BitVec 32} {s4 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "gz_room" = some c) (hsym : c.sym = "gz_room") (hret : c.retTy = .int .u32)
    (hpt : c.paramTys = gzreadTU_fn_gz_room.params.map (·.ty)) (hva : c.variadic = false)
    (HC : GzRoomPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .u32 v0] →
      c.pre m1 os1 [.ptr gw.gzBid 0, .int .u32 v0] ∧ ∀ rv m2 os2, c.post m1 os1 [.ptr gw.gzBid 0, .int .u32 v0] rv m2 os2 →
        GzRoomPostS prog m1 os1 [.ptr gw.gzBid 0, .int .u32 v0] rv m2 os2)
    (hst : GzReadStepPre prog gEnv m0 os0 m1 os1 gw) (hv0 : v0.toNat ≥ 1)
    (hs : GzrdSlotOK m1 bid) (hr : Sem.readVal prog.tags m1 bid 0 (.int .u32) = some (.int .u32 v0))
    (H : ∀ (m' : Mem) (r : BitVec 32), GzrdSlotOK m' bid →
      Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 r) → r.toNat ≤ v0.toNat →
      (∀ xPos, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos → xPos + (r.toNat : Int) ≤ 2 ^ 63 - 1) →
      (r.toNat < v0.toNat → ∀ xPos, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
        0 < xPos ∧ xPos + (r.toNat : Int) = 2 ^ 63 - 1) →
      MemMutRange m1 m' bid 0 4 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
        { regs := gzrdReadRegs gw.gzBid buf len got err, stack := [("n", bid, .int .u32)], mem := m', os := os1 }
        (s4 :: rest)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gw.gzBid buf len got err, stack := [("n", bid, .int .u32)], mem := m1, os := os1 }
      (gzrdS3 :: s4 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine gzrd_nWrite rfl ?_
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_room ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk]
  refine gzrd_nRead rfl (let ⟨blk, hb, _⟩ := hs; ⟨blk, hb⟩) hr ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_gz_room]
  dsimp only
  have hpre : GzRoomPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .u32 v0] := ⟨gw, v0, rfl, hst, hv0⟩
  refine ⟨(HC hpre).1, fun rv m2 os2 hpo => ?_⟩
  obtain ⟨⟨⟨hnb, hbl⟩, hos, ⟨mx, r, htl, hrv, hle⟩, hpos⟩, hposS⟩ := (HC hpre).2 rv m2 os2 hpo
  simp only [List.tail_cons] at htl
  cases htl
  subst hrv hos
  have hs2 := gzrd_slotOK_congr hbl hs
  rw [hret]
  refine gzrd_nFinish hs2 (fun m3 hw3 => ?_)
  obtain ⟨hs3, hr3, -, -⟩ := gzrd_slot_after_write (prog := prog) hs2 hw3
  refine H m3 r hs3 hr3 hle (fun xPos hx => hpos gw.gzBid r xPos rfl rfl ?_)
    (fun hlt xPos hx => hposS gw.gzBid _ r xPos rfl rfl
      (by rw [readIntField?_congr_block prog.tags (hbl gw.gzBid)]; exact hx) hlt)
    (gzL_memMut_trans (lo := 0) (hi := 4) (lo1 := 0) (hi1 := 4) ⟨hnb, fun x _ => hbl x, fun blk hb => ⟨blk, (hbl bid).trans hb, BlockMetaEq.refl blk,
    fun _ _ => rfl⟩⟩ (gzrd_mut_of_write hs2 hw3) (by decide) (by decide) (by decide) (by decide))
  rw [readIntField?_congr_block prog.tags (hbl gw.gzBid)]; exact hx

end Zlib.Proof.GzreadRd
