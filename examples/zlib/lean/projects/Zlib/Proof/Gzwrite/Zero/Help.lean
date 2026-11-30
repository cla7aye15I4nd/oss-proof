import Zlib.Proof.Gzwrite.Zero.AfterComp

/-! # Helpers for the `gz_zero` assembly (`Zlib.Proof.GzwriteZeroHelp`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

/-- The `in`-buffer clause of the write invariant with `checkWriteIn = true`. -/
theorem gzw_inClause_of_inv {tP cX : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (hinv : GzStateInvBase tP cX true tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ ib blk nI a, gw.in? = some ib ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) ∧
      m.blocks ib = some blk ∧ 2 * sz ≤ blk.size ∧
      readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nI ∧
      readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a ∧
      ((a = 0 ∧ (nI = .null ∨ ∃ o ≤ 2 * sz, nI = .ptr ib (Int64.ofNat o))) ∨
       (∃ o : Nat, nI = .ptr ib (Int64.ofNat o) ∧ o + a ≤ 2 * sz ∧
         ∀ j < a, ∃ u : UInt8, blk.bytes (o + j) = .byte u)) := by
  rcases hinv with ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, _, _, hwrite⟩
  rw [hmode] at f1; cases f1
  rw [hsz] at f3; cases f3
  obtain ⟨_, _, inBid, inBlk, hinw, hin_m, _, _, hin_sz, _, hin_f, hcI, _⟩ := hwrite ⟨hpos, rfl⟩
  obtain ⟨nI, a, hni, hav, hcl⟩ := hcI rfl
  exact ⟨inBid, inBlk, nI, a, hinw, hin_f, hin_m, hin_sz, hni, hav, hcl⟩

theorem gzw_strm_structAt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {tP cX cI : Bool} {m : Mem} {gw : GzWitness} (hinv : GzStateInvBase tP cX cI prog.tags gEnv m gw) :
    StructAt prog.tags m gw.gzBid 136 zStreamSchema true FieldVals.empty := by
  obtain ⟨_, _, _, hpath⟩ := hinv.2.2.1
  have hS := gzState_to_structAt_empty h hinv.2.1 hpath
  have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
  have := gzState_strm_member hS (zStreamLayoutOK_of_init h); rw [h136] at this; exact this

/-- Upgrade of a relaxed step post from the `in`-buffer clause at the post-state. -/
theorem gzw_frozen_upgrade_clause {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m' : Mem} {os' : OSState} {gw' : GzWitness} {sz : Nat} {ib : BlockId}
    (P : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw')
    (hsz : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hcl : ∀ blk, m'.blocks ib = some blk →
      ∃ nextIn availIn,
          readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "next_in" = some nextIn ∧
          readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn ∧
          ((availIn = 0 ∧ (nextIn = .null ∨ ∃ o ≤ 2 * sz, nextIn = .ptr ib (Int64.ofNat o))) ∨
           (∃ o : Nat, nextIn = .ptr ib (Int64.ofNat o) ∧ o + availIn ≤ 2 * sz ∧
             ∀ j < availIn, ∃ u : UInt8, blk.bytes (o + j) = .byte u))) :
    FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gw m' os' gw' := by
  obtain ⟨⟨L, e, rb, g, pa, inv, mo, fr, nw, sv, st, FR, SP, NHL, ms⟩, rest⟩ := P
  have inv0 := inv
  obtain ⟨_, hgz, _, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, _⟩ := inv0
  have inv' : GzStateInvBase true true true prog.tags gEnv m' gw' :=
    gzwInv_transfer inv mo hsz hpos hin (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun s p hs hp => ⟨s, p, hs, hp, rfl, by rw [f10] at hs; cases hs; exact b6, Int.le_refl _⟩)
      (fun _ _ _ _ => rfl) hgz (fun _ _ _ _ => rfl)
      (fun blk1 h => ⟨blk1, h, BlockMetaEq.refl _, fun _ => hcl blk1 h⟩)
  exact ⟨⟨L, e, rb, g, pa, inv', mo, fr, nw, sv, st, FR, SP, NHL, ms⟩, rest⟩

/-- Memory-level facts of a coherent `gz_comp(state, Z_NO_FLUSH)` post. -/
theorem gzw_compPostC_facts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 : Mem} {os1 : OSState} {gz : BlockId} {r : BitVec 32} {m2 : Mem} {os2 : OSState} {sz : Nat}
    (hpo : GzCompPostC prog gEnv m0 os0 m1 os1 [.ptr gz 0, .int .i32 0] (.int .i32 r) m2 os2)
    (hsz : readNatField? prog.tags m1 (.ptr gz 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    (r.toInt = 0 ∨ r.toInt = -1) ∧
    (∀ fld, fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) →
      readField? prog.tags m2 (.ptr gz 0) "gz_state" fld = readField? prog.tags m1 (.ptr gz 0) "gz_state" fld) ∧
    readIntField? prog.tags m2 (.ptr gz 0) "gzFile_s" "pos" = readIntField? prog.tags m1 (.ptr gz 0) "gzFile_s" "pos" ∧
    (r.toInt = -1 → ∃ err', readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    readField? prog.tags m2 (.ptr gz 0) "gz_state" "in" = readField? prog.tags m1 (.ptr gz 0) "gz_state" "in" := by
  obtain ⟨⟨⟨⟨gwX, flush, r', gwX', hargs, hrv, hr, hpos', hfl, herr, _, _, hP⟩, _⟩, hinW⟩, _⟩ := hpo
  simp only [List.cons.injEq, Val.ptr.injEq, and_true, Val.int.injEq, true_and] at hargs
  obtain ⟨hgX, _⟩ := hargs
  have hr' : r' = r := by cases hrv; rfl
  subst hr' hgX
  have hg' := hP.2.2.2.1
  rw [hg'] at hpos' hfl herr
  exact ⟨hr, hfl, hpos', herr, hinW gwX.gzBid sz rfl hsz hpos⟩

end Zlib.Proof
