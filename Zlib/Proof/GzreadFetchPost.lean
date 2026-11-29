import Zlib.Proof.GzreadFetchCoh
import Zlib.Proof.GzreadWitnessUnique

/-! # `gz_fetch`: the coherent post at a return from the loop invariant (`Zlib.Proof.GzreadFetchPost`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The tight position bound from an explicit bound on `pos + have`. -/
theorem gzr_inv_tight_of_bound {cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    {x : Int} {hv : Nat} (h1 : GzStateInvBase false cX cI tags gEnv m gw)
    (hp : readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x)
    (hh : readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv) (hb : x + (hv : Int) ≤ 2 ^ 63 - 1) :
    GzStateInvBase true cX cI tags gEnv m gw := by
  rcases h1 with ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, r1, r2, r3, r4, r5⟩
  rw [hp] at f13; cases f13
  rw [hh] at f12; cases f12
  exact ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, _, _, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, hh, hp,
    b1, b2, b3, b4, b5, b6, b7, b8, by simp only [ite_true]; exact hb, b10, r1, r2, r3, r4, r5⟩

/-- `gz_fetch` returning `r` at a state satisfying the loop invariant. -/
theorem gzr_fetchPostCoh_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {r : BitVec 32}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrFetchInv prog gEnv m0 os0 m os gw m1 os1 gw1) (hr : r.toInt = 0 ∨ r.toInt = -1)
    (hinvT : ∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m1 gw1)
    (hhave : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 → r.toInt = 0 →
      readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 →
      ((∃ eof', readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      ∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' < rb) :
    FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m1 os1 := by
  obtain ⟨_, F1, p1, s1, b1, b2⟩ := I
  refine ⟨⟨gw, r, gw1, rfl, rfl, hr, p1, s1, hinvT, hhave, b1, b2, F1.1⟩, fun gwX hargs hX => ⟨gw1, ?_⟩⟩
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have e := GzStateInvBase.gzr_witness_unique hstep.2.1 hX.2.1 hargs hstep.2.2.1
  subst e
  exact F1

/-- `return -1` at the entry of `gz_fetch` (sticky error). -/
theorem gzr_fetchPostCoh_entryErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hhv : readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0) :
    FrozenGzFetchPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 (-1))) m os :=
  gzr_fetchPostCoh_of_inv hstep (gzr_fetchInv_init hstep) (Or.inr (by decide))
    (fun x hx hlt => gzr_inv_tight_of_bound hstep.2.1 hx hhv (by omega))
    (fun _ h0 => absurd h0 (by decide))

end Zlib.Proof.Gzread
