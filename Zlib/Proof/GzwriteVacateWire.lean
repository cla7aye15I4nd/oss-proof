import Zlib.Proof.GzwriteVacateMove

/-! # `gz_vacate`: all VC segments assembled (`Zlib.Proof.GzwriteVacateWire`)

The whole `gz_vacate` VC is discharged here.  What remains is `GzVacatePostHyp`: the purely semantic
obligation that, after `gz_comp` returns (any `FrozenGzCompPost` outcome), the memory facts
`GzVacateMid` hold and the two final memories (`next_in` store only, or `memmove` into `in` plus the
`next_in` store) satisfy `FrozenGzVacatePost`.  `gzVacateSpecOfPost` builds the `gz_vacate` field of
`FrozenGzwriteSpecs` from it and the frozen `gz_comp` field. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Semantic post obligation of `gz_vacate` (after the `gz_comp` call). -/
def GzVacatePostHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness), GzVacatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    ∀ sz ib o availIn,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) →
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)) →
      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn →
      sz < o + availIn → o + availIn ≤ 2 * sz →
      ∀ rv m1 os1, FrozenGzCompPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0] rv m1 os1 →
      ∃ a q blk, GzVacateMid prog m1 gw.gzBid ib sz a q blk ∧
        (a = 0 → ∀ m2, MemMutRange m1 m2 gw.gzBid 136 144 →
          readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
          FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 0) m2 os1) ∧
        (a ≠ 0 → ∀ m2 m3 blk1, m1.nextBlock ≤ m2.nextBlock → (∀ x, x ≠ ib → m2.blocks x = m1.blocks x) →
          m2.blocks ib = some blk1 →
          BlockWrittenAt blk blk1 0 ((List.range a).map fun i => blk.bytes ((Int64.ofNat q).toInt.toNat + i)) →
          MemMutRange m2 m3 gw.gzBid 136 144 →
          readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib 0) →
          ∀ r : BitVec 32, (r = 1 ∧ sz < a) ∨ (r = 0 ∧ ¬ sz < a) →
          FrozenGzVacatePost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m3 os1)

theorem gzVacate_after_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (P : GzVacatePostHyp prog gEnv m0 os0) :
    GzVacateAfterHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzVacateSpecs h userExt C) := by
  intro m os gw hp sz ib o availIn hsz hin hni hav hgt hle rv m1 os1 hpo
  obtain ⟨a, q, blk, hmid, F0, F1⟩ := P m os gw hp sz ib o availIn hsz hin hni hav hgt hle rv m1 os1 hpo
  refine gzVacate_tail h hmid F0 (fun ha0 => ?_)
  exact gzVacate_move h (memmoveSpec h.prog_fns_memmove fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
    rfl rfl rfl rfl rfl rfl rfl hmid ha0 (F1 ha0)

/-- `gz_vacate` as the `gz_vacate` field of `FrozenGzwriteSpecs`, from the frozen `gz_comp` field and
the semantic post obligation `GzVacatePostHyp`. -/
noncomputable def gzVacateSpecOfPost {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (FrozenGzCompPost prog gEnv m0 os0))
    (P : GzVacatePostHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (FrozenGzVacatePost prog gEnv m0 os0) :=
  gzVacateSpecOfMain h userExt C (gzVacate_main_of_after h userExt C (gzVacate_after_of_post h userExt C P))

end Zlib.Proof
