import Zlib.Proof.Gzwrite.Init.Coh

/-! # The coherent `gz_zero` post (`Zlib.Proof.GzwriteZeroCoh`)

`GzwZeroPostC` (same body as the upper layer's `GzwriteWr.GzZeroPostC`): the frozen post, plus for every
pre-state witness a frozen step to the post-state, and `avail_in = 0` on success. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwZeroPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzZeroPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gw : GzWitness, args = [.ptr gw.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw' ∧
      (ret = .int .i32 0 → readNatField? prog.tags m' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0)

/-- `GzwZeroPostC` plus (under the switch `Q`) "a call at a rest point ends at a rest point". -/
def GzwZeroPostCQ (Q : Prop) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzwZeroPostC prog gEnv m0 os0 m os args ret m' os' ∧
  (Q → ∀ gz, args = [.ptr gz 0] → GzWriteRest prog.tags m gz → GzWriteRest prog.tags m' gz)

theorem gzw_val_m1_ne_0 : (Val.int .i32 (BitVec.ofInt 32 (-1))) ≠ .int .i32 0 :=
  fun h => Val.noConfusion h (fun _ hb => (by decide : BitVec.ofInt 32 (-1) ≠ (0 : BitVec 32)) (eq_of_heq hb))

/-- Build the coherent post from a frozen step out of a pre-state witness (by witness uniqueness). -/
theorem gzw_zeroPostC_mk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gwE : GzWitness} {gz : BlockId} {rv : Val} {m' : Mem} {os' : OSState} {gw1 : GzWitness}
    (hgE : gwE.gzBid = gz) (hP : GzWriteStepPre prog gEnv m0 os0 m os gwE)
    (P : FrozenGzZeroPost prog gEnv m0 os0 m os [.ptr gz 0] rv m' os')
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gwE m' os' gw1)
    (hav : rv = .int .i32 0 → readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some 0) :
    GzwZeroPostC prog gEnv m0 os0 m os [.ptr gz 0] rv m' os' := by
  refine ⟨P, fun gwX ha hX => ⟨gw1, ?_⟩⟩
  have hg : gwX.gzBid = gwE.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; rw [hgE]; exact ha.symm
  have e : gwX = gwE := gzw_gw_unique0 hX.2.1 hP.2.1 hg hX.2.2.1
  subst e
  exact ⟨F.1.2.2.2.1, F, fun h => by rw [hgE]; exact hav h⟩

/-- A failing `gz_init` (coherent post) gives the coherent `gz_zero` post. -/
theorem gzw_zeroPostC_of_initFail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz : BlockId} {m1 : Mem} {os1 : OSState}
    (P : FrozenGzZeroPost prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1)
    (hpo : FrozenGzInitPostC0 prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1) :
    GzwZeroPostC prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m1 os1 :=
  ⟨P, fun gwX ha hX => let ⟨gw', F⟩ := hpo.2 gwX ha hX;
    ⟨gw', F.1.2.2.2.1, F, fun h => absurd h gzw_val_m1_ne_0⟩⟩

end Zlib.Proof
