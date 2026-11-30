import Zlib.Proof.Gzread.StepTrans
import Zlib.Proof.Gzread.PostsCoh

/-! # `gz_look`: witness-coherent postcondition and its transfer through a prefix
(`Zlib.Proof.GzreadLookCoh`)

`FrozenGzLookPost` quantifies the pre/post `GzWitness` existentially and independently of the
precondition's witness, so a post proved from a later program point cannot be composed with the
prefix effect (the witnesses cannot be identified). `FrozenGzLookPostCoh` fixes the pre-witness. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Prefix of `gz_look` from the entry to a later program point that again satisfies the step
precondition (the successful `inflateInit2` path). -/
def GzLookPrefix (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) : Prop :=
  FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m1 os1 gw1 ∧
  (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m1 gw1) ∧
  readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
  readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
  readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 ∧
  readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
  os1.readBudget = os.readBudget ∧
  readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0

theorem gzLookPostW_prefix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os1 os2 : OSState} {gw gw1 gw2 : GzWitness} {r : BitVec 32}
    (hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true)
    (P : GzLookPrefix prog gEnv m0 os0 m os gw m1 os1 gw1)
    (W : GzLookPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2) :
    GzLookPostW prog gEnv m0 os0 m os gw r gw2 m2 os2 := by
  obtain ⟨S1, I1, p1, s1, h1, a1, b1, z0⟩ := P
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _⟩ := W
  refine ⟨w1, fun hi => w2 (I1 hi), w3.trans p1, w4.trans s1, fun _ hr => ?_, fun _ hr hh => ?_,
    fun rb hb => w7 rb (b1.trans hb), fun hb => w8 (b1 ▸ hb), frozenGzReadStepPost_trans hown S1 w9, fun hr => ?_, w11, Or.inr z0⟩
  · rcases w1 with h | h
    · rw [h] at hr; exact absurd hr (by decide)
    · exact w5 h1 h
  · obtain ⟨x, y⟩ := w6 h1 hr hh
    exact ⟨x, y.imp id (fun hb rb hrb => hb rb (b1.trans hrb))⟩
  · obtain ⟨sz, how', c1, c2, c3, c4, c5, c6⟩ := w10 hr
    refine ⟨sz, how', c1, c2, c3, c4, fun h2 => ?_, c6⟩
    obtain ⟨iw', d1, d2, d3, d4⟩ := c5 h2
    refine ⟨iw', d1, d2, d3, fun rb hrb => ?_⟩
    obtain ⟨rb', e1, e2⟩ := d4 rb (b1.trans hrb)
    refine ⟨rb', e1, e2.imp id (fun ⟨f1, f2⟩ => ⟨f1, fun x0 x' hx0 hx' => ?_⟩)⟩
    have := f2 0 x' a1 hx'
    omega

/-- Transfer of the coherent post from the end of the prefix to the entry witness. -/
theorem frozenGzLookPostCoh_prefix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os os1 : OSState} {gw gw1 : GzWitness} {rv : Val} {m2 : Mem} {os2 : OSState}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (P : GzLookPrefix prog gEnv m0 os0 m os gw m1 os1 gw1) (hgz : gw1.gzBid = gw.gzBid)
    (hstep1 : GzReadStepPre prog gEnv m0 os0 m1 os1 gw1)
    (H : FrozenGzLookPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] rv m2 os2) :
    ∃ r gw', rv = .int .i32 r ∧ GzLookPostW prog gEnv m0 os0 m os gw r gw' m2 os2 := by
  obtain ⟨r, gw2, hrv, W⟩ := H gw1 (by rw [hgz]) hstep1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hstep.2.1.owned_heap b hb; rw [h1]; rfl
  exact ⟨r, gw2, hrv, gzLookPostW_prefix hown P W⟩

end Zlib.Proof
