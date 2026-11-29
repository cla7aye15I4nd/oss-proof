import Zlib.Proof.GzreadStepTrans

/-! # `gz_look`: witness-coherent postcondition and its transfer through a prefix
(`Zlib.Proof.GzreadLookCoh`)

`FrozenGzLookPost` quantifies the pre/post `GzWitness` existentially and independently of the
precondition's witness, so a post proved from a later program point cannot be composed with the
prefix effect (the witnesses cannot be identified). `FrozenGzLookPostCoh` fixes the pre-witness. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The value part of `GzLookPost` for fixed witnesses. -/
def GzLookPostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (r : BitVec 32) (gw' : GzWitness) (m' : Mem) (os' : OSState) : Prop :=
  (r.toInt = 0 ∨ r.toInt = -1) ∧
    (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw') ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      r.toInt = -1 → readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0) ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      r.toInt = 0 →
      readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some 0 →
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0 ∧
      (((∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
       ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb)) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw' ∧
    (r.toInt = 0 →
      ∃ sz how',
        readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some sz ∧ sz ≥ 8 ∧
        readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some how' ∧
        (how' = 0 ∨ how' = 1 ∨ how' = 2) ∧
        (how' = 2 →
          ∃ iw', gw'.stream? = some (.inl iw') ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "mode" = some 16180 ∧
            readNatField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "bits" = some 0 ∧
            ∀ rb, os.readBudget = some rb →
              ∃ rb', os'.readBudget = some rb' ∧
                (rb' < rb ∨
                  (rb' = rb ∧
                    ∀ availIn0 availIn',
                      readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                      readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                      availIn' ≤ availIn0))))

/-- Witness-coherent `gz_look` post: for the precondition's witness. -/
def FrozenGzLookPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ r gw', ret = .int .i32 r ∧ GzLookPostW prog gEnv m0 os0 m os gw r gw' m' os'

theorem frozenGzLookPost_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzLookPre prog gEnv m0 os0 m os args) (h : FrozenGzLookPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzLookPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, hargs, hstep, _⟩ := hp
  obtain ⟨r, gw', hret, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h gw hargs hstep
  exact ⟨⟨gw, r, gw', hargs, hret, a1, a2, a3, a4, a5, a6, a7, a8, a9.1, a10⟩, gw, gw', hargs, a9⟩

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
  os1.readBudget = os.readBudget

theorem gzLookPostW_prefix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os1 os2 : OSState} {gw gw1 gw2 : GzWitness} {r : BitVec 32}
    (hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true)
    (P : GzLookPrefix prog gEnv m0 os0 m os gw m1 os1 gw1)
    (W : GzLookPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2) :
    GzLookPostW prog gEnv m0 os0 m os gw r gw2 m2 os2 := by
  obtain ⟨S1, I1, p1, s1, h1, a1, b1⟩ := P
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := W
  refine ⟨w1, fun hi => w2 (I1 hi), w3.trans p1, w4.trans s1, fun _ hr => ?_, fun _ hr hh => ?_,
    fun rb hb => w7 rb (b1.trans hb), fun hb => w8 (b1 ▸ hb), frozenGzReadStepPost_trans hown S1 w9, fun hr => ?_⟩
  · rcases w1 with h | h
    · rw [h] at hr; exact absurd hr (by decide)
    · exact w5 h1 h
  · obtain ⟨x, y⟩ := w6 h1 hr hh
    exact ⟨x, y.imp id (fun hb rb hrb => hb rb (b1.trans hrb))⟩
  · obtain ⟨sz, how', c1, c2, c3, c4, c5⟩ := w10 hr
    refine ⟨sz, how', c1, c2, c3, c4, fun h2 => ?_⟩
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
