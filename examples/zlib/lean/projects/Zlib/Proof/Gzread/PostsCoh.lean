import Zlib.Proof.Gzread.Avail.Spec

/-! # Coherent (pre-tied) postconditions of the `gz_read` layer (`Zlib.Proof.GzreadPostsCoh`)

All on one pattern: `∀ gw, args = … → <step precondition at gw> → ∃ r gw', ret = … ∧ <value clauses and
step post for the same gw, gw'>`, each with its weakening to the frozen post. `gzclose_r` is already of
this form (`GzCloseRPost` / `FrozenGzCloseRPost` quantify over the precondition's view).

Appended clauses (2026-11-30): `GzLookPostW` ends with the failure clause (`r = -1`, `size = 0` →
`err ∉ {Z_OK, Z_BUF_ERROR}`) and the size clause (`size' = size ∨ size = 0`); `GzrFetchPostW` ends with
the same size clause (`size` is written only on `gz_look`'s first-call allocation path). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-! ## `gz_load` -/

/-- `gz_load`: the step post and effect for the precondition's witness (from the pre-tied `GzLoadPostCoh`). -/
def GzrLoadPostCohA (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw bufPtr len hb hoff, args = [.ptr gw.gzBid 0, bufPtr, .int .u32 len, .ptr hb hoff] →
    GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', FrozenGzReadStepPost prog gEnv m0 os0 m os gw
        (fun b => (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock bufPtr = some b)) m' os' gw' ∧
      gw'.in? = gw.in? ∧ gw'.out? = gw.out? ∧ gw'.stream? = gw.stream? ∧
      (∀ ob, gw.out? = some ob → (len.toNat = 0 ∨ PtrBlock bufPtr ≠ some ob) → m'.blocks ob = m.blocks ob)

theorem gzr_loadCohA_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {m' : Mem} {os' : OSState}
    (h : GzLoadPostCoh prog gEnv m0 os0 m os args m' os') : GzrLoadPostCohA prog gEnv m0 os0 m os args m' os' := by
  intro gwX bp ln hb hoff hX hsX
  obtain ⟨gw, gw', bp', ln', hb', hoff', hargs, hst, P, h1, h2, h3, h4⟩ := h
  rw [hargs] at hX
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hX
  obtain ⟨hg, rfl, ⟨_, rfl⟩, rfl, rfl⟩ := hX
  have e := GzStateInvBase.gzr_witness_unique hst.2.1 hsX.2.1 hg hst.2.2.1
  subst e
  exact ⟨gw', P, h1, h2, h3, h4⟩

/-! ## `gz_avail` -/

def FrozenGzAvailPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzAvailPostEof prog m os args ret m' os' ∧
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ r gw', ret = .int .i32 r ∧ GzrAvailPostW prog gEnv m0 os0 m os gw r gw' m' os' ∧
      FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

theorem gzr_availCoh_of_at {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hE : GzAvailPostEof prog m os args ret m' os') (h : GzrAvailAt prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzAvailPostCoh prog gEnv m0 os0 m os args ret m' os' := by
  refine ⟨hE, fun gwX hX hsX => ?_⟩
  obtain ⟨gw, r, gw', hargs, hrv, hst, hw, F⟩ := h
  rw [hargs] at hX
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hX
  have e := GzStateInvBase.gzr_witness_unique hst.2.1 hsX.2.1 hX hst.2.2.1
  subst e
  exact ⟨r, gw', hrv, hw, F⟩

theorem gzr_availCoh_of_E {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : FrozenGzAvailPostE prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzAvailPostCoh prog gEnv m0 os0 m os args ret m' os' :=
  gzr_availCoh_of_at h.2.1 h.2.2

theorem gzr_availFrozen_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzAvailPre prog gEnv m0 os0 m os args) (h : FrozenGzAvailPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzAvailPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, _, hargs, hstep, _⟩ := hp
  obtain ⟨r, gw', hrv, hw, F⟩ := h.2 gw hargs hstep
  exact ⟨⟨gw, r, gw', hargs, hrv, hw⟩, gw, r, gw', hargs, hrv, F⟩

/-! ## `gz_look` -/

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
                      availIn' ≤ availIn0))) ∧
        (how' = 1 → readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0)) ∧
    (r.toInt = -1 → readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" = some 0 →
      ∃ e, readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some e ∧ e ≠ 0 ∧ e ≠ -5) ∧
    (readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" =
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∨
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)

/-- `readNatField?` along an equality of the underlying field reads. -/
theorem gzr_natField_eq {tags : TypeEnv} {m m' : Mem} {p p' : Val} {st fld : String}
    (h : readField? tags m' p' st fld = readField? tags m p st fld) :
    readNatField? tags m' p' st fld = readNatField? tags m p st fld := by
  unfold readNatField?; rw [h]

/-- `gz_error(state, Z_MEM_ERROR, msg)` leaves `err == Z_MEM_ERROR`. -/
theorem gzr_err_m4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {gz : BlockId} {msgArg rv : Val} {m' : Mem} {os' : OSState}
    (hpo : GzErrorCorePost prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), msgArg] rv m' os') :
    readIntField? prog.tags m' (.ptr gz 0) "gz_state" "err" = some (-4) := by
  obtain ⟨_, _, sP, eV, mA, gzB, pB, mb?, mb'?, hargs, hst, _, _, _, _, _, _, ⟨e', he', h1, h2, _⟩⟩ := hpo
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, he, rfl⟩ := hargs
  injection he with _ he; subst he
  have hm4 : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
  cases hmb : mb'? with
  | some mb => exact absurd ((h1 (by simp [hmb])).1.trans hm4) (h1 (by simp [hmb])).2
  | none =>
    rcases h2 hmb with e | e
    · rw [hm4] at e; subst e; exact he'
    · subst e; exact he'

/-- The failure clause of `GzLookPostW` under a state-block congruence. -/
theorem gzr_lookFail_congr {tags : TypeEnv} {m1 m2 : Mem} {gz : BlockId} {r : BitVec 32}
    (hg : m2.blocks gz = m1.blocks gz)
    (h : r.toInt = -1 → readNatField? tags m1 (.ptr gz 0) "gz_state" "size" = some 0 →
      ∃ e, readIntField? tags m1 (.ptr gz 0) "gz_state" "err" = some e ∧ e ≠ 0 ∧ e ≠ -5) :
    r.toInt = -1 → readNatField? tags m2 (.ptr gz 0) "gz_state" "size" = some 0 →
      ∃ e, readIntField? tags m2 (.ptr gz 0) "gz_state" "err" = some e ∧ e ≠ 0 ∧ e ≠ -5 := by
  intro hr hs
  rw [readNatField?_congr_block tags hg] at hs
  obtain ⟨e, he, h1, h2⟩ := h hr hs
  exact ⟨e, by rw [readIntField?_congr_block tags hg]; exact he, h1, h2⟩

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
  obtain ⟨r, gw', hret, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h gw hargs hstep
  exact ⟨⟨gw, r, gw', hargs, hret, a1, a2, a3, a4, a5, a6, a7, a8, a9.1,
    fun h0 => let ⟨sz, hw, x1, x2, x3, x4, x5, _⟩ := a10 h0; ⟨sz, hw, x1, x2, x3, x4, x5⟩⟩, gw, gw', hargs, a9⟩


/-- Pre-tied `gz_look` pack (the post proved by the `gz_look` VC). -/
def GzrLookAt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ GzReadStepPre prog gEnv m0 os0 m os gw ∧
    GzLookPostW prog gEnv m0 os0 m os gw r gw' m' os'

theorem gzr_lookCoh_of_at {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzrLookAt prog gEnv m0 os0 m os args ret m' os') : FrozenGzLookPostCoh prog gEnv m0 os0 m os args ret m' os' := by
  intro gwX hX hsX
  obtain ⟨gw, r, gw', hargs, hrv, hst, hw⟩ := h
  rw [hargs] at hX
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hX
  have e := GzStateInvBase.gzr_witness_unique hst.2.1 hsX.2.1 hX hst.2.2.1
  subst e
  exact ⟨r, gw', hrv, hw⟩

theorem gzr_lookFrozen_of_at {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzrLookAt prog gEnv m0 os0 m os args ret m' os') : FrozenGzLookPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, r, gw', hargs, hrv, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h
  exact ⟨⟨gw, r, gw', hargs, hrv, a1, a2, a3, a4, a5, a6, a7, a8, a9.1,
    fun h0 => let ⟨sz, hw, x1, x2, x3, x4, x5, _⟩ := a10 h0; ⟨sz, hw, x1, x2, x3, x4, x5⟩⟩, gw, gw', hargs, a9⟩

/-! ## `gz_skip_have`, `gz_skip`, `gz_read` -/

def FrozenGzSkipHavePostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ret = .void ∧ os' = os ∧
    (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw) ∧
    (∀ xHave skip,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some skip →
      xHave > 0 → skip > 0 →
      ∃ skip', readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "skip" = some skip' ∧ skip' < skip) ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw

theorem gzr_skipHaveFrozen_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzSkipHavePre prog gEnv m0 os0 m os args) (h : FrozenGzSkipHavePostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzSkipHavePost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, hargs, hstep⟩ := hp
  obtain ⟨h1, h2, h3, h4, F⟩ := h gw hargs hstep
  exact ⟨⟨h1, h2, gw, hargs, h3, h4, F.1⟩, gw, hargs, F⟩

def FrozenGzSkipPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ r gw', ret = .int .i32 r ∧ (r.toInt = 0 ∨ r.toInt = -1) ∧
      (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw') ∧
      (r.toInt = 0 → readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" = some 0) ∧
      (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
      (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
      FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

theorem gzr_skipFrozen_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzSkipPre prog gEnv m0 os0 m os args) (h : FrozenGzSkipPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzSkipPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, hargs, hstep, _⟩ := hp
  obtain ⟨r, gw', hrv, h1, h2, h3, h4, h5, F⟩ := h gw hargs hstep
  exact ⟨⟨gw, r, gw', hargs, hrv, h1, h2, h3, h4, h5, F.1⟩, gw, gw', hargs, F⟩

def FrozenGzReadPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw bufPtr len, args = [.ptr gw.gzBid 0, bufPtr, .int .u64 len] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ r gw', ret = .int .u64 r ∧ r.toNat ≤ len.toNat ∧
      (GzStateInv prog.tags gEnv m gw → GzStateInv prog.tags gEnv m' gw') ∧
      (r.toNat = 0 ∨ Readable m' bufPtr r.toNat) ∧
      (∀ bb boff, bufPtr = .ptr bb boff → PreservesOutsideRange m m' bb boff len.toNat) ∧
      (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
      (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
      FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun b => len.toNat > 0 ∧ PtrBlock bufPtr = some b) m' os' gw'

theorem gzr_readFrozen_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzReadPre prog gEnv m0 os0 m os args) (h : FrozenGzReadPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzReadPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, bufPtr, len, hargs, hstep, _⟩ := hp
  obtain ⟨r, gw', hrv, h1, h2, h3, h4, h5, h6, F⟩ := h gw bufPtr len hargs hstep
  exact ⟨⟨gw, bufPtr, len, r, gw', hargs, hrv, h1, h2, h3, h4, h5, h6, F.1⟩, gw, bufPtr, len, gw', hargs, F⟩

end Zlib.Proof

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-! ## `gz_decomp`, `gz_fetch` -/

/-- Value and step part of `GzDecompPost` for the witnesses `gw`, `gw'`. -/
def GzrDecompPostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (gw : GzWitness) (r : BitVec 32) (gw' : GzWitness) (m' : Mem) (os' : OSState) : Prop :=
  ∃ nextOut availOut xHave' availOut', (r.toInt = 0 ∨ r.toInt = -1) ∧
    readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some xHave' ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_out" = some availOut' ∧
    availOut' ≤ availOut ∧ xHave' = availOut - availOut' ∧
    readField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "next" = some nextOut ∧
    (xHave' = 0 ∨ Readable m' nextOut xHave') ∧
    (∀ ob ooff, nextOut = .ptr ob ooff → PreservesOutsideRange m m' ob ooff availOut) ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    gw'.out? = gw.out? ∧ gw'.in? = gw.in? ∧
    readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∧
    (r.toInt = 0 → xHave' = 0 →
      ((∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      (readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some 0 ∧
        ∀ rb, os.readBudget = some rb →
          ∃ rb', os'.readBudget = some rb' ∧
            (rb' < rb ∨
              (rb' = rb ∧
                ∀ availIn0 availIn',
                  readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                  readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                  availIn' ≤ availIn0 ∧
                  ((∃ iw, gw.stream? = some (.inl iw) ∧
                      readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
                      readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some 0) →
                    availIn' < availIn0))))) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPostCore false prog gEnv m0 os0 m os gw (fun b => PtrBlock nextOut = some b) m' os' gw'

/-- Coherent `gz_decomp` post. -/
def FrozenGzDecompPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ r gw' nextOut, ret = .int .i32 r ∧ GzrDecompPostW prog gEnv m0 os0 m os gw r gw' m' os' ∧
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
      FrozenGzReadStepPostCore false prog gEnv m0 os0 m os gw (fun b => PtrBlock nextOut = some b) m' os' gw'

theorem frozenGzDecompPost_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzDecompPre prog gEnv m0 os0 m os args) (h : FrozenGzDecompPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzDecompPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, _, _, _, hargs, hstep, _⟩ := hp
  obtain ⟨r, gw', nextOut, hrv, ⟨no, ao, xh, ao', W⟩, hno, F⟩ := h gw hargs hstep
  exact ⟨⟨gw, r, gw', no, ao, xh, ao', hargs, hrv, W⟩, gw, gw', nextOut, hargs, hno, F⟩

/-- Value and step part of `GzFetchPost` for the witnesses `gw`, `gw'`. -/
def GzrFetchPostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (gw : GzWitness) (r : BitVec 32) (gw' : GzWitness) (m' : Mem) (os' : OSState) : Prop :=
  (r.toInt = 0 ∨ r.toInt = -1) ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
    readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
    (∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m' gw') ∧
    (readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      r.toInt = 0 →
      readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" = some 0 →
      ((∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb) ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw' ∧
    (readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" =
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∨
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)

/-- Coherent `gz_fetch` post. -/
def FrozenGzFetchPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∀ gw, args = [.ptr gw.gzBid 0] → GzReadStepPre prog gEnv m0 os0 m os gw →
    ∃ r gw', ret = .int .i32 r ∧ GzrFetchPostW prog gEnv m0 os0 m os gw r gw' m' os' ∧
      FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

theorem frozenGzFetchPost_of_coh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hp : GzFetchPre prog gEnv m0 os0 m os args) (h : FrozenGzFetchPostCoh prog gEnv m0 os0 m os args ret m' os') :
    FrozenGzFetchPost prog gEnv m0 os0 m os args ret m' os' := by
  obtain ⟨gw, hargs, hstep, _⟩ := hp
  obtain ⟨r, gw', hrv, ⟨w1, w2, w3, w4, w5, w6, w7, w8, _⟩, F⟩ := h gw hargs hstep
  exact ⟨⟨gw, r, gw', hargs, hrv, w1, w2, w3, w4, w5, w6, w7, w8⟩, gw, gw', hargs, F⟩

end Zlib.Proof.Gzread
