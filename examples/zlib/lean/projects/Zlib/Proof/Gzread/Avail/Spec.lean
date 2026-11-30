import Zlib.Proof.Gzread.Load.Closed
import Zlib.Proof.Gzread.WitnessUnique

/-! # `gz_avail` frame obligations and packaging (`Zlib.Proof.GzreadAvailSpec`)

`gzAvailSpecOfVC` turns a `vcFnSafeSplit` proof of the `gz_avail` body (callee `gz_load` given by
any `FrozenCallSafeSpec`) into the `gz_avail` field of `FrozenGzreadSpecs`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_avail`. -/
noncomputable def gzAvailSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_load" => some L.spec
  | _ => none

theorem gzAvailPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzAvailPre prog gEnv m0 os0 m_clean os args) :
    GzAvailPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, sz, hargs, hstep, hsz, hpos, hhow⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  exact ⟨gw, sz, hargs, hslot.gzReadStepPreCore hstep, by rw [readNatField?_congr_block prog.tags hag]; exact hsz, hpos,
    fun how hh => hhow how (by rwa [readIntField?_congr_block prog.tags hag] at hh)⟩

theorem frozenGzAvailPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzAvailPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzAvailPost prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hin, hout, hstrm, hob, hf1, hf2, hf3, herr, hr0, hbud1, hbud2, hstep⟩,
    gwa, ra, gwa', hargsa, hrva, hfz⟩ := hpo
  refine ⟨⟨gw, r, gw', hargs, hrv, hr, hin, hout, hstrm, fun ob ho => (hblks ob).trans (hob ob ho),
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hf1 f hf,
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hf2 f hf,
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hf3 f hf,
    fun h => let ⟨e, he, hne⟩ := herr h; ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩,
    fun h0 a0 a' ha0 ha' => ?_, hbud1, hbud2, hstep.post_ext hle hblks⟩,
    gwa, ra, gwa', hargsa, hrva, hfz.post_ext hle hblks⟩
  rw [readNatField?_congr_block prog.tags (hblks _)] at ha'
  obtain ⟨c1, c2, c3, c4⟩ := hr0 h0 a0 a' ha0 ha'
  refine ⟨fun hz => let ⟨e, he, hne⟩ := c1 hz; ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩,
    fun hq => ⟨(c2 hq).1, fun hz => let ⟨e, he, hne⟩ := (c2 hq).2 hz;
      ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩⟩, c3, c4⟩

theorem frozenGzAvailPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzAvailPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzAvailPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hspp.1, fun x _ blk hbm hk => (hspp.2 x blk hbm hk).1 (fun h => h), fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩

theorem frozenGzAvailPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzAvailPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzAvailPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzAvailPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, _, hargs0, hstep0, _⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  have hA : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x := fun x hx => hslot.agree x hx
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hin, hout, hstrm, hob, hf1, hf2, hf3, herr, hr0, hbud1, hbud2, hstep⟩,
    gwa, ra, gwa', hargsa, hrva, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    rw [hargs0] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid', hgeq]; exact hgz_n
  have hgzw : gw.gzBid ∉ bs := by rw [hgeq]; exact hgz_n
  have hDg := hD _ hgz'
  have hAg := hA _ hgzw
  refine ⟨⟨gw, r, gw', hargs, hrv, hr, hin, hout, hstrm, fun ob ho => ?_,
    fun f hf => by rw [readField?_congr_block prog.tags hDg, hf1 f hf, readField?_congr_block prog.tags hAg],
    fun f hf => by rw [readField?_congr_block prog.tags hDg, hf2 f hf, readField?_congr_block prog.tags hAg],
    fun f hf => by rw [readField?_congr_block prog.tags hDg, hf3 f hf, readField?_congr_block prog.tags hAg],
    fun h => let ⟨e, he, hne⟩ := herr h; ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
    fun h0 a0 a' ha0 ha' => ?_, hbud1, hbud2, hstep.drop hslot hstk hlib0⟩,
    gwa, ra, gwa', hargsa, hrva, hfz.drop hslot hstk hlib0⟩
  · by_cases hobs : ob ∈ bs
    · rw [dropBlks_blocks_mem _ _ hobs, hslot.abs_clean ob hobs]
    · rw [hD ob hobs, hob ob ho, hA ob hobs]
  · rw [readNatField?_congr_block prog.tags hDg] at ha'
    rw [← readNatField?_congr_block prog.tags hAg] at ha0
    obtain ⟨c1, c2, c3, c4⟩ := hr0 h0 a0 a' ha0 ha'
    refine ⟨fun hz => let ⟨e, he, hne⟩ := c1 hz; ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
      fun hq => ?_, c3, c4⟩
    obtain ⟨hb1, hb2⟩ := c2 hq
    refine ⟨hb1, fun hz => ?_⟩
    obtain ⟨e, he, hne⟩ := hb2 (by rwa [readIntField?_congr_block prog.tags hAg])
    exact ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩

private theorem gz_avail_params_scalar : ∀ q ∈ gzreadTU_fn_gz_avail.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_avail, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl

/-- `gz_avail` as the `gz_avail` field of `FrozenGzreadSpecs`, from a `vcFnSafeSplit` proof of its
body under any annotation config. -/
noncomputable def gzAvailSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig (gzAvailSpecs L) gzreadTU_fn_gz_avail
      (annotateCStmt cfgS gzreadTU_fn_gz_avail.body) (annotateCStmt cfgT gzreadTU_fn_gz_avail.body)
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPost prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPost prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local (gzAvailSpecs L) gzreadTU_fn_gz_avail
    (annotateCStmt cfgS gzreadTU_fn_gz_avail.body) (annotateCStmt cfgT gzreadTU_fn_gz_avail.body) _ _
    h.prog_fns_gz_avail (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gz_avail_params_scalar (Or.inl rfl)
    frozenGzAvailPost_ext gzAvailPre_mono frozenGzAvailPost_stack
    (fun hslot hp hpo => frozenGzAvailPost_drop hslot (frozenGzAvailPost_stack hslot hp hpo).2.1 hp hpo) hvc

/-! ## The `gz_avail` post for a fixed witness pair (`GzrAvailPostW`) and the pre-tied pack -/

/-- The value and step part of `GzAvailPost` for the witnesses `gw` (pre) and `gw'` (post). -/
abbrev GzrAvailPostW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (gw : GzWitness) (r : BitVec 32) (gw' : GzWitness) (m' : Mem) (os' : OSState) : Prop :=
  (r.toInt = 0 ∨ r.toInt = -1) ∧
    gw'.in? = gw.in? ∧ gw'.out? = gw.out? ∧ gw'.stream? = gw.stream? ∧
    (∀ ob, gw.out? = some ob → m'.blocks ob = m.blocks ob) ∧
    (∀ fld, fld ∈ (["mode", "size", "want", "fd", "direct", "junk", "how", "start",
        "past", "level", "strategy", "reset", "skip", "in", "out", "path"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
    (∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld) ∧
    (∀ fld, fld ∈ (["next_out", "avail_out"] : List String) →
      readField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" fld =
        readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
    (r.toInt = -1 →
      ∃ err', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "err" = some err' ∧ err' ≠ 0) ∧
    (r.toInt = 0 →
      ∀ availIn0 availIn',
        readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
        readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
        (availIn' = 0 →
          ∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        (availIn' = availIn0 →
          os'.readBudget = os.readBudget ∧
          (readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some 0 →
            ∃ eof', readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0)) ∧
        (availIn0 < availIn' →
          ∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' < rb) ∧
        availIn0 ≤ availIn') ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
    GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

/-- Pre-tied pack: the `gz_avail` post for a witness that satisfies the step precondition at entry. -/
def GzrAvailAt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ gw r gw', args = [.ptr gw.gzBid 0] ∧ ret = .int .i32 r ∧ GzReadStepPre prog gEnv m0 os0 m os gw ∧
    GzrAvailPostW prog gEnv m0 os0 m os gw r gw' m' os' ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os' gw'

theorem gzrAvailW_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {gw gw' : GzWitness} {r : BitVec 32}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hw : GzrAvailPostW prog gEnv m0 os0 m os gw r gw' m1 os') : GzrAvailPostW prog gEnv m0 os0 m os gw r gw' m2 os' := by
  obtain ⟨hr, hin, hout, hstrm, hob, hf1, hf2, hf3, herr, hr0, hbud1, hbud2, hstep⟩ := hw
  refine ⟨hr, hin, hout, hstrm, fun ob ho => (hblks ob).trans (hob ob ho),
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hf1 f hf,
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hf2 f hf,
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hf3 f hf,
    fun h => let ⟨e, he, hne⟩ := herr h; ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩,
    fun h0 a0 a' ha0 ha' => ?_, hbud1, hbud2, hstep.post_ext hle hblks⟩
  rw [readNatField?_congr_block prog.tags (hblks _)] at ha'
  obtain ⟨c1, c2, c3, c4⟩ := hr0 h0 a0 a' ha0 ha'
  refine ⟨fun hz => let ⟨e, he, hne⟩ := c1 hz; ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩,
    fun hq => ⟨(c2 hq).1, fun hz => let ⟨e, he, hne⟩ := (c2 hq).2 hz;
      ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩⟩, c3, c4⟩

theorem gzrAvailAt_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzrAvailAt prog gEnv m0 os0 m os args rv m1 os') : GzrAvailAt prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨gw, r, gw', hargs, hrv, hst, hw, F⟩ := hpo
  exact ⟨gw, r, gw', hargs, hrv, hst, gzrAvailW_ext hle hblks hw, F.post_ext hle hblks⟩

theorem gzrAvailAt_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzAvailPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzrAvailAt prog gEnv m0 os0 m os args rv m_after os') :
    GzrAvailAt prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gw0, _, hargs0, hstep0, _⟩ := hp
  have hlib0 := hstep0.1
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  have hA : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x := fun x hx => hslot.agree x hx
  obtain ⟨gw, r, gw', hargs, hrv, hst, ⟨hr, hin, hout, hstrm, hob, hf1, hf2, hf3, herr, hr0, hbud1, hbud2, hstep⟩, hfz⟩ := hpo
  have hgeq : gw.gzBid = gw0.gzBid := by
    have ha := hargs
    rw [hargs0] at ha; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
  have hgw : gw = gw0 := by
    have hm := hslot.gzReadStepPreCore hstep0
    exact (GzStateInvBase.gzr_witness_unique hm.2.1 hst.2.1 hgeq.symm hm.2.2.1).symm
  subst hgw
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  have hgz' : gw'.gzBid ∉ bs := by rw [hbid']; exact hgz_n
  have hDg := hD _ hgz'
  have hAg := hA _ hgz_n
  refine ⟨gw, r, gw', hargs, hrv, hstep0, ⟨hr, hin, hout, hstrm, fun ob ho => ?_,
    fun f hf => by rw [readField?_congr_block prog.tags hDg, hf1 f hf, readField?_congr_block prog.tags hAg],
    fun f hf => by rw [readField?_congr_block prog.tags hDg, hf2 f hf, readField?_congr_block prog.tags hAg],
    fun f hf => by rw [readField?_congr_block prog.tags hDg, hf3 f hf, readField?_congr_block prog.tags hAg],
    fun h => let ⟨e, he, hne⟩ := herr h; ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
    fun h0 a0 a' ha0 ha' => ?_, hbud1, hbud2, hstep.drop hslot hstk hlib0⟩, hfz.drop hslot hstk hlib0⟩
  · by_cases hobs : ob ∈ bs
    · rw [dropBlks_blocks_mem _ _ hobs, hslot.abs_clean ob hobs]
    · rw [hD ob hobs, hob ob ho, hA ob hobs]
  · rw [readNatField?_congr_block prog.tags hDg] at ha'
    rw [← readNatField?_congr_block prog.tags hAg] at ha0
    obtain ⟨c1, c2, c3, c4⟩ := hr0 h0 a0 a' ha0 ha'
    refine ⟨fun hz => let ⟨e, he, hne⟩ := c1 hz; ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩,
      fun hq => ?_, c3, c4⟩
    obtain ⟨hb1, hb2⟩ := c2 hq
    refine ⟨hb1, fun hz => ?_⟩
    obtain ⟨e, he, hne⟩ := hb2 (by rwa [readIntField?_congr_block prog.tags hAg])
    exact ⟨e, by rw [readIntField?_congr_block prog.tags hDg]; exact he, hne⟩

/-- The frozen post from the pre-tied pack. -/
theorem gzrAvailAt_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (h : GzrAvailAt prog gEnv m0 os0 m os args rv m' os') : FrozenGzAvailPost prog gEnv m0 os0 m os args rv m' os' := by
  obtain ⟨gw, r, gw', hargs, hrv, _, hw, F⟩ := h
  exact ⟨⟨gw, r, gw', hargs, hrv, hw⟩, gw, r, gw', hargs, hrv, F⟩

/-! ## `FrozenGzAvailPostE`: the frozen post with the "no progress ⇒ `eof` set" clause -/

/-- An unchanged `avail_in` after `gz_avail` returned `0` means `eof` is now set. -/
def GzAvailPostEof (prog : Prog) (m : Mem) (_os : OSState) (args : List Val) (ret : Val) (m' : Mem) (_os' : OSState) :
    Prop :=
  ∀ (gz : BlockId) (r : BitVec 32) (a0 : Nat), args = [.ptr gz 0] → ret = .int .i32 r → r.toInt = 0 →
    readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a0 →
    readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a0 →
    ∃ eof', readIntField? prog.tags m' (.ptr gz 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0

def FrozenGzAvailPostE (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzAvailPost prog gEnv m0 os0 m os args ret m' os' ∧ GzAvailPostEof prog m os args ret m' os' ∧
    GzrAvailAt prog gEnv m0 os0 m os args ret m' os'

theorem gzAvailPostEof_ext {prog : Prog} {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hp : GzAvailPostEof prog m os args rv m1 os') :
    GzAvailPostEof prog m os args rv m2 os' := by
  intro gz r a0 ha hr hr0 h0 h1
  rw [readNatField?_congr_block prog.tags (hblks _)] at h1
  obtain ⟨e, he, hne⟩ := hp gz r a0 ha hr hr0 h0 h1
  exact ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩

theorem gzAvailPostEof_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzAvailPre prog gEnv m0 os0 m_clean os args)
    (hpo : GzAvailPostEof prog m os args rv m_after os') :
    GzAvailPostEof prog m_clean os args rv (dropBlks m_after bs) os' := by
  intro gz r a0 ha hr hr0 h0 h1
  obtain ⟨gw0, _, hargs0, hstep0, _⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep0.2.1.2.1
  rw [hargs0] at ha; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; subst ha
  have hgz_n : gw0.gzBid ∉ bs := hslot.not_mem_of_some hgb
  rw [readNatField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_n)] at h1
  rw [← readNatField?_congr_block prog.tags (hslot.agree _ hgz_n)] at h0
  obtain ⟨e, he, hne⟩ := hpo _ r a0 hargs0 hr hr0 h0 h1
  exact ⟨e, by rw [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_n)]; exact he, hne⟩

theorem frozenGzAvailPostE_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzAvailPostE prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzAvailPostE prog gEnv m0 os0 m os args rv m2 os' :=
  ⟨frozenGzAvailPost_ext hle hblks hpo.1, gzAvailPostEof_ext hblks hpo.2.1, gzrAvailAt_ext hle hblks hpo.2.2⟩

noncomputable def gzAvailSpecOfVCE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0)) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig (gzAvailSpecs L) gzreadTU_fn_gz_avail
      (annotateCStmt cfgS gzreadTU_fn_gz_avail.body) (annotateCStmt cfgT gzreadTU_fn_gz_avail.body)
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local (gzAvailSpecs L) gzreadTU_fn_gz_avail
    (annotateCStmt cfgS gzreadTU_fn_gz_avail.body) (annotateCStmt cfgT gzreadTU_fn_gz_avail.body) _ _
    h.prog_fns_gz_avail (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gz_avail_params_scalar (Or.inl rfl)
    (fun hle hblks hpo => ⟨frozenGzAvailPost_ext hle hblks hpo.1, gzAvailPostEof_ext hblks hpo.2.1,
      gzrAvailAt_ext hle hblks hpo.2.2⟩)
    gzAvailPre_mono (fun hslot hp hpo => frozenGzAvailPost_stack hslot hp hpo.1)
    (fun hslot hp hpo => ⟨frozenGzAvailPost_drop hslot (frozenGzAvailPost_stack hslot hp hpo.1).2.1 hp hpo.1,
      gzAvailPostEof_drop hslot hp hpo.2.1, gzrAvailAt_drop hslot (frozenGzAvailPost_stack hslot hp hpo.1).2.1 hp hpo.2.2⟩) hvc

/-- The `E` spec implies the frozen-typed one. -/
noncomputable def gzAvailSpecOfE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPost prog gEnv m0 os0) :=
  S.weakenPost (fun _ _ _ _ _ _ h => h.1) (fun hslot hp hpo => frozenGzAvailPost_stack hslot hp hpo)
    (fun hslot hp hpo => frozenGzAvailPost_drop hslot (frozenGzAvailPost_stack hslot hp hpo).2.1 hp hpo)

end Zlib.Proof
