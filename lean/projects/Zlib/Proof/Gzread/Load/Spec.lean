import Zlib.Proof.Gzread.Load.Safe
import Zlib.Proof.Gzread.WitnessUnique

/-! # `gz_load` packaging (`Zlib.Proof.GzreadLoadSpec`)

Frame obligations of `FrozenCallSafeSpec.of_vcFnSafeSplit_local` for the frozen
`GzLoadPre` / `FrozenGzLoadPost`, and the packaging `gzLoadSpecOfVC`, which turns a `vcFnSafeSplit`
proof of the `gz_load` body (for any annotation config) into the `gz_load` field of
`FrozenGzreadSpecs`.

Note: `FrozenGzLoadPost`'s footprint existential quantifies its own witnesses `gw gw'`
(only `gzBid` is tied to the arguments), so the stack obligation cannot be derived from that
footprint (as `of_vcFnSafeSplit_osLocalEffect` would need). It is derived instead from the
`StackPostPreserved` part of `GzLoadPost`'s `GzReadStepPost`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

/-! ## 1. Block-congruence helpers -/

theorem Readable.congr_block {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (heq : m2.blocks b = m1.blocks b) (h : Readable m1 (.ptr b off) len) : Readable m2 (.ptr b off) len := by
  obtain ⟨b', off', blk, hp, hb, hin, hc⟩ := h
  cases hp
  exact ⟨b, off, blk, rfl, heq.trans hb, hin, hc⟩

theorem PreservesOutsideRange.congr_block {m1 m2 m1' m2' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h0 : m2.blocks b = m1.blocks b) (h1 : m2'.blocks b = m1'.blocks b)
    (h : PreservesOutsideRange m1 m1' b off len) : PreservesOutsideRange m2 m2' b off len := by
  obtain ⟨hm, hr⟩ := h
  refine ⟨fun blk hb => ?_, fun blk hb => ?_⟩
  · rw [h0] at hb; obtain ⟨blk', hb', hrest⟩ := hm blk hb; exact ⟨blk', h1.trans hb', hrest⟩
  · rw [h0] at hb; obtain ⟨blk', hb', hrest⟩ := hr blk hb; exact ⟨blk', h1.trans hb', hrest⟩

/-! ## 2. Facts extracted from `GzLoadPre` -/

/-- The blocks `gz_load` touches all exist before the call. -/
theorem GzLoadPre.blocks_some {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} (hp : GzLoadPre prog gEnv m0 os0 m os args) :
    ∃ (gz bb hb : BlockId) (boff hoff : Int64) (len : BitVec 32),
      args = [.ptr gz 0, .ptr bb boff, .int .u32 len, .ptr hb hoff] ∧
      (m.blocks gz).isSome = true ∧ (m.blocks bb).isSome = true ∧ (m.blocks hb).isSome = true := by
  obtain ⟨gw, bufPtr, len, havePtr, hb, hoff, hargs, hstep, hhp, hcell, _, _, _, _, _, _, _, _,
    ⟨bb, boff, bblk, hbp, hbb, _⟩, _⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  subst hhp hbp
  obtain ⟨hb', hoff', hblk, hc, hbm, _⟩ := hcell
  cases hc
  exact ⟨gw.gzBid, bb, hb, boff, hoff, len, hargs, by simp [hgb], by simp [hbb], by simp [hbm]⟩

theorem gzLoadPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzLoadPre prog gEnv m0 os0 m_clean os args) :
    GzLoadPre prog gEnv m0 os0 m os args := by
  obtain ⟨gw, bufPtr, len, havePtr, hb, hoff, hargs, hstep, hhp, hcell, h1, h2, h3, h4, h5, h6, h7, h8,
    hwr, hdisj, hgzc, hdisj2, hpos, heof, hsz⟩ := hp
  obtain ⟨gblk, hgb, _⟩ := hstep.2.1.2.1
  have hag := hslot.agree gw.gzBid (hslot.not_mem_of_some hgb)
  refine ⟨gw, bufPtr, len, havePtr, hb, hoff, hargs, hslot.gzReadStepPreCore hstep, hhp, ?_, h1, h2, h3, h4, h5,
    h6, h7, h8, ?_, hdisj, fun hh => ?_, hdisj2, fun hh x hx => hpos hh x (by rwa [readIntField?_congr_block prog.tags hag] at hx),
    fun e he hne => by rw [readNatField?_congr_block prog.tags hag]; exact heof e (by rwa [readIntField?_congr_block prog.tags hag] at he) hne,
    let ⟨sz, hs, hp⟩ := hsz; ⟨sz, by rw [readNatField?_congr_block prog.tags hag]; exact hs, hp⟩⟩
  · obtain ⟨b, off, blk, hpv, hbm, hrest⟩ := hcell
    exact ⟨b, off, blk, hpv, hslot.blocks_eq_of_some hbm, hrest⟩
  · obtain ⟨b, off, blk, hpv, hbm, hrest⟩ := hwr
    exact ⟨b, off, blk, hpv, hslot.blocks_eq_of_some hbm, hrest⟩
  · obtain ⟨sz, ob, hs, ho, hbo, hle, hnx⟩ := hgzc hh
    exact ⟨sz, ob, by rw [readNatField?_congr_block prog.tags hag]; exact hs, ho, hbo, hle,
      by rw [readField?_congr_block prog.tags hag]; exact hnx⟩

/-! ## 3. `FrozenGzLoadPost` frame obligations -/

theorem frozenGzLoadPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenGzLoadPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenGzLoadPost prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨⟨gw, bufPtr, len, havePtr, hb, hoff, r, have', gw', hargs, hhp, hrv, hr, hrd, hle', hrdbl, hpor,
    hin, hout, hstrm, hob, herr, heof, hbud1, hbud2, hfl, hsfl, hbud3, hstep⟩, hextra, gwa, gwa', bp, ln, hb2, ho2, mr, mb,
    hargs2, heff, hfoot⟩ := hpo
  refine ⟨⟨gw, bufPtr, len, havePtr, hb, hoff, r, have', gw', hargs, hhp, hrv, hr,
    by rw [readVal_congr_block_gz prog.tags (hblks hb)]; exact hrd, hle', ?_,
    fun bb boff hbp => PreservesOutsideRange.congr_block rfl (hblks bb) (hpor bb boff hbp),
    hin, hout, hstrm, fun ob ho hc => (hblks ob).trans (hob ob ho hc),
    fun h => let ⟨e, he, hne⟩ := herr h; ⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩,
    fun h1 h2 => let ⟨⟨e, he, hne⟩, hb'⟩ := heof h1 h2; ⟨⟨e, by rw [readIntField?_congr_block prog.tags (hblks _)]; exact he, hne⟩, hb'⟩,
    hbud1, hbud2, fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hfl f hf,
    fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact hsfl f hf, hbud3,
    hstep.post_ext hle hblks⟩, fun gb bp' ln' hb' ho' ha => ?_, gwa, gwa', bp, ln, hb2, ho2, mr, mb, hargs2,
    heff.post_ext hle hblks, hfoot⟩
  · rcases hrdbl with h0 | ⟨b, off, blk, hbp, hbm, hrest⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, off, blk, hbp, (hblks b).trans hbm, hrest⟩
  · obtain ⟨e1, e2, e3⟩ := hextra gb bp' ln' hb' ho' ha
    refine ⟨fun f hf => by rw [readField?_congr_block prog.tags (hblks _)]; exact e1 f hf,
      fun hne => by rw [readField?_congr_block prog.tags (hblks _)]; exact e2 hne, fun h0 e he hne => ?_⟩
    rw [readIntField?_congr_block prog.tags (hblks _)]
    exact e3 h0 e (by rwa [readIntField?_congr_block prog.tags (hblks _)] at he) hne

/-- Stack obligation, from the `StackPostPreserved` part of the step post. -/
theorem frozenGzLoadPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzLoadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzLoadPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨gz, bb, hb0, boff, hoff0, len0, hargs0, _, hbb, hhb⟩ := hp.blocks_some
  obtain ⟨⟨gw, bufPtr, len, havePtr, hb, hoff, _, _, _, hargs, hhp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hstep⟩, _⟩ := hpo
  have hspp := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hhp
  rw [hargs0] at hargs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨_, rfl, hlen, rfl, rfl⟩ := hargs
  have hbb_n : bb ∉ bs := hslot.not_mem_of_isSome hbb
  have hhb_n : hb0 ∉ bs := hslot.not_mem_of_isSome hhb
  refine ⟨hspp.1, fun x hx blk hbm hk => (hspp.2 x blk hbm hk).1 ?_, fun x blk hbm hk => (hspp.2 x blk hbm hk).2⟩
  rintro (⟨_, rfl⟩ | ⟨_, hpb⟩)
  · exact hhb_n hx
  · cases hpb; exact hbb_n hx

theorem frozenGzLoadPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzLoadPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzLoadPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzLoadPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hlib0 := (show GzLoadPre prog gEnv m0 os0 m_clean os args from hp).elim fun _ h => h.elim fun _ h => h.elim
    fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.2.1.1
  obtain ⟨gz, bb, hb0, boff, hoff0, len0, hargs0, hgz, hbb, hhb⟩ := hp.blocks_some
  have hgz_n : gz ∉ bs := hslot.not_mem_of_isSome hgz
  have hbb_n : bb ∉ bs := hslot.not_mem_of_isSome hbb
  have hhb_n : hb0 ∉ bs := hslot.not_mem_of_isSome hhb
  -- block identities for blocks that exist in `m_clean`
  have hD : ∀ x, x ∉ bs → (dropBlks m_after bs).blocks x = m_after.blocks x := fun x hx => dropBlks_blocks_not_mem _ _ hx
  have hA : ∀ x, x ∉ bs → m.blocks x = m_clean.blocks x := fun x hx => hslot.agree x hx
  obtain ⟨⟨gw, bufPtr, len, havePtr, hb, hoff, r, have', gw', hargs, hhp, hrv, hr, hrd, hle', hrdbl, hpor,
    hin, hout, hstrm, hob, herr, heof, hbud1, hbud2, hfl, hsfl, hbud3, hstep⟩, hextra, gwa, gwa', bp, ln, hb2, ho2, mr, mb,
    hargs2, heff, hfoot⟩ := hpo
  subst hhp
  have hargs' := hargs0.symm.trans hargs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs'
  obtain ⟨hgzeq, ⟨rfl, rfl⟩, hlen, rfl, rfl⟩ := hargs'
  subst hgzeq
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  refine ⟨⟨gw, .ptr bb boff, len, .ptr hb0 hoff0, hb0, hoff0, r, have', gw', hargs, rfl, hrv, hr,
    by rw [readVal_congr_block_gz prog.tags (hD hb0 hhb_n)]; exact hrd, hle', ?_,
    fun bb' boff' hbp => ?_, hin, hout, hstrm, fun ob ho hc => ?_,
    fun h => let ⟨e, he, hne⟩ := herr h; ⟨e, by rw [hbid', readIntField?_congr_block prog.tags (hD _ hgz_n)]; rw [hbid'] at he; exact he, hne⟩,
    fun h1 h2 => let ⟨⟨e, he, hne⟩, hb'⟩ := heof h1 h2; ⟨⟨e, by rw [hbid', readIntField?_congr_block prog.tags (hD _ hgz_n)]; rw [hbid'] at he; exact he, hne⟩, hb'⟩,
    hbud1, hbud2, fun f hf => ?_, fun f hf => ?_, hbud3, hstep.drop hslot hstk hlib0⟩, fun gb bp' ln' hb' ho' ha => ?_,
    gwa, gwa', bp, ln, hb2, ho2, mr, mb, hargs2, heff.post_drop_no_stack_freed hslot, hfoot⟩
  · rcases hrdbl with h0 | hrd'
    · exact Or.inl h0
    · exact Or.inr (Readable.congr_block (hD bb hbb_n) hrd')
  · cases hbp
    exact PreservesOutsideRange.congr_block (hA bb hbb_n).symm (hD bb hbb_n) (hpor bb boff rfl)
  · by_cases hobs : ob ∈ bs
    · rw [dropBlks_blocks_mem _ _ hobs, hslot.abs_clean ob hobs]
    · rw [hD ob hobs, hob ob ho hc, hA ob hobs]
  · have hq := hfl f hf; rw [hbid'] at hq ⊢
    rw [readField?_congr_block prog.tags (hD _ hgz_n), hq, readField?_congr_block prog.tags (hA _ hgz_n)]
  · have hq := hsfl f hf; rw [hbid'] at hq ⊢
    rw [readField?_congr_block prog.tags (hD _ hgz_n), hq, readField?_congr_block prog.tags (hA _ hgz_n)]
  · have ha' := hargs0.symm.trans ha
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha'
    obtain ⟨rfl, ⟨rfl, rfl⟩, -, rfl, rfl⟩ := ha'
    obtain ⟨e1, e2, e3⟩ := hextra _ _ _ _ _ ha
    refine ⟨fun f hf => by rw [readField?_congr_block prog.tags (hD _ hgz_n), e1 f hf,
        readField?_congr_block prog.tags (hA _ hgz_n)],
      fun hne => by rw [readField?_congr_block prog.tags (hD _ hgz_n), e2 hne,
        readField?_congr_block prog.tags (hA _ hgz_n)], fun h0 e he hne => ?_⟩
    rw [readIntField?_congr_block prog.tags (hD _ hgz_n)]
    exact e3 (by rwa [readIntField?_congr_block prog.tags (hA _ hgz_n)]) e
      (by rwa [readIntField?_congr_block prog.tags (hD _ hgz_n)] at he) hne

/-! ## 4. Packaging -/

private theorem gz_load_params_scalar : ∀ q ∈ gzreadTU_fn_gz_load.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by
    simp only [gzreadTU_fn_gz_load, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl

/-- `gz_load` as the `gz_load` field of `FrozenGzreadSpecs`, from a `vcFnSafeSplit` proof of its
body under any annotation config. -/
noncomputable def gzLoadSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig (gzLoadSpecs h userExt) gzreadTU_fn_gz_load
      (annotateCStmt cfgS gzreadTU_fn_gz_load.body) (annotateCStmt cfgT gzreadTU_fn_gz_load.body)
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPost prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPost prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local (gzLoadSpecs h userExt) gzreadTU_fn_gz_load
    (annotateCStmt cfgS gzreadTU_fn_gz_load.body) (annotateCStmt cfgT gzreadTU_fn_gz_load.body) _ _
    h.prog_fns_gz_load (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gz_load_params_scalar (Or.inl rfl)
    frozenGzLoadPost_ext gzLoadPre_mono frozenGzLoadPost_stack
    (fun hslot hp hpo => frozenGzLoadPost_drop hslot (frozenGzLoadPost_stack hslot hp hpo).2.1 hp hpo) hvc

/-! ## 4a. The coherent `gz_load` post `FrozenGzLoadPostCoh`

The frozen `FrozenGzLoadPost` states its `OSLocalEffect` for witnesses unrelated to the
`GzLoadPost` ones; `GzLoadPostCoh` is the single-witness form (step post and effect on one pair).
`FrozenGzLoadPostCoh` is the frozen post together with it, which is equivalent to the frozen post
with its third conjunct replaced by `GzLoadPostCoh` (`GzLoadPostCoh` implies that conjunct). -/

/-- `gz_load` post with the effect and the step post on the same witness pair. -/
def GzLoadPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (args : List Val) (m' : Mem) (os' : OSState) : Prop :=
  ∃ (gw gw' : GzWitness) (bufPtr : Val) (len : BitVec 32) (hb : BlockId) (hoff : Int64),
    args = [.ptr gw.gzBid 0, bufPtr, .int .u32 len, .ptr hb hoff] ∧
    GzReadStepPre prog gEnv m0 os0 m os gw ∧
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw
      (fun b => (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock bufPtr = some b)) m' os' gw' ∧
    gw'.in? = gw.in? ∧ gw'.out? = gw.out? ∧ gw'.stream? = gw.stream? ∧
    (∀ ob, gw.out? = some ob → (len.toNat = 0 ∨ PtrBlock bufPtr ≠ some ob) → m'.blocks ob = m.blocks ob)

def FrozenGzLoadPostCoh (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzLoadPost prog gEnv m0 os0 m os args ret m' os' ∧ GzLoadPostCoh prog gEnv m0 os0 m os args m' os'

theorem gzLoadPostCoh_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os' : OSState} {args : List Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hc : GzLoadPostCoh prog gEnv m0 os0 m os args m1 os') : GzLoadPostCoh prog gEnv m0 os0 m os args m2 os' := by
  obtain ⟨gw, gw', bp, len, hb, hoff, hargs, hst, P, hin, hout, hstr, hob⟩ := hc
  exact ⟨gw, gw', bp, len, hb, hoff, hargs, hst, P.post_ext hle hblks, hin, hout, hstr,
    fun ob ho hc => (hblks ob).trans (hob ob ho hc)⟩

theorem gzLoadPostCoh_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzLoadPre prog gEnv m0 os0 m_clean os args)
    (hc : GzLoadPostCoh prog gEnv m0 os0 m os args m_after os') :
    GzLoadPostCoh prog gEnv m0 os0 m_clean os args (dropBlks m_after bs) os' := by
  have hlib0 := (show GzLoadPre prog gEnv m0 os0 m_clean os args from hp).elim fun _ h => h.elim fun _ h => h.elim
    fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.2.1.1
  obtain ⟨gw, gw', bp, len, hb, hoff, hargs, hst, P, hin, hout, hstr, hob⟩ := hc
  have hst0 : GzReadStepPre prog gEnv m0 os0 m_clean os gw := by
    obtain ⟨gw0, _, _, _, _, _, hargs0, hstep0, _⟩ := hp
    have ha := hargs
    rw [hargs0] at ha
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    have hm := hslot.gzReadStepPreCore hstep0
    have e := GzStateInvBase.gzr_witness_unique hm.2.1 hst.2.1 ha.1 hm.2.2.1
    rw [← e]; exact hstep0
  refine ⟨gw, gw', bp, len, hb, hoff, hargs, hst0, P.drop hslot hstk hlib0, hin, hout, hstr, fun ob ho hcnd => ?_⟩
  by_cases hobs : ob ∈ bs
  · rw [dropBlks_blocks_mem _ _ hobs, hslot.abs_clean ob hobs]
  · rw [dropBlks_blocks_not_mem _ _ hobs, hob ob ho hcnd, hslot.agree ob hobs]

/-- Weakening the post of a frozen spec (the weaker post must keep the stack frame properties). -/
noncomputable def FrozenCallSafeSpec.weakenPost {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {P Q : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (S : FrozenCallSafeSpec prog cfg ext fn Pre P)
    (hw : ∀ m os args rv m' os', P m os args rv m' os' → Q m os args rv m' os')
    (hstack : ∀ {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean os args → Q m os args rv m' os' →
      m.nextBlock ≤ m'.nextBlock ∧
      (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
      (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
        ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack))
    (hdrop : ∀ {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId},
      StackSlotExt bs m_clean m → Pre m_clean os args → Q m os args rv m_after os' →
      Q m_clean os args rv (dropBlks m_after bs) os') :
    FrozenCallSafeSpec prog cfg ext fn Pre Q where
  spec := { S.spec with
    post := Q
    post_stack := fun _ h1 h2 h3 h4 h5 hpre hpo => hstack ⟨h1, h2, h3, h4, h5⟩ (S.pre_eq ▸ hpre) hpo
    post_drop := fun _ h1 h2 h3 h4 h5 hpre hpo => hdrop ⟨h1, h2, h3, h4, h5⟩ (S.pre_eq ▸ hpre) hpo
    sound_safe := fun hs hty hp hco hpre hk =>
      S.spec.sound_safe hs hty hp hco hpre (fun rv m' os' hpo => hk rv m' os' (hw _ _ _ _ _ _ (S.post_eq ▸ hpo)))
    sound_term := fun hb hs hty hp hco hpre hk =>
      S.spec.sound_term hb hs hty hp hco hpre (fun rv m' os' hpo => hk rv m' os' (hw _ _ _ _ _ _ (S.post_eq ▸ hpo))) }
  sym_eq := S.sym_eq
  paramTys_eq := S.paramTys_eq
  retTy_eq := S.retTy_eq
  variadic_eq := S.variadic_eq
  pre_eq := S.pre_eq
  post_eq := rfl

/-- The coherent `gz_load` spec implies the frozen-typed one. -/
noncomputable def gzLoadSpecOfCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPost prog gEnv m0 os0) :=
  S.weakenPost (fun _ _ _ _ _ _ h => h.1) (fun hslot hp hpo => frozenGzLoadPost_stack hslot hp hpo)
    (fun hslot hp hpo => frozenGzLoadPost_drop hslot (frozenGzLoadPost_stack hslot hp hpo).2.1 hp hpo)

/-- `gz_load` against `FrozenGzLoadPostCoh`, from a `vcFnSafeSplit` proof of its body. -/
noncomputable def gzLoadSpecOfVCCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (cfgS cfgT : AnnConfig)
    (hvc : vcFnSafeSplit prog zlibPointerConfig (gzLoadSpecs h userExt) gzreadTU_fn_gz_load
      (annotateCStmt cfgS gzreadTU_fn_gz_load.body) (annotateCStmt cfgT gzreadTU_fn_gz_load.body)
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  FrozenCallSafeSpec.of_vcFnSafeSplit_local (gzLoadSpecs h userExt) gzreadTU_fn_gz_load
    (annotateCStmt cfgS gzreadTU_fn_gz_load.body) (annotateCStmt cfgT gzreadTU_fn_gz_load.body) _ _
    h.prog_fns_gz_load (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) gz_load_params_scalar (Or.inl rfl)
    (fun hle hblks hpo => ⟨frozenGzLoadPost_ext hle hblks hpo.1, gzLoadPostCoh_ext hle hblks hpo.2⟩)
    gzLoadPre_mono (fun hslot hp hpo => frozenGzLoadPost_stack hslot hp hpo.1)
    (fun hslot hp hpo => ⟨frozenGzLoadPost_drop hslot (frozenGzLoadPost_stack hslot hp hpo.1).2.1 hp hpo.1,
      gzLoadPostCoh_drop hslot (frozenGzLoadPost_stack hslot hp hpo.1).2.1 hp hpo.2⟩) hvc

end Zlib.Proof
