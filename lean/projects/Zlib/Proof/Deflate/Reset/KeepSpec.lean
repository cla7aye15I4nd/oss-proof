import Zlib.Proof.Deflate.Reset.Keep

/-!
# Packaging of `deflateResetKeepSpec` (`Zlib.Proof.DeflateResetKeepSpec`)

`FrozenCallSpec` obligations (`post_ext`, `pre_mono`, `post_drop`, local-effect footprint) for
`deflateResetKeep`, the callee `SpecEnv`, and `deflateResetKeepSpecOf` from the body `vcFn`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def deflateResetKeepAnn : AnnStmt := annotateCStmt {} deflateTU_fn_deflateResetKeep.body

theorem deflateResetKeepAnn_erase : deflateResetKeepAnn.erase = deflateTU_fn_deflateResetKeep.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateResetKeep.body

noncomputable def deflateResetKeepSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert
        (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
          (deflateStateCheckSpec h userExt).spec)
        (adler32_vcTermSpec (ext := zlibExt userExt) h.base))
      (crc32ProtoCallSpec (ext := zlibExt userExt) h.base))
    (Zlib.Proof.TreesBuild.trInitSpec h userExt).spec

theorem deflateResetKeep_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, strmPtr, sb, soff, dw, harg, hsp, halloc, hready, himp, hacc, hti, hto, hgz,
    hwrap, hstrm, hmsg, hpres, hfp, hspp, hnhl, hslk, hlf⟩, sbF, soffF, dwF, hargF, hallocF, heff⟩
  subst hsp
  exact ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb soff, sb, soff, dw, harg, rfl, halloc,
    hready.congr_blocks (hblks sb) (fun b _ => hblks b),
    fun hi => (himp hi).congr_blocks (fun b _ => hblks b)
      ⟨readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
       readField?_congr_block prog.tags (hblks sb), readField?_congr_block prog.tags (hblks sb),
       readField?_congr_block prog.tags (hblks sb)⟩,
    hacc.congr_block (hblks sb),
    (readNatField?_congr_block prog.tags (hblks sb)).trans hti,
    (readNatField?_congr_block prog.tags (hblks sb)).trans hto,
    (readField?_congr_block prog.tags (hblks dw.stBid)).trans hgz,
    fun w h0 => (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans (hwrap w h0),
    fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (hstrm fld hm),
    (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
    PreservesOutsideRange.congr_blocks_right hblks hpres,
    FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hle hblks hspp,
    NoHeapLeak.congr_blocks_right hblks hnhl, hslk.congr_block (hblks dw.stBid), (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans hlf⟩,
    sbF, soffF, dwF, hargF, hallocF, heff.post_ext hle hblks⟩

theorem deflateResetKeep_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : DeflateResetKeepLivePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hp with ⟨hlib_c, _, sb_c, soff_c, dw_c, rfl, rfl, htc, _, _, _⟩
  rcases hpo with ⟨⟨hrv, hos, hlib_a, strmPtr, sb, soff, dw, harg, hsp, halloc, hready, himp, hacc, hti, hto, hgz,
    hwrap, hstrm, hmsg, hpres, hfp, hspp, hnhl, hslk, hlf⟩, sbF, soffF, dwF, hargF, hallocF, heff⟩
  subst hsp
  injection harg with e1; injection e1 with e1a e1b; subst sb_c soff_c
  injection hargF with e2; injection e2 with e2a e2b; subst sbF soffF
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_c : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_not
  have hsb_d : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not
  have hst_not : dw.stBid ∉ bs := by
    obtain ⟨b0, hb0, hk0, _⟩ := DeflateAllocInv.owned_heap halloc dw.stBid (by simp [DeflateWitness.ownedList])
    intro hm; obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hst_not
  have hown_d : ∀ b ∈ dw.ownedList, (dropBlks m_after bs).blocks b = m_after.blocks b := fun b hb => by
    obtain ⟨blk', hb', hk', _⟩ := DeflateAllocInv.owned_heap hready.1 b hb
    exact dropBlks_blocks_not_mem m_after bs (hslot.drop_blocks_eq_of_nonStack hstk hb' (by rw [hk']; decide)).1
  exact ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), .ptr sb soff, sb, soff, dw, rfl, rfl,
    allocInv_back_dr hslot hsb_not halloc,
    hready.congr_blocks hsb_d hown_d,
    fun hi => (himp (Zlib.Proof.TreesCore.stackSlotExt_deflateStateInv h hslot hi)).congr_blocks hown_d
      ⟨readField?_congr_block prog.tags hsb_d, readField?_congr_block prog.tags hsb_d,
       readField?_congr_block prog.tags hsb_d, readField?_congr_block prog.tags hsb_d,
       readField?_congr_block prog.tags hsb_d⟩,
    hacc.congr_block hsb_d,
    (readNatField?_congr_block prog.tags hsb_d).trans hti,
    (readNatField?_congr_block prog.tags hsb_d).trans hto,
    (readField?_congr_block prog.tags hst_d).trans hgz,
    fun w h0 => (readIntField?_congr_block prog.tags hst_d).trans
      (hwrap w ((readIntField?_congr_block prog.tags hst_c).trans h0)),
    fun fld hm => (readField?_congr_block prog.tags hsb_d).trans
      ((hstrm fld hm).trans (readField?_congr_block prog.tags hsb_c)),
    (readField?_congr_block prog.tags hsb_d).trans hmsg,
    hslot.drop_preservesOutsideRange hsb_not hpres,
    Zlib.Proof.TreesCore.FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block hst_d, (readIntField?_congr_block prog.tags hst_d).trans hlf⟩,
    sb, soff, dwF, rfl, allocInv_back_dr hslot hsb_not hallocF,
    LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)⟩

/-- `FrozenCallSpec` for `deflateResetKeep` from its body `vcFn`. -/
noncomputable def deflateResetKeepSpecOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hvc : vcFn prog zlibPointerConfig (deflateResetKeepSpecs h userExt)
      deflateTU_fn_deflateResetKeep deflateResetKeepAnn
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateResetKeepSpecs h userExt)
    deflateTU_fn_deflateResetKeep deflateResetKeepAnn
    (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0)
    h.prog_fns_deflateResetKeep deflateResetKeepAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateResetKeep] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff deflateResetKeep_post_ext (fun hslot hp => deflateResetPre_mono hslot hp)
    (deflateResetKeep_post_drop h) hvc
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, _, sb_c, soff_c, _, rfl, rfl, htc, _, _, _⟩
    ⟨_, sb, soff, dwF, hargF, hallocF, heff⟩
  injection hargF with e2; injection e2 with e2a e2b; subst sb_c soff_c
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  refine ⟨_, _, _, _, heff, fun x hx => ⟨fun ht => ?_, fun hm => ?_⟩⟩
  · rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr
    dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsblk0 hx
  · obtain ⟨b0, hb0, hk0, _⟩ := DeflateAllocInv.owned_heap hallocF x hm
    obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk

end Zlib.Proof
