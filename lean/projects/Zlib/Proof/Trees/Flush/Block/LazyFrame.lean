import Zlib.Proof.Trees.StoredBlockLazy

/-!
# `_tr_flush_block` under the Lazy invariant: framing and the post-flush invariant (`Zlib.Proof.TreesFlushBlockLazyFrame`)

Copies over `DeflateStateInvLazy` / `TrFlushBlockPreLazy` / `TrFlushBlockPostLazyC` of the framing
obligations (`TreesFlushBlockFrame`), `DetectDataTypePre.of_deflateStateInv*` (`TreesTallyDetect`),
`deflateStateInv_after_flush` (`TreesFlushBlockInv`) and `tfb_inv_of_done` / `tfb_post_of_done`
(`TreesFlushBlockDone`); proofs verbatim (the relaxed clauses are carried through as opaque conjuncts).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
open Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
set_option maxRecDepth 4096
open Zlib.Proof.TreesTallyDetect
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem DetectDataTypePre.of_deflateStateInvCore {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {strmPtr : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInvCoreLazy prog.tags gEnv m strmPtr dw) : DetectDataTypePre prog gEnv m0 os0 m os [.ptr dw.stBid 0] := by
  rcases hinv with ⟨_, ⟨sblk, hsb, _, _, hsz, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt573, _⟩
  exact ⟨hlib, dw.stBid, sblk, rfl, hsb, by omega, fun i hi => let ⟨fc, _, hfc, _⟩ := hlt573 i (by omega); ⟨fc, hfc⟩⟩

theorem DetectDataTypePre.of_deflateStateInv {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {strmPtr : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInvLazy prog.tags gEnv m strmPtr dw) : DetectDataTypePre prog gEnv m0 os0 m os [.ptr dw.stBid 0] :=
  DetectDataTypePre.of_deflateStateInvCore hlib hinv.1

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesScan
  Zlib.Proof.TreesSend Zlib.Proof.TreesCompress
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_strm_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInvLazy tags gEnv m strmPtr dw) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" "strm" = some strmPtr :=
  hinv.1.2.2.2.2.2.2.2.1

theorem tfb_st_some {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInvLazy tags gEnv m strmPtr dw) :
    ∃ blk, m.blocks dw.stBid = some blk ∧ blk.kind = .heap :=
  let ⟨b0, hb0, hk0, _⟩ := hinv.1.2.1; ⟨b0, hb0, hk0⟩

/-- Facts shared by all framing obligations: the pre-state `m_clean`, the extended memory `m`, and
a `TrFlushBlockPostLazyBase` from `m` agree on `stBid` and on the stream block `sb ∉ bs`. -/
theorem tfb_link {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : TrFlushBlockPreLazy prog gEnv m0 os0 m_clean os args)
    (hpo : TrFlushBlockPostLazyBase prog gEnv m0 os0 m os args rv m' os') :
    ∃ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), args.head? = some (.ptr dw.stBid 0) ∧
      (∃ sblk, m_clean.blocks sb = some sblk) ∧ sb ∉ bs ∧ dw.stBid ∉ bs ∧
      m.blocks sb = m_clean.blocks sb ∧ m.blocks dw.stBid = m_clean.blocks dw.stBid ∧
      readField? prog.tags m_clean (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      ∃ (sPtr bufPtr : Val) (storedLen : BV64) (last : BV32) (dw1 : DeflateWitness),
        args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧ dw1.stBid = dw.stBid ∧
        sPtr = .ptr dw.stBid 0 ∧
        DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw1 ∧
        DeflateStateInvLazy prog.tags gEnv m' (.ptr sb soff) dw1 ∧
        (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
        readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
        (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
            "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
            "block_start", "lookahead", "match_available", "match_length", "prev_length",
            "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
            "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end",
            "strm", "head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"] : List String) →
          readField? prog.tags m' sPtr "internal_state" fld =
            readField? prog.tags m sPtr "internal_state" fld) ∧
        (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
            "total_out", "adler", "msg"] : List String) →
          readField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
            readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b => b = sb ∨ b = dw1.stBid ∨ b = dw1.pbufBid) ∧
        StackPostPreserved m m' (fun b => b = sb) ∧
        NoHeapLeak m m' (fun _ => False) := by
  rcases hp with ⟨_, sPtr0, bufPtr0, storedLen0, last0, strmPtr0, sb, soff, dw, _, _, _, _,
    hargs0, _, hsp0, hstrm0, hinv0, htc0, _⟩
  subst hsp0 hstrm0
  rcases htc0 with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
  obtain ⟨stblk, hstblk, _⟩ := tfb_st_some hinv0
  have hsb_not := hslot.not_mem_of_some hsblk
  have hst_not := hslot.not_mem_of_some hstblk
  have hsb_eq := hslot.agree sb hsb_not
  have hst_eq := hslot.agree dw.stBid hst_not
  have hstrm_c := tfb_strm_of_inv hinv0
  rcases hpo with ⟨_, _, _, sPtr, bufPtr, storedLen, last, strmPtr, sb1, soff1, dw1,
    hargs, hsp, hstrm1, hinv_m, hinv_a, hacc, hsn, hflds, hsflds, hpor, hfp, hspp, hnhl⟩
  subst hsp hstrm1
  have hst1 : dw1.stBid = dw.stBid := tfb_args_head (hargs.symm.trans hargs0)
  have hstrm_m := tfb_strm_of_inv hinv_m
  rw [hst1, readField?_congr_block prog.tags hst_eq, hstrm_c] at hstrm_m
  injection hstrm_m with hsbeq; injection hsbeq with e1 e2; subst e1 e2
  refine ⟨sb, soff, dw, by rw [hargs0]; rfl, ⟨sblk, hsblk⟩, hsb_not, hst_not, hsb_eq, hst_eq, hstrm_c,
    .ptr dw1.stBid 0, bufPtr, storedLen, last, dw1, hargs, hst1, by rw [hst1],
    hinv_m, hinv_a, hacc, hsn, hflds, hsflds, hpor, hfp, hspp, hnhl⟩

theorem tfb_heff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : TrFlushBlockPreLazy prog gEnv m0 os0 m_clean os args)
    (hpo : TrFlushBlockPostLazyC prog gEnv m0 os0 m os args rv m' os') :
    ∃ mr mb a f, LocalEffect m m' os os' mr mb a f ∧
      (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  obtain ⟨sb, soff, dw, hhd, _, hsb_not, _, _, hst_eq, hstrm_c, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hspp, _⟩ := tfb_link hslot hp hpo.1
  rcases hpo with ⟨_, dw2, sb2, soff2, hhd2, hstrm2, heff⟩
  have hst2 : dw2.stBid = dw.stBid := by
    rw [hhd] at hhd2; injection hhd2 with e; injection e with e1
    exact e1.symm
  rw [hst2, readField?_congr_block prog.tags hst_eq, hstrm_c] at hstrm2
  injection hstrm2 with e; injection e with e1 e2; subst e1 e2
  have htouch : ∀ x ∈ bs, ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] x :=
    fun x hx ht => hsb_not ((tfb_touches_single ht) ▸ hx)
  refine ⟨_, _, _, _, localEffect_restrict_bs heff (fun b hb _ => ?_),
    fun x hx => ⟨htouch x hx, fun h => h.2 hx⟩⟩
  obtain ⟨blk, hblk, hk⟩ := hslot.is_stack b hb
  have := (hspp.2 b blk hblk hk).1 (fun he => hsb_not (he ▸ hb))
  rw [this, hblk]

theorem tfb_post_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : TrFlushBlockPostLazyC prog gEnv m0 os0 m0' os0' args rv m1 os') :
    TrFlushBlockPostLazyC prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw,
    hargs, hsp, hstrm, hinv_m, hinv_a, hacc, hsn, hflds, hsflds, hpor, hfp, hspp, hnhl⟩,
    dw2, sb2, soff2, hhd2, hstrm2, heff⟩
  subst hsp hstrm
  exact ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, _, bufPtr, storedLen, last, _, sb, soff, dw,
    hargs, rfl, rfl, hinv_m, deflateStateInv_congr_all hblks hinv_a,
    fun ha => (hacc ha).congr_block (hblks sb),
    (readNatField?_congr_block prog.tags (hblks dw.stBid)).trans hsn,
    fun fld hm => (readField?_congr_block prog.tags (hblks dw.stBid)).trans (hflds fld hm),
    fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (hsflds fld hm),
    PreservesOutsideRange.congr_blocks_right hblks hpor,
    FramePreserved.congr_blocks_right hblks hfp,
    StackPostPreserved.congr_blocks_right hle hblks hspp,
    NoHeapLeak.congr_blocks_right hblks hnhl⟩,
    dw2, sb2, soff2, hhd2, hstrm2, heff.post_ext hle hblks⟩

theorem tfb_pre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : TrFlushBlockPreLazy prog gEnv m0 os0 m_clean os args) :
    TrFlushBlockPreLazy prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, lvl, pend, bv, pbsz,
    hargs, hlast, hsp, hstrm, hinv, htc, hstatus, hlvl, hdt, hsb_own, hpo, hpend, hbv, hpbsz, hsl,
    hlvl0, hlvlpos, hbuf⟩
  subst hsp hstrm
  have htc' := htc
  rcases htc' with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
  obtain ⟨stblk, hstblk, _⟩ := tfb_st_some hinv
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hstblk)
  refine ⟨hslot.libGlobalsOk hlib, _, bufPtr, storedLen, last, _, sb, soff, dw, lvl, pend, bv, pbsz,
    hargs, hlast, rfl, rfl, stackSlotExt_deflateStateInv h hslot hinv, tfb_typedCell_congr hsb_eq htc,
    ?_, (readIntField?_congr_block prog.tags hst_eq).trans hlvl,
    hdt.imp id (fun ⟨dt, hd⟩ => ⟨dt, (readIntField?_congr_block prog.tags hsb_eq).trans hd⟩),
    hsb_own, (readField?_congr_block prog.tags hst_eq).trans hpo,
    (readNatField?_congr_block prog.tags hst_eq).trans hpend,
    (readNatField?_congr_block prog.tags hst_eq).trans hbv,
    (readNatField?_congr_block prog.tags hst_eq).trans hpbsz, hsl,
    fun hl => ⟨(readNatField?_congr_block prog.tags hst_eq).trans (hlvl0 hl).1, (hlvl0 hl).2⟩,
    hlvlpos, hbuf.imp id (fun h2 => h2.imp id (fun ⟨hr, hd⟩ => ⟨hslot.readable hr, hd⟩))⟩
  obtain ⟨st, hst, hle⟩ := hstatus
  exact ⟨st, (readIntField?_congr_block prog.tags hst_eq).trans hst, hle⟩

theorem tfb_post_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : TrFlushBlockPreLazy prog gEnv m0 os0 m_clean os args)
    (hpo : TrFlushBlockPostLazyC prog gEnv m0 os0 m os args rv m_after os') :
    TrFlushBlockPostLazyC prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hlib_c := hp.1
  obtain ⟨sb, soff, dw, hhd, _, hsb_not, hst_not, hsb_eq, hst_eq, hstrm_c, sPtr, bufPtr, storedLen, last,
    dw1, hargs, hst1, hsp, hinv_m, hinv_a, hacc, hsn, hflds, hsflds, hpor, hfp, hspp, hnhl⟩ :=
    tfb_link hslot hp hpo.1
  rcases hpo with ⟨⟨hrv, hos, hlib_a, -⟩, dw2, sb2, soff2, hhd2, hstrm2, heff⟩
  subst hsp
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hst_not
  have hsb_d : (dropBlks m_after bs).blocks sb = m_after.blocks sb :=
    dropBlks_blocks_not_mem m_after bs hsb_not
  have hst2 : dw2.stBid = dw.stBid := by
    rw [hhd] at hhd2; injection hhd2 with e; injection e with e1
    exact e1.symm
  refine ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr dw.stBid 0, bufPtr, storedLen, last,
    .ptr sb soff, sb, soff, dw1, hargs, by rw [hst1], rfl,
    stackSlotExt_deflateStateInv_back hslot hsb_not hinv_m,
    stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv_a,
    fun ha => ((hacc (ha.congr_block hsb_eq)).congr_block hsb_d),
    (readNatField?_congr_block prog.tags hst_d).trans hsn,
    fun fld hm => (readField?_congr_block prog.tags hst_d).trans
      ((hflds fld hm).trans (readField?_congr_block prog.tags hst_eq)),
    fun fld hm => (readField?_congr_block prog.tags hsb_d).trans
      ((hsflds fld hm).trans (readField?_congr_block prog.tags hsb_eq)),
    hslot.drop_preservesOutsideRange hsb_not hpor,
    FramePreserved.dropBlks_step hslot hfp, tfb_spp_drop hslot hspp, hslot.drop_noHeapLeak hnhl⟩,
    dw2, sb2, soff2, hhd2, ?_, heff.post_drop hslot (fun _ _ hf => hf)⟩
  rw [hst2]; rw [hst2, readField?_congr_block prog.tags hst_eq] at hstrm2
  exact hstrm2

/-- `trFlushBlockSpec` from the body VC. -/
noncomputable def trFlushBlockSpec_of_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hvc : vcFn prog zlibPointerConfig (trFlushBlockSpecEnv h userExt)
      treesTU_fn__tr_flush_block trFlushBlockAnn
      (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazyC prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn__tr_flush_block
      (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazyC prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (trFlushBlockSpecEnv h userExt)
    treesTU_fn__tr_flush_block trFlushBlockAnn
    (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazyC prog gEnv m0 os0)
    h.prog_fns__tr_flush_block trFlushBlockAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_flush_block] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (fun hslot hp hpo => tfb_heff hslot hp hpo)
    (fun hle hblks hpo => tfb_post_ext hle hblks hpo)
    (fun hslot hp => tfb_pre_mono h hslot hp)
    (fun hslot hstk hp hpo => tfb_post_drop hslot hstk hp hpo)
    hvc

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem deflateStateInv_after_flush {tags : TypeEnv} {gEnv : Env}
    {mInit m : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInvLazy tags gEnv mInit (.ptr sb soff) dw)
    (hstrm : ∀ fld ∈ (["state", "zalloc", "zfree", "opaque", "adler"] : List String),
      readField? tags m (.ptr sb soff) "z_stream_s" fld = readField? tags mInit (.ptr sb soff) "z_stream_s" fld)
    (hwin_eq : m.blocks dw.winBid = mInit.blocks dw.winBid)
    (hprev_eq : m.blocks dw.prevBid = mInit.blocks dw.prevBid)
    (hhead_eq : m.blocks dw.headBid = mInit.blocks dw.headBid)
    (hst_meta : ∀ s0, mInit.blocks dw.stBid = some s0 →
      ∃ s1, m.blocks dw.stBid = some s1 ∧
        s1.size = s0.size ∧ s1.align = s0.align ∧ s1.perm = s0.perm ∧ s1.kind = s0.kind)
    (hrf_un : ∀ fld ∈ tfbCoreFields,
      readField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags mInit (.ptr dw.stBid 0) "internal_state" fld)
    (hrv_desc : ∀ off ∈ ([2904, 2920, 2928, 2944, 2952, 2968] : List Nat), ∀ el,
      Sem.readVal tags m dw.stBid (Int64.ofNat off) (.ptr el) =
        Sem.readVal tags mInit dw.stBid (Int64.ofNat off) (.ptr el))
    (htree : TfbTreeRegion tags m dw)
    (hpbuf : TfbPbufPart tags m dw)
    (hsymt : DeflateSymTreeInv tags m dw)
    (hmatch0 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some 0)
    (hlvl_or : ∀ level matches0,
      readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hstat : ∃ st, readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st) :
    DeflateStateInvLazy tags gEnv m (.ptr sb soff) dw := by
  have hrn_un : ∀ fld ∈ tfbCoreFields,
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hrf_un fld hf]
  have hri_un : ∀ fld ∈ tfbCoreFields,
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags mInit (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hrf_un fld hf]
  have hmatchesI : ∃ mt, readNatField? tags mInit (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hmt, _⟩
    exact ⟨mt, hmt⟩
  obtain ⟨mtI, hmtI⟩ := hmatchesI
  rcases htree with ⟨hmc, h573, h61, h39, h16, h5308⟩
  have hcore : DeflateStateInvCoreLazy tags gEnv m (.ptr sb soff) dw := by
    have hinv1 := hinv.1
    refine ⟨hinv1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpbuf, ?_, hmc, h573, h61, h39,
      h16, h5308, ?_, hsymt⟩
    · rcases hinv1.2.1 with ⟨sb0, hsb0, hk0, hp0, hsz0, hal0⟩
      obtain ⟨sb1, hsb1, hsz1, hal1, hp1, hk1⟩ := hst_meta sb0 hsb0
      exact ⟨sb1, hsb1, hk1.trans hk0, hp1.trans hp0, hsz1 ▸ hsz0, hal1 ▸ hal0⟩
    · exact (hstrm "state" (by simp)).trans hinv1.2.2.1
    · exact (hstrm "zalloc" (by simp)).trans hinv1.2.2.2.1
    · exact (hstrm "zfree" (by simp)).trans hinv1.2.2.2.2.1
    · rcases hinv1.2.2.2.2.2.1 with ⟨op, hop, h⟩; exact ⟨op, (hstrm "opaque" (by simp)).trans hop, h⟩
    · rcases hinv1.2.2.2.2.2.2.1 with ⟨ad, had⟩
      refine ⟨ad, Eq.trans ?_ had⟩
      unfold readNatField?; rw [hstrm "adler" (by simp)]
    · exact (hrf_un "strm" (by simp [tfbCoreFields])).trans hinv1.2.2.2.2.2.2.2.1
    · rcases hinv1.2.2.2.2.2.2.2.2.1 with ⟨st, hst, hm⟩
      exact ⟨st, (hri_un "status" (by simp [tfbCoreFields])).trans hst, hm⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.1 with ⟨w, hw1, hlo, hhi, hng⟩
      exact ⟨w, (hri_un "wrap" (by simp [tfbCoreFields])).trans hw1, hlo, hhi,
        fun h => (hri_un "status" (by simp [tfbCoreFields])).trans (hng h)⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.1 with ⟨g, hg, h⟩
      exact ⟨g, (hrf_un "gzhead" (by simp [tfbCoreFields])).trans hg, h⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gi, me, lf, lv, st, h1, h2, h2e, h3, h4, h4l, h4h, h5, h5l, h5h⟩
      exact ⟨gi, me, lf, lv, st, (hrn_un "gzindex" (by simp [tfbCoreFields])).trans h1,
        (hrn_un "method" (by simp [tfbCoreFields])).trans h2, h2e,
        (hri_un "last_flush" (by simp [tfbCoreFields])).trans h3,
        (hri_un "level" (by simp [tfbCoreFields])).trans h4, h4l, h4h,
        (hri_un "strategy" (by simp [tfbCoreFields])).trans h5, h5l, h5h⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws, wm, wins, hw1, hw2, hw3, hw4, hwb1, hwb2, hws, hwm,
        hwins, hwinp, hwinH, hprevp, hprevH, hprevBA, hprevNP, hhash, hmatch⟩
      refine ⟨wb, ws, wm, wins,
        (hrn_un "w_bits" (by simp [tfbCoreFields])).trans hw1, (hrn_un "w_size" (by simp [tfbCoreFields])).trans hw2,
        (hrn_un "w_mask" (by simp [tfbCoreFields])).trans hw3,
        (hrn_un "window_size" (by simp [tfbCoreFields])).trans hw4,
        hwb1, hwb2, hws, hwm, hwins,
        (hrf_un "window" (by simp [tfbCoreFields])).trans hwinp, hwinH.congr_blocks hwin_eq,
        (hrf_un "prev" (by simp [tfbCoreFields])).trans hprevp, hprevH.congr_blocks hprev_eq,
        fun blk hb => hprevBA blk (hprev_eq ▸ hb), hprevNP.congr_block hprev_eq, ?_, ?_⟩
      · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, hi1, hi2, hi3, hi4, hi5, hhb1, hhb2, hhs, hhm1, hhsh1,
          hhsh2, hih, hhp, hhb, hhk, hhpr, hhsz, hhal, hhba, hhrd⟩
        refine ⟨ih, hb, hs, hm, hsh, hblk,
          (hrn_un "ins_h" (by simp [tfbCoreFields])).trans hi1,
          (hrn_un "hash_bits" (by simp [tfbCoreFields])).trans hi2,
          (hrn_un "hash_size" (by simp [tfbCoreFields])).trans hi3,
          (hrn_un "hash_mask" (by simp [tfbCoreFields])).trans hi4,
          (hrn_un "hash_shift" (by simp [tfbCoreFields])).trans hi5,
          hhb1, hhb2, hhs, hhm1, hhsh1, hhsh2, hih,
          (hrf_un "head" (by simp [tfbCoreFields])).trans hhp, hhead_eq.trans hhb, hhk, hhpr, hhsz, hhal, hhba, ?_⟩
        intro i hi; rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hhrd i hi
      · rcases hmatch with ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
          f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
          c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwb_eq, hwcon⟩
        exact ⟨bs, ml, pm, ma, ss, ms, la, pl, mc, mlz, gm, nm, ins, sl, hwtr, wblk,
          (hri_un "block_start" (by simp [tfbCoreFields])).trans f1,
          (hrn_un "match_length" (by simp [tfbCoreFields])).trans f2,
          (hrn_un "prev_match" (by simp [tfbCoreFields])).trans f3,
          (hri_un "match_available" (by simp [tfbCoreFields])).trans f4,
          (hrn_un "strstart" (by simp [tfbCoreFields])).trans f5,
          (hrn_un "match_start" (by simp [tfbCoreFields])).trans f6,
          (hrn_un "lookahead" (by simp [tfbCoreFields])).trans f7,
          (hrn_un "prev_length" (by simp [tfbCoreFields])).trans f8,
          (hrn_un "max_chain_length" (by simp [tfbCoreFields])).trans f9,
          (hrn_un "max_lazy_match" (by simp [tfbCoreFields])).trans f10,
          (hrn_un "good_match" (by simp [tfbCoreFields])).trans f11,
          (hri_un "nice_match" (by simp [tfbCoreFields])).trans f12,
          (hrn_un "insert" (by simp [tfbCoreFields])).trans f13,
          (hri_un "slid" (by simp [tfbCoreFields])).trans f14,
          (hrn_un "high_water" (by simp [tfbCoreFields])).trans f15,
          c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin_eq.trans hwb_eq, hwcon⟩
    · rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨b1, b2, b3, g1, g2, g3, r1, r2, r3, r4, r5, r6⟩
      exact ⟨b1, b2, b3, g1, g2, g3,
        (hrv_desc 2904 (by simp) _).trans r1, (hrv_desc 2920 (by simp) _).trans r2,
        (hrv_desc 2928 (by simp) _).trans r3, (hrv_desc 2944 (by simp) _).trans r4,
        (hrv_desc 2952 (by simp) _).trans r5, (hrv_desc 2968 (by simp) _).trans r6⟩
    · intro level matches_ wsize hsize strstart insert hl hm hws hhs hss hins
      rw [hri_un "level" (by simp [tfbCoreFields])] at hl
      rw [hrn_un "w_size" (by simp [tfbCoreFields])] at hws
      rw [hrn_un "insert" (by simp [tfbCoreFields])] at hins
      rw [hrn_un "hash_size" (by simp [tfbCoreFields])] at hhs
      rw [hrn_un "strstart" (by simp [tfbCoreFields])] at hss
      have hm0 : matches_ = 0 := Option.some.inj (hm.symm.trans hmatch0)
      subst hm0
      rcases hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level mtI wsize hsize strstart insert
        hl hmtI hws hhs hss hins with ⟨c2, _⟩
      exact ⟨fun _ => ValidPrevChain.congr_blocks hhead_eq hprev_eq (c2 (hlvl_or level mtI hl hmtI)),
        fun h => absurd h.2 (by decide)⟩
  refine ⟨hcore, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro st bv h1 _ hlt
    rw [hri_un "status" (by simp [tfbCoreFields])] at h1
    obtain ⟨st0, hst0, hge⟩ := hstat
    have := Option.some.inj (h1.symm.trans hst0); omega
  · intro hn st h1
    rw [hrf_un "gzhead" (by simp [tfbCoreFields])] at hn
    rw [hri_un "status" (by simp [tfbCoreFields])] at h1
    exact hinv.2.1.2.1 hn st h1
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hrn_un "match_length" (by simp [tfbCoreFields])] at f1
    rw [hri_un "match_available" (by simp [tfbCoreFields])] at f2
    rw [hrn_un "lookahead" (by simp [tfbCoreFields])] at f3
    rw [hri_un "level" (by simp [tfbCoreFields])] at f4
    rw [hri_un "strategy" (by simp [tfbCoreFields])] at f5
    rw [hri_un "last_flush" (by simp [tfbCoreFields])] at f6
    rw [hri_un "block_start" (by simp [tfbCoreFields])] at f7
    rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f8
    rw [hrn_un "insert" (by simp [tfbCoreFields])] at f9
    exact hinv.2.1.2.2 ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, ?_⟩
    · intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
      rw [hri_un "level" (by simp [tfbCoreFields])] at f1
      rw [hrn_un "hash_size" (by simp [tfbCoreFields])] at f3
      rw [hrn_un "w_size" (by simp [tfbCoreFields])] at f4
      rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f5
      rw [hrn_un "insert" (by simp [tfbCoreFields])] at f6
      have hm0 : mt = 0 := Option.some.inj (f2.symm.trans hmatch0)
      subst hm0
      obtain ⟨hh1, _⟩ := hinv.2.2.1.1 lv mtI hs ws ss ins f1 hmtI f3 f4 f5 f6
      refine ⟨fun _ i hi => ?_, fun h => absurd h.2 (by decide)⟩
      obtain ⟨hv, hrv, hlt⟩ := hh1 (hlvl_or lv mtI f1 hmtI) i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv, hlt⟩
    · intro lv mt hs ws ss lk f1 f2 f3 f4 f5 f6
      rw [hri_un "level" (by simp [tfbCoreFields])] at f1
      rw [hrn_un "hash_size" (by simp [tfbCoreFields])] at f3
      rw [hrn_un "w_size" (by simp [tfbCoreFields])] at f4
      rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f5
      rw [hrn_un "lookahead" (by simp [tfbCoreFields])] at f6
      have hm0 : mt = 0 := Option.some.inj (f2.symm.trans hmatch0)
      subst hm0
      obtain ⟨hh1, _⟩ := hinv.2.2.1.2 lv mtI hs ws ss lk f1 hmtI f3 f4 f5 f6
      refine ⟨fun _ i hi => ?_, fun h => absurd h.2 (by decide)⟩
      obtain ⟨hv, hrv, hlt⟩ := hh1 (hlvl_or lv mtI f1 hmtI) i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhead_eq]; exact hrv, hlt⟩
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hrn_un "lookahead" (by simp [tfbCoreFields])] at f1
    rw [hri_un "level" (by simp [tfbCoreFields])] at f2
    rw [hri_un "last_flush" (by simp [tfbCoreFields])] at f3
    rw [hri_un "block_start" (by simp [tfbCoreFields])] at f4
    rw [hrn_un "strstart" (by simp [tfbCoreFields])] at f5
    exact hinv.2.2.2 lk lv lf bs ss f1 f2 f3 f4 f5

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_inv_of_done {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mF : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hstat : ∃ st, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st)
    (hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hdone : TfbDone prog gEnv m0 os0 m os dw sb soff mF) :
    DeflateStateInvLazy prog.tags gEnv mF (.ptr sb soff) dw := by
  rcases hdone with ⟨_, hmeta, hwin, hprev, hhead, hstrm, _, _, _, hcore, hdesc,
    htree, hpbuf, hsymt, hmatch0, _, _, _, _, _⟩
  exact deflateStateInv_after_flush hinv
      (fun fld hf => hstrm fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [tfbStrmFields]))
      hwin hprev hhead hmeta hcore hdesc htree hpbuf hsymt hmatch0 hlvl_or hstat

theorem tfb_post_of_done {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m mF : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {bufPtr : Val} {storedLen : BV64} {last : BV32}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hstat : ∃ st, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st)
    (hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hdone : TfbDone prog gEnv m0 os0 m os dw sb soff mF) :
    TrFlushBlockPostLazyC prog gEnv m0 os0 m os
      [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void mF os := by
  have hinvF := tfb_inv_of_done (m0 := m0) (os0 := os0) (os := os) hinv hstat hlvl_or hdone
  rcases hdone with ⟨hlib, hmeta, hwin, hprev, hhead, hstrm, hacc, hpor, hpost, hcore, hdesc,
    htree, hpbuf, hsymt, hmatch0, hsn0, hfp, hspp, hnhl, heff⟩
  exact ⟨⟨rfl, rfl, hlib, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, sb, soff, dw,
    rfl, rfl, rfl, hinv, hinvF, hacc, hsn0, hpost,
    fun fld hf => hstrm fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tfbStrmFields]),
    hpor, hfp, hspp, hnhl⟩,
    dw, sb, soff, rfl, tfb_strm_of_inv hinv, heff⟩

end

end Zlib.Proof.TreesFlushBlockLazy
