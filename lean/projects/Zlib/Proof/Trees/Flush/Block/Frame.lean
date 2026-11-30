import Zlib.Proof.Trees.NearOpt
import Zlib.Proof.Trees.Compress
import Zlib.Proof.Trees.TallyDetect

/-!
# `_tr_flush_block` stage (i): obligations, annotation, framing (`Zlib.Proof.TreesFlushBlockFrame`)

Stage (i) of `trFlushBlockSpec` (`Zlib/Code/trees.c.lean:476-516`):

1. The remaining open obligation of the dynamic-tree arm (`HdrSmallObl`), taken as an explicit
   hypothesis; `tfb_dynTreeNearOpt` discharges the former large-buffer near-optimality obligation.
2. The annotated body (`trFlushBlockAnn`, no loops) and its `erase` equation.
3. The callee `SpecEnv` (`trFlushBlockSpecEnv`).
4. The four framing obligations of `FrozenCallSpec.of_vcFn_localEffect` for
   `TrFlushBlockPre` / `FrozenTrFlushBlockPost` (`tfb_heff`, `tfb_post_ext`, `tfb_pre_mono`,
   `tfb_post_drop`) and `trFlushBlockSpec_of_vcFn`, which reduces `trFlushBlockSpec` to the body VC.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesScan
  Zlib.Proof.TreesSend Zlib.Proof.TreesCompress

/-! ## 1. Open obligations of the dynamic-tree arm -/

/-- Formerly open obligation 1 (`DynTreeNearOpt` for `litBuf > 2582`), now discharged for every
`litBuf ≤ 32768` (a conjunct of `DeflateStateInvCore`'s `pending_buf` part, `TfbPbufPart`) by
`TreesNearOpt.dynTreeNearOpt_of_buildTree'`. -/
theorem tfb_dynTreeNearOpt {prog : Prog} {mL mL' mD mD' : Mem} {osL osL' osD osD' : OSState}
    {rvL rvD : Val} {stL stD : BlockId} {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hpostL : BuildTreePost prog mL osL [.ptr stL 0, .ptr stL (Int64.ofNat TreeKind.lit.descOff)] rvL mL' osL')
    (hfreqL : ∀ i < 286, Sem.readVal prog.tags mL stL (Int64.ofNat (212 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk litBuf n i))))
    (hlenL : ∀ i < 286, lLen i < 65536 ∧
      Sem.readVal prog.tags mL' stL (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (lLen i))))
    (hpostD : BuildTreePost prog mD osD [.ptr stD 0, .ptr stD (Int64.ofNat TreeKind.dist.descOff)] rvD mD' osD')
    (hfreqD : ∀ i < 30, Sem.readVal prog.tags mD stD (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pblk litBuf n i))))
    (hlenD : ∀ i < 30, dLen i < 65536 ∧
      Sem.readVal prog.tags mD' stD (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (dLen i))))
    (hn : n ≤ litBuf - 1) (hlb2 : litBuf ≤ 32768) :
    DynTreeNearOpt pblk litBuf n lLen dLen :=
  TreesNearOpt.dynTreeNearOpt_of_buildTree' hpostL hfreqL hlenL hpostD hfreqD hlenD hn hlb2

/-- **Open obligation.** The `hhdr` hypothesis of `dyn_compress_prefix_safe'` for
`litBuf < 384`, under all the other hypotheses of `dyn_compress_prefix_safe'` plus the arm-selection
fact `hopt_lt` (dynamic block strictly cheaper than static), without which it is false. -/
def HdrSmallObl : Prop :=
  ∀ (pblk : Block) (litBuf n bv0 maxL maxD blcodes : Nat) (lLen dLen blLen : Nat → Nat),
    128 ≤ litBuf → litBuf ≤ 32768 → litBuf < 384 →
    n ≤ litBuf - 1 → bv0 ≤ 16 →
    256 ≤ maxL → maxL ≤ 285 → maxD ≤ 29 → blcodes ≤ 19 →
    (∀ j < n, symDistAt pblk litBuf j ≤ 32768) →
    (∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15) →
    (∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15) →
    (∀ i < 286, lLen i ≤ 15) → (∀ i < 30, dLen i ≤ 15) →
    (∀ b < 19, blLen b ≤ 7) →
    rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15 →
    rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15 →
    DynTreeNearOpt pblk litBuf n lLen dLen →
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256 →
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf

/-! ## 2. Annotated body & callee environment -/

def trFlushBlockAnn : AnnStmt :=
  annotateCStmt {} treesTU_fn__tr_flush_block.body

theorem trFlushBlockAnn_erase :
    trFlushBlockAnn.erase = treesTU_fn__tr_flush_block.body :=
  erase_annotateCStmt {} treesTU_fn__tr_flush_block.body

/-- Callee environment: `detect_data_type`, `build_tree`, `build_bl_tree`, `_tr_stored_block`
(`BitStreamHeap`-level raw spec), `compress_block`, `send_all_trees`, `init_block`, `bi_windup`. -/
noncomputable def trFlushBlockSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  let e0 := SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)
  let e1 := Zlib.Proof.SpecEnv.insert e0 (TreesTallyDetect.detectDataTypeSpec h userExt).spec
  let e2 := Zlib.Proof.SpecEnv.insert e1 (TreesBuildTree.buildTreeSpec h userExt).spec
  let e3 := Zlib.Proof.SpecEnv.insert e2 (TreesBlTree.buildBlTreeSpec h userExt).spec
  let e4 := Zlib.Proof.SpecEnv.insert e3 (trStoredBlockRawSpec h userExt).spec
  let e5 := Zlib.Proof.SpecEnv.insert e4 (compressBlockSpec h userExt).spec
  let e6 := Zlib.Proof.SpecEnv.insert e5 (sendAllTreesSpec h userExt).spec
  let e7 := Zlib.Proof.SpecEnv.insert e6 (initBlockSpec h userExt).spec
  Zlib.Proof.SpecEnv.insert e7 (biWindupSpec h userExt).spec

/-! ## 3. Generic framing helpers -/

theorem tfb_touches_single {sb b : BlockId} {lo hi : Nat}
    (h : TouchesBlock [(sb, lo, hi)] b) : b = sb := by
  rcases h with ⟨r, hr, hrb⟩
  simp only [List.mem_singleton] at hr
  subst hr; exact hrb.symm

/-- Remove the (fresh, stack) slot blocks `bs` from the mutable-block set of a `LocalEffect`. -/
theorem localEffect_restrict_bs {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop} {bs : List BlockId}
    (heff : LocalEffect m m' os os' mr mb a f)
    (hkeep : ∀ b ∈ bs, mb b → m'.blocks b = m.blocks b) :
    LocalEffect m m' os os' mr (fun b => mb b ∧ b ∉ bs) a f := by
  rcases heff with ⟨hn, hos, hp, hm, hfr, hal⟩
  refine ⟨hn, hos, ?_, ?_, hfr, hal⟩
  · intro b hs hnt hnm hnf
    by_cases hmb : mb b
    · have hbs : b ∈ bs := Classical.byContradiction fun hc => hnm ⟨hmb, hc⟩
      exact hkeep b hbs hmb
    · exact hp b hs hnt hmb hnf
  · intro b blk hb htm hnf
    obtain ⟨blk', hb', hmeta, hout⟩ := hm b blk hb (htm.imp id (fun h => h.1)) hnf
    refine ⟨blk', hb', hmeta, fun hnm i hi => ?_⟩
    by_cases hmb : mb b
    · have hbs : b ∈ bs := Classical.byContradiction fun hc => hnm ⟨hmb, hc⟩
      have heq := hkeep b hbs hmb
      rw [heq, hb] at hb'; cases hb'; rfl
    · exact hout hmb i hi

theorem tfb_spp_drop {m_clean m m_after : Mem} {bs : List BlockId} {S : BlockSet}
    (hslot : StackSlotExt bs m_clean m)
    (hsp : StackPostPreserved m m_after S) :
    StackPostPreserved m_clean (dropBlks m_after bs) S := by
  refine ⟨by rw [dropBlks_nextBlock]; exact Nat.le_trans hslot.next_le hsp.1, fun b blk hb hk => ?_⟩
  have hnot : b ∉ bs := hslot.not_mem_of_some hb
  have hbm : m.blocks b = some blk := (hslot.agree b hnot).trans hb
  obtain ⟨h1, blk', hb', hk'⟩ := hsp.2 b blk hbm hk
  rw [dropBlks_blocks_not_mem m_after bs hnot]
  exact ⟨h1, blk', hb', hk'⟩

theorem tfb_typedCell_congr {tags : TypeEnv} {m1 m2 : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (heq : m2.blocks b = m1.blocks b) (h : TypedCell tags m1 (.ptr b off) ty) :
    TypedCell tags m2 (.ptr b off) ty := by
  rcases h with ⟨_, _, blk, hinj, hb, hp, hin, hal⟩; cases hinj
  exact ⟨b, off, blk, rfl, heq.trans hb, hp, hin, hal⟩

theorem tfb_strm_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) :
    readField? tags m (.ptr dw.stBid 0) "internal_state" "strm" = some strmPtr :=
  hinv.1.2.2.2.2.2.2.2.1

theorem tfb_st_some {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw) :
    ∃ blk, m.blocks dw.stBid = some blk ∧ blk.kind = .heap :=
  let ⟨b0, hb0, hk0, _⟩ := hinv.1.2.1; ⟨b0, hb0, hk0⟩

theorem tfb_args_head {a b : BlockId} {t1 t2 : List Val}
    (h : (Val.ptr a 0 :: t1) = (Val.ptr b 0 :: t2)) : a = b := by
  injection h with e; injection e with e1

/-- Facts shared by all framing obligations: the pre-state `m_clean`, the extended memory `m`, and
a `TrFlushBlockPost` from `m` agree on `stBid` and on the stream block `sb ∉ bs`. -/
theorem tfb_link {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : TrFlushBlockPre prog gEnv m0 os0 m_clean os args)
    (hpo : TrFlushBlockPost prog gEnv m0 os0 m os args rv m' os') :
    ∃ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), args.head? = some (.ptr dw.stBid 0) ∧
      (∃ sblk, m_clean.blocks sb = some sblk) ∧ sb ∉ bs ∧ dw.stBid ∉ bs ∧
      m.blocks sb = m_clean.blocks sb ∧ m.blocks dw.stBid = m_clean.blocks dw.stBid ∧
      readField? prog.tags m_clean (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      ∃ (sPtr bufPtr : Val) (storedLen : BV64) (last : BV32) (dw1 : DeflateWitness),
        args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧ dw1.stBid = dw.stBid ∧
        sPtr = .ptr dw.stBid 0 ∧
        DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw1 ∧
        DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw1 ∧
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

/-! ## 4. The four framing obligations -/

theorem tfb_heff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : TrFlushBlockPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenTrFlushBlockPost prog gEnv m0 os0 m os args rv m' os') :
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
    (hpo : FrozenTrFlushBlockPost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    FrozenTrFlushBlockPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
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
    (hp : TrFlushBlockPre prog gEnv m0 os0 m_clean os args) :
    TrFlushBlockPre prog gEnv m0 os0 m os args := by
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
    (hp : TrFlushBlockPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenTrFlushBlockPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenTrFlushBlockPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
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
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (trFlushBlockSpecEnv h userExt)
    treesTU_fn__tr_flush_block trFlushBlockAnn
    (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0)
    h.prog_fns__tr_flush_block trFlushBlockAnn_erase
    (fun p hp => by simp [treesTU_fn__tr_flush_block] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (fun hslot hp hpo => tfb_heff hslot hp hpo)
    (fun hle hblks hpo => tfb_post_ext hle hblks hpo)
    (fun hslot hp => tfb_pre_mono h hslot hp)
    (fun hslot hstk hp hpo => tfb_post_drop hslot hstk hp hpo)
    hvc

end Zlib.Proof.TreesFlushBlock
