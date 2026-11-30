import Zlib.Proof.Deflate.Init.Init2

/-!
# `deflateInit_` (`Zlib.Proof.DeflateInit`): thin wrapper over `deflateInit2_`
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def deflateInitAnn : AnnStmt := annotateCStmt {} deflateTU_fn_deflateInit_.body

theorem deflateInitAnn_erase : deflateInitAnn.erase = deflateTU_fn_deflateInit_.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateInit_.body

noncomputable def deflateInitSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (userExt : ExtHandler)
    (f2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2PostBase prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) f2.spec

theorem dinit_cast (x : BitVec IntKind.i32.bits) :
    Sem.ofIntCast IntKind.i32 (if IntKind.i32.signed = true then x.toInt else ↑x.toNat) = Val.int IntKind.i32 x := by
  simp only [Sem.ofIntCast, show IntKind.i32.signed = true from rfl, ↓reduceIte, BitVec.ofInt_toInt]

theorem dinit_cast0 : Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 0#IntKind.i32.bits := rfl

theorem deflateInitPost_of_init2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {strmPtr ver rv : Val} {level ss : BitVec IntKind.i32.bits}
    (hpo : FrozenDeflateInit2PostBase prog gEnv m0 os0 m os
      [strmPtr, .int .i32 level, .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
       .int .i32 (BitVec.ofInt IntKind.i32.bits 15), .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
       .int .i32 0, ver, .int .i32 ss] rv m' os') :
    FrozenDeflateInitPostBase prog gEnv m0 os0 m os [strmPtr, .int .i32 level, ver, .int .i32 ss] rv m' os' := by
  rcases hpo with ⟨⟨hos, hlib, strm1, lv1, me1, wb1, ml1, st1, ss1, ver1, r, hargs, hret, hsp, hor⟩,
    strm2, mr, mb, alloced, hhd, heff, htouch, hall⟩
  simp only [List.cons.injEq, Val.int.injEq, true_and, and_true] at hargs
  obtain ⟨rfl, rfl, _, rfl, _, _, rfl, rfl⟩ := hargs
  refine ⟨⟨hos, hlib, strmPtr, level, ss, ver, r, rfl, hret, hsp, hor.imp ?_ id⟩,
    strm2, mr, mb, alloced, by simpa using hhd, heff, htouch, hall⟩
  rintro ⟨hr0, sb, so, dw, hsp0, hsbn, hnone, hfresh, hinv, hacc, hgz, hwrap, h4f, hmsg, hpor, hfp, hnhl⟩
  exact ⟨hr0, sb, so, dw, hsp0, hsbn, hnone, hfresh, hinv, hacc, hgz, hwrap.trans (by decide), h4f, hmsg,
    hpor, hfp, hnhl⟩

theorem deflateInit_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (f2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2PostBase prog gEnv m0 os0)) :
    vcFn prog zlibPointerConfig (deflateInitSpecs userExt f2)
      deflateTU_fn_deflateInit_ deflateInitAnn
      (DeflateInitPre prog gEnv m0 os0) (FrozenDeflateInitPostBase prog gEnv m0 os0) := by
  have hsym : f2.spec.sym = "deflateInit2_" := f2.sym_eq
  have hctr : (deflateInitSpecs userExt f2).toContracts "deflateInit2_" = some f2.spec.toCallContract := by
    dsimp only [deflateInitSpecs]; rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, level, ss, ver, rfl, hver, hst⟩
  dsimp only [deflateTU_fn_deflateInit_, deflateInitAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateInit_, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk,
    vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateInit2_ ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, f2.retTy_eq.symm, by rw [f2.paramTys_eq], f2.variadic_eq.symm, ?_⟩
  vc_steps
  have hstrm_ne : strmPtr ≠ .undef := by rcases hst with rfl | ⟨sb, so, rfl, _⟩ <;> exact Val.noConfusion
  have hver_ne : ver ≠ .undef := by rcases hver with rfl | ⟨vb, voff, len, rfl, _⟩ <;> exact Val.noConfusion
  refine ⟨hstrm_ne, hver_ne, ?_⟩
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m f2.spec.paramTys f2.spec.variadic
      [(strmPtr, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr),
        (Val.int IntKind.i32 level, CTy.int IntKind.i32),
        (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8), CTy.int IntKind.i32),
        (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 15), CTy.int IntKind.i32),
        (Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 8), CTy.int IntKind.i32),
        (Val.int IntKind.i32 0, CTy.int IntKind.i32), (ver, (CTy.int IntKind.i8).const_.ptr),
        (Val.int IntKind.i32 ss, CTy.int IntKind.i32)] =
      some [strmPtr, .int .i32 level, .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
        .int .i32 (BitVec.ofInt IntKind.i32.bits 15), .int .i32 (BitVec.ofInt IntKind.i32.bits 8),
        .int .i32 0, ver, .int .i32 ss] := by
    rw [f2.paramTys_eq, f2.variadic_eq]
    rcases hst with rfl | ⟨sb, so, rfl, _⟩ <;> rcases hver with rfl | ⟨vb, voff, len, rfl, _⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, deflateTU_fn_deflateInit2_,
        dinit_cast, dinit_cast0] <;> exact ⟨rfl, rfl, rfl⟩
  rw [hco]; dsimp only; rw [f2.pre_eq]
  refine ⟨⟨hlib, strmPtr, level, _, _, _, _, ss, ver, rfl, hver, hst⟩, ?_⟩
  intro rv m' os' hpo
  rw [f2.post_eq] at hpo
  have hp := deflateInitPost_of_init2 hpo
  obtain ⟨_, _, _, _, _, _, r, _, hret, _⟩ := hp.1
  subst hret
  vc_steps
  exact hp

theorem deflateInitPre_stack_ext {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem} {os0 os : OSState}
    {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : DeflateInitPre prog gEnv m0 os0 m_clean os args) :
    DeflateInitPre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, strm, lv, ss, ver, rfl, hver, hst⟩
  refine ⟨hslot.libGlobalsOk hlib, strm, lv, ss, ver, rfl,
    hver.imp id (fun ⟨vb, voff, len, hpt, hstr⟩ => ⟨vb, voff, len, hpt, hslot.strlenAt hstr⟩),
    hst.imp id fun ⟨sb, so, hpt, ⟨_, _, sblk, hp2, hsb, h1, h2, h3⟩, hm0_sb, hne_e, ⟨za, hza, hza_ok⟩,
      ⟨zf, hzf, hzf_ok⟩⟩ => by
      subst hpt; cases hp2
      have hsb_eq := hslot.blocks_eq_of_some hsb
      have hsb_ag : m.blocks sb = m_clean.blocks sb := hsb_eq.trans hsb.symm
      exact ⟨sb, so, rfl, ⟨sb, so, sblk, rfl, hsb_eq, h1, h2, h3⟩, hm0_sb, hne_e,
        ⟨za, (readField?_congr_block prog.tags hsb_ag).trans hza,
          hza_ok.imp id fun ⟨hfn, op, hop, hop_ok⟩ =>
            ⟨hfn, op, (readField?_congr_block prog.tags hsb_ag).trans hop, hop_ok⟩⟩,
        ⟨zf, (readField?_congr_block prog.tags hsb_ag).trans hzf, hzf_ok⟩⟩⟩

theorem frozenDeflateInitPost_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflateInitPostBase prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflateInitPostBase prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hos, hlib, strm, lv, ss, ver, r, hargs, hret, hsp, hor⟩,
    strm1, mr, mb, alloced, hhd, heff, htouch, hall⟩
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, strm, lv, ss, ver, r, hargs, hret,
    StackPostPreserved.congr_blocks_right hle hblks hsp, hor.imp ?_ ?_⟩,
    strm1, mr, mb, alloced, hhd, heff.post_ext hle hblks, htouch, fun b ha => ?_⟩
  · rintro ⟨hr0, sb, so, dw, hsp0, hsbn, hnone, hfresh, hinv, hacc, hgz, hwrap, h4f, hmsg, hpor, hfp, hnhl⟩
    subst hsp0
    exact ⟨hr0, sb, so, dw, rfl, hsbn, hnone, hfresh,
      Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv,
      StreamAccumulatorsInit.congr_block (hblks sb) hacc,
      (readField?_congr_block prog.tags (hblks dw.stBid)).trans hgz,
      (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans hwrap,
      fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (h4f fld hm),
      (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
      PreservesOutsideRange.congr_blocks_right hblks hpor,
      FramePreserved.congr_blocks_right hblks hfp,
      NoHeapLeak.congr_blocks_right hblks hnhl⟩
  · rintro ⟨hne0, hpor, hfp, hnhl⟩
    exact ⟨hne0, fun sb so hsp => PreservesOutsideRange.congr_blocks_right hblks (hpor sb so hsp),
      FramePreserved.congr_blocks_right hblks hfp, NoHeapLeak.congr_blocks_right hblks hnhl⟩
  · obtain ⟨c1, c2, c3, sb, so, dw, hsp0, hinv, hb⟩ := hall b ha
    subst hsp0
    exact ⟨c1, c2, c3, sb, so, dw, rfl, Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv, hb⟩

theorem frozenDeflateInitPost_stack_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m_after.blocks b = some blk)
    (hpre : DeflateInitPre prog gEnv m0 os0 m_clean os args)
    (hpost : FrozenDeflateInitPostBase prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateInitPostBase prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨hlib_c, strm0, lv0, ss0, ver0, rfl, _, hst0⟩
  rcases hpost with ⟨⟨hos_a, hlib_a, strm1, lv1, ss1, ver1, r, hargs1, hret, hsp, hor⟩,
    strm2, mr, mb, alloced, hhd, heff, htouch, hall⟩
  subst os'
  injection hargs1 with ha1 hargs1; subst ha1
  simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
  have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
  have hsp_d : StackPostPreserved m_clean (dropBlks m_after bs) (fun b => PtrBlock strm0 = some b) :=
    LocalEffect.to_stackPostPreserved heff_d (fun b hb => by
      rcases hb with ht | hm; exact htouch b (Or.inl ht); exact htouch b (Or.inr hm))
  refine ⟨⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, strm0, lv1, ss1, ver1, r,
    by rw [hargs1], hret, hsp_d, ?_⟩, strm0, mr, mb, alloced, rfl, heff_d, htouch, ?_⟩
  · rcases hor with ⟨hr0, sb, so, dw, rfl, hsbn, hnone, hfresh, hinv_a, hacc_a, hgz_a, hwrap_a, h4f_a, hmsg_a,
        hpor_a, _, hnhl_a⟩ | ⟨hne0, hpor_a, _, hnhl_a⟩
    · rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
      · cases hbad
      injection hpt with h1 h2; subst h1 h2; cases hp2
      have hnot_sb := hslot.not_mem_of_some hsb0
      have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
      have hnot_own : ∀ b ∈ dw.ownedList, b ∉ bs := fun b hb hm => by
        obtain ⟨_, hb_m, _⟩ := hslot.is_stack b hm
        have := hnone b hb; rw [hb_m] at this; simp at this
      have hnot_st : dw.stBid ∉ bs := hnot_own _ (by simp [DeflateWitness.ownedList])
      have hdst := dropBlks_blocks_not_mem m_after bs hnot_st
      exact Or.inl ⟨hr0, sb, so, dw, rfl, hsbn,
        fun b hb => by rw [← hslot.agree b (hnot_own b hb)]; exact hnone b hb, hfresh,
        Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk hnot_sb hinv_a,
        StreamAccumulatorsInit.congr_block hdsb hacc_a,
        (readField?_congr_block prog.tags hdst).trans hgz_a,
        (readIntField?_congr_block prog.tags hdst).trans hwrap_a,
        fun fld hm => (readField?_congr_block prog.tags hdsb).trans
          ((h4f_a fld hm).trans (readField?_congr_block prog.tags (hslot.agree sb hnot_sb))),
        (readField?_congr_block prog.tags hdsb).trans hmsg_a,
        hslot.drop_preservesOutsideRange hnot_sb hpor_a,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨fun ht => hna (Or.inl (by have := htouch b (Or.inl ht); simp [PtrBlock] at this; exact this.symm)),
            fun hm => hna (Or.inl (by have := htouch b (Or.inr hm); simp [PtrBlock] at this; exact this.symm)), id⟩)
          (fun b _ hna ha => by
            obtain ⟨_, _, _, sb1, so1, dw1, hpt1, hdw1, hb1⟩ := hall b ha
            injection hpt1 with h1 h2; subst h1 h2
            have := deflateStateInv_unique_de hdw1 hinv_a; subst this
            exact hna (Or.inr hb1)),
        hslot.drop_noHeapLeak hnhl_a⟩
    · refine Or.inr ⟨hne0, fun sb so hpt => by
        subst hpt
        rcases hst0 with hbad | ⟨sb', so', hpt2, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
        · cases hbad
        injection hpt2 with h1 h2; subst h1 h2; cases hp2
        exact hslot.drop_preservesOutsideRange (hslot.not_mem_of_some hsb0) (hpor_a sb so rfl),
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨fun ht => hna (htouch b (Or.inl ht)), fun hm => hna (htouch b (Or.inr hm)), id⟩)
          (fun b _ _ ha => by
            obtain ⟨hnm, _, _, _, _, dw1, _, hdw1, hb1⟩ := hall b ha
            obtain ⟨blk_b, hblk_b, hk_b, _⟩ := hdw1.owned_heap b hb1
            rcases hnhl_a b blk_b hblk_b hk_b with his | hf
            · rw [Option.isNone_iff_eq_none.mp hnm] at his; cases his
            · exact False.elim hf),
        hslot.drop_noHeapLeak hnhl_a⟩
  · intro b ha
    obtain ⟨hnm, hm0n, hne_e, sb, so, dw, rfl, hdw_a, hb_eq⟩ := hall b ha
    rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
    · cases hbad
    injection hpt with h1 h2; subst h1 h2; cases hp2
    have hnot_b : b ∉ bs := fun hm => by
      obtain ⟨_, hb_m, _⟩ := hslot.is_stack b hm; rw [hb_m] at hnm; simp at hnm
    exact ⟨by rw [← hslot.agree b hnot_b]; exact hnm, hm0n, hne_e, sb, so, dw, rfl,
      Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk (hslot.not_mem_of_some hsb0) hdw_a, hb_eq⟩


/-- `FrozenCallSpec` for `deflateInit_` from any `deflateInit2_` spec. -/
noncomputable def deflateInitSpecOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (f2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2PostBase prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit_
      (DeflateInitPre prog gEnv m0 os0) (FrozenDeflateInitPostBase prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (deflateInitSpecs userExt f2)
    deflateTU_fn_deflateInit_ deflateInitAnn
    (DeflateInitPre prog gEnv m0 os0) (FrozenDeflateInitPostBase prog gEnv m0 os0)
    h.prog_fns_deflateInit_ deflateInitAnn_erase
    (fun p hp => by
      simp [deflateTU_fn_deflateInit_] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, strm0, _, _, _, rfl, _, hst0⟩ ⟨_, strm1, mr, mb, alloced, hhd, heff, htouch, _⟩
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      refine ⟨mr, mb, alloced, (fun _ => False), heff, fun x hx => ⟨?_, ?_⟩⟩
      · intro ht; have hpb := htouch x (Or.inl ht)
        rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
        · simp [PtrBlock] at hpb
        · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
      · intro hm; have hpb := htouch x (Or.inr hm)
        rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
        · simp [PtrBlock] at hpb
        · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx)
    frozenDeflateInitPost_ext
    (fun hslot hpre => deflateInitPre_stack_ext hslot hpre)
    (fun hslot hstk hpre hpo => frozenDeflateInitPost_stack_drop hslot hstk hpre hpo)
    (deflateInit_vcFn h userExt f2)

/-- `FrozenCallSpec` for `deflateInit_` (`FrozenDeflateExportSpecs.deflateInit_`), modulo the
`deflateInit2_` body VC (`DeflateInit2VC`) and a partial-state `deflateEnd` spec `fend`. -/
noncomputable def deflateInitSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PreE : Mem → OSState → List Val → Prop} {PostE : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (fend : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateEnd PreE PostE)
    (hvc : DeflateInit2VC h userExt fend) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit_
      (DeflateInitPre prog gEnv m0 os0) (FrozenDeflateInitPostBase prog gEnv m0 os0) :=
  deflateInitSpecOf h userExt (deflateInit2Spec h userExt fend hvc)

end Zlib.Proof
