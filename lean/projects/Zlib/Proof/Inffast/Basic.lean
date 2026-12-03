import Zlib.Proof.Inffast.LoopFBTail

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inffast

/-! ## Top-level `inflate_fast` VCGen proof and `InffastSpecs` export -/

private def inflateFastTailAnn (prog : Prog) : List AnnStmt :=
  [inffastBlock42Ann prog, inffastLoopFBAnn prog, AnnStmt.ofCStmt inffastLeaveLabelStmt] ++
    inffastLeaveAnn

private def inflateFastAnn (prog : Prog) : AnnStmt :=
  .block (inffastPrologueAnn ++ inflateFastTailAnn prog)

private theorem inflateFastAnn_erase (prog : Prog) :
    (inflateFastAnn prog).erase = inffastTU_fn_inflate_fast.body := by
  have hbody : inffastTU_fn_inflate_fast.body = .block inffastBodyStmts := rfl
  have htake : inffastPrologueStmts = inffastBodyStmts.take 42 := rfl
  have happ : ∀ xs ys : List AnnStmt,
      AnnStmt.eraseList (xs ++ ys) = AnnStmt.eraseList xs ++ AnnStmt.eraseList ys := by
    intro xs ys; induction xs with
    | nil => rfl
    | cons x xs ih => simp [AnnStmt.eraseList, ih]
  rw [hbody, inflateFastAnn, AnnStmt.erase_block, happ, inffastPrologueAnn_erase, htake]
  have htail : AnnStmt.eraseList (inflateFastTailAnn prog) =
      [inffastBlock42Stmt, inffastLoopFBStmt, inffastLeaveLabelStmt] ++ inffastLeaveStmts := rfl
  rw [htail, ← inffastBodyStmts_drop42_eq, List.take_append_drop]

private theorem inffast_fn_regs_eq (ctx : InffastCtx) :
    List.map (fun x => (x.fst.name, x.snd, x.fst.ty))
      (inffastTU_fn_inflate_fast.params.zip
        (List.take inffastTU_fn_inflate_fast.params.length
          [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start])).reverse =
    [("start", Val.int IntKind.u32 ctx.start, CTy.int IntKind.u32),
      ("strm", Val.ptr ctx.sb ctx.soff,
        CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] :=
  rfl

private theorem inflate_fast_vcFn_local
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inffastCallSpecs h userExt) inffastTU_fn_inflate_fast
      (inflateFastAnn prog) (InflateFastPre prog gEnv m0 os0)
      (InflateFastLocalPost prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  obtain ⟨ctx, init, hctx_prog, hctx_gEnv, hctx_m0, hctx_os0, hctx_mInit, hctx_osInit, hargs⟩ :=
    InffastCtx.of_pre hpre.1 h.prog_tags_eq hpre
  subst hargs
  suffices hmain : ∀ (prog' : Prog) (gEnv' : Env) (m0' : Mem) (os0' : OSState)
      (m' : Mem) (os' : OSState) (h' : InitLibzAllProps prog' gEnv' m0' os0'),
      ctx.prog = prog' → ctx.gEnv = gEnv' → ctx.m0 = m0' → ctx.os0 = os0' →
      ctx.mInit = m' → ctx.osInit = os' →
      vcStmt prog' zlibPointerConfig (inffastCallSpecs h' userExt)
        (prog'.fnStatics "inflate_fast" ++ prog'.globalEnv) CTy.void
        { normal := fun s' =>
            if CTy.void.isVoid = true then
              InflateFastLocalPost prog' gEnv' m0' os0' m' os'
                [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start] Val.void s'.exitFn s'.os
            else
              InflateFastLocalPost prog' gEnv' m0' os0' m' os'
                [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start] Val.undef s'.exitFn s'.os
          onBreak := fun _ => False
          onContinue := fun _ => False
          onReturn := fun rv m'' os'' =>
            InflateFastLocalPost prog' gEnv' m0' os0' m' os'
              [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start] rv m'' os'' }
        { regs := List.map (fun x => (x.fst.name, x.snd, x.fst.ty))
            (inffastTU_fn_inflate_fast.params.zip
              (List.take inffastTU_fn_inflate_fast.params.length
                [Val.ptr ctx.sb ctx.soff, Val.int IntKind.u32 ctx.start])).reverse
          mem := m', os := os' }
        (inflateFastAnn prog') by
    exact hmain prog gEnv m0 os0 m os h hctx_prog hctx_gEnv hctx_m0 hctx_os0 hctx_mInit hctx_osInit
  intro prog' gEnv' m0' os0' m' os' h' hp hg hm0 hos0 hmI hosI
  cases hp; cases hg; cases hm0; cases hos0; cases hmI; cases hosI
  rw [h'.prog_fnStatics_inflate_fast, List.nil_append, h'.globalEnv_eq, vcStmt_eq_vcStmtGen]
  rw [inffast_fn_regs_eq ctx]
  dsimp only [inffastTU_fn_inflate_fast, inflateFastAnn]
  obtain ⟨hd_p, tl_p, hpro_cons⟩ : ∃ hd tl, inffastPrologueAnn = hd :: tl := ⟨_, _, rfl⟩
  rw [hpro_cons, List.cons_append, vcStmtGen_block_cons_mk, ← List.cons_append, ← hpro_cons]
  simp only [inflateFastTailAnn, List.cons_append, List.length,
    show CTy.void.isVoid = true from rfl, ↓reduceIte]
  refine inflate_fast_prologue_vc init ?_
  obtain ⟨hd_l, tl_l, hl_eq⟩ : ∃ hd tl, inffastLeaveAnn = hd :: tl := ⟨_, _, rfl⟩
  intro rv hm_pro
  rw [vcStmtListGen_cons_mk]
  rw [show (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
      CTy → ContPost → SymState → AnnStmt → Prop) =
    vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
    congrArg (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
  refine inffastBlock42_vc h' userExt init hm_pro ?_ ?_
  · intro rv1 m1 inPos1 outPos1 bits1 hold1 mode1 strmVals1 stateVals1 hm1
    have hfind : AnnStmt.findGotoAnnList "leave"
        (inffastLoopFBAnn ctx.prog :: AnnStmt.ofCStmt inffastLeaveLabelStmt :: inffastLeaveAnn) =
        some (AnnStmt.nop, [.stmts inffastLeaveAnn]) := rfl
    dsimp only
    rw [List.nil_append, hfind]
    dsimp only
    rw [vcStmtGen_nop_mk]
    have hk_fr : ∀ (c : ContPost) (s1 : SymState),
        (vcFramesCont true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv
          CTy.void c s1 [.stmts inffastLeaveAnn]).normal s1 =
        vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv
          CTy.void c s1 inffastLeaveAnn := fun _ _ => by
      rw [hl_eq]
      simp only [vcFramesCont, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [hk_fr]
    rw [show (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
        CTy → ContPost → SymState → List AnnStmt → Prop) =
      vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
      congrArg (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
    exact inflate_fast_leave_vc hm1 fun _ _ hp => hp
  · intro rv1 m1 inPos1 outPos1 bits1 hold1 strmVals1 stateVals1 madeProg1 hm1 hmut1 hin1 hout1
    dsimp only
    rw [vcStmtListGen_cons_mk]
    rw [show (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
        CTy → ContPost → SymState → AnnStmt → Prop) =
      vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
      congrArg (vcStmtGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
    refine inflate_fast_loop_fb_vc h' userExt ctx init rfl hm1 hmut1 hin1 hout1 ?_
    intro rv_d m_d inPos_d outPos_d bits_d hold_d mode_d strmVals_d stateVals_d hm_d
    dsimp only
    rw [hl_eq, List.nil_append, vcStmtListGen_cons_mk]
    have hlbl : AnnStmt.ofCStmt inffastLeaveLabelStmt = AnnStmt.labelStmt "leave" AnnStmt.nop := rfl
    rw [hlbl, vcStmtGen_labelStmt_mk, vcStmtGen_nop_mk, ← hl_eq]
    rw [show (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.gEnv :
        CTy → ContPost → SymState → List AnnStmt → Prop) =
      vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts ctx.prog.globalEnv from
      congrArg (vcStmtListGen true ctx.prog zlibPointerConfig (inffastCallSpecs h' userExt).toContracts) h'.globalEnv_eq.symm]
    exact inflate_fast_leave_vc hm_d fun _ _ hp => hp

private theorem readNatField?_some_blk {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {st fld : String} {n : Nat}
    (hr : readNatField? tags m (.ptr b off) st fld = some n) :
    ∃ blk, m.blocks b = some blk := by
  unfold readNatField? readField? Sem.readVal at hr
  cases hfl : fieldLayout? tags (.structTy st) fld with
  | none => simp [hfl] at hr
  | some pf =>
    simp only [hfl, bind, Option.bind] at hr
    cases hb : m.blocks b with
    | none =>
      cases hq : pf.2.unqual with
      | bitField base w sh =>
        rw [hq] at hr
        dsimp only at hr
        cases hbu : base.unqual with
        | bool =>
          simp only [hbu] at hr
          by_cases valid : sh < 8 ∧ 0 < w ∧ sh + w ≤ IntKind.u8.bits
          · simp [valid, guard, Mem.readBytes, hb] at hr
          · simp [valid, guard, failure] at hr
        | «int» k =>
          simp only [hbu, CTy.intKind?] at hr
          by_cases valid : sh < 8 ∧ 0 < w ∧ sh + w ≤ k.bits
          · simp [valid, guard, Mem.readBytes, hb] at hr
          · simp [valid, guard, failure] at hr
        | enumTy _ isU =>
          simp only [hbu, CTy.intKind?] at hr
          by_cases valid : sh < 8 ∧ 0 < w ∧ sh + w ≤ (if isU then IntKind.u32 else IntKind.i32).bits
          · simp [valid, guard, Mem.readBytes, hb] at hr
          · simp [valid, guard, failure] at hr
        | _ => simp [hbu, CTy.intKind?] at hr
      | flt fk =>
        simp [hq, hb] at hr
        cases hf : Sem.fltIntKind? fk <;> simp [hf] at hr
      | _ => simp [hq, CTy.unqual, CTy.intKind?, hb, Mem.readBytes] at hr
    | some blk => exact ⟨blk, rfl⟩

private theorem readable_of_blocks_eq {m1 m2 : Mem} {p : Val} {n : Nat}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : Readable m1 p n) : Readable m2 p n := by
  rcases h with ⟨b, off, blk, rfl, hb, hin, hcon⟩
  exact ⟨b, off, blk, rfl, by rw [hblks b]; exact hb, hin, hcon⟩

private theorem writable_of_blocks_eq {m1 m2 : Mem} {p : Val} {n : Nat}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : Writable m1 p n) : Writable m2 p n := by
  rcases h with ⟨b, off, blk, rfl, hb, hperm, hin⟩
  exact ⟨b, off, blk, rfl, by rw [hblks b]; exact hb, hperm, hin⟩

private theorem cstring_of_blocks_eq {m1 m2 : Mem} {p : Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : CString m1 p) : CString m2 p := by
  rcases h with ⟨b, off, len, rfl, hlen⟩
  exact ⟨b, off, len, rfl, by rw [VCGen.strlenAt_of_blocks_eq (hblks b)]; exact hlen⟩

theorem InflateFastLocalPost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : InflateFastLocalPost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    InflateFastLocalPost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  rcases hp with ⟨⟨hrv, hos, hlib, strmPtr, start, nextIn, nextIn', nextOut, nextOut', stPtr,
    availIn, availIn', availOut, availOut', bits, bits', mode', stBid, sb, ob, inOff, outOff, soff,
    hargs, hstrm_ptr, hst_f, hst_ptr, hni_f, hai_f, hno_f, hao_f, hbits_f, hpb_ni, hni_eq,
    hni_f', hai_f', hai_le, hni_rd, hno_eq, hno_eq', hno_f', hao_f', hao_le, hno_wr, hbeg_wr, hbeg_rd,
    hbits_f', hbits_lt, hmode_f', hmode_ok, hprog_lt, hmsg, hmsg_unch, hti, hto,
    hlc, hdc, hlb, hdb, hlast, hwhave, ⟨hold_f', hhold_f'⟩, hcodes,
    hpor_sb, hpor_ob, hfp, hsp, hinv_iw, hibw, hibw_win⟩,
    sb1, ob1, stBid1, soff1, ooff1, availOut1, hhd1, hst1, hno1, hao1, heff, hmsg_glob, hob_g⟩
  have hro12 : ROExt m1 m2 :=
    ⟨hle, fun b _ => hblks b, fun b blk hge hb => by
      rw [hblks b] at hb; rw [m1.fresh b hge] at hb; cases hb⟩
  have hpor12 : ∀ b off len, PreservesOutsideRange m1 m2 b off len :=
    fun b off len => PreservesOutsideRange.of_blocks_eq (hblks b)
  refine ⟨⟨hrv, hos, hlib.roExt hro12, strmPtr, start, nextIn, nextIn', nextOut, nextOut', stPtr,
    availIn, availIn', availOut, availOut', bits, bits', mode', stBid, sb, ob, inOff, outOff, soff,
    hargs, hstrm_ptr, hst_f, hst_ptr, hni_f, hai_f, hno_f, hao_f, hbits_f, hpb_ni, hni_eq,
    ?_, ?_, hai_le, ?_, hno_eq, hno_eq', ?_, ?_, hao_le, writable_of_blocks_eq hblks hno_wr,
    writable_of_blocks_eq hblks hbeg_wr, readable_of_blocks_eq hblks hbeg_rd,
    ?_, hbits_lt, ?_, hmode_ok, hprog_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hpor_sb.trans (hpor12 sb soff 112), hpor_ob.trans (hpor12 ob outOff availOut),
    ⟨fun b hs hna => (hblks b).trans (hfp.1 b hs hna),
     fun b blk hn hb hna => hfp.2 b blk hn (by rw [← hblks b]; exact hb) hna⟩,
    ⟨Nat.le_trans hsp.1 hle, fun b blk hbm hk =>
      let ⟨h1, blk', hbm', hk'⟩ := hsp.2 b blk hbm hk
      ⟨fun hn => by rw [hblks b]; exact h1 hn, blk', by rw [hblks b]; exact hbm', hk'⟩⟩,
    ?_, ?_, ?_⟩,
    sb1, ob1, stBid1, soff1, ooff1, availOut1, hhd1, hst1, hno1, hao1,
    LocalEffect.post_ext hle hblks heff, ?_⟩
  · subst hstrm_ptr; rw [readField?_blocks_eq_same (hblks sb)]; exact hni_f'
  · subst hstrm_ptr; rw [readNatField?_blocks_eq_same (hblks sb)]; exact hai_f'
  · rcases hni_rd with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (readable_of_blocks_eq hblks hr)
  · subst hstrm_ptr; rw [readField?_blocks_eq_same (hblks sb)]; exact hno_f'
  · subst hstrm_ptr; rw [readNatField?_blocks_eq_same (hblks sb)]; exact hao_f'
  · subst hst_ptr; rw [readNatField?_blocks_eq_same (hblks stBid)]; exact hbits_f'
  · subst hst_ptr; rw [readNatField?_blocks_eq_same (hblks stBid)]; exact hmode_f'
  · intro hm_bad
    obtain ⟨msg, hm_msg, hcs⟩ := hmsg hm_bad
    refine ⟨msg, ?_, ?_⟩
    · subst hstrm_ptr; rw [readField?_blocks_eq_same (hblks sb)]; exact hm_msg
    · rcases hcs with rfl | hcs
      · exact Or.inl rfl
      · exact Or.inr (cstring_of_blocks_eq hblks hcs)
  · intro hne; subst hstrm_ptr; rw [readField?_blocks_eq_same (hblks sb)]; exact hmsg_unch hne
  · subst hstrm_ptr; rw [readField?_blocks_eq_same (hblks sb)]; exact hti
  · subst hstrm_ptr; rw [readField?_blocks_eq_same (hblks sb)]; exact hto
  · subst hst_ptr; rw [readField?_blocks_eq_same (hblks stBid)]; exact hlc
  · subst hst_ptr; rw [readField?_blocks_eq_same (hblks stBid)]; exact hdc
  · subst hst_ptr; rw [readField?_blocks_eq_same (hblks stBid)]; exact hlb
  · subst hst_ptr; rw [readField?_blocks_eq_same (hblks stBid)]; exact hdb
  · subst hst_ptr; rw [readField?_blocks_eq_same (hblks stBid)]; exact hlast
  · subst hst_ptr; rw [readField?_blocks_eq_same (hblks stBid)]; exact hwhave
  · subst hst_ptr; exact ⟨hold_f', by rw [readNatField?_blocks_eq_same (hblks stBid)]; exact hhold_f'⟩
  · intro j hj
    obtain ⟨h1, h2, h3⟩ := hcodes j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [readVal_blocks_eq_same (hblks stBid)]; exact h1
    · rw [readVal_blocks_eq_same (hblks stBid)]; exact h2
    · rw [readVal_blocks_eq_same (hblks stBid)]; exact h3
  · intro iw hiw
    subst hstrm_ptr
    refine InflateStateInv.congr_blocks rfl (fun b _ => hblks b)
      ⟨readField?_blocks_eq_same (hblks sb), readField?_blocks_eq_same (hblks sb),
       readField?_blocks_eq_same (hblks sb), readField?_blocks_eq_same (hblks sb)⟩
      (fun b _ _ _ _ => hblks b) (hinv_iw iw hiw)
  · intro ibw hback
    subst hstrm_ptr
    have hback' := hibw ibw hback
    refine InflateBackInv.congr_blocks (hblks ibw.stBid)
      (writable_of_blocks_eq hblks hback'.2.2.2.2.2.1)
      ⟨readField?_blocks_eq_same (hblks sb), readField?_blocks_eq_same (hblks sb),
       readField?_blocks_eq_same (hblks sb), readField?_blocks_eq_same (hblks sb)⟩
      hback'
  · intro ibw hback hwh hrd
    subst hstrm_ptr
    exact readable_of_blocks_eq hblks (hibw_win ibw hback hwh hrd)
  · refine ⟨fun hbad => ?_, fun hav => ?_⟩
    · rw [readNatField?_blocks_eq_same (hblks stBid1)] at hbad
      obtain ⟨mb, blk, hm_msg, hblk, hglob, hro⟩ := hmsg_glob hbad
      exact ⟨mb, blk, by rw [readField?_blocks_eq_same (hblks sb1)]; exact hm_msg,
        by rw [hblks mb]; exact hblk, hglob, hro⟩
    · rw [readNatField?_blocks_eq_same (hblks sb1)] at hav
      rw [hblks ob1]; exact hob_g hav

private theorem inflateStateInv_of_stackSlotExt {tags : TypeEnv} {gEnv : Env}
    {bs : List BlockId} {m_clean m : Mem} {strmPtr : Val} {iw : InflateWitness}
    {sb : BlockId} {soff : Int64}
    (hslot : VCGen.StackSlotExt bs m_clean m)
    (hptr : strmPtr = .ptr sb soff)
    (hsb_nb : sb ∉ bs)
    (hiw : InflateStateInv tags gEnv m_clean strmPtr iw) :
    InflateStateInv tags gEnv m strmPtr iw := by
  subst hptr
  have hsb_eq := hslot.agree sb hsb_nb
  have hpres : ∀ b, b ∈ iw.ownedList → m.blocks b = m_clean.blocks b := by
    intro b hb
    obtain ⟨blk, hblk, _⟩ := hiw.owned_heap b hb
    exact hslot.agree b (hslot.not_mem_of_some hblk)
  refine InflateStateInv.congr_blocks rfl hpres
    ⟨readField?_blocks_eq_same hsb_eq, readField?_blocks_eq_same hsb_eq,
     readField?_blocks_eq_same hsb_eq, readField?_blocks_eq_same hsb_eq⟩
    (fun b _ hblk _ _ => hslot.agree b (hslot.not_mem_of_some hblk)) hiw

private theorem inflateBackInv_of_stackSlotExt {tags : TypeEnv}
    {bs : List BlockId} {m_clean m : Mem} {strmPtr : Val} {ibw : InflateBackWitness}
    {sb : BlockId} {soff : Int64}
    (hslot : VCGen.StackSlotExt bs m_clean m)
    (hptr : strmPtr = .ptr sb soff)
    (hsb_nb : sb ∉ bs)
    (hibw : InflateBackInv tags m_clean strmPtr ibw) :
    InflateBackInv tags m strmPtr ibw := by
  subst hptr
  have hsb_eq := hslot.agree sb hsb_nb
  obtain ⟨stblk, hstblk, _⟩ := hibw.owned_heap ibw.stBid (by simp [InflateBackWitness.ownedList])
  exact InflateBackInv.congr_blocks
    (hslot.agree ibw.stBid (hslot.not_mem_of_some hstblk))
    (writable_of_regSlotExt bs hslot.abs_clean hslot.agree hibw.2.2.2.2.2.1)
    ⟨readField?_blocks_eq_same hsb_eq, readField?_blocks_eq_same hsb_eq,
     readField?_blocks_eq_same hsb_eq, readField?_blocks_eq_same hsb_eq⟩
    hibw

theorem InflateFastPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : VCGen.StackSlotExt bs m_clean m)
    (hpre : InflateFastPre prog gEnv m0 os0 m_clean os args) :
    InflateFastPre prog gEnv m0 os0 m os args := by
  rcases hpre with ⟨hlib, strmPtr, start, nextIn, nextOut, begPtr, stPtr, availIn, availOut, bits, stBid,
    rfl, htc, hst_f, rfl, hni_f, hai_f, hno_f, hao_f, h6, hni_rd, h258, hno_wr, hle_start,
    ⟨ob, ooff, rfl, hbeg_eq, hbeg_rd, hbeg_wr, hob_st, hdisj_ni_ob, hsb_ob⟩,
    hdisj_ni_st, hmode_f, hbits_f, hbits_lt8, ⟨hold, hhold_f⟩, hinv_disj⟩
  rcases htc with ⟨sb, soff, sblk, hstrm_ptr, hsblk, hperm_sb, hin_sb, hal_sb⟩
  have hsb_nb : sb ∉ bs := hslot.not_mem_of_some hsblk
  have hsb_eq : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_nb
  obtain ⟨stblk, hstblk⟩ := readNatField?_some_blk hmode_f
  have hst_nb : stBid ∉ bs := hslot.not_mem_of_some hstblk
  have hst_eq : m.blocks stBid = m_clean.blocks stBid := hslot.agree stBid hst_nb
  refine ⟨libGlobalsOk_of_regSlotExt bs hslot.abs_clean hslot.agree hlib,
    strmPtr, start, nextIn, .ptr ob ooff, begPtr, .ptr stBid 0, availIn, availOut, bits, stBid,
    rfl, typedCell_of_regSlotExt bs hslot.abs_clean hslot.agree
      ⟨sb, soff, sblk, hstrm_ptr, hsblk, hperm_sb, hin_sb, hal_sb⟩,
    ?_, rfl, ?_, ?_, ?_, ?_, h6,
    readable_of_regSlotExt bs hslot.abs_clean hslot.agree hni_rd, h258,
    writable_of_regSlotExt bs hslot.abs_clean hslot.agree hno_wr, hle_start,
    ⟨ob, ooff, rfl, hbeg_eq,
      readable_of_regSlotExt bs hslot.abs_clean hslot.agree hbeg_rd,
      writable_of_regSlotExt bs hslot.abs_clean hslot.agree hbeg_wr,
      hob_st, hdisj_ni_ob, hsb_ob⟩,
    hdisj_ni_st, ?_, ?_, hbits_lt8, ⟨hold, ?_⟩, ?_⟩
  · subst hstrm_ptr; rw [readField?_blocks_eq_same hsb_eq]; exact hst_f
  · subst hstrm_ptr; rw [readField?_blocks_eq_same hsb_eq]; exact hni_f
  · subst hstrm_ptr; rw [readNatField?_blocks_eq_same hsb_eq]; exact hai_f
  · subst hstrm_ptr; rw [readField?_blocks_eq_same hsb_eq]; exact hno_f
  · subst hstrm_ptr; rw [readNatField?_blocks_eq_same hsb_eq]; exact hao_f
  · rw [readNatField?_blocks_eq_same hst_eq]; exact hmode_f
  · rw [readNatField?_blocks_eq_same hst_eq]; exact hbits_f
  · rw [readNatField?_blocks_eq_same hst_eq]; exact hhold_f
  · rcases hinv_disj with ⟨iw, hiw, hiw_st, hds1, hds2, hds3⟩ |
        ⟨ibw, lc, dc, lb, db, lcnt, dcnt, hibw, hibw_st, hpb_no, hno_ibw, hstart_eq,
          ⟨whave, hwh_f, hwh_disj⟩, hdisj_ni_w, hlc_f, hdc_f, hlb_f, hdb_f, hdisj_lc, hdisj_dc, hct_l, hct_d⟩
    · exact Or.inl ⟨iw, inflateStateInv_of_stackSlotExt hslot hstrm_ptr hsb_nb hiw,
        hiw_st, hds1, hds2, hds3⟩
    · refine Or.inr ⟨ibw, lc, dc, lb, db, lcnt, dcnt,
        inflateBackInv_of_stackSlotExt hslot hstrm_ptr hsb_nb hibw,
        hibw_st, hpb_no, hno_ibw, hstart_eq, ⟨whave, ?_, ?_⟩, hdisj_ni_w,
        ?_, ?_, ?_, ?_, hdisj_lc, hdisj_dc, ?_, ?_⟩
      · rw [readNatField?_blocks_eq_same hst_eq]; exact hwh_f
      · rcases hwh_disj with rfl | ⟨hwh_eq, hwin_rd⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hwh_eq, readable_of_regSlotExt bs hslot.abs_clean hslot.agree hwin_rd⟩
      · rw [readField?_blocks_eq_same hst_eq]; exact hlc_f
      · rw [readField?_blocks_eq_same hst_eq]; exact hdc_f
      · rw [readNatField?_blocks_eq_same hst_eq]; exact hlb_f
      · rw [readNatField?_blocks_eq_same hst_eq]; exact hdb_f
      · have hct_l' := hct_l
        rcases hct_l' with ⟨_, _, _, _, b_l, _, blk_l, hlc_eq, hblk_l, _⟩
        exact CodeTableValid.congr_block (by rw [hlc_eq]; rfl)
          (hslot.agree b_l (hslot.not_mem_of_some hblk_l)) hct_l
      · have hct_d' := hct_d
        rcases hct_d' with ⟨_, _, _, _, b_d, _, blk_d, hdc_eq, hblk_d, _⟩
        exact CodeTableValid.congr_block (by rw [hdc_eq]; rfl)
          (hslot.agree b_d (hslot.not_mem_of_some hblk_d)) hct_d

theorem InflateFastLocalPost_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : VCGen.StackSlotExt bs m_clean m)
    (hpre : InflateFastPre prog gEnv m0 os0 m_clean os args)
    (hpost : InflateFastLocalPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  rcases hpre with ⟨_, strmPtr, start, _, nextOut, _, stPtr, _, availOut, _, stBid0,
    rfl, htc, hst_f, rfl, _, _, hno_f, _, _, _, _, hno_wr, _, ⟨ob0, ooff0, rfl, _⟩, _, hmode_f, _⟩
  rcases htc with ⟨sb0, soff0, sblk0, hstrm_ptr, hsblk0, _⟩
  subst hstrm_ptr
  rcases hno_wr with ⟨_, _, oblk0, hinj_ob, hoblk0, _⟩
  cases hinj_ob
  obtain ⟨stblk0, hstblk0⟩ := readNatField?_some_blk hmode_f
  have hsb0_nb : sb0 ∉ bs := hslot.not_mem_of_some hsblk0
  have hob0_nb : ob0 ∉ bs := hslot.not_mem_of_some hoblk0
  have hst0_nb : stBid0 ∉ bs := hslot.not_mem_of_some hstblk0
  rcases hpost with ⟨⟨_, _, _, strmPtr', _, _, _, _, _, _,
    _, _, _, _, _, _, _, stBid, sb, ob, _, _, soff,
    hargs, hstrm_ptr', hst_f', hst_ptr', _, _, hno_f', _, _, _, _, _, _, _, _, hno_eq, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _⟩, _⟩
  injection hargs with harg1 _
  rw [← harg1] at hstrm_ptr' hst_f' hno_f'
  injection hstrm_ptr' with hsb_eq _; subst sb
  have hsb_eq_m : m.blocks sb0 = m_clean.blocks sb0 := hslot.agree sb0 hsb0_nb
  rw [readField?_blocks_eq_same hsb_eq_m, hst_f] at hst_f'
  injection hst_f' with hst_eq'
  rw [← hst_eq'] at hst_ptr'
  injection hst_ptr' with hstBid_eq _; subst stBid
  rw [readField?_blocks_eq_same hsb_eq_m, hno_f] at hno_f'
  injection hno_f' with hno_eq'
  rw [← hno_eq'] at hno_eq
  injection hno_eq with hob_eq _; subst ob
  refine ⟨hsp.1, fun b hb blk hbm hk => ?_, fun b blk hbm hk => (hsp.2 b blk hbm hk).2⟩
  refine (hsp.2 b blk hbm hk).1 ?_
  rintro (rfl | rfl | rfl)
  · exact hst0_nb hb
  · exact hob0_nb hb
  · exact hsb0_nb hb

theorem InflateFastLocalPost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : VCGen.StackSlotExt bs m_clean m)
    (hpre : InflateFastPre prog gEnv m0 os0 m_clean os args)
    (hpost : InflateFastLocalPost prog gEnv m0 os0 m os args rv m_after os') :
    InflateFastLocalPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hpre with ⟨hlib_c, strmPtr0, start0, nextIn0, nextOut0, begPtr0, stPtr0, availIn0, availOut0,
    bits0, stBid0, rfl, htc0, hst_f0, rfl, hni_f0, hai_f0, hno_f0, hao_f0, _, hni_rd0, _, hno_wr0,
    _, ⟨ob0, ooff0, rfl, _⟩, _, hmode_f0, _⟩
  rcases htc0 with ⟨sb0, soff0, sblk0, hstrm_ptr0, hsblk0, _⟩
  subst hstrm_ptr0
  rcases hno_wr0 with ⟨_, _, oblk0, hinj_ob0, hoblk0, _⟩
  cases hinj_ob0
  rcases hni_rd0 with ⟨ib0, inOff0, iblk0, hni_ptr0, hiblk0, _⟩
  obtain ⟨stblk0, hstblk0⟩ := readNatField?_some_blk hmode_f0
  have hsb0_nb : sb0 ∉ bs := hslot.not_mem_of_some hsblk0
  have hob0_nb : ob0 ∉ bs := hslot.not_mem_of_some hoblk0
  have hib0_nb : ib0 ∉ bs := hslot.not_mem_of_some hiblk0
  have hst0_nb : stBid0 ∉ bs := hslot.not_mem_of_some hstblk0
  have hsb_eq_m : m.blocks sb0 = m_clean.blocks sb0 := hslot.agree sb0 hsb0_nb
  have hst_eq_m : m.blocks stBid0 = m_clean.blocks stBid0 := hslot.agree stBid0 hst0_nb
  have hsb_drop : (dropBlks m_after bs).blocks sb0 = m_after.blocks sb0 :=
    dropBlks_blocks_not_mem m_after bs hsb0_nb
  have hob_drop : (dropBlks m_after bs).blocks ob0 = m_after.blocks ob0 :=
    dropBlks_blocks_not_mem m_after bs hob0_nb
  have hst_drop : (dropBlks m_after bs).blocks stBid0 = m_after.blocks stBid0 :=
    dropBlks_blocks_not_mem m_after bs hst0_nb
  rcases hpost with ⟨⟨hrv, hos, hlib_a, strmPtr, start, nextIn, nextIn', nextOut, nextOut', stPtr,
    availIn, availIn', availOut, availOut', bits, bits', mode', stBid, sb, ob, inOff, outOff, soff,
    hargs, hstrm_ptr, hst_f, hst_ptr, hni_f, hai_f, hno_f, hao_f, hbits_f, hpb_ni, hni_eq,
    hni_f', hai_f', hai_le, hni_rd, hno_eq, hno_eq', hno_f', hao_f', hao_le, hno_wr, hbeg_wr, hbeg_rd,
    hbits_f', hbits_lt, hmode_f', hmode_ok, hprog_lt, hmsg, hmsg_unch, hti, hto,
    hlc, hdc, hlb, hdb, hlast, hwhave, ⟨hold_f', hhold_f'⟩, hcodes,
    hpor_sb, hpor_ob, hfp, hsp, hinv_iw, hibw, hibw_win⟩,
    sb1, ob1, stBid1, soff1, ooff1, availOut1, hhd1, hst1, hno1, hao1, heff, hmsg_glob, hob_g⟩
  injection hargs with harg1 harg2
  have hstart_eq : start = start0 := by
    injection harg2 with h_hd _; injection h_hd with _ hs; exact hs.symm
  rw [← harg1] at hstrm_ptr hst_f hni_f hai_f hno_f hao_f hni_f' hai_f' hno_f' hao_f' hmsg hmsg_unch hti hto hinv_iw hibw hibw_win
  injection hstrm_ptr with hsb_eq hsoff_eq
  subst sb; subst soff
  have hst_same : stPtr = .ptr stBid0 0 := by
    rw [readField?_blocks_eq_same hsb_eq_m, hst_f0] at hst_f; cases hst_f; rfl
  cases hst_same
  injection hst_ptr with hstBid_eq _; subst stBid
  have hni_same0 : nextIn = nextIn0 := by
    rw [readField?_blocks_eq_same hsb_eq_m, hni_f0] at hni_f; cases hni_f; rfl
  subst hni_same0
  have hno_same : nextOut = .ptr ob0 ooff0 := by
    rw [readField?_blocks_eq_same hsb_eq_m, hno_f0] at hno_f; cases hno_f; rfl
  rw [hno_same] at hno_eq
  injection hno_eq with hob_eq hooff_eq
  subst ob; subst outOff
  have hao_eq : availOut = availOut0 := by
    rw [readNatField?_blocks_eq_same hsb_eq_m, hao_f0] at hao_f; cases hao_f; rfl
  subst availOut
  have hai_eq : availIn = availIn0 := by
    rw [readNatField?_blocks_eq_same hsb_eq_m, hai_f0] at hai_f; cases hai_f; rfl
  subst availIn
  have hsb1_eq : sb1 = sb0 ∧ soff1 = soff0 := by
    injection hhd1 with h1; injection h1 with h2 h3; exact ⟨h2.symm, h3.symm⟩
  rcases hsb1_eq with ⟨hsb1, hsoff1⟩; subst sb1; subst soff1
  have hst1_eq : stBid1 = stBid0 := by
    rw [readField?_blocks_eq_same hsb_eq_m, hst_f0] at hst1; cases hst1; rfl
  have hob1_eq : ob1 = ob0 ∧ ooff1 = ooff0 := by
    rw [readField?_blocks_eq_same hsb_eq_m, hno_f0] at hno1; cases hno1; exact ⟨rfl, rfl⟩
  have hao1_eq : availOut1 = availOut0 := by
    rw [readNatField?_blocks_eq_same hsb_eq_m, hao_f0] at hao1; cases hao1; rfl
  subst stBid1; subst availOut1
  rcases hob1_eq with ⟨hob1, hooff1⟩; subst ob1; subst ooff1
  have hni_ib : nextIn' = .ptr ib0 (Int64.ofInt (inOff.toInt + (availIn0 - availIn'))) ∧
      inOff = inOff0 := by
    rcases hni_eq with ⟨ib_a, h1, h2⟩
    rw [hni_ptr0] at h1; injection h1 with h_ib h_off; subst ib_a; exact ⟨h2, h_off.symm⟩
  rcases hni_ib with ⟨hni'_ptr, rfl⟩
  have heff_drop := LocalEffect.post_drop hslot heff (fun _ _ h => h)
  have hnot_bs_glob : ∀ b blk, m_after.blocks b = some blk → blk.kind = .global → b ∉ bs := by
    intro b blk hb_a hgk hm_bs
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm_bs
    have hnt : ¬ VCGen.TouchesBlock
        (inffastMutRanges sb0 soff0 ob0 ooff0 (ooff0.toInt.toNat + availOut0) stBid0) b := by
      intro ht
      rcases inffast_touchesBlock_inv ht with rfl | rfl | rfl
      · exact hsb0_nb hm_bs
      · exact hob0_nb hm_bs
      · exact hst0_nb hm_bs
    have hb_eq := heff.2.2.1 b (by simp [hsblk]) hnt id id
    rw [hb_eq, hsblk] at hb_a; cases hb_a
    rw [hgk] at hsk; cases hsk
  refine ⟨⟨hrv, hos, libGlobalsOk_dropBlks bs hslot.abs_clean hlib_c hlib_a,
    .ptr sb0 soff0, start, nextIn, nextIn', .ptr ob0 ooff0, nextOut', .ptr stBid0 0,
    availIn0, availIn', availOut0, availOut', bits, bits', mode', stBid0, sb0, ob0, inOff, ooff0, soff0,
    by rw [hstart_eq], rfl, hst_f0, rfl, hni_f0, hai_f0, hno_f0, hao_f0, ?_, hpb_ni,
    ⟨ib0, hni_ptr0, hni'_ptr⟩, ?_, ?_, hai_le, ?_, rfl, hno_eq', ?_, ?_, hao_le, ?_, ?_, ?_,
    ?_, hbits_lt, ?_, hmode_ok, hprog_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_,
    framePreserved_dropBlks bs hslot.abs_clean hslot.agree hfp,
    StackPostPreserved.post_drop bs hslot.next_le hslot.abs_clean hslot.agree hsp,
    ?_, ?_, ?_⟩,
    sb0, ob0, stBid0, soff0, ooff0, availOut0,
    rfl, hst_f0, hno_f0, hao_f0, heff_drop, ?_⟩
  · rw [← readNatField?_blocks_eq_same hst_eq_m]; exact hbits_f
  · rw [readField?_blocks_eq_same hsb_drop]; exact hni_f'
  · rw [readNatField?_blocks_eq_same hsb_drop]; exact hai_f'
  · rcases hni_rd with rfl | hr
    · exact Or.inl rfl
    · rw [hni'_ptr] at hr ⊢
      exact Or.inr (readable_dropBlks_of_nmem hib0_nb hr)
  · rw [readField?_blocks_eq_same hsb_drop]; exact hno_f'
  · rw [readNatField?_blocks_eq_same hsb_drop]; exact hao_f'
  · rw [hno_eq'] at hno_wr ⊢
    exact writable_dropBlks_of_nmem hob0_nb hno_wr
  · exact writable_dropBlks_of_nmem hob0_nb hbeg_wr
  · exact readable_dropBlks_of_nmem hob0_nb hbeg_rd
  · rw [readNatField?_blocks_eq_same hst_drop]; exact hbits_f'
  · rw [readNatField?_blocks_eq_same hst_drop]; exact hmode_f'
  · intro hm_bad
    have hm_bad_a : readNatField? prog.tags m_after (.ptr stBid0 0) "inflate_state" "mode" = some 16209 :=
      hm_bad ▸ hmode_f'
    obtain ⟨mb, blk, hrf_mb, hblk_mb, hglob_mb, _⟩ := hmsg_glob hm_bad_a
    have hmb_nb := hnot_bs_glob mb blk hblk_mb hglob_mb
    obtain ⟨msg, hm_msg, hcs⟩ := hmsg hm_bad
    rw [readField?_blocks_eq_same hsb_drop]
    refine ⟨msg, hm_msg, ?_⟩
    rcases hcs with rfl | hcs
    · exact Or.inl rfl
    · rw [hm_msg] at hrf_mb; cases hrf_mb
      exact Or.inr (cString_dropBlks_of_nmem hmb_nb hcs)
  · intro hne; rw [readField?_blocks_eq_same hsb_drop, ← readField?_blocks_eq_same hsb_eq_m]; exact hmsg_unch hne
  · rw [readField?_blocks_eq_same hsb_drop, ← readField?_blocks_eq_same hsb_eq_m]; exact hti
  · rw [readField?_blocks_eq_same hsb_drop, ← readField?_blocks_eq_same hsb_eq_m]; exact hto
  · rw [readField?_blocks_eq_same hst_drop, ← readField?_blocks_eq_same hst_eq_m]; exact hlc
  · rw [readField?_blocks_eq_same hst_drop, ← readField?_blocks_eq_same hst_eq_m]; exact hdc
  · rw [readField?_blocks_eq_same hst_drop, ← readField?_blocks_eq_same hst_eq_m]; exact hlb
  · rw [readField?_blocks_eq_same hst_drop, ← readField?_blocks_eq_same hst_eq_m]; exact hdb
  · rw [readField?_blocks_eq_same hst_drop, ← readField?_blocks_eq_same hst_eq_m]; exact hlast
  · rw [readField?_blocks_eq_same hst_drop, ← readField?_blocks_eq_same hst_eq_m]; exact hwhave
  · exact ⟨hold_f', by rw [readNatField?_blocks_eq_same hst_drop]; exact hhold_f'⟩
  · intro j hj
    obtain ⟨h1, h2, h3⟩ := hcodes j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [readVal_blocks_eq_same hst_drop, ← readVal_blocks_eq_same hst_eq_m]; exact h1
    · rw [readVal_blocks_eq_same hst_drop, ← readVal_blocks_eq_same hst_eq_m]; exact h2
    · rw [readVal_blocks_eq_same hst_drop, ← readVal_blocks_eq_same hst_eq_m]; exact h3
  · exact (PreservesOutsideRange.of_blocks_eq hsb_eq_m).trans
      (hpor_sb.trans (PreservesOutsideRange.of_blocks_eq hsb_drop))
  · exact (PreservesOutsideRange.of_blocks_eq (hslot.agree ob0 hob0_nb)).trans
      (hpor_ob.trans (PreservesOutsideRange.of_blocks_eq hob_drop))
  · intro iw hiw_c
    have hiw_a := hinv_iw iw (inflateStateInv_of_stackSlotExt hslot rfl hsb0_nb hiw_c)
    have hpres_drop : ∀ b, b ∈ iw.ownedList → (dropBlks m_after bs).blocks b = m_after.blocks b := by
      intro b hb
      obtain ⟨blk, hblk, hkind_eq, _⟩ := hiw_a.owned_heap b hb
      have hnb : b ∉ bs := by
        intro hm_bs
        obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm_bs
        have hnt : ¬ VCGen.TouchesBlock
            (inffastMutRanges sb0 soff0 ob0 ooff0 (ooff0.toInt.toNat + availOut0) stBid0) b := by
          intro ht
          rcases inffast_touchesBlock_inv ht with rfl | rfl | rfl
          · exact hsb0_nb hm_bs
          · exact hob0_nb hm_bs
          · exact hst0_nb hm_bs
        have hb_eq := heff.2.2.1 b (by simp [hsblk]) hnt id id
        rw [hb_eq, hsblk] at hblk; cases hblk
        cases hsk.symm.trans hkind_eq
      exact dropBlks_blocks_not_mem m_after bs hnb
    refine InflateStateInv.congr_blocks rfl hpres_drop
      ⟨readField?_blocks_eq_same hsb_drop, readField?_blocks_eq_same hsb_drop,
       readField?_blocks_eq_same hsb_drop, readField?_blocks_eq_same hsb_drop⟩
      (fun b blk hb hgk _ => dropBlks_blocks_not_mem m_after bs (hnot_bs_glob b blk hb hgk))
      hiw_a
  · intro ibw hibw_c
    have hibw_a := hibw ibw (inflateBackInv_of_stackSlotExt hslot rfl hsb0_nb hibw_c)
    rcases hibw_c.2.2.2.2.2.1 with ⟨_, _, wblk_c, hw_eq, hwblk_c, _⟩
    cases hw_eq
    have hw_nb : ibw.winBid ∉ bs := hslot.not_mem_of_some hwblk_c
    obtain ⟨stblk_c, hstblk_c, _⟩ := hibw_c.owned_heap ibw.stBid (by simp [InflateBackWitness.ownedList])
    have hst_ibw_nb : ibw.stBid ∉ bs := hslot.not_mem_of_some hstblk_c
    exact InflateBackInv.congr_blocks
      (dropBlks_blocks_not_mem m_after bs hst_ibw_nb)
      (writable_dropBlks_of_nmem hw_nb hibw_a.2.2.2.2.2.1)
      ⟨readField?_blocks_eq_same hsb_drop, readField?_blocks_eq_same hsb_drop,
       readField?_blocks_eq_same hsb_drop, readField?_blocks_eq_same hsb_drop⟩
      hibw_a
  · intro ibw hibw_c hwh_c hrd_c
    have hibw_a := inflateBackInv_of_stackSlotExt hslot rfl hsb0_nb hibw_c
    rcases hibw_c.2.2.2.2.2.1 with ⟨_, _, wblk_c, hw_eq, hwblk_c, _⟩
    cases hw_eq
    have hw_nb : ibw.winBid ∉ bs := hslot.not_mem_of_some hwblk_c
    obtain ⟨stblk_c, hstblk_c, _⟩ := hibw_c.owned_heap ibw.stBid (by simp [InflateBackWitness.ownedList])
    have hst_ibw_nb : ibw.stBid ∉ bs := hslot.not_mem_of_some hstblk_c
    have hwh_a : readNatField? prog.tags m (.ptr stBid0 0) "inflate_state" "whave" =
        some (2 ^ ibw.wbits) := by
      rw [readNatField?_blocks_eq_same hst_eq_m]
      exact hwh_c
    have hrd_a := readable_of_regSlotExt bs hslot.abs_clean hslot.agree hrd_c
    exact readable_dropBlks_of_nmem hw_nb (hibw_win ibw hibw_a hwh_a hrd_a)
  · refine ⟨fun hbad => ?_, fun hav => ?_⟩
    · rw [readNatField?_blocks_eq_same hst_drop] at hbad
      obtain ⟨mb, blk, hm_msg, hblk, hglob, hro⟩ := hmsg_glob hbad
      have hmb_nb := hnot_bs_glob mb blk hblk hglob
      exact ⟨mb, blk, by rw [readField?_blocks_eq_same hsb_drop]; exact hm_msg,
        by rw [dropBlks_blocks_not_mem m_after bs hmb_nb]; exact hblk, hglob, hro.1,
        by rw [← hslot.agree mb hmb_nb]; exact hro.2⟩
    · rw [readNatField?_blocks_eq_same hsb_drop] at hav
      rw [hob_drop, hob_g hav]; exact hslot.agree ob0 hob0_nb

noncomputable def inflateFastLocalCallSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    VCGen.CallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt) :=
  VCGen.CallSpec.of_vcFn_local (inffastCallSpecs h userExt)
    inffastTU_fn_inflate_fast (inflateFastAnn prog)
    (InflateFastPre prog gEnv m0 os0)
    (InflateFastLocalPost prog gEnv m0 os0)
    h.prog_fns_inflate_fast
    (inflateFastAnn_erase prog)
    (by
      intro p hp
      simp only [inffastTU_fn_inflate_fast, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    InflateFastLocalPost_ext
    InflateFastPre_mono
    InflateFastLocalPost_stack
    InflateFastLocalPost_drop
    (inflate_fast_vcFn_local h userExt)

theorem inflate_fast_spec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    CallWPTermSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      inffastTU_fn_inflate_fast
      (InflateFastPre prog gEnv m0 os0)
      (InflateFastPost prog gEnv m0 os0) := by
  refine CallWPTermSpec.mono (Pre1 := InflateFastPre prog gEnv m0 os0)
    (Post1 := InflateFastLocalPost prog gEnv m0 os0)
    (fun _ _ _ hp => hp) (fun _ _ _ _ _ _ _ hp => hp.1) ?_
  refine Zlib.Proof.vcFn_to_callWPTermSpec (specs := inffastCallSpecs h userExt)
    h.prog_fns_inflate_fast (inflateFastAnn_erase prog)
    (by
      intro p hp
      simp only [inffastTU_fn_inflate_fast, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ hp => hp.1.1⟩)
    (fun _ _ _ _ _ _ _ hle hblks hp => InflateFastLocalPost_ext hle hblks hp)
    ?_
    (inflate_fast_vcFn_local h userExt)
  intro m os args hpre _ pv hpv
  rcases hpre with ⟨_, strmPtr, start, _, _, _, _, _, _, _, _, rfl, htc, _⟩
  rcases htc with ⟨sb, soff, _, rfl, _⟩
  simp only [inffastTU_fn_inflate_fast, List.zip, List.zipWith, List.mem_cons,
    List.not_mem_nil, or_false] at hpv
  rcases hpv with rfl | rfl
  · exact Or.inr ⟨sb, soff, rfl⟩
  · exact ⟨start, rfl⟩

theorem inffastSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    InffastSpecs prog gEnv m0 os0 userExt :=
  ⟨inflate_fast_spec h userExt⟩

end Zlib.Proof
