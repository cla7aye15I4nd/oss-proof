import Zlib.Proof.Infback.Main.Main23

/-!
# `Zlib.Proof.InfbackMain24` — `IbAfterStateW'` proved: statements 15..24, `IbCtx`, `IbLoopInv`, and
the hand-over to `IbTailOK`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- The `IbTailOK` return obligation gives the function-frame return postcondition. -/
theorem ib_retQ_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite userIn : BlockSet}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {args : List Val} {r : BitVec 32}
    {m_ret : Mem} {os_ret : OSState}
    (hp : ∃ owned' v',
        inflateBack_contract.post prog.tags owned v m args (.int .i32 r) m_ret v' ∧
        (∀ key k, (key, k) ∈ v.streams →
          (args[0]? ≠ some (.ptr key.1 key.2) ∨
            (match inflateBack_contract.paramTys[0]?.map CTy.unqual with
             | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
          m_ret.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s"))) ∧
        ZlibInv prog gEnv m0 os0 v' owned' m_ret os_ret ∧
        OwnershipStep m m_ret owned owned' ∧
        OSStepPreserved m os os_ret ∧
        FramePreserved m m_ret (fun b =>
          owned b ∨ owned' b ∨
          inflateBack_contract.modSet prog.tags owned v m args b ∨
          (userWrite b ∨ userIn b) ∨ b = os.errnoBlk ∨
          os.strerrorBlk = some b ∨ os_ret.strerrorBlk = some b) ∧
        NoHeapLeak m m_ret owned' ∧
        (v'.isEmpty → ∀ b, ¬ owned' b)) :
    IbPostC (IbRetQ prog gEnv m0 os0 userWrite userIn v owned m os args) m os args (.int .i32 r) m_ret os_ret := by
  intro m'' hb hle
  obtain ⟨owned', v', hpost, hnt, hInv', hof, hos, hfp, hnhl, hemp⟩ := hp
  refine ⟨_, castVal_int_self m'' .i32 _, owned', v', by simpa [Zlib.Infback.inflateBack_contract] using hpost,
    fun key k hmem hnt' => by
      have hrb : m''.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
          m_ret.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
        simp [Mem.readBytes, hb key.1]
      exact hrb.trans (hnt key k hmem hnt'),
    ?_, ⟨hof.1, fun b hb₀ => (hof.2 b hb₀).imp (fun freed => (hb b).trans freed) id⟩, hos,
    ⟨fun b hs hna => (hb b).trans (hfp.1 b hs hna), fun b blk hn hs hna => hfp.2 b blk hn ((hb b).symm.trans hs) hna⟩,
    fun b blk hs hk => hnhl b blk ((hb b).symm.trans hs) hk, hemp⟩
  exact hInv'.roExt ⟨hle, fun b _ => hb b, fun b blk hge hs => by
    rw [hb, m_ret.fresh _ hge] at hs; cases hs⟩

theorem ib_readNat_of_rf {tags : TypeEnv} {m : Mem} {p : Val} {st f : String} {n : Nat} {ty : CTy}
    {b : BlockId} {off : Int64}
    (hrf : readField? tags m p st f = Sem.readVal tags m b off ty) (hty : ty.unqual = .int .u32)
    (h : readNatField? tags m p st f = some n) :
    ∃ bv : BitVec IntKind.u32.bits, Sem.readVal tags m b off ty = some (.int .u32 bv) ∧ bv.toNat = n := by
  unfold readNatField? at h
  rw [hrf] at h
  cases hr : Sem.readVal tags m b off ty with
  | none => simp [hr, bind, Option.bind] at h
  | some x =>
    obtain ⟨bv, rfl⟩ := ib_readVal_int_shape hty hr
    simp [hr, bind, Option.bind, IntKind.signed] at h
    exact ⟨bv, rfl, h⟩

theorem ib_readable_congr' {m1 m2 : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (h : Readable m1 (.ptr b off) len) (heq : m2.blocks b = m1.blocks b) :
    Readable m2 (.ptr b off) len := by
  rcases h with ⟨b', off', blk, hp, hb, hin, hby⟩
  cases hp
  exact ⟨b, off, blk, rfl, heq.trans hb, hin, hby⟩

set_option maxHeartbeats 4000000 in
/-- `IbAfterStateW'` holds: statements 15..24, then `IbCtx`, `IbCore`, `IbLoopInv`, `IbTailOK`. -/
theorem ibAfterStateW'_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    IbAfterStateW' prog gEnv m0 os0 userWrite userIn userExt := by
  intro hcell hheap htl v owned m os sb soff a1 a2 a3 a4 ibw hInv hcbp hpre hawt _ hmodStream hhas hibw hnowin strict W hm
    hbud Q cur env blks k regs stk mem nb hb lb cur1 env1 blks1 m1' kpB hk hret hpost hr
  have hsb_tc0 := (ib_arg_facts hInv hpre hawt hhas hibw).2.2.1
  obtain ⟨hown_st, hsb_not_own, _, ⟨inSym, rfl, hin1, hin2, hin3⟩, ⟨outSym, rfl, hout1, hout2, hout3⟩,
    hd2, hd4⟩ := ib_arg_facts hInv hpre hawt hhas hibw
  have hsb_unique : ∀ key k, (key, k) ∈ v.streams → key.1 = sb → key = (sb, soff) := by
    intro key k hmem hkb
    have hmod_sb : inflateBack_contract.modSet prog.tags owned v m
        [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4] key.1 := by
      dsimp only [inflateBack_contract, writesStream, writes]
      exact ⟨.ptr sb soff, .head _, by simp [PtrBlock, hkb]⟩
    rcases (hmodStream key k hmem hmod_sb).2 with harg | ⟨_, _, _, hmulti, _⟩
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at harg
      exact Prod.ext harg.1.symm harg.2.symm
    · exact False.elim (by simp [inflateBack_contract] at hmulti)
  obtain ⟨hdow, hdiw, hsafe, hnext0⟩ := hcbp
  have hpre' := hpre
  dsimp only [inflateBack_contract] at hpre'
  obtain ⟨hsr, _, hsep, _⟩ := hpre'
  obtain ⟨nIn, hrnin, hinput⟩ := hsr.2 (by simp)
  obtain ⟨avIn, hravin, hinR⟩ : ∃ avIn : Nat,
      (nIn ≠ .null → readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some avIn) ∧
      (avIn = 0 ∨ (Readable m nIn avIn ∧ DisjointFrom nIn (fun b => owned b ∨ PtrBlock (.ptr sb soff) = some b))) := by
    rcases hinput with hn | ⟨n, hr, hin⟩
    · exact ⟨0, fun h => (h hn).elim, Or.inl rfl⟩
    · exact ⟨n, fun _ => hr, hin⟩
  rcases hsep with hnull | hsep
  · cases hnull
  have hpost0 := hpost
  obtain ⟨hregs, hstk, _, hnb, hhb, hlb, _, hoth, hnbB, hhbB, hlbB⟩ := hpost0
  dsimp only at hregs hstk
  subst hregs hstk
  have hfresh : ∀ x, (m.blocks x).isSome = true → x ≠ nb ∧ x ≠ hb ∧ x ≠ lb := fun x hx =>
    ⟨fun e => (by rw [e, m.fresh nb hnb] at hx; cases hx),
     fun e => (by rw [e, m.fresh hb (Nat.le_trans hnb (Nat.le_of_lt hhb))] at hx; cases hx),
     fun e => (by rw [e, m.fresh lb (Nat.le_trans hnb (Nat.le_of_lt (Nat.lt_trans hhb hlb)))] at hx; cases hx)⟩
  have hmem_eq : ∀ x, (m.blocks x).isSome = true → mem.blocks x = m.blocks x := fun x hx =>
    hoth x (hfresh x hx).1 (hfresh x hx).2.1 (hfresh x hx).2.2
  let ctx : IbCtx := ibMkCtx h v owned userWrite userIn userExt m os hInv hsafe hdow hdiw hcell hheap sb soff ibw
    hhas hsb_unique hown_st hsb_not_own hsb_tc0 hibw hnowin (fun b hb' => hnext0 (.ptr sb soff) b rfl hb') inSym outSym a2 a4
    hin1 hin2 hin3 hout1 hout2 hout3 hd2 hd4 nb hb lb
    ⟨m.fresh nb hnb, m.fresh hb (Nat.le_trans hnb (Nat.le_of_lt hhb)), m.fresh lb (Nat.le_trans hnb (Nat.le_of_lt (Nat.lt_trans hhb hlb)))⟩
    ⟨Nat.ne_of_lt hhb, Nat.ne_of_lt (Nat.lt_trans hhb hlb), Nat.ne_of_lt hlb⟩
  have hf0 : IbFrame ctx mem os := ib_frame_entry (ctx := ctx) hpost
  -- block facts at `m`
  rcases hsb_tc0 with ⟨_, _, sblk, hinj_s, hsb0, _⟩; cases hinj_s
  obtain ⟨stblk, hstb0, _⟩ := hibw.1
  rcases hibw.2.2.2.2.2.1 with ⟨_, _, wblk, hinj_w, hwb0, _⟩; cases hinj_w
  have hsbm := hmem_eq sb (by simp [hsb0])
  have hstm := hmem_eq ibw.stBid (by simp [hstb0])
  have hwinm := hmem_eq ibw.winBid (by simp [hwb0])
  have hss0 : IbSbSt ctx mem :=
    ⟨TypedCell.congr_block hsbm ctx.hsb_tc,
     InflateBackInv.congr_blocks hstm (Writable.congr_block hwinm hibw.2.2.2.2.2.1)
      ⟨readField?_congr_block _ hsbm, readField?_congr_block _ hsbm,
       readField?_congr_block _ hsbm, readField?_congr_block _ hsbm⟩ hibw⟩
  have hord : prog.fnStatics "inflateBack" =
      [("order", ctx.b_ord, .array (.const_ (.int .u16)) (some 19))] := ctx.hord_lu
  have hbase : prog.fnStatics "inflateBack" ++ prog.globalEnv = ctx.baseEnv := by
    rw [hord, h.globalEnv_eq]; rfl
  rw [hbase] at hk hr
  have hok := zStreamLayoutOK_of_init h
  have hne_sb_st : sb ≠ ibw.stBid := ctx.blocks_disj.1
  have hne_sb_win : sb ≠ ibw.winBid := ctx.blocks_disj.2.1
  have hne_win_st : ibw.winBid ≠ ibw.stBid := ctx.blocks_disj.2.2
  -- 15: `strm->msg = Z_NULL;`
  obtain ⟨m2, hwr2, hmut2⟩ := ib_write_msg hss0
  have hss2 := hss0.step_sb hmut2 (Or.inl (by omega))
  have hf2 := hf0.step_memMutRange hmut2 (Or.inl rfl)
  rw [show infbackFnStmts.drop 15 = (AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "strm").arrow "msg")
      (CExpr.lit 0))).erase :: infbackFnStmts.drop 16 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _
    (fun s2 => s2 = ⟨(ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), ctx.stkEnv, m2, os⟩) hk hr
    (p15 rfl hok ⟨sblk, hsbm.trans hsb0⟩ hwr2 rfl) ?_
  rintro cur2 s2 env2 blks2 mm2 hr2 rfl
  -- 16: `state->mode = TYPE;`
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr3, hrd3, hmut3⟩ :=
    writeVal_state_scalar (ctx := ctx) hss2.2 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 16191)) (by rw [hsz_m]; decide) ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut3
  have hwh2 := hss2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hss3 := hss2.step_st hmut3 (Or.inl (by decide))
    (by rw [ib_st_readNat_unch hss2 hmut3 "whave" 76 (by zlib_schema_field_tac) (by decide) (Or.inr (by decide))]
        exact hwh2)
  have hf3 := hf2.step_memMutRange hmut3 (Or.inr (Or.inl rfl))
  have hfl_mode : fieldLayout? prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  rw [show infbackFnStmts.drop 16 = (AnnStmt.expr (ibSetMode "TYPE")).erase :: infbackFnStmts.drop 17 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _
    (fun s2 => s2 = ⟨(ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), ctx.stkEnv, m3, os⟩) hk hr2
    (p16 rfl rfl rfl (ib_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (enumConst_TYPE_ctx h.prog_tags_eq) hfl_mode ⟨_, (hmut2.2.1 _ hne_sb_st.symm).trans (hstm.trans hstb0)⟩
      hwr3 rfl) ?_
  rintro cur3 s3 env3 blks3 mm3 hr3 rfl
  -- 17: `state->last = 0;`
  obtain ⟨m4, hwr4, hrd4, hmut4⟩ :=
    writeVal_state_scalar (ctx := ctx) hss3.2 12 (.int .i32) (Sem.ofIntCast .i32 0)
      (by rw [sizeofTy_int]; decide) ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut4
  have hss4 := hss3.step_st hmut4 (Or.inl (by decide))
    (by rw [ib_st_readNat_unch hss3 hmut4 "whave" 76 (by zlib_schema_field_tac) (by decide) (Or.inr (by decide))]
        rw [ib_st_readNat_unch hss2 hmut3 "whave" 76 (by zlib_schema_field_tac) (by decide) (Or.inr (by decide))]
        exact hwh2)
  have hf4 := hf3.step_memMutRange hmut4 (Or.inr (Or.inl rfl))
  have hfl_last : fieldLayout? prog.tags (.structTy "inflate_state") "last" = some (12, .int .i32) :=
    (inflateStateLayoutOK_of_init h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "last" = some _)
  obtain ⟨stb3, hstb3, _⟩ := hss3.2.1
  rw [show infbackFnStmts.drop 17 = (AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "last")
      (CExpr.lit 0))).erase :: infbackFnStmts.drop 18 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _
    (fun s2 => s2 = ⟨(ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), ctx.stkEnv, m4, os⟩) hk hr3
    (p_st_lit0 (fld := "last") (off := 12) (k := .i32) rfl hfl_last ⟨_, hstb3⟩ hwr4 rfl) ?_
  rintro cur4 s4 env4 blks4 mm4 hr4 rfl
  -- 18: `state->whave = 0;`
  obtain ⟨m5, hwr5, hrd5, hmut5⟩ :=
    writeVal_state_scalar (ctx := ctx) hss4.2 76 (.int .u32) (Sem.ofIntCast .u32 0)
      (by rw [sizeofTy_int]; decide) ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  rw [sizeofTy_int] at hmut5
  have hrd5' : Sem.readVal ctx.prog.tags m5 ctx.ibw.stBid (Int64.ofNat 76) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 0)) := by rw [hrd5]; rfl
  have hss5 := hss4.step_st hmut5 (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
    ⟨0, ib_readNat_of_readVal_u32 "whave" 76 (by zlib_schema_field_tac) (by decide) hrd5', Nat.zero_le _⟩
  have hf5 := hf4.step_memMutRange hmut5 (Or.inr (Or.inl rfl))
  have hfl_wh : fieldLayout? prog.tags (.structTy "inflate_state") "whave" = some (76, .int .u32) :=
    ib_fl_u32 ctx "whave" 76 (by zlib_schema_field_tac)
  obtain ⟨stb4, hstb4, _⟩ := hss4.2.1
  rw [show infbackFnStmts.drop 18 = (AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "state").arrow "whave")
      (CExpr.lit 0))).erase :: infbackFnStmts.drop 19 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _
    (fun s2 => s2 = ⟨(ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), ctx.stkEnv, m5, os⟩) hk hr4
    (p_st_lit0 (fld := "whave") (off := 76) (k := .u32) rfl hfl_wh ⟨_, hstb4⟩ hwr5 rfl) ?_
  rintro cur5 s5 env5 blks5 mm5 hr5 rfl
  -- sb facts at `m5`
  have hsb_inb : 0 ≤ soff.toInt ∧ soff.toInt.toNat + 112 ≤ sblk.size := by
    rcases ctx.hsb_tc with ⟨_, _, sblk', hinj', hsb', _, hsin', _⟩; cases hinj'
    have : sblk' = sblk := by
      have e := hsb'; change m.blocks sb = some sblk' at e; rw [hsb0] at e; injection e with e; exact e.symm
    subst this
    have hbnd := inBounds_iff.mp hsin'
    have hsz112 : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init ctx.h).sizeEq
    rw [hsz112] at hbnd; exact hbnd
  have hmut2' : MemMutRange mem m2 sb (soff.toInt.toNat + 48) (soff.toInt.toNat + 56) := hmut2
  have hsb_m5 : m5.blocks sb = m2.blocks sb :=
    ((hmut5.2.1 _ hne_sb_st).trans (hmut4.2.1 _ hne_sb_st)).trans (hmut3.2.1 _ hne_sb_st)
  have hsb_rd : ∀ (off sz : Nat) (ty : CTy), sizeofTy prog.tags ty = sz → off + sz ≤ 48 →
      ∀ mm, mm.blocks sb = m2.blocks sb →
      Sem.readVal prog.tags mm sb (ctx.sOff off) ty = Sem.readVal prog.tags m sb (ctx.sOff off) ty := by
    intro off sz ty hsz hle mm hmm
    have hoff : (ctx.sOff off).toInt = soff.toInt + (off : Int) := ctx.sOff_toInt (off := off) (by omega)
    have htn : (ctx.sOff off).toInt.toNat = soff.toInt.toNat + off := ctx.sOff_toInt_toNat (off := off) (by omega)
    rw [readVal_eq_of_blocks_eq _ hmm,
      readVal_eq_of_memMutRange_disjoint_ib hmut2' (hsbm.trans hsb0) (by rw [hoff]; omega)
        (by rw [htn, hsz]; omega) (Or.inr (by rw [htn, hsz]; omega)),
      readVal_eq_of_blocks_eq _ hsbm]
  -- 19: `next = strm->next_in;`
  have hrn0 : Sem.readVal prog.tags m sb (ctx.sOff 0)
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some nIn :=
    (readField?_z_stream_eq (ctx := ctx) (m := m) (fld := "next_in")
      (fd := ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩)
      (by zlib_schema_field_tac)).symm.trans hrnin
  have hnshape := ib_readVal_ptr_shape rfl hrn0
  have hrn5 := (hsb_rd 0 8 _ (sizeofTy_ptr _ _) (by decide) m5 hsb_m5).trans hrn0
  obtain ⟨nblk, hnbm, hnk, hnp, hnsz, hnal⟩ := hnbB
  change mem.blocks nb = some nblk at hnbm
  have hnb_m5 : m5.blocks nb = some nblk := by
    have h1 : nb ≠ ibw.stBid := fun e => (hfresh ibw.stBid (by simp [hstb0])).1 e.symm
    have h2 : nb ≠ sb := fun e => (hfresh sb (by simp [hsb0])).1 e.symm
    rw [hmut5.2.1 _ h1, hmut4.2.1 _ h1, hmut3.2.1 _ h1, hmut2.2.1 _ h2]
    exact hnbm
  have hsz_nx : sizeofTy prog.tags u8ConstPtrTy = 8 := sizeofTy_ptr _ _
  have hal_nx : alignofTy prog.tags u8ConstPtrTy = 8 := by unfold alignofTy alignofAux; rfl
  rw [hsz_nx] at hnsz
  rw [hal_nx] at hnal
  have hin_nx : Mem.inBounds nblk 0 (sizeofTy prog.tags u8ConstPtrTy) = true := by
    rw [inBounds_iff, hsz_nx, hnsz]; decide
  have hnal8 : nblk.align = 8 := by rw [hnal]; rfl
  have hba_n := nblk.baseAligned
  rw [hnal8] at hba_n
  have hal_nx_ok : Mem.isAligned nblk 0 (alignofTy prog.tags u8ConstPtrTy) = true := by
    unfold Mem.isAligned
    rw [hal_nx]
    have h0i : (0 : Int64).toInt = 0 := rfl
    rw [h0i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  obtain ⟨m6, hwr6, hrd6, hmut6⟩ := writeVal_scalar_some_readVal_memMut (tags := prog.tags)
    (ty := u8ConstPtrTy) (v := nIn) hnb_m5 hnp hin_nx hal_nx_ok rfl hnshape
  rw [hsz_nx] at hmut6
  have hnb_ne := hfresh sb (by simp [hsb0])
  have hnst_ne := hfresh ibw.stBid (by simp [hstb0])
  have hnw_ne := hfresh ibw.winBid (by simp [hwb0])
  have hss6 := hss5.step_other hmut6 (fun e => hnb_ne.1 e.symm) (fun e => hnst_ne.1 e.symm)
    (fun e => hnw_ne.1 e.symm)
  have hf6 := hf5.step_memMutRange hmut6 (Or.inr (Or.inr (Or.inr (by
    show nb ∈ [lb, hb, nb]; simp))))
  rw [show infbackFnStmts.drop 19 = (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "next")
      ((CExpr.var "strm").arrow "next_in"))).erase :: infbackFnStmts.drop 20 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _
    (fun s2 => s2 = ⟨(ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state")), ctx.stkEnv, m6, os⟩) hk hr5
    (p19 rfl rfl rfl hok ⟨_, hsb_m5.trans ((hmut2.2.2 sblk (hsbm.trans hsb0)).choose_spec.1)⟩ ⟨_, hnb_m5⟩
      hrn5 hnshape hwr6 rfl) ?_
  rintro cur6 s6 env6 blks6 mm6 hr6 rfl
  -- 20: `have = next != Z_NULL ? strm->avail_in : 0;`
  have hrfav : readField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" =
      Sem.readVal prog.tags m sb (ctx.sOff 8) (.typedef "uInt" (.int .u32)) :=
    readField?_z_stream_eq (ctx := ctx) (m := m) (fld := "avail_in")
      (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩) (by zlib_schema_field_tac)
  obtain ⟨av, hra, hav⟩ : ∃ av : BitVec 32,
      (nIn ≠ .null → Sem.readVal prog.tags m sb (ctx.sOff 8) (.typedef "uInt" (.int .u32)) = some (.int .u32 av)) ∧
      (nIn ≠ .null → av.toNat = avIn) := by
    by_cases hn : nIn = .null
    · exact ⟨0, fun h => (h hn).elim, fun h => (h hn).elim⟩
    · obtain ⟨av, hr, he⟩ := ib_readNat_of_rf hrfav rfl (hravin hn)
      exact ⟨av, fun _ => hr, fun _ => he⟩
  have hsb_m6 : m6.blocks sb = m2.blocks sb := (hmut6.2.1 _ hnb_ne.1).trans hsb_m5
  have hra6 := fun (hn : nIn ≠ .null) => (hsb_rd 8 4 (.typedef "uInt" (.int .u32)) (by rw [← sizeofTy_unqual]; exact sizeofTy_int _ _)
    (by decide) m6 hsb_m6).trans (hra hn)
  have hsb2 := (hmut2.2.2 sblk (hsbm.trans hsb0)).choose_spec.1
  obtain ⟨nblk6, hnb6, hmeta6, _⟩ := hmut6.2.2 nblk hnb_m5
  let hvB : BitVec 32 := if nIn = .null then 0 else av
  rw [show infbackFnStmts.drop 20 = (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "have")
      ((CExpr.binary BinOp.ne (CExpr.var "next") (CExpr.lit 0)).cond ((CExpr.var "strm").arrow "avail_in")
        (CExpr.lit 0)))).erase :: infbackFnStmts.drop 21 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _
    (fun s2 => s2 = ⟨((ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state"))).set "have" (.int .u32 hvB) (.int .u32),
      ctx.stkEnv, m6, os⟩) hk hr6
    (p20 rfl rfl rfl rfl ⟨_, hnb6⟩ hrd6 hnshape hok ⟨_, hsb_m6.trans hsb2⟩ hra6
      (fun hn => by simp only [hvB, hn, ↓reduceIte] <;> rfl)
      (fun hn => by simp only [hvB, hn, ↓reduceIte] <;> rfl)) ?_
  rintro cur7 s7 env7 blks7 mm7 hr7 rfl
  -- 21, 22: `hold = 0; bits = 0;`
  rw [show infbackFnStmts.drop 21 = (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "hold")
      (CExpr.lit 0))).erase :: infbackFnStmts.drop 22 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _ (fun s2 => s2 = _) hk hr7 (vc_reg_lit0 rfl rfl) ?_
  rintro cur8 s8 env8 blks8 mm8 hr8 rfl
  rw [show infbackFnStmts.drop 22 = (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "bits")
      (CExpr.lit 0))).erase :: infbackFnStmts.drop 23 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _ (fun s2 => s2 = _) hk hr8 (vc_reg_lit0 rfl rfl) ?_
  rintro cur9 s9 env9 blks9 mm9 hr9 rfl
  -- 23: `put = state->window;`
  have hfl_win : fieldLayout? prog.tags (.structTy "inflate_state") "window" = some (88, .ptr (.int .u8)) :=
    (inflateStateLayoutOK_of_init h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "window" = some _)
  have hrdw : Sem.readVal prog.tags m6 ibw.stBid (Int64.ofNat 88) (.ptr (.int .u8)) =
      some (.ptr ibw.winBid ibw.winOff) :=
    (readField?_inflate_state_eq (ctx := ctx) (m := m6) (fld := "window")
      (fd := ⟨"window", 88, .ptr (.int .u8), 8, 8⟩) (by zlib_schema_field_tac)).symm.trans
      hss6.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨stb6, hstb6, _⟩ := hss6.2.1
  rw [show infbackFnStmts.drop 23 = (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "put")
      ((CExpr.var "state").arrow "window"))).erase :: infbackFnStmts.drop 24 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _ (fun s2 => s2 = _) hk hr9
    (p23 rfl rfl hfl_win ⟨_, hstb6⟩ hrdw rfl) ?_
  rintro cur10 s10 env10 blks10 mm10 hr10 rfl
  -- 24: `left = state->wsize;`
  have hrfws : readField? prog.tags m6 (.ptr ibw.stBid 0) "inflate_state" "wsize" =
      Sem.readVal prog.tags m6 ibw.stBid (Int64.ofNat 72) (.int .u32) :=
    readField?_inflate_state_eq (ctx := ctx) (m := m6) (fld := "wsize")
      (fd := ⟨"wsize", 72, .int .u32, 4, 4⟩) (by zlib_schema_field_tac)
  obtain ⟨ws, hrdws, hwsN⟩ := ib_readNat_of_rf hrfws rfl hss6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [show infbackFnStmts.drop 24 = (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "left")
      ((CExpr.var "state").arrow "wsize"))).erase :: infbackFnStmts.drop 25 from rfl]
  refine wpMode_cons_nogoto hm (fun _ => none) _ _ (fun s2 => s2 = _) hk hr10
    (p24 rfl rfl (ib_fl_u32 ctx "wsize" 72 (by zlib_schema_field_tac)) ⟨_, hstb6⟩ hrdws rfl) ?_
  rintro cur11 s11 env11 blks11 mm11 hr11 rfl
  -- registers after statement 24
  have hpow32 : 2 ^ ibw.wbits < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by
    have := hibw.2.2.2.2.1; omega)
  have hws' : ws = BitVec.ofNat 32 (2 ^ ibw.wbits) := by
    apply BitVec.eq_of_toNat_eq
    rw [hwsN]; exact (Nat.mod_eq_of_lt hpow32).symm
  subst hws'
  have hvB' : BitVec.ofNat 32 hvB.toNat = hvB := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hR : (((((((ibDeclRegs ++ ibParamRegs [.ptr sb soff, .fnPtr inSym, a2, .fnPtr outSym, a4]).set "state"
      (.ptr ibw.stBid 0) (.ptr (.structTy "inflate_state"))).set "have" (.int .u32 hvB) (.int .u32)).set "hold"
      (.int .u64 (BitVec.ofInt IntKind.u64.bits 0)) (.int .u64)).set "bits"
      (.int .u32 (BitVec.ofInt IntKind.u32.bits 0)) (.int .u32)).set "put" (.ptr ibw.winBid ibw.winOff)
      (.ptr (.int .u8))).set "left" (.int .u32 (BitVec.ofNat 32 (2 ^ ibw.wbits))) (.int .u32)) =
      mkIbRegs ctx (ibRegsInit ctx hvB.toNat) := by
    rw [show (Val.int IntKind.u32 hvB) = Val.int .u32 (BitVec.ofNat 32 hvB.toNat) by rw [hvB']]
    first
      | rfl
      | simp [mkIbRegs, ibRegsInit, ibDeclRegs, ibParamRegs, infbackTU_fn_inflateBack, RegEnv.set]
  rw [hR] at hr11
  -- memory facts at `m6`
  have hst_ne_nb : ibw.stBid ≠ nb := hnst_ne.1
  have e6 : ∀ off ty, Sem.readVal ctx.prog.tags m6 ctx.ibw.stBid off ty =
      Sem.readVal ctx.prog.tags m5 ctx.ibw.stBid off ty :=
    fun off ty => readVal_eq_of_blocks_eq _ (hmut6.2.1 _ hst_ne_nb) off ty
  have h3' : Sem.readVal ctx.prog.tags m3 ctx.ibw.stBid (Int64.ofNat 8) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 16191)) := by simpa [Sem.readVal, CTy.unqual] using hrd3
  have hmode6 : Sem.readVal ctx.prog.tags m6 ctx.ibw.stBid 8 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 MODE_TYPE)) := by
    rw [show (8 : Int64) = Int64.ofNat 8 from rfl, e6,
      state_readVal_disj hss4.2 hmut5 8 (.int .u32) (by rw [sizeofTy_int]; decide)
        (Or.inl (by rw [sizeofTy_int]; decide)),
      state_readVal_disj hss3.2 hmut4 8 (.int .u32) (by rw [sizeofTy_int]; decide)
        (Or.inl (by rw [sizeofTy_int]; decide))]
    exact h3'
  have hlast6 : Sem.readVal ctx.prog.tags m6 ctx.ibw.stBid 12 (.int .i32) =
      some (.int .i32 (BitVec.ofNat 32 0)) := by
    rw [show (12 : Int64) = Int64.ofNat 12 from rfl, e6,
      state_readVal_disj hss4.2 hmut5 12 (.int .i32) (by rw [sizeofTy_int]; decide)
        (Or.inl (by rw [sizeofTy_int]; decide)), hrd4]
    rfl
  have hwhave6 : Sem.readVal ctx.prog.tags m6 ctx.ibw.stBid 76 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 0)) := by
    rw [show (76 : Int64) = Int64.ofNat 76 from rfl, e6]; exact hrd5'
  have hst6 := ib_stateAt_init hmode6 hlast6 hwhave6
  -- stack cells
  obtain ⟨hblk, hhbm, hhk, hhp, hhsz, hhal⟩ := hhbB
  obtain ⟨lblk, hlbm, hlk, hlp, hlsz, hlal⟩ := hlbB
  change mem.blocks hb = some hblk at hhbm
  change mem.blocks lb = some lblk at hlbm
  have hcell_eq : ∀ x, x ≠ nb → x ≠ sb → x ≠ ibw.stBid → m6.blocks x = mem.blocks x := by
    intro x h1 h2 h3
    rw [hmut6.2.1 _ h1, hmut5.2.1 _ h3, hmut4.2.1 _ h3, hmut3.2.1 _ h3, hmut2.2.1 _ h2]
  have hhb_ne_sb : hb ≠ sb := fun e => (hfresh sb (by simp [hsb0])).2.1 e.symm
  have hhb_ne_st : hb ≠ ibw.stBid := fun e => (hfresh ibw.stBid (by simp [hstb0])).2.1 e.symm
  have hlb_ne_sb : lb ≠ sb := fun e => (hfresh sb (by simp [hsb0])).2.2 e.symm
  have hlb_ne_st : lb ≠ ibw.stBid := fun e => (hfresh ibw.stBid (by simp [hstb0])).2.2 e.symm
  have hhb6 := (hcell_eq hb (Nat.ne_of_gt hhb) hhb_ne_sb hhb_ne_st).trans hhbm
  have hlb6 := (hcell_eq lb (Nat.ne_of_gt (Nat.lt_trans hhb hlb)) hlb_ne_sb hlb_ne_st).trans hlbm
  have hcode : ∀ (blk : Block), blk.kind = .stack → blk.perm = .rw →
      blk.size = max 1 (sizeofTy prog.tags codeCTy) → blk.align = max 1 (alignofTy prog.tags codeCTy) →
      blk.size = 4 ∧ blk.align = 2 ∧ blk.perm = .rw ∧ blk.kind = .stack ∧ blk.baseAddr.toNat % 2 = 0 := by
    intro blk hk hp hsz hal
    have ha : blk.align = 2 := by rw [hal, alignofTy_codeCTy]; rfl
    have hba := blk.baseAligned
    rw [ha] at hba
    exact ⟨by rw [hsz, sizeofTy_codeCTy]; rfl, ha, hp, hk, hba⟩
  have hstk6 : IbStkAt ctx m6 { next := nIn, here := none, last := none } := by
    have hba6 := nblk6.baseAligned
    have hal6 : nblk6.align = 8 := hmeta6.2.1.trans hnal8
    rw [hal6] at hba6
    exact ⟨⟨nblk6, hnb6, by rw [hmeta6.1, hnsz]; rfl, hal6, hmeta6.2.2.1.trans hnp,
        hmeta6.2.2.2.1.trans hnk, hba6⟩, hrd6,
      ⟨⟨hblk, hhb6, hcode hblk hhk hhp hhsz hhal⟩, fun _ h => absurd h (by simp)⟩,
      ⟨⟨lblk, hlb6, hcode lblk hlk hlp hlsz hlal⟩, fun _ h => absurd h (by simp)⟩⟩
  -- input buffer
  have hin6 : IbInBuf ctx m6 hvB.toNat nIn := by
    refine ⟨hnshape, ?_⟩
    by_cases hn : nIn = .null
    · left; simp [hvB, hn]
    · specialize hav hn
      specialize hravin hn
      have hvB_eq : hvB = av := by simp only [hvB, hn, ↓reduceIte] <;> rfl
      by_cases hav0 : av.toNat = 0
      · left; rw [hvB_eq]; exact hav0
      · right
        have havIn : avIn ≠ 0 := by rw [← hav]; exact hav0
        rcases hinR with h0 | ⟨hRd, hDJ⟩
        · exact absurd h0 havIn
        obtain ⟨ib, io, iblk, hp, hib, hin_ib, hby⟩ := hRd
        have hib_some : (m.blocks ib).isSome = true := by simp [hib]
        have hib_sb : ib ≠ sb := fun e => hDJ ib (by rw [hp]; rfl) (Or.inr (by rw [e]; rfl))
        have hib_st : ib ≠ ibw.stBid := fun e => hDJ ib (by rw [hp]; rfl) (Or.inl (e ▸ hown_st))
        have hib_win : ib ≠ ibw.winBid := by
          rcases hsep (.ptr ibw.stBid 0) hibw.2.2.2.2.2.2.1 with h0 | hsep'
          · exact absurd (h0 avIn hravin) havIn
          · intro e
            exact hsep' nIn hrnin (.ptr ibw.winBid ibw.winOff) hibw.2.2.2.2.2.2.2.2.2.2.1 ib
              (by rw [hp]; rfl) (by rw [e]; rfl)
        have hib6 : m6.blocks ib = m.blocks ib :=
          (hcell_eq ib (hfresh ib hib_some).1 hib_sb hib_st).trans (hmem_eq ib hib_some)
        refine ⟨Nat.pos_of_ne_zero (by rw [hvB_eq]; exact hav0), ib, io, hp, ?_, hib_win, hib_sb, hib_st, ?_, ?_⟩
        · rw [hvB_eq]
          have hr6 := ib_readable_congr' ⟨ib, io, iblk, rfl, hib, hin_ib, hby⟩ hib6
          rw [← hav] at hr6
          exact hr6
        · obtain ⟨h1, h2, h3⟩ := hfresh ib hib_some
          show ib ∉ [lb, hb, nb]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨h3, h2, h1⟩
        · exact hnext0 (.ptr sb soff) ib rfl (by rw [hrnin, hp]; rfl)
  have hcore := ib_core_init (ctx := ctx) (strict := strict) (os := os) hf6 hss6 hbud hst6 hstk6 hin6 hvB.isLt
  exact htl ctx (s := ⟨mkIbRegs ctx (ibRegsInit ctx hvB.toNat), ctx.stkEnv, m6, os⟩) hm hk hr11
    (ib_loopInv_init hcore) ⟨_, _, _, _, rfl⟩
    (fun r m_ret os_ret hp => by rw [hret]; exact ib_retQ_of_tail hp)

end Zlib.Proof.Infback
