import Zlib.Proof.Deflate.Stored.Tail.X

/-!
# `deflate_stored` A1 sub-segment a: `used >= w_size` (`Zlib.Proof.DeflateStoredTailY`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsAaM : AnnStmt := .expr (.assign .eq ((CExpr.var "s").arrow "matches") (.lit 2))
def dsAaCpy : AnnStmt := .expr ((CExpr.var "memcpy").call
  [(CExpr.var "s").arrow "window",
   CExpr.binary .sub (((CExpr.var "s").arrow "strm").arrow "next_in") ((CExpr.var "s").arrow "w_size"),
   (CExpr.var "s").arrow "w_size"])
def dsAaSs : AnnStmt := .expr (.assign .eq ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "w_size"))
def dsAaIns : AnnStmt := .expr (.assign .eq ((CExpr.var "s").arrow "insert") ((CExpr.var "s").arrow "strstart"))

theorem dsA1a_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsA1a prog gEnv m0 os0 = .block [dsAaM, dsAaCpy, dsAaSs, dsAaIns] := rfl

/-! ## Frame steps for a write into one heap block -/

theorem ds_le_step {mE m m' : Mem} {os : OSState} {bb : BlockId} {lo hi : Nat} {S : BlockId → Prop}
    (hle : ∃ mr mb, LocalEffect mE m os os mr mb (fun _ => False) (fun _ => False) ∧
      ∀ b, (TouchesBlock mr b ∨ mb b) → S b)
    (hmut : MemMutRange m m' bb lo hi) (hbs : (m.blocks bb).isSome = true) (hS : S bb) :
    ∃ mr mb, LocalEffect mE m' os os mr mb (fun _ => False) (fun _ => False) ∧
      ∀ b, (TouchesBlock mr b ∨ mb b) → S b := by
  obtain ⟨mr, mb, hle, hsub⟩ := hle
  have ht := hle.trans (LocalEffect.of_memMutRange (os := os) hmut hbs)
  have hf : (fun b => False ∨ (False ∧ (mE.blocks b).isSome = true)) = fun _ => False :=
    funext fun _ => propext ⟨fun h => by simp at h, fun h => h.elim⟩
  rw [hf] at ht
  refine ⟨mr ++ [(bb, lo, hi)], mb, LocalEffect.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_ ht, ?_⟩
  · rintro b (h | h | ⟨_, h⟩)
    · exact h
    · exact h.elim
    · exact h.elim
  · rintro b (⟨h, _⟩ | h) <;> exact h.elim
  · intro b h
    rcases h with ⟨r, hr, hrb⟩ | h
    · rcases List.mem_append.mp hr with hr | hr
      · exact hsub b (Or.inl ⟨r, hr, hrb⟩)
      · simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hS
    · exact hsub b (Or.inr h)

theorem ds_fr_step {mE m m' : Mem} {bb : BlockId} {P : BlockId → Prop} (hfr : FramePreserved mE m P)
    (heq : ∀ x, x ≠ bb → m'.blocks x = m.blocks x) (hP : P bb) : FramePreserved mE m' P :=
  ⟨fun b hs hna => by rw [heq b (fun e => hna (e ▸ hP))]; exact hfr.1 b hs hna,
   fun b blk h0 h1 hna => by rw [heq b (fun e => hna (e ▸ hP))] at h1; exact hfr.2 b blk h0 h1 hna⟩

theorem ds_stk_step {mE m m' : Mem} {bb : BlockId} {lo hi : Nat} {Q : BlockSet} {blk : Block}
    (hstk : StackPostPreserved mE m Q) (hmut : MemMutRange m m' bb lo hi) (hbb : m.blocks bb = some blk)
    (hk : blk.kind = .heap) : StackPostPreserved mE m' Q := by
  refine ⟨Nat.le_trans hstk.1 hmut.1, fun b blk0 hb hk0 => ?_⟩
  obtain ⟨h1, blk', hb', hk'⟩ := hstk.2 b blk0 hb hk0
  by_cases hbs : b = bb
  · subst hbs; rw [hbb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
  · rw [hmut.2.1 b hbs]; exact ⟨h1, blk', hb', hk'⟩

theorem ds_nhl_step {mE m m' : Mem} {bb : BlockId} {lo hi : Nat} {F : BlockSet} {blk : Block}
    (hnl : NoHeapLeak mE m F) (hmut : MemMutRange m m' bb lo hi) (hbb : m.blocks bb = some blk)
    (hk : blk.kind = .heap) : NoHeapLeak mE m' F := by
  intro b blk0 hb hk0
  by_cases hbs : b = bb
  · subst hbs; exact hnl _ blk hbb hk
  · rw [hmut.2.1 b hbs] at hb; exact hnl b blk0 hb hk0

/-- `DsTailSt` across a write into the window followed by a write into the `internal_state` block. -/
theorem ds_tailSt_two {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m m1 m2 : Mem} {os : OSState}
    {stBid winBid : BlockId} {flush : BitVec 32} {lo1 hi1 lo2 hi2 : Nat}
    (hT : DsTailSt prog gEnv m0 os0 mE m os stBid flush)
    (hwinR : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hmutW : MemMutRange m m1 winBid lo1 hi1) (hmutS : MemMutRange m1 m2 stBid lo2 hi2)
    (hinv' : ∀ (dw : DeflateWitness) sb soff, stBid = dw.stBid →
      DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hfix : ∀ fld, fld ∈ dsTailFixed →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) :
    DsTailSt prog gEnv m0 os0 mE m2 os stBid flush := by
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  obtain ⟨_, _, wblk, _, hwin0, hwb, _, _, _, _, _⟩ := ds_inv_win2 hinv
  have ew := Option.some.inj (hwin0.symm.trans hwinR)
  simp only [Val.ptr.injEq, and_true] at ew
  subst ew
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hown : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hownW : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have heq : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → m2.blocks x = m.blocks x :=
    fun x h1 h2 => (hmutS.2.1 x h1).trans (hmutW.2.1 x h2)
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (e ▸ hown)
  have hsbneW : sb ≠ dw.winBid := fun e => hsbo (e ▸ hownW)
  have hsbE := heq sb hsbne hsbneW
  obtain ⟨sblk, hsblk, hsk, hsp, _, _⟩ := hinv.1.2.1
  have hsblk1 : m1.blocks dw.stBid = some sblk := (hmutW.2.1 _ hSW).trans hsblk
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    hwin', ⟨wb0, hwb0, hwk, hwp, _, _⟩, _⟩
  have ewb : wb0 = wblk := Option.some.inj (hwb0.symm.trans hwb)
  subst wb0
  have hz : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbE
  have hzN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld => by unfold readNatField?; rw [hz]
  have hnot : ∀ b, b ∉ dw.ownedList → m2.blocks b = m.blocks b :=
    fun b hb => heq b (fun e => hb (e ▸ hown)) (fun e => hb (e ▸ hownW))
  have hinblk : ∀ b, PtrBlock nInE = some b → aInE ≠ 0 → m2.blocks b = m.blocks b := by
    intro b hb hne
    rcases hinE with h0 | ⟨hd, _⟩
    · exact absurd h0 hne
    · exact hnot b (fun hm => hd b hb (Or.inl hm))
  have houtblk : 0 < aOE → ∀ b, PtrBlock nOE = some b → m2.blocks b = m.blocks b :=
    fun hpos b hb => hnot b (fun hm => (ds_or0 hdisjO hpos) b hb (Or.inl hm))
  have hblkI : ∀ b, PtrBlock nIn = some b → PtrBlock nInE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aIn aInE with h1 | h1
    · obtain ⟨ib, ioff, f1, f2, _⟩ := hnil h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnie (by omega)]; exact hb
  have hblkO : ∀ b, PtrBlock nOut = some b → PtrBlock nOE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aOut aOE with h1 | h1
    · obtain ⟨ob, ooff, f1, f2, _, _⟩ := hnol h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnoe (by omega)]; exact hb
  have hle' := ds_le_step (ds_le_step hleE hmutW (by rw [hwb]; rfl) (Or.inr (Or.inl hownW))) hmutS
    (by rw [hsblk1]; rfl) (Or.inr (Or.inl hown))
  refine ⟨ds_lib_memMut (ds_lib_memMut hlib hmutW ⟨wblk, hwb, hwp⟩) hmutS ⟨sblk, hsblk1, hsp⟩, dw, sb, soff,
    nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, rfl,
    hpreE, hstrmE, rniE, raiE, rnoE, raoE, ds_typedCell_congr hsbE htc, hinv' dw sb soff rfl hinv,
    (hz _).trans rni, (hzN _).trans rai, (hz _).trans rno, (hzN _).trans rao, haIle, haOle, hnie,
    fun h1 => ?_, ?_, hnoe, fun h1 => ?_, ?_, fun fld hf => (hfix fld hf).trans (hfz fld hf),
    fun hA => (hacc hA).congr_block hsbE, (hz _).trans hmsg, hpor.trans (ds_por_of_eq hsbE),
    ds_fr_step (ds_fr_step hfr hmutW.2.1 (Or.inr (Or.inl hownW))) hmutS.2.1 (Or.inr (Or.inl hown)),
    ds_stk_step (ds_stk_step hstk hmutW hwb hwk) hmutS hsblk1 hsk,
    ds_nhl_step (ds_nhl_step hnl hmutW hwb hwk) hmutS hsblk1 hsk,
    hsbo, hdisjO, hinE, hle',
    ds_errno_congr hErrE (fun _ => heq _ (Ne.symm (ds_errno_ne_owned hlib hinv hown))
      (Ne.symm (ds_errno_ne_owned hlib hinv hownW)))⟩
  · obtain ⟨ib, ioff, f1, f2, f3⟩ := hnil h1
    exact ⟨ib, ioff, f1, f2, (hinblk ib (by rw [f1]; rfl) (by omega)).trans f3⟩
  · rcases hrdi with h0 | hr
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    right
    obtain ⟨b, off, blk, rfl, hb, hrest⟩ := hr
    exact readable_congr_block (hinblk b (hblkI b rfl) (by omega)) ⟨b, off, blk, rfl, hb, hrest⟩
  · obtain ⟨ob, ooff, f1, f2, f3, f4⟩ := hnol h1
    have hb := houtblk (by omega) ob (by rw [f1]; rfl)
    exact ⟨ob, ooff, f1, f2, by rw [f1] at f3 ⊢; exact readable_congr_block hb f3, f4.trans (ds_por_of_eq hb)⟩
  · rcases hwr with h0 | hw
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      · exact Or.inr (writable_congr_dr (fun b hb => houtblk (by omega) b (hblkO b hb)) hw)

/-! ## The A1a copy `zmemcpy(s->window, s->strm->next_in - s->w_size, s->w_size);` -/

theorem ds_aa_coerce {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {m : Mem} {b1 b2 : BlockId} {o1 o2 : Int64}
    {v : BitVec IntKind.u32.bits} {t1 t2 t3 : CTy} :
    Sem.coerceCallArgs m (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy
        (zlibExt_memcpy_iff_dw userExt)).paramTys
      (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic
      [(.ptr b1 o1, t1), (.ptr b2 o2, t2), (.int .u32 v, t3)] =
      some [.ptr b1 o1, .ptr b2 o2, .int .u64 (BitVec.ofNat 64 v.toNat)] := by
  have hp_m : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).paramTys =
      [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
  have hv_m : (memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)).variadic =
      false := rfl
  rw [hp_m, hv_m]
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    Sem.ofIntCast, IntKind.signed]

theorem ds_aa_cpy_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid winBid sb ib : BlockId} {soff : Int64} {wsz io : Nat} {wblk iblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hregmc : r.lookup "memcpy" = none)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hws : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat io)))
    (hwb : m.blocks winBid = some wblk) (hperm : wblk.perm = .rw) (hwsz : wsz ≤ wblk.size)
    (hib : m.blocks ib = some iblk) (hio : wsz ≤ io) (hiosz : io ≤ iblk.size)
    (hrd : Readable m (.ptr ib (Int64.ofNat (io - wsz))) wsz) (hne : ib ≠ winBid)
    (hk : ∀ m2, MemcpyPost m os [.ptr winBid (Int64.ofNat 0), .ptr ib (Int64.ofNat (io - wsz)),
        .int .u64 (BitVec.ofNat 64 wsz)] (.ptr winBid (Int64.ofNat 0)) m2 os →
      Kc.normal (SymState.mk r [] m2 os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r [] m os) dsAaCpy := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws
  have hwsT : (BitVec.ofNat IntKind.u32.bits wsz).toNat = wsz := ds_toNat_ofNat32 wsz hws32
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hszi := iblk.sizeLt; rw [ptrDiffLimit_val] at hszi
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr ib (Int64.ofNat io))
      (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_ (-(wsz : Int)) = some (.ptr ib (Int64.ofNat (io - wsz))) := by
    rw [ds_evalPtrAdd_u8 hib rfl hiosz (by omega) (by omega)]
    congr 3; omega
  have hto0 : (Int64.ofNat 0).toInt = 0 := rfl
  have hn64 : (BitVec.ofNat 64 wsz).toNat = wsz := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hwrit : Writable m (.ptr winBid (Int64.ofNat 0)) wsz :=
    ⟨winBid, _, wblk, rfl, hwb, hperm, inBounds_iff.mpr ⟨by rw [hto0]; omega, by rw [hto0]; simp; omega⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, hpre⟩ := memcpy_pre_of_readable_writable (os := os) hrd (Nat.le_refl _) hwrit hne hn64
  unfold dsAaCpy
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hregmc rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_memcpy]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_strm_ds h hsr (by decide) hstrm rfl (by decide) hni ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.sub == BinOp.eq) = false from rfl, show (BinOp.sub == BinOp.ne) = false from rfl, hwsT,
    hadd, Option.map]
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl, ds_aa_coerce h userExt, hwsT]
  dsimp only
  refine ⟨hpre, fun rv m2 os2 hpost => ?_⟩
  have hpost' := hpost
  obtain ⟨bd, bs, od, os_, n, hargs_mc, hrv, hos2, _⟩ := hpost'
  subst hos2
  have e := congrArg List.head? hargs_mc
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  subst hrv
  exact hk m2 hpost

theorem ds_aa_arith (o a b uN sz : Nat) (huN : uN = a - b) (hsz : o + a ≤ sz) :
    uN ≤ o + (a - b) ∧ o + (a - b) ≤ sz ∧
    ∀ j, o + (a - b) - uN ≤ j → j < o + (a - b) → j - o < a ∧ o + (j - o) = j := by
  refine ⟨by omega, by omega, fun j h1 h2 => ⟨by omega, by omega⟩⟩

theorem ds_aa_cast (x : Int) (a b : Nat) (hle : b ≤ a) (h0 : 0 ≤ x) :
    ((x.toNat + (a - b) : Nat) : Int) = x + ((a : Int) - b) := by omega

/-- The consumed input at the loop exit: `used` bytes before `next_in` are readable in the input block. -/
theorem ds_aa_input {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {s0 s3 : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used u : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hs0 : s0.stack = [])
    (hent : DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used)
    (hm : DsTailM1 prog gEnv m0 os0 s0 s3) (hu : s3.regs.lookup "used" = some (.int .u32 u, .int .u32))
    (hu0 : u ≠ 0) :
    ∃ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (ib : BlockId) (io : Nat) (iblk : Block),
      stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv s3.mem (.ptr sb soff) dw ∧
      readField? prog.tags s3.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags s3.mem (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat io)) ∧
      s3.mem.blocks ib = some iblk ∧ u.toNat ≤ io ∧ io ≤ iblk.size ∧
      (∀ j, io - u.toNat ≤ j → j < io → ∃ byte : UInt8, iblk.bytes j = .byte byte) ∧
      ib ∉ dw.ownedList ∧ ib ≠ sb := by
  have hm' := hm
  obtain ⟨s2, ⟨⟨_, _, hreg2, _, _⟩, _⟩, hm3, _, _, _, hregs3, u0, u', aI2, hu0r, hu', hueq, stB, sbA, soffA, hs0sB, hstrm2,
    hai2⟩ := hm'
  obtain ⟨_, _, hT⟩ := ds_m1_facts hr0 hs0 hm
  have eu : u' = u := ds_reg_u32_uniq hu' hu
  rw [eu] at hueq
  have hu0' : s0.regs.lookup "used" = some (.int .u32 used, .int .u32) := by rw [hr0]; rfl
  have eu0 : u0 = used := ds_reg_u32_uniq ((hreg2 "used" (by simp [dsLoopLocals])).symm.trans hu0r) hu0'
  subst eu0
  obtain ⟨_, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have hstrm3 := hinv.1.2.2.2.2.2.2.2.1
  have estB : stB = dw.stBid := by
    have := hs0sB.symm.trans (show s0.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) by rw [hr0]; rfl)
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst estB
  rw [← hm3] at hstrm2 hai2
  have es := Option.some.inj (hstrm2.symm.trans hstrm3)
  simp only [Val.ptr.injEq] at es
  obtain ⟨e1, e2⟩ := es
  subst sbA soffA
  have eai := Option.some.inj (hai2.symm.trans rai)
  subst aI2
  -- entry: `used = avail_in`
  obtain ⟨_, sbE0, soffE0, _, _, aIE0, hstrmE0, _, _, haiE0, _, husedE⟩ := hent
  have es0 := Option.some.inj (hstrmE0.symm.trans hstrmE)
  simp only [Val.ptr.injEq] at es0
  obtain ⟨e3, e4⟩ := es0
  subst sbE0 soffE0
  have eaE := Option.some.inj (haiE0.symm.trans raiE)
  subst eaE
  obtain ⟨hai32, _⟩ := ds_rf_u32 (zStreamLayoutOK_of_init h) rfl (by deflate_schema_field_tac) rfl rai
  have hAT := ds_toNat_ofNat32 aIn hai32
  have huN : u.toNat = aIE0 - aIn := by
    rw [hueq, ds_toNat_sub _ _ (by rw [husedE, hAT]; exact haIle), husedE, hAT]
  have hlt : aIn < aIE0 := by
    rcases Nat.lt_or_ge aIn aIE0 with h1 | h1
    · exact h1
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [huN]; show aIE0 - aIn = 0; omega)) hu0
  obtain ⟨ib, ioff0, f1, f2, f3⟩ := hnil hlt
  obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, nIE, nOE', aIE, aOE', hargsE, hspE, hstrmPE, _, _, _, hinvE, _, _, _, _, _, _, _, _, _, _,
    r_niE, r_aiE, r_noE, _, _, hwrE, _, hin_orE, _, _⟩, _⟩, stA, flA, hargsA, haccE⟩ := hpreE
  subst hstrmPE hspE
  have eE : dwE.stBid = dw.stBid := by
    have := (List.cons.inj hargsE).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eE]; exact hstrmE))
  simp only [Val.ptr.injEq] at esE
  obtain ⟨esE1, esE2⟩ := esE
  subst sbE soffE
  have ee1 := Option.some.inj (r_niE.symm.trans rniE)
  have ee2 := Option.some.inj (r_aiE.symm.trans raiE)
  subst nIE aIE
  rcases hin_orE with hE0 | ⟨hrdE, _⟩
  · omega
  obtain ⟨ib0, ioff0', blkE, hpE, hbE, hinEb, hbyE⟩ := hrdE
  rw [f1] at hpE
  simp only [Val.ptr.injEq] at hpE
  obtain ⟨e5, e6⟩ := hpE
  subst ib0 ioff0'
  obtain ⟨hE0', hEsz⟩ := inBounds_iff.mp hinEb
  rcases hinE with hE0 | ⟨hdE, _⟩
  · omega
  have hnS := hdE ib (by rw [f1]; rfl)
  have hio : ((ioff0.toInt.toNat + (aIE0 - aIn) : Nat) : Int) = ioff0.toInt + ((aIE0 : Int) - aIn) :=
    ds_aa_cast _ _ _ (Nat.le_of_lt hlt) hE0'
  obtain ⟨A1, A2, A3⟩ := ds_aa_arith ioff0.toInt.toNat aIE0 aIn u.toNat blkE.size huN hEsz
  refine ⟨dw, sb, soff, ib, ioff0.toInt.toNat + (aIE0 - aIn), blkE, rfl, hinv, hstrm3, ?_, by rw [f3]; exact hbE,
    A1, A2, fun j hj1 hj2 => ?_, fun hh => hnS (Or.inl hh), fun hh => hnS (Or.inr hh)⟩
  · rw [rni, f2, ds_int64_ofNat_eq_ofInt, hio]
  · obtain ⟨B1, B2⟩ := A3 j hj1 hj2
    obtain ⟨b, hb⟩ := hbyE (j - ioff0.toInt.toNat) B1
    rw [B2] at hb
    exact ⟨b, hb⟩

/-! ## A1a: the statements -/

/-- State after `matches = 2; zmemcpy(...); strstart = w_size; insert = strstart;` (`n`: registers at the block
entry). -/
def DsAa4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (n : Nat) (s : SymState) : Prop :=
  ∃ (sp : SymState) (u : BitVec IntKind.u32.bits) (m1 m2 m3 : Mem) (wsz : Nat) (dw : DeflateWitness) (sb : BlockId)
      (soff : Int64) (wblk : Block),
    DsA1Pre prog gEnv m0 os0 s0 sp u ∧ sp.stack = [] ∧ sp.regs.length = n ∧ s.regs = sp.regs ∧ s.stack = [] ∧
    s.os = sp.os ∧ stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv sp.mem (.ptr sb soff) dw ∧
    readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧ wsz ≤ u.toNat ∧
    sp.mem.blocks dw.winBid = some wblk ∧
    MemMutRange sp.mem m1 stBid 5928 5932 ∧
    readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "matches" = some 2 ∧
    (∀ fld, fld ≠ "matches" → readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags sp.mem (.ptr stBid 0) "internal_state" fld) ∧
    MemMutRange m1 m2 dw.winBid 0 wsz ∧ Readable m2 (.ptr dw.winBid (Int64.ofNat 0)) wsz ∧
    MemMutRange m2 m3 stBid 172 176 ∧
    readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "strstart" = some wsz ∧
    (∀ fld, fld ≠ "strstart" → readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld) ∧
    MemMutRange m3 s.mem stBid 5932 5936 ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "insert" = some wsz ∧
    (∀ fld, fld ≠ "insert" → readField? prog.tags s.mem (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld) ∧
    TypedCell prog.tags s.mem (.ptr stBid 0) (.structTy "internal_state")

/-- Obligation (A1a end, a pure state implication): the block exit after the A1a statements gives `DsA1Q`. -/
def DsTailA1aEndOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits)
    (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsAa4 prog gEnv m0 os0 s0 stBid n s → DsA1Q prog gEnv m0 os0 s0 stBid flush n (s.exitBlock n 0)

theorem dsTailA1aVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hEnd : DsTailA1aEndOk prog gEnv m0 os0) : DsTailA1aVC h userExt := by
  intro K s0 s stBid flush mb used u hr0 hs0 hent hpre hwle _
  obtain ⟨r, stk, m, os⟩ := s
  have hpre' := hpre
  obtain ⟨hm, hu, hu0⟩ := hpre'
  obtain ⟨hstk, hsr, hT⟩ := ds_m1_facts hr0 hs0 hm
  simp only at hstk hsr hT hu hwle
  subst hstk
  obtain ⟨dw, sb, soff, ib, io, iblk, hstd, hinv, hstrm, hni, hib, huio, hiosz, hbytesI, hibO, hibsb⟩ :=
    ds_aa_input h hr0 hs0 hent hm hu hu0
  simp only at hinv hstrm hni hib
  subst hstd
  have hm' := hm
  obtain ⟨s2, ⟨⟨_, _, hreg2, _, _⟩, _⟩, _, _, _, _, hregs3, _⟩ := hm'
  have hmc : r.lookup "memcpy" = none :=
    (hregs3 _ (by decide)).trans ((hreg2 _ (by simp [dsLoopLocals])).trans (by rw [hr0]; rfl))
  obtain ⟨_, dwT, sbT, soffT, _, _, _, _, _, _, _, _, hstdT, _, _, _, _, _, _, htc, hinvT, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT
  have edw : dwT = dw := ds_dw_unique hinvT.1 hinv.1 hstdT.symm
  subst dwT
  have esb := Option.some.inj (hinvT.1.2.2.2.2.2.2.2.1.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, e2⟩ := esb
  subst sbT soffT
  obtain ⟨wsz, wsA, _, _, _, hwz, hwsA, _, _, hws2, _, _, _, _⟩ := ds_inv_win hinv
  have hwle' := hwle wsz hwz
  obtain ⟨wsB, _, wblk, hwsB, hwin, hwb, hwbsz, _, _, _, _⟩ := ds_inv_win2 hinv
  have ewsAB : wsA = wsB := Option.some.inj (hwsA.symm.trans hwsB)
  have hwszb : wsz ≤ wblk.size := by omega
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, ⟨wb0, hwb0, _, hwp, _, _⟩, _⟩
  have ewb : wb0 = wblk := Option.some.inj (hwb0.symm.trans hwb)
  subst wb0
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hibS : ib ≠ dw.stBid := fun e => hibO (by simp [e, DeflateWitness.ownedList])
  have hibW : ib ≠ dw.winBid := fun e => hibO (by simp [e, DeflateWitness.ownedList])
  have hWS : dw.winBid ≠ dw.stBid := fun e => hnd.1.1 e.symm
  have zs := TypedCell.to_structAt_empty hokz htc
  have ss0 := TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss0
  have hlen0 : r.length = r.length := rfl
  rw [dsA1a_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  -- `s->matches = 2;`
  unfold dsAaM
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh0.s2
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fld := "matches") sh0.s2 (by deflate_schema_field_tac) rfl (by decide)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m1 _ hs1 hmut1 => ?_⟩
  have sh1 := sh0.step_writeField2 (fld := "matches") (by deflate_schema_field_tac) hs1 hmut1
  have hmt1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some 2 := by
    have hrf := sh1.s2.readField?_eq (fld := "matches") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readNatField?; rw [hrf]; rfl
  have hf1 : ∀ fld, fld ≠ "matches" → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    sh1.readField?_unchanged2 hcs rfl (by simp [hf])
  have hm1e : ∀ x, x ≠ dw.stBid → m1.blocks x = m.blocks x := hmut1.2.1
  -- `zmemcpy(s->window, s->strm->next_in - s->w_size, s->w_size);`
  dsimp only
  rw [vcStmtListGen_cons_mk]
  have hrd1 : Readable m1 (.ptr ib (Int64.ofNat (io - wsz))) wsz := by
    have hto := int64_ofNat_toInt_dw (n := io - wsz) (by have := iblk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
    refine ⟨ib, _, iblk, rfl, (hm1e ib hibS).trans hib, inBounds_iff.mpr ⟨by rw [hto]; omega,
      by rw [hto, Int.toNat_natCast]; omega⟩, fun i hi => ?_⟩
    rw [hto, Int.toNat_natCast]
    exact hbytesI _ (by omega) (by omega)
  refine ds_aa_cpy_stmt h userExt hsr hmc ((hf1 _ (by decide)).trans hwin)
    (by unfold readNatField? at hwz ⊢; rw [hf1 _ (by decide)]; exact hwz)
    ((hf1 _ (by decide)).trans hstrm) ((readField?_congr_block _ (hm1e sb hsb_st)).trans hni)
    ((hm1e _ hWS).trans hwb) hwp hwszb ((hm1e ib hibS).trans hib) (Nat.le_trans hwle' huio) hiosz hrd1 hibW
    (fun m2 hpost => ?_)
  have hn64 : (BitVec.ofNat 64 wsz).toNat = wsz := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := wblk.sizeLt; rw [ptrDiffLimit_val] at this; omega)
  have hto0 : (Int64.ofNat 0).toInt = 0 := rfl
  have hwrit1 : Writable m1 (.ptr dw.winBid (Int64.ofNat 0)) wsz :=
    ⟨dw.winBid, _, wblk, rfl, (hm1e _ hWS).trans hwb, hwp,
      inBounds_iff.mpr ⟨by rw [hto0]; omega, by rw [hto0]; simp; omega⟩⟩
  obtain ⟨bytes, bblk1, hbb1, _, hin_b1, hrd_mc, hlen_bytes, hconcr_bytes, _⟩ :=
    memcpy_pre_of_readable_writable (os := os) hrd1 (Nat.le_refl _) hwrit1 hibW hn64
  have hpost' := hpost
  obtain ⟨bd, bs, od, os_, nn, hargs_mc, _, _, hnext2, hother2, hwr2⟩ := hpost'
  injection hargs_mc with e0 t1; injection e0 with e_bd e_od
  injection t1 with e1' t2; injection e1' with e_bs e_os
  injection t2 with e2' _; have e_n := eq_of_heq (Val.int.inj e2').2
  subst bd od bs os_ nn
  obtain ⟨bblk2, hbb2, hwa2⟩ := hwr2 bblk1 bytes hbb1 hrd_mc
  obtain ⟨hmm2, hread_dst2, _⟩ := memcpy_post_facts hlen_bytes hconcr_bytes hbb1 hin_b1 hnext2 hother2 hbb2 hwa2
  have hmm2' : MemMutRange m1 m2 dw.winBid 0 wsz := by
    rw [hto0, show ((0 : Int)).toNat = 0 from rfl, Nat.zero_add] at hmm2; exact hmm2
  have hm2e : ∀ x, x ≠ dw.winBid → m2.blocks x = m1.blocks x := hother2
  have htcz2 := ds_typedCell_congr ((hm2e sb (fun e => hsbo (by simp [e, DeflateWitness.ownedList]))).trans
    (hm1e sb hsb_st)) htc
  have htcs2 := ds_typedCell_congr (hm2e _ (fun e => hWS e.symm)) (ds_structAt_typedCell sh1.s2)
  have zs2 := TypedCell.to_structAt_empty hokz htcz2
  have ss2 := TypedCell.to_structAt_empty hok htcs2
  have sh2 := SymHeap2.init (os := os) hsb_st zs2 ss2
  have hst2 : ∀ fld, readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun _ => readField?_congr_block _ (hm2e _ (fun e => hWS e.symm))
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hwz
  have hws_rf2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsz)) :=
    (hst2 _).trans ((hf1 _ (by decide)).trans hws_rf)
  -- `s->strstart = s->w_size;`
  dsimp only
  rw [vcStmtListGen_cons_mk]
  unfold dsAaSs
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh2.s2
    (by deflate_schema_field_tac) (by decide) ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf2 ?_
  refine StructAt.vc_write_match_at (fld := "strstart") sh2.s2 (by deflate_schema_field_tac) rfl (by decide)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m3 _ hs3 hmut3 => ?_⟩
  have sh3 := sh2.step_writeField2 (fld := "strstart") (by deflate_schema_field_tac) hs3 hmut3
  have hrfS3 := sh3.s2.readField?_eq (fld := "strstart") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hss3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some wsz := by
    unfold readNatField?; rw [hrfS3]
    simp only [bind, Option.bind, ofIntCast]
    exact congrArg some (by rw [ds_u32_cast_toNat, ds_toNat_ofNat32 wsz hws32])
  -- `s->insert = s->strstart;`
  dsimp only
  rw [vcStmtListGen_singleton_mk]
  unfold dsAaIns
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh3.s2
    (by deflate_schema_field_tac) (by decide) ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hrfS3 ?_
  refine StructAt.vc_write_match_at (fld := "insert") sh3.s2 (by deflate_schema_field_tac) rfl (by decide)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m4 _ hs4 hmut4 => ?_⟩
  have sh4 := sh3.step_writeField2 (fld := "insert") (by deflate_schema_field_tac) hs4 hmut4
  have hrfI4 := sh4.s2.readField?_eq (fld := "insert") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hrfS4 := sh4.s2.readField?_eq (fld := "strstart") rfl (by deflate_schema_field_tac)
    (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
  have hins4 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "insert" = some wsz := by
    unfold readNatField?; rw [hrfI4]
    simp only [bind, Option.bind, ofIntCast]
    exact congrArg some (by rw [ds_u32_cast_toNat, ds_u32_cast_toNat, ds_toNat_ofNat32 wsz hws32])
  refine hEnd s0 _ dw.stBid flush mb used r.length hr0 hs0 hent
    ⟨SymState.mk r [] m os, u, m1, m2, m3, wsz, dw, sb, soff, wblk, hpre, rfl, rfl, rfl, rfl, rfl, rfl, hinv, hwz,
      hwle', hwb, hmut1, hmt1, hf1, hmm2', hread_dst2, hmut3, hss3,
      fun fld hf => sh3.readField?_unchanged2 hcs rfl (by simp [hf]), hmut4, hins4, fun fld hf => ?_,
      ds_structAt_typedCell sh4.s2⟩
  by_cases hfs : fld = "strstart"
  · subst hfs; rw [hrfS4, hrfS3]
  · rw [sh4.readField?_unchanged2 hcs rfl (by simp [hf, hfs]), sh3.readField?_unchanged2 hcs rfl (by simp [hfs])]

end Zlib.Proof
