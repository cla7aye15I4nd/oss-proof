import Zlib.Proof.Deflate.Stored.Tail.Q

/-!
# `deflate_stored` C1 fill body: `read_buf(s->strm, s->window + s->strstart, have); s->strstart += have;
s->insert += MIN(have, s->w_size - s->insert);` (`Zlib.Proof.DeflateStoredTailR`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsF1 : AnnStmt := .expr ((CExpr.var "read_buf").call
  [(CExpr.var "s").arrow "strm", CExpr.binary .add ((CExpr.var "s").arrow "window") ((CExpr.var "s").arrow "strstart"),
   CExpr.var "have"])

def dsF2 : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "strstart") (.var "have"))

def dsF3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match dsC7Body prog gEnv m0 os0 with
  | .block [_, _, c] => c
  | _ => .nop

theorem dsC7Body_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsC7Body prog gEnv m0 os0 = .block [dsF1, dsF2, dsF3 prog gEnv m0 os0] := rfl

/-- `read_buf(s->strm, s->window + s->strstart, have);`, given the callee precondition. -/
theorem ds_fill_call_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid sb winBid : BlockId} {soff : Int64} {hv : BitVec IntKind.u32.bits} {ss : Nat} {wblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hhave : r.lookup "have" = some (.int .u32 hv, .int .u32))
    (hreg : r.lookup "read_buf" = none)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hwb : m.blocks winBid = some wblk) (hssz : ss ≤ wblk.size)
    (hpre : ReadBufPre prog gEnv m0 os0 m os [.ptr sb soff, .ptr winBid (Int64.ofNat ss), .int .u32 hv])
    (hk : ∀ rv m' os', FrozenReadBufPost prog gEnv m0 os0 m os
      [.ptr sb soff, .ptr winBid (Int64.ofNat ss), .int .u32 hv] rv m' os' → Kc.normal (SymState.mk r [] m' os')) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r [] m os) dsF1 := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr winBid (Int64.ofNat 0))
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (ss : Int) = some (.ptr winBid (Int64.ofNat ss)) := by
    rw [ds_evalPtrAdd_u8 hwb rfl (Nat.zero_le _) (by omega) (by omega)]
    congr 3; omega
  let frb := readBufSpec h userExt
  unfold dsF1
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos_read_buf ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_readBuf]; dsimp only [CallSpec.toCallContract]
  refine ⟨frb.sym_eq, frb.retTy_eq.symm, by rw [frb.paramTys_eq], frb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl, hssT,
    show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl, hadd, Option.map]
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hhave, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco3 : ∀ t1 t2, Sem.coerceCallArgs m frb.spec.paramTys frb.spec.variadic
      [(Val.ptr sb soff, t1), (Val.ptr winBid (Int64.ofNat ss), t2), (Val.int IntKind.u32 hv, CTy.int IntKind.u32)] =
      some [.ptr sb soff, .ptr winBid (Int64.ofNat ss), .int .u32 hv] := by
    intro t1 t2
    rw [frb.paramTys_eq, frb.variadic_eq]
    simp [deflateTU_fn_read_buf, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
      Sem.ofIntCast, IntKind.signed]
    exact congrArg _ (fw_ofNat_toNat32 _)
  rw [hco3]; dsimp only
  rw [frb.pre_eq, frb.post_eq]
  exact ⟨hpre, fun rv m' os' hpo => hk rv m' os' hpo⟩

theorem ds_fill_arith (ss ws bsz hvN ai : Nat) (h1 : hvN = min (ws - ss) ai) (h2 : ws ≤ bsz)
    (h3 : bsz < 2 ^ 63) (h4 : ss ≤ ws) :
    ss < 2 ^ 63 ∧ ss + min ai hvN ≤ bsz ∧ ss ≤ bsz := by
  omega

/-- The `read_buf` precondition at a `DsC1C` state with `have ≠ 0`. -/
theorem ds_fill_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {r : RegEnv} {m : Mem} {os : OSState}
    {hv : BitVec IntKind.u32.bits}
    (h3 : DsC1C prog gEnv m0 os0 s0 stBid flush (SymState.mk r [] m os))
    (hH : r.lookup "have" = some (.int .u32 hv, .int .u32)) :
    ∃ (sb : BlockId) (soff : Int64) (winBid : BlockId) (ss : Nat) (wblk : Block),
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
      m.blocks winBid = some wblk ∧ ss ≤ wblk.size ∧
      ReadBufPre prog gEnv m0 os0 m os [.ptr sb soff, .ptr winBid (Int64.ofNat ss), .int .u32 hv] := by
  obtain ⟨hc, hv', ws, ss, hH', hws, hss, hcl⟩ := h3
  have e := ds_reg_u32_uniq hH' hH
  subst hv'
  have hT := hc.1.2.2.2.2.2.2.2.1
  obtain ⟨hlib, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htc, hinv, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwr, hfz, hacc, hmsg, hpor, hfr, hstk, hnl, hsbo, hdisjO, hinE, hleE, hErrE⟩ := hT
  subst hstd
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, winSize, _, _, _, w4, _, _, _, _, _,
    hwin, ⟨blk, hblk, _, hbp, hbsz, _⟩, _⟩
  obtain ⟨wsz, ws2, ss2, look, bs, hwz, hws2, hss2, hbs, _, _, hl2, _, _⟩ := ds_inv_win hinv
  have e1 : ws2 = ws := Option.some.inj (hws2.symm.trans hws)
  have e2 : ss2 = ss := Option.some.inj (hss2.symm.trans hss)
  have e3 : winSize = ws := Option.some.inj (w4.symm.trans hws)
  subst ws2 ss2
  rw [e3] at hbsz
  obtain ⟨hmin, _⟩ := hcl sb soff aIn bs wsz hstrm rai hbs hwz
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  obtain ⟨A1, A2, A3⟩ := ds_fill_arith ss ws blk.size hv.toNat aIn hmin hbsz hszlt (by omega)
  have hto64 : (Int64.ofNat ss).toInt = (ss : Int) := int64_ofNat_toInt_dw A1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  -- the input's block is the entry input block, disjoint from the state
  have hinD : aIn = 0 ∨ DisjointFrom nIn (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    · right
      rcases hinE with h0 | ⟨hd, _⟩
      · omega
      · rcases Nat.lt_or_ge aIn aInE with hlt | hge
        · obtain ⟨ib, ioff, rfl, rfl, _⟩ := hnil hlt
          intro b hb
          simp only [PtrBlock, Option.some.injEq] at hb
          subst hb
          exact hd _ rfl
        · rw [hnie (by omega)]; exact hd
  obtain ⟨stB3, fl3, hargs3, hacc3⟩ := hpreE.2
  have est3 : stB3 = dw.stBid := by
    have := (List.cons.inj hargs3).1
    simp only [Val.ptr.injEq, and_true] at this; exact this.symm
  subst est3
  obtain ⟨tin, htin⟩ := (hacc (hacc3 sb soff hstrmE)).1
  refine ⟨sb, soff, dw.winBid, ss, blk, hstrm, hwin, hss, hblk, A3, hlib, .ptr sb soff,
    .ptr dw.winBid (Int64.ofNat ss), hv, sb, soff, dw, nIn, aIn, rfl, rfl, htc, hinv.toWindowInv,
    ⟨tin, htin⟩, hsbo, rni, rai, ?_, ?_⟩
  · rcases hinD with h0 | hd
    · exact Or.inl h0
    · rcases hrdi with h0 | hr
      · exact Or.inl h0
      · exact Or.inr ⟨hr, fun b hb hh => hd b hb (hh.elim Or.inr Or.inl)⟩
  · rcases hinD with h0 | hd
    · exact Or.inr (Or.inl h0)
    · refine Or.inr (Or.inr ⟨⟨dw.winBid, _, blk, rfl, hblk, hbp, inBounds_iff.mpr ⟨by rw [hto64]; omega,
        by rw [hto64, Int.toNat_natCast]; exact A2⟩⟩, ?_, ?_⟩)
      · intro b hb
        simp only [PtrBlock, Option.some.injEq] at hb
        subst hb
        rintro (h1 | h1 | h1 | h1 | h1)
        · exact hsbo (by rw [← h1]; simp [DeflateWitness.ownedList])
        · exact hnd.1.1 h1.symm
        · exact hnd.2.1.1 h1
        · exact hnd.2.1.2.1 h1
        · exact hnd.2.1.2.2 h1
      · exact separatedSlices_of_ptrBlock_ne fun heq => by
          rcases hb0 : PtrBlock nIn with _ | b0
          · rw [hb0] at heq; simp [PtrBlock] at heq
          · rw [hb0] at heq
            simp only [PtrBlock, Option.some.injEq] at heq
            subst heq
            exact hd _ hb0 (Or.inl (by simp [DeflateWitness.ownedList]))

/-- State after `read_buf(...)` in the fill body (`n`: register count at the block entry). -/
def DsFill1 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ (sp : SymState) (hv : BitVec IntKind.u32.bits), DsC1C prog gEnv m0 os0 s0 stBid flush sp ∧
    sp.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧ hv ≠ 0 ∧ sp.stack = [] ∧ sp.regs.length = n ∧
    s.regs = sp.regs ∧ s.stack = [] ∧
    ∃ (sb : BlockId) (soff : Int64) (winBid : BlockId) (ss : Nat) (rv : Val),
      readField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
      readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
      FrozenReadBufPost prog gEnv m0 os0 sp.mem sp.os [.ptr sb soff, .ptr winBid (Int64.ofNat ss), .int .u32 hv]
        rv s.mem s.os

/-- Obligation (C1 fill, after `read_buf`): `s->strstart += have; s->insert += MIN(have, s->w_size - s->insert);`
and the block exit, ready for the `high_water` update. -/
def DsTailFill2VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsFill1 prog gEnv m0 os0 s0 stBid flush n s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := fun t => DsHwPre prog stBid (DsTailD prog gEnv m0 os0 s0 stBid flush) (t.exitBlock n 0) } s
      [dsF2, dsF3 prog gEnv m0 os0]

theorem dsTailFillVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hF2 : DsTailFill2VC h userExt) : DsTailFillVC h userExt := by
  intro K s0 s stBid flush mb used hv hr0 hs0 hent h3 hH hnz hR
  obtain ⟨r, stk, m, os⟩ := s
  have h3' := h3
  obtain ⟨hc, _⟩ := h3'
  obtain ⟨⟨hstk, _, hsr, _, _, _, _, _, _, _, _, _, _, _, _, _, hoth, _⟩, _, _⟩ := hc
  simp only at hstk hsr hoth hH
  subst hstk
  obtain ⟨sb, soff, winBid, ss, wblk, hstrm, hwin, hss, hwb, hssz, hpre⟩ := ds_fill_pre h3 hH
  have hreg : r.lookup "read_buf" = none := hoth _ (by simp)
  rw [dsC7Body_shape, vcStmtGen_block_cons_mk]
  have e : [dsF1, dsF2, dsF3 prog gEnv m0 os0] = [dsF1] ++ [dsF2, dsF3 prog gEnv m0 os0] := rfl
  rw [e]
  refine vcStmtListGen_append (J := DsFill1 prog gEnv m0 os0 s0 stBid flush r.length)
    (fun _ => rfl) (fun _ => rfl) (ds_list_single ?_)
    (fun s' hs' => hF2 (dsBlockK K r.length) s0 s' stBid flush mb used r.length hr0 hs0 hent hs' hR)
  exact ds_fill_call_vc h userExt hsr hH hreg hstrm hwin hss hwb hssz hpre
    (fun rv m' os' hpo => ⟨SymState.mk r [] m os, hv, h3, hH, hnz, rfl, rfl, rfl, rfl, sb, soff, winBid, ss, rv,
      hstrm, hwin, hss, hpo⟩)

end Zlib.Proof
