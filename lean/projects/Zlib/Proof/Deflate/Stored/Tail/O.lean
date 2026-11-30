import Zlib.Proof.Deflate.Stored.Tail.N

/-!
# `deflate_stored` final block, sub-segment e2a: `s->block_start += len;` (`Zlib.Proof.DeflateStoredTailO`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_bs_add_val (bs : Int) (len : BitVec IntKind.u32.bits) (h0 : 0 ≤ bs) (h1 : bs < 2 ^ 62) :
    (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits
      (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs)) +
        BitVec.ofInt IntKind.i64.bits (valIntNum .u32 len)))).toInt = bs + len.toNat := by
  have hl : len.toNat < 4294967296 := len.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs) = bs :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .u32 len = (len.toNat : Int) := rfl
  have e4 : (BitVec.ofInt IntKind.i64.bits (len.toNat : Int)).toInt = (len.toNat : Int) :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e2, e1]
  have e3 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs + BitVec.ofInt IntKind.i64.bits (len.toNat : Int)) =
      bs + len.toNat := by
    show (BitVec.ofInt IntKind.i64.bits bs + BitVec.ofInt IntKind.i64.bits (len.toNat : Int)).toInt = _
    rw [BitVec.toInt_add, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega), e4,
      ← BitVec.toInt_ofInt, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)]
  rw [e3]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)

/-- State after `s->block_start += len;`. -/
def DsTailG2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ s1 : SymState, DsTailG1 prog gEnv m0 os0 s0 stBid flush n s1 ∧ s.regs = s1.regs ∧ s.stack = s1.stack ∧
    s.os = s1.os ∧ ∃ (bs : Int) (lenv : BitVec IntKind.u32.bits),
      s1.regs.lookup "len" = some (.int .u32 lenv, .int .u32) ∧
      readIntField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "block_start" = some bs ∧
      MemMutRange s1.mem s.mem stBid 152 160 ∧
      readIntField? prog.tags s.mem (.ptr stBid 0) "internal_state" "block_start" = some (bs + lenv.toNat) ∧
      ∀ fld, fld ≠ "block_start" → readField? prog.tags s.mem (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags s1.mem (.ptr stBid 0) "internal_state" fld

/-- Obligation (final block, sub-segment e2b): `flush_pending(s->strm);` and the block exit. -/
def DsTailEmit3VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailG2 prog gEnv m0 os0 s0 stBid flush n s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := fun t => DsTailE prog gEnv m0 os0 s0 stBid flush (t.exitBlock n 0) } s
      [dsT13Fp prog gEnv m0 os0]

theorem dsTailEmit2VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hE3 : DsTailEmit3VC h userExt) : DsTailEmit2VC h userExt := by
  intro K s0 s stBid flush mb used n hr0 hs0 hent hg1 hR
  obtain ⟨r, stk, m, os⟩ := s
  have hg1' := hg1
  obtain ⟨sh, hg, hreg, hstk, winBid, o, lenv, lastv, hlen, hlast, hpost⟩ := hg1'
  obtain ⟨r0, lenv', lft, hv, lastv', ai, hF, _, hstk0, _, hregs0, hL, _, _, elen, _⟩ := hg
  obtain ⟨⟨⟨_, _, hsr0, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, ⟨bs, hbsR, hbs0⟩, _⟩, _, _, _⟩, hv', mbk, lft', _,
    _, hL', bvN, pbs, wsz, ss, bs', _, _, _, rss, rbs, _, _, elft⟩ := hF
  simp only at hreg hstk hlen hsr0 hT hbsR hL' rss rbs
  have e2 := ds_reg_u32_uniq hL' hL
  have e3 : bs' = bs := Option.some.inj (rbs.symm.trans hbsR)
  subst lft' bs'
  obtain ⟨_, dwT, sbT, soffT, _, _, _, _, _, _, _, _, hstdT, _, _, _, _, _, _, htcT, hinvT, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hsboT, _⟩ := hT
  subst hstdT
  obtain ⟨⟨_, hos', _, sPtr, bufPtr, sl, lst, strmPtr, dw', pd, bvv, pd', hargs, hsp, hinvPre, hinv', _, _, _, _, _, _,
    hflds, hfr, _, _⟩, _⟩ := hpost
  simp only at hos' hflds hfr hinv'
  have esp : sPtr = .ptr dwT.stBid 0 := ((List.cons.inj hargs).1).symm
  rw [esp] at hsp
  have edw : dw'.stBid = dwT.stBid := by
    simp only [Val.ptr.injEq, and_true] at hsp; exact hsp.symm
  have edw' : dw' = dwT := ds_dw_unique hinvPre.1 hinvT.1 edw
  subst dw'
  -- the register `s` and the `len` value
  have hsr : r.lookup "s" = some (.ptr dwT.stBid 0, dsSPtrTy) := by
    rw [hreg, hregs0, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]
    exact hsr0
  have hlenr : r.lookup "len" = some (.int .u32 lenv, .int .u32) := by rw [hreg]; exact hlen
  have hstkE : stk = [] := hstk.trans hstk0
  subst hstkE
  -- facts at the post-call memory `m`
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hbsm : readIntField? prog.tags m (.ptr dwT.stBid 0) "internal_state" "block_start" = some bs := by
    unfold readIntField?; rw [← esp, hflds "block_start" (by decide), esp]; exact hbsR
  obtain ⟨hss32, _⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl rss
  have hbs1 : bs < 2 ^ 62 := by
    have : (lft.toNat : Int) = (ss : Int) - bs := elft
    omega
  obtain ⟨hb1, hb2, hbs_rf⟩ := ds_rf_i64b hok rfl (by deflate_schema_field_tac) rfl hbsm
  have hsb_st : sbT ≠ dwT.stBid := fun e => hsboT (by simp [e, DeflateWitness.ownedList])
  have hsbo' := hsboT
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsbo'
  have hsbS : (sh.mem.blocks sbT).isSome := by
    rcases htcT with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsbE : m.blocks sbT = sh.mem.blocks sbT :=
    hfr.1 sbT hsbS (fun hh => hh.elim (fun e => hsbo'.1 e) (fun e => hsbo'.2.2.2.2 e))
  have zs := TypedCell.to_structAt_empty hokz (ds_typedCell_congr hsbE htcT)
  have ss0 := (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv'.1).withField (fld := "block_start")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hbs_rf)
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss0
  rw [vcStmtListGen_cons_mk]
  unfold dsT13Bs
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl ss0
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_var_mk, hlenr, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound2 (op := .addEq) (bop := .add) (s := SymState.mk r [] m os) (fld := "block_start") sh0 rfl
    (by deflate_schema_field_tac) rfl (by decide) (FieldVals.set_self _ _ _) (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s17f_side bs lenv hbs0 hbs1, ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m4 sh4 hmut4 => ?_⟩
  refine hE3 K s0 _ dwT.stBid flush mb used n hr0 hs0 hent
    ⟨SymState.mk r [] m os, hg1, rfl, rfl, rfl, bs, lenv, hlenr, hbsm, hmut4, ?_,
      fun fld hf => sh4.readField?_unchanged2 hcs rfl (by simp [hf])⟩ hR
  have hrf := sh4.s2.readField?_eq (fld := "block_start") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  unfold readIntField?; rw [hrf]
  simp only [bind, Option.bind, ofIntCast]
  exact congrArg some (ds_bs_add_val bs lenv hbs0 hbs1)

end Zlib.Proof
