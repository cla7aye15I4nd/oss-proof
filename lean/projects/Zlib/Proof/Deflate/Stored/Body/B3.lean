import Zlib.Proof.Deflate.Stored.Body.B2
import Zlib.Proof.Deflate.Stored.InvPbuf

/-!
# `deflate_stored` segment 2b-iii: re-establishing the invariant after the four length bytes, and
statement 16, `flush_pending(s->strm);` (`Zlib.Proof.DeflateStoredBodyB3`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem ds_typedCell_congr {tags : TypeEnv} {m1 m2 : Mem} {sb : BlockId} {soff : Int64} {ty : CTy}
    (heq : m2.blocks sb = m1.blocks sb) (h : TypedCell tags m1 (.ptr sb soff) ty) :
    TypedCell tags m2 (.ptr sb soff) ty := by
  rcases h with ⟨a, b, sblk, hpeq, hsblk, h1, h2, h3⟩
  cases hpeq
  exact ⟨sb, soff, sblk, rfl, heq.trans hsblk, h1, h2, h3⟩

/-- Witness uniqueness: two `DeflateStateInvCore` witnesses with the same state block coincide. -/
theorem ds_dw_unique {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp1 sp2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInvCore tags gEnv m sp1 dw1) (h2 : DeflateStateInvCore tags gEnv m sp2 dw2)
    (hst : dw1.stBid = dw2.stBid) : dw1 = dw2 := by
  obtain ⟨s1, w1, p1, hd1, b1⟩ := dw1
  obtain ⟨s2, w2, p2, hd2, b2⟩ := dw2
  simp only at hst
  subst hst
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wa, _, pa, _, _, _, ⟨_, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wb, _, pb, _, _, _, ⟨_, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩, _⟩
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qa, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qb, _⟩
  have e1 := wa.symm.trans wb
  have e2 := pa.symm.trans pb
  have e3 := ha.symm.trans hb
  have e4 := qa.symm.trans qb
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

/-- One `u8` write into `pending_buf`: invariant, library globals, frame, `sym_next`. -/
theorem ds_write_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {off : Int64} {x : BitVec IntKind.u8.bits}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hsb : sb ∉ dw.ownedList)
    (hsym : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hw : Sem.writeVal m dw.pbufBid off dsBytefTy (.int .u8 x) = some m') :
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 m' os ∧
    (∀ b, b ≠ dw.pbufBid → m'.blocks b = m.blocks b) ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
  have hne : ∀ b, b ≠ dw.pbufBid → m'.blocks b = m.blocks b := fun b hb => writeVal_blocks_ne hw hb
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hst := hne _ hnd.1.2.2.2
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, pblk,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pb1, pb2, pb3, _⟩
  refine ⟨ds_inv_pbuf_bytes hst (hne _ hnd.2.1.2.2) (hne _ hnd.2.2.1.2) (hne _ hnd.2.2.2.1) (hne _ hsb'.2.2.2.2)
      (fun pblk hp => ds_writeVal_u8 rfl rfl hp hw) hsym hinv, ?_, hne,
    (readNatField?_congr_block _ hst).trans hsym⟩
  refine LibGlobalsOk.of_framePreserved hlib ⟨fun b _ hb => hne b hb, fun b blk h0 h1 hb => ?_⟩
    (fun b hm0 hne0 hb => ?_) rfl ?_
  · rw [hne b hb, h0] at h1; cases h1
  · subst hb
    obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hm0
    have hro := (hlib.2.1.1 _ blk0 hb0 hne0).1
    have hm_eq := hlib.2.2.roGlobals _ hm0 hne0
    rw [hb0, pb1] at hm_eq; cases hm_eq; rw [pb3] at hro; cases hro
  · obtain ⟨eblk, heblk, h1, h2, h3, h4⟩ := hlib.2.2.errnoValid
    refine ⟨eblk, ?_, h1, h2, h3, h4⟩
    by_cases he : os.errnoBlk = dw.pbufBid
    · rw [he, pb1] at heblk; cases heblk; rw [pb2] at h4; cases h4
    · rw [hne _ he]; exact heblk

/-- `FlushPendingPre2` at the state after the four length bytes. -/
theorem ds_flush_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s3 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB2 prog gEnv m0 os0 s0 n s3) :
    ∃ sb soff, s3.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
      readField? prog.tags s3.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      FlushPendingPre2 prog gEnv m0 os0 s3.mem s3.os [.ptr sb soff] := by
  have hs0s : s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  obtain ⟨s2, hB1, hr3, _, ho3, stB2, pb, p, m1, m2, m3, x1, x2, x3, x4, hsr2, hpb2, _, _, hw1, hw2, hw3, hw4⟩ :=
    hmid
  obtain ⟨sh, hA, hr2, _, stB1, sl, lastv, hsrh, _, _, hpost⟩ := hB1
  obtain ⟨_, _, hregsA, stA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsA, _, _, _, _, _, _, _, hstL, _⟩ := hA
  have eA : stA = stBid := by
    have := hsA.symm.trans hs0s; cases this; rfl
  subst stA
  have hsh_s : sh.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) := (hregsA "s" (by decide)).trans hs0s
  have e1 : stB1 = stBid := by
    have := hsrh.symm.trans hsh_s; cases this; rfl
  subst stB1
  have e2 : stB2 = stBid := by
    rw [hr2] at hsr2; have := hsr2.symm.trans hsh_s; cases this; rfl
  subst stB2
  obtain ⟨⟨_, hos2, hlib2, sPtr, bufPtr, storedLen, lst, strmPtr, dw, pend, bv, pend', hargs, hsp, hinv_h,
    hinv2, _, _, _, _, _, _, hflds, hfp, _, _⟩, _⟩ := hpost
  subst hsp
  have est : dw.stBid = stBid := by
    have := congrArg List.head? hargs
    simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this.symm
  obtain ⟨hlibh, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, _, _, _, _, _, _,
    htc, hinvL, hx, _, _, _, hto, _, _, rno, rao, _, haOle, _, _, _, hnoe, hnol, hwr, _, _, _, _, _, _, _, _, _,
    hsbo, hdisjO, _, _⟩ := hstL
  have edw : dwL = dw := (ds_dw_unique hinv_h.1 hinvL.1 (est.trans hstd)).symm
  subst dwL
  have estrm : strmPtr = .ptr sbL soffL := by
    have := hinv_h.1.2.2.2.2.2.2.2.1.symm.trans hinvL.1.2.2.2.2.2.2.2.1
    exact Option.some.inj this
  subst estrm
  -- `sym_next = 0` after `_tr_stored_block`
  have hsym2 : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    have : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "sym_next" =
        readNatField? prog.tags sh.mem (.ptr dw.stBid 0) "internal_state" "sym_next" := by
      unfold readNatField?; rw [hflds "sym_next" (by decide)]
    rw [this]; exact hx.2.1
  -- `pb` is the pending buffer
  have epb : pb = dw.pbufBid := by
    rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r3, _⟩
    have := hpb2.symm.trans (est ▸ r3)
    cases this; rfl
  subst epb
  obtain ⟨i1, l1, e1, y1⟩ := ds_write_step hinv2 (hos2 ▸ hlib2) hsbo hsym2 hw1
  obtain ⟨i2, l2, e2, y2⟩ := ds_write_step i1 l1 hsbo y1 hw2
  obtain ⟨i3, l3, e3, y3⟩ := ds_write_step i2 l2 hsbo y2 hw3
  obtain ⟨i4, l4, e4, y4⟩ := ds_write_step i3 l3 hsbo y3 hw4
  have hnd := hinvL.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hframe : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → (sh.mem.blocks b).isSome →
      s3.mem.blocks b = sh.mem.blocks b := fun b h1 h2 hs =>
    (e4 b h2).trans ((e3 b h2).trans ((e2 b h2).trans ((e1 b h2).trans
      (hfp.1 b hs (fun h => h.elim h1 h2)))))
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsbS : (sh.mem.blocks sbL).isSome := by
    rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq; simp [hsblk]
  have hsbE := hframe sbL hsb'.1 hsb'.2.2.2.2 hsbS
  have hdis : aOut ≠ 0 → DisjointFrom nOut (fun b => b ∈ dw.ownedList ∨ b = sbL) := by
    intro hne b hb
    rcases hdisjO with h0 | hdisjO
    · omega
    rcases Nat.lt_or_ge aOut aOE with hlt | hge
    · obtain ⟨ob, ooff, rfl, rfl, _, _⟩ := hnol hlt
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact hdisjO _ rfl
    · rw [hnoe (by omega)] at hb; exact hdisjO b hb
  have hos : s3.os = sh.os := ho3.trans hos2
  refine ⟨sbL, soffL, by rw [hr3, hr2]; exact hsh_s, est ▸ i4.1.2.2.2.2.2.2.2.1, ?_⟩
  rw [hos]
  refine ⟨l4, .ptr sbL soffL, sbL, soffL, dw, nOut, aOut, rfl, rfl, ds_typedCell_congr hsbE htc, i4,
    ?_, hsbo, (readField?_congr_block _ hsbE).trans rno, (readNatField?_congr_block _ hsbE).trans rao, ?_,
    fun _ _ _ => y4⟩
  · obtain ⟨to_, hto'⟩ := hto; exact ⟨to_, (readNatField?_congr_block _ hsbE).trans hto'⟩
  · rcases hwr with h0 | hwr'
    · exact Or.inl h0
    · by_cases hz : aOut = 0
      · exact Or.inl hz
      refine Or.inr ⟨writable_congr_dr (fun b hb => ?_) hwr', hdis hz⟩
      have hd := hdis hz b hb
      have h1 : b ≠ dw.stBid := fun e => hd (Or.inl (by simp [e, DeflateWitness.ownedList]))
      have h2 : b ≠ dw.pbufBid := fun e => hd (Or.inl (by simp [e, DeflateWitness.ownedList]))
      rcases hwr' with ⟨wb, woff, wblk, hpeq, hwb, _⟩
      subst hpeq; simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact hframe _ h1 h2 (by simp [hwb])

end Zlib.Proof

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dsSpecs_flushPending {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (dsSpecs h userExt).toContracts "flush_pending" = some (flushPendingSpec h userExt).spec.toCallContract := by
  have hsym : (flushPendingSpec h userExt).spec.sym = "flush_pending" := (flushPendingSpec h userExt).sym_eq
  dsimp only [dsSpecs]
  rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(readBufSpec h userExt).sym_eq]; decide),
    ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl

def dsS16 : AnnStmt := .expr ((CExpr.var "flush_pending").call [(CExpr.var "s").arrow "strm"])

theorem dsBodyB3_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsBodyB prog gEnv m0 os0).drop 5 = dsS16 :: (dsBodyB prog gEnv m0 os0).drop 6 := rfl

/-- State after statement 16: a `DsMidB2` state `s3` followed by `flush_pending(s->strm)`. -/
def DsMidB3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s4 : SymState) : Prop :=
  ∃ s3 : SymState, DsMidB2 prog gEnv m0 os0 s0 n s3 ∧ s4.regs = s3.regs ∧ s4.stack = s3.stack ∧
    ∃ (stBid sb : BlockId) (soff : Int64),
      s3.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
      readField? prog.tags s3.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      FlushPendingPre2 prog gEnv m0 os0 s3.mem s3.os [.ptr sb soff] ∧
      FrozenFlushPendingPost prog gEnv m0 os0 s3.mem s3.os [.ptr sb soff] .void s4.mem s4.os

/-- Obligation (segment 2b-iv): statements 17-18 (the window copy and `read_buf` into `next_out`)
from a `DsMidB3` state, re-establishing `StoredIterEnd`. -/
def DsBodyB4VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s4 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB3 prog gEnv m0 os0 s0 n s4 →
    (∀ s5, s5.regs.length = s4.regs.length → s5.stack.length = s4.stack.length →
      StoredIterEnd prog gEnv m0 os0 s0 n s5 → K.normal s5) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s4 ((dsBodyB prog gEnv m0 os0).drop 6)

theorem dsBodyB3VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hB4 : DsBodyB4VC h userExt) : DsBodyB3VC h userExt := by
  intro K s0 s3 n stBid flush mb used hr0 hs0 hent hmid hN hR
  obtain ⟨sb, soff, hsr, hstrm, hpre⟩ := ds_flush_pre hr0 hmid
  have hmid' := hmid
  obtain ⟨s2, ⟨sh, ⟨_, hstA, hregsA, _⟩, hr2, hst2, _⟩, hr3, hst3, _⟩ := hmid'
  obtain ⟨r, stk, m, os⟩ := s3
  simp only at hr3 hst3 hsr hstrm hpre
  have hstk0 : stk = [] := hst3.trans (hst2.trans (hstA.trans hs0))
  subst hstk0
  have hreg : r.lookup "flush_pending" = none := by
    rw [hr3, hr2, hregsA _ (by decide), hr0]; rfl
  have hok := internalStateLayoutOK_of_init h
  let ffp := flushPendingSpec h userExt
  have hd : (dsBodyB prog gEnv m0 os0).drop 6 =
      (dsBodyB prog gEnv m0 os0).getD 6 .nop :: (dsBodyB prog gEnv m0 os0).drop 7 := rfl
  rw [dsBodyB3_shape, hd, vcStmtListGen_cons_mk, ← hd]
  unfold dsS16
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos_flush_pending ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_flushPending]; dsimp only [CallSpec.toCallContract]
  refine ⟨ffp.sym_eq, ffp.retTy_eq.symm, by rw [ffp.paramTys_eq], ffp.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append]
  have hco : ∀ ty, Sem.coerceCallArgs m ffp.spec.paramTys ffp.spec.variadic [(Val.ptr sb soff, ty)] =
      some [.ptr sb soff] := by
    intro ty; rw [ffp.paramTys_eq, ffp.variadic_eq]
    exact coerceCallArgs_singleton_scalar (by unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩)
  rw [hco]
  dsimp only
  rw [ffp.pre_eq]
  refine ⟨hpre, fun rv m1 os1 hp => ?_⟩
  rw [ffp.post_eq] at hp
  have hrv : rv = .void := hp.1.1
  subst hrv
  exact hB4 K s0 _ n stBid flush mb used hr0 hs0 hent
    ⟨_, hmid, rfl, rfl, stBid, sb, soff, hsr, hstrm, hpre, hp⟩ hN hR

end Zlib.Proof
