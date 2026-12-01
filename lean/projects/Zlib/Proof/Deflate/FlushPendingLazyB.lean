import Zlib.Proof.Deflate.FlushPendingLazyA

/-!
# `flush_pending` over `DeflateStateInvLazy`, part B (`Zlib.Proof.DeflateFlushPendingLazyB`): copies (suffix `Lz`) of
`DeflateReset.lean`'s `flushPending_vcFn` and its helpers, against `trFlushBitsSpecLazy`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (BitStreamHeap BV16 deflateCoreLazy_bitStream_setup fd_pending
  internalStateSchemaComplete_of_init localEffect_tighten_of_framePreserved cmpOrd_gt_true cmpOrd_gt_false
  cmpOrd_eq_true cmpOrd_eq_false localEffect_of_mem_ext
  deflateStateInvLazy_congr_all stackSlotExt_deflateStateInvLazy stackSlotExt_deflateStateInvLazy_back
  stackSlotExt_drop_deflateStateInvLazy FramePreserved.dropBlks_step StackPostPreserved.dropBlks_step)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "sa_read " hs:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus vc_field_vals_tac))

noncomputable def flushPendingSpecsLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)))
    (Zlib.Proof.trFlushBitsSpecLazy h userExt).spec

theorem flushPending_zero_postLz {prog : Prog} {gEnv : Env} {m0 m m1 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {nextOut : Val}
    {availOut pend pend' bv bv' : Nat} {mb0 : BlockId → Prop}
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInvLazy prog.tags gEnv m1 (.ptr sb soff) dw)
    (hsb1 : m1.blocks sb = m.blocks sb)
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut)
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (hp0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hp1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pend')
    (hbv0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hbv1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv')
    (hbv_eq : bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv))
    (hp_eq : pend' = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0))
    (hbb_un : bv < 8 →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf")
    (hun1 : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hfp1 : FramePreserved m m1 (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)))
    (hspp1 : StackPostPreserved m m1 (fun _ => False))
    (hnhl1 : NoHeapLeak m m1 (fun _ => False))
    (heff1 : LocalEffect m m1 os os [] mb0 (fun _ => False) (fun _ => False))
    (hlen0 : min pend' availOut = 0) :
    FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr sb soff] .void m1 os := by
  have heff := localEffect_tighten_of_framePreserved heff1 hfp1
  have hlen0' : min (pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) availOut = 0 := by
    rw [← hp_eq]; exact hlen0
  refine ⟨⟨rfl, rfl, hlib1, .ptr sb soff, sb, soff, dw, nextOut, nextOut, availOut, availOut,
    pend, pend', bv, bv', rfl, rfl, hinv, hinv1,
    fun hacc => hacc.congr_block hsb1,
    fun fld _ => readField?_congr_block prog.tags hsb1,
    fun fld hfld => hun1 fld (fun hm => hfld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with h | h | h <;> simp [h])),
    r_no, r_ao, (readField?_congr_block prog.tags hsb1).trans r_no,
    (readNatField?_congr_block prog.tags hsb1).trans r_ao,
    hp0, hp1, hbv0, hbv1, hbv_eq, hbb_un, ?_⟩,
    sb, soff, dw, nextOut, availOut, pend, bv, [], fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid),
    rfl, hinv, r_no, r_ao, hp0, hbv0, heff, ?_, fun h0 => by
      obtain ⟨eblk, heb, _, _, _, hek⟩ := hlib1.2.2.errnoValid
      have hne_st : os.errnoBlk ≠ dw.stBid := fun he => by
        obtain ⟨b0, hb0, hk0, _⟩ := hinv1.1.2.1
        rw [← he, heb] at hb0; cases hb0; rw [hek] at hk0; cases hk0
      have hne_pb : os.errnoBlk ≠ dw.pbufBid := fun he => by
        obtain ⟨b0, hb0, hk0, _⟩ := hinv1.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
        rw [← he, heb] at hb0; cases hb0; rw [hek] at hk0; cases hk0
      have hs0 : (m.blocks os.errnoBlk).isSome = true := by obtain ⟨b, hb, _⟩ := h0; rw [hb]; rfl
      exact h0.congr (hfp1.1 _ hs0 (fun hA => hA.elim hne_st (fun h => hne_pb h.2)))⟩
  · dsimp only
    rw [hlen0']
    refine ⟨by omega, by rw [hp_eq]; omega, fun hz => pendingOut_zero_of_invLz hinv1 hp1 hz,
      fun _ => rfl, fun hpos => absurd hpos (by omega),
      fun _ => PreservesOutsideRange.of_blocks_eq hsb1,
      fun _ _ _ hpos _ => absurd hpos (by omega), ?_, ?_, hnhl1⟩
    · exact ⟨fun b hs hna => hfp1.1 b hs (fun hm => hna (Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h))))),
        fun b blk h0 h1 hna => hfp1.2 b blk h0 h1
          (fun hm => hna (Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h)))))⟩
    · exact ⟨hspp1.1, fun b blk hb hk => ⟨fun _ => (hspp1.2 b blk hb hk).1 id, (hspp1.2 b blk hb hk).2⟩⟩
  · dsimp only
    intro b hb
    rcases hb with ht | hm
    · exact absurd ht (touchesBlock_nil b)
    · exact Or.inr (hm.elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- Output may share the stream allocation when the writable slices are disjoint. -/
def FlushOutputStreamDisjoint (sb : BlockId) (soff : Int64) (nextOut : Val) (availOut : Nat) : Prop :=
  ∀ ob ooff, nextOut = .ptr ob ooff →
    ob ≠ sb ∨ ooff.toInt.toNat + availOut ≤ soff.toInt.toNat ∨
      soff.toInt.toNat + zStreamSchema.size ≤ ooff.toInt.toNat

/-- Remaining obligation of `flush_pending` (statements after `if (len == 0) return;` when `len > 0`). -/
def FlushPendingPosOblLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m m1 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (lenBv : BitVec 32)
    (k : ContPost) (nextOut : Val) (availOut pend pend' bv bv' to0 : Nat) (mb0 : BlockId → Prop)
    (vals1 vals2 : FieldVals),
    (LibGlobalsOk prog gEnv m0 os0 m1 os) →
    (DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw) →
    (DeflateStateInvLazy prog.tags gEnv m1 (.ptr sb soff) dw) →
    (sb ∉ dw.ownedList) →
    (m1.blocks sb = m.blocks sb) →
    (readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut) →
    (readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut) →
    (readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to0) →
    (availOut = 0 ∨ (Writable m nextOut availOut ∧ DisjointFrom nextOut (fun b => b ∈ dw.ownedList) ∧
      FlushOutputStreamDisjoint sb soff nextOut availOut)) →
    (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend) →
    (readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pend') →
    (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv) →
    (readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv') →
    (bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv)) →
    (pend' = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)) →
    (bv < 8 → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_buf" = readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf") →
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld = readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) →
    (FramePreserved m m1 (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid))) →
    (StackPostPreserved m m1 (fun _ => False)) →
    (NoHeapLeak m m1 (fun _ => False)) →
    (LocalEffect m m1 os os [] mb0 (fun _ => False) (fun _ => False)) →
    (StructAt prog.tags m1 sb soff zStreamSchema true vals1) →
    (StructAt prog.tags m1 dw.stBid 0 internalStateSchema true vals2) →
    (vals1 "next_out" = some nextOut) →
    (vals1 "avail_out" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits availOut))) →
    (vals1 "total_out" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits to0))) →
    (vals2 "pending" = some (.int .u64 (BitVec.ofNat 64 pend'))) →
    (availOut < 2 ^ IntKind.u32.bits) →
    (pend' < 2 ^ 32) →
    (bv' < 8) →
    (lenBv.toNat = min pend' availOut) →
    (0 < lenBv.toNat) →
    (∀ m', FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr sb soff] .void m' os → k.normal { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m', os := os }) →
    vcStmtListGen true prog zlibPointerConfig (flushPendingSpecsLz h userExt).toContracts gEnv CTy.void k
      { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m1, os := os }
      flushPendingTail

theorem flushPending_rest_vcLz {prog : Prog} {gEnv : Env} {m0 m m1 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {lenBv : BitVec 32} {k : ContPost}
    {nextOut : Val} {availOut pend pend' bv bv' to0 : Nat} {mb0 : BlockId → Prop} {vals1 vals2 : FieldVals}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os)
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
    (hinv1 : DeflateStateInvLazy prog.tags gEnv m1 (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList)
    (hsb1 : m1.blocks sb = m.blocks sb)
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut)
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (r_to : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to0)
    (hout_or : availOut = 0 ∨ (Writable m nextOut availOut ∧ DisjointFrom nextOut (fun b => b ∈ dw.ownedList) ∧
      FlushOutputStreamDisjoint sb soff nextOut availOut))
    (hp0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hp1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some pend')
    (hbv0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv)
    (hbv1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv')
    (hbv_eq : bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv))
    (hp_eq : pend' = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0))
    (hbb_un : bv < 8 →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf")
    (hun1 : ∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hfp1 : FramePreserved m m1 (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)))
    (hspp1 : StackPostPreserved m m1 (fun _ => False))
    (hnhl1 : NoHeapLeak m m1 (fun _ => False))
    (heff1 : LocalEffect m m1 os os [] mb0 (fun _ => False) (fun _ => False))
    (hs1 : StructAt prog.tags m1 sb soff zStreamSchema true vals1)
    (hd1 : StructAt prog.tags m1 dw.stBid 0 internalStateSchema true vals2)
    (hv1_no : vals1 "next_out" = some nextOut)
    (hv1_ao : vals1 "avail_out" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits availOut)))
    (hv1_to : vals1 "total_out" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits to0)))
    (hv2_pd : vals2 "pending" = some (.int .u64 (BitVec.ofNat 64 pend')))
    (hao_lt : availOut < 2 ^ IntKind.u32.bits) (hpend'_lt : pend' < 2 ^ 32) (hbv'_lt : bv' < 8)
    (hlen : lenBv.toNat = min pend' availOut)
    (hpos : FlushPendingPosOblLz h userExt)
    (hk_ret : ∀ m', FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr sb soff] .void m' os →
      k.onReturn .void m' os)
    (hk_norm : ∀ m', FlushPendingPostLazyC prog gEnv m0 os0 m os [.ptr sb soff] .void m' os →
      k.normal { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig (flushPendingSpecsLz h userExt).toContracts gEnv CTy.void k
      { regs := flushPendingRegs sb soff dw.stBid (.int .u32 lenBv), stack := [], mem := m1, os := os }
      flushPendingRest := by
  rw [flushPendingRest, flushPendingTail, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk,
    vcExprR_var_mk]
  simp only [flushPendingRegs, RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  have hA : valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 lenBv)) = (lenBv.toNat : Int) := by
    show ((BitVec.ofInt 32 (lenBv.toNat : Int)).toNat : Int) = lenBv.toNat
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lenBv.isLt]
  have hB : valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
    decide
  by_cases hlen0 : lenBv.toNat = 0
  · have hcmp0 : Sem.cmpOrd .eq
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 lenBv)))
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) = true := by
      rw [hA, hB]; simp [Sem.cmpOrd, hlen0]
    unfold vcBranch vcTruthy; simp only [hcmp0, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcStmtGen_returnStmt_none_mk]
    refine ⟨rfl, ?_⟩
    dsimp only [SymState.exitFn]; try simp only [freeStack_nil]
    exact hk_ret m1 (flushPending_zero_postLz hlib1 hinv hinv1 hsb1 r_no r_ao hp0 hp1 hbv0 hbv1 hbv_eq hp_eq
      hbb_un hun1 hfp1 hspp1 hnhl1 heff1 (by omega))
  · have hcmp0 : Sem.cmpOrd .eq
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 lenBv)))
        (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) = false := by
      rw [hA, hB]; simp [Sem.cmpOrd, hlen0]
    unfold vcBranch vcTruthy; simp only [hcmp0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hpos m m1 os sb soff dw lenBv k nextOut availOut pend pend' bv bv' to0 mb0 vals1 vals2
      hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1 hbv_eq hp_eq hbb_un hun1 hfp1 hspp1 hnhl1 heff1 hs1 hd1 hv1_no hv1_ao hv1_to hv2_pd hao_lt hpend'_lt hbv'_lt hlen (Nat.pos_of_ne_zero hlen0) hk_norm

theorem flushPending_vcFnLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hpos : FlushPendingPosOblLz h userExt) :
    vcFn prog zlibPointerConfig (flushPendingSpecsLz h userExt)
      deflateTU_fn_flush_pending flushPendingAnn
      (FlushPendingPreLazy prog gEnv m0 os0)
      (FlushPendingPostLazyC prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, sb, soff, dw, nextOut, availOut, rfl, rfl, htc, hinv,
    ⟨to0, r_to⟩, hsb, r_no, r_ao, hout_or, hsym8⟩
  dsimp only [deflateTU_fn_flush_pending, flushPendingAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_flush_pending, List.nil_append, h.globalEnv_eq]
  let ftb := Zlib.Proof.trFlushBitsSpecLazy h userExt
  let fmemcpy := memcpySpec (cfg := zlibPointerConfig) h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)
  have hsym_tb : ftb.spec.sym = "_tr_flush_bits" := ftb.sym_eq
  have hctr_tb : (flushPendingSpecsLz h userExt).toContracts "_tr_flush_bits" = some ftb.spec.toCallContract := by
    dsimp only [flushPendingSpecsLz]
    rw [SpecEnv.toContracts_apply, ← hsym_tb, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_mc : (flushPendingSpecsLz h userExt).toContracts "memcpy" = some fmemcpy.toCallContract := by
    dsimp only [flushPendingSpecsLz]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tb]; decide)]
    change Option.map CallSpec.toCallContract (Zlib.Proof.SpecEnv.insert _ fmemcpy fmemcpy.sym) = _
    rw [Zlib.Proof.SpecEnv.insert_self]; rfl
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have r_st := hinv.1.2.2.1
  have hst_rv := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) r_st
  have hs0 := (typedCell_to_structAt_zStream h htc).withField (fld := "state") (by deflate_schema_field_tac) (by exact hst_rv)
  have sh : SymHeap1 prog.tags m os m os sb soff zStreamSchema _ [] := SymHeap1.init hs0
  -- `unsigned len;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  -- `deflate_state *s = strm->state;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk]
  sh1_read_fld sh
  refine vcCast_of_pure (rv := .ptr dw.stBid 0) rfl ?_
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, Or.inr ⟨_, _, rfl⟩, fun v0 hv0 => ?_⟩
  subst hv0
  rw [vcDeclList_nil_mk, contPost_normal_mk]
  -- `_tr_flush_bits(s);`
  obtain ⟨bv0, r_bvi, hbv0_lo, hbv0_hi⟩ : ∃ bv0 : Int,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv0 ∧ 0 ≤ bv0 ∧ bv0 ≤ 16 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bvx, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, hb1, hb2, _⟩
    exact ⟨bvx, r13, hb1, hb2⟩
  have r_bv := readNatField?_of_readIntField?_nonneg r_bvi hbv0_lo
  obtain ⟨pend0, pbsz0, r_pend, r_pbsz, hpo8, h16, h8⟩ : ∃ pend0 pbsz0,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend0 ∧
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz0 ∧
      (8 ≤ bv0.toNat → readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid 0)) ∧
      (16 ≤ bv0.toNat → pend0 + 2 ≤ pbsz0) ∧ (8 ≤ bv0.toNat → pend0 + 1 ≤ pbsz0) := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, pbs, po, pd, _, _, _, _, _, _, bvx, _, _,
      _, r2, _, r4, r5, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, _, _, _, k9, k10, k11, _⟩
    have hbe : bvx = bv0 := Option.some.inj (r13.symm.trans r_bvi)
    subst hbe
    refine ⟨pd, pbs, r5, r2, fun h8' => ?_, fun h16' => k10 (by omega), fun h8' => k11 (by omega)⟩
    rw [r4, k9 (by omega)]; rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide) h.prog_fnProtos__tr_flush_bits ?_
  dsimp only [CTy.unqual]; rw [hctr_tb]; dsimp only [CallSpec.toCallContract]
  refine ⟨ftb.sym_eq.symm, ftb.retTy_eq.symm, by rw [ftb.paramTys_eq], ftb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, 
     beq_self_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m ftb.spec.paramTys ftb.spec.variadic
      [(.ptr dw.stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr dw.stBid 0] := by
    rw [ftb.paramTys_eq, ftb.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨dw.stBid, 0, rfl⟩)
  rw [hco]; dsimp only; rw [ftb.pre_eq]
  refine ⟨⟨hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, bv0.toNat, pend0, pbsz0, rfl, rfl, rfl,
    hinv.1, hinv.2.toRestTail, hsb, r_bv, r_pend, r_pbsz, hpo8, fun h8' => hsym8 _ r_bv h8', h16, h8⟩, ?_⟩
  intro rv_tb m1 os1 hpo_tb
  rw [ftb.post_eq] at hpo_tb
  rcases hpo_tb with ⟨⟨⟨_, rfl, hlib1, sPtr', strmPtr', dw', pend, pend', bv, bv', harg', hsp', hcore0, hinv1,
    hp0, hp1, hbv0, hbv1, hbv_eq, hp_eq, hbb_un1, hun1, hfp1, hspp1, hnhl1⟩, _, _, _, _, heff1⟩, _⟩
  subst hsp'
  have hst_eq : dw.stBid = dw'.stBid := by
    injection harg' with e; injection e with e1
  have hdw : dw = dw' := (hinv.1.witness_eq' hcore0 hst_eq).1
  subst hdw
  have hstrm' : strmPtr' = .ptr sb soff :=
    Option.some.inj (hcore0.2.2.2.2.2.2.2.1.symm.trans hinv.1.2.2.2.2.2.2.2.1)
  subst hstrm'
  have hpend_eq : pend0 = pend := Option.some.inj (r_pend.symm.trans hp0)
  subst hpend_eq
  have hbv_eq' : bv0.toNat = bv := Option.some.inj (r_bv.symm.trans hbv0)
  subst hbv_eq'
  have hsb_some : (m.blocks sb).isSome = true := Zlib.Proof.TreesCore.DeflateStateInvCoreLazy.strm_blk_some h hinv.1
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hinv.1.1
  have hsb' : sb ≠ dw.stBid ∧ sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid ∧ sb ≠ dw.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact hsb
  have hsb1 : m1.blocks sb = m.blocks sb :=
    hfp1.1 sb hsb_some (fun hc => hc.elim hsb'.1 (fun h' => hsb'.2.2.2.2 h'.2))
  have hbv_lt8 : bv' < 8 := by
    rw [hbv_eq]; split
    · omega
    · split <;> omega
  have hpend'_lt : pend' < 2 ^ 32 := by
    rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, _, pd, _, _, _, _, _, _, _, _, _,
      _, r2, _, _, r5, _, _, _, _, _, _, _, _, _, _, k2, k3, _, _, k6, _⟩
    have := Option.some.inj (r5.symm.trans hp1); omega
  -- strm / s struct views in `m1`
  obtain ⟨hao_lt, hao_rv⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) (by rfl) r_ao
  have hno_rv := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) r_no
  obtain ⟨_, hto_rv⟩ := readVal_u64_of_readNatField?_dw hok_s rfl (by deflate_schema_field_tac) (by rfl) r_to
  have hs1 := ((((typedCell_to_structAt_zStream h htc).withField (fld := "state") (by deflate_schema_field_tac) (by exact hst_rv)
    |>.withField (fld := "avail_out") (by deflate_schema_field_tac) (by exact hao_rv))
    |>.withField (fld := "next_out") (by deflate_schema_field_tac) (by exact hno_rv))
    |>.withField (fld := "total_out") (by deflate_schema_field_tac) (by exact hto_rv)).of_blocks_eq hsb1
  obtain ⟨_, hpd1_rv⟩ := Zlib.Proof.TreesCore.readVal_u64_of_readNatField?_schema hok_d rfl
    Zlib.Proof.TreesCore.fd_pending rfl hp1
  have hd1 := (Zlib.Proof.TreesCore.DeflateStateInvCoreLazy.to_structAt_empty h hinv1.1).withField
    (fld := "pending") (by deflate_schema_field_tac) (by simpa [bv_toInt_zero] using hpd1_rv)
  -- `len = s->pending > strm->avail_out ? strm->avail_out : (unsigned)s->pending;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_cond_mk, vcExprR_binary_mk]
  sa_read hd1
  sa_read hs1
  dsimp only [vcBinary, vcIntBinOp, CTy.decay, CTy.intKind?, CTy.unqual, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.usualArith .u64 .u32 = .u64 from rfl]
  dsimp only [valIntNum, vcBranch, vcTruthy]
  simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  simp only [u32to64_rt_drLz availOut hao_lt]
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rw [u64_mod_drLz pend' hpend'_lt]
  by_cases hgt : availOut < pend'
  · rw [cmpOrd_gt_true (by omega : (availOut : Int) < (pend' : Int))]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    sa_read hs1
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
    simp only [string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits availOut))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
          exact congrArg (Val.int IntKind.u32) (cast_u32_drLz availOut hao_lt)) ?_
    refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
    subst hbv'
    refine flushPending_rest_vcLz h userExt hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1
      hbv_eq hp_eq hbb_un1 hun1 hfp1 hspp1 hnhl1 heff1 hs1 hd1 (by vc_field_vals_tac) (by vc_field_vals_tac)
      (by vc_field_vals_tac) (by vc_field_vals_tac) hao_lt hpend'_lt hbv_lt8 (by show (BitVec.ofNat 32 availOut).toNat = _; rw [ofNat32_toNat_drLz availOut hao_lt]; exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm) hpos
      (fun m' hpo => hpo) (fun m' hpo => ?_)
    dsimp only [SymState.exitBlock, SymState.exitFn, flushPendingRegs]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil, List.length]
    exact hpo
  · rw [cmpOrd_gt_false (by omega : ¬ (availOut : Int) < (pend' : Int))]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    rw [vcExprR_cast_mk]
    sa_read hd1
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits pend'))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
          exact congrArg (Val.int IntKind.u32) (cast_u32_64_drLz pend' hpend'_lt)) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
    simp only [string_beq_eq_decide, String.reduceEq, decide_false,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofNat IntKind.u32.bits pend'))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
          exact congrArg (Val.int IntKind.u32) (cast_u32_drLz pend' hpend'_lt)) ?_
    refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
    subst hbv'
    refine flushPending_rest_vcLz h userExt hlib1 hinv hinv1 hsb hsb1 r_no r_ao r_to hout_or hp0 hp1 hbv0 hbv1
      hbv_eq hp_eq hbb_un1 hun1 hfp1 hspp1 hnhl1 heff1 hs1 hd1 (by vc_field_vals_tac) (by vc_field_vals_tac)
      (by vc_field_vals_tac) (by vc_field_vals_tac) hao_lt hpend'_lt hbv_lt8 (by show (BitVec.ofNat 32 pend').toNat = _; rw [ofNat32_toNat_drLz pend' hpend'_lt]; exact (Nat.min_eq_left (Nat.le_of_not_lt hgt)).symm) hpos
      (fun m' hpo => hpo) (fun m' hpo => ?_)
    dsimp only [SymState.exitBlock, SymState.exitFn, flushPendingRegs]
    simp only [Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil, List.length]
    exact hpo

end Zlib.Proof
